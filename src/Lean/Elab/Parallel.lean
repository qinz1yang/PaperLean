/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Lean.Elab.Task
import Lean.PaperLean.Base

/-!
# Iterator-based parallelization for Lean's tactic monads.

This file provides utilities for running computations in parallel using Lean's task system,
with support for collecting results in different ways.

## Main functions

For each monad (`IO`, `CoreM`, `MetaM`, `TermElabM`, `TacticM`), the following functions are provided:

- `par` / `par'`
  - Run jobs in parallel, collect results in original order
  - Takes `List (MonadM α)`, returns `MonadM (List (Except Error (α × State)))` / `MonadM (List (Except Error α))`
  - All tasks run in parallel, results returned in input order
  - `par` returns state information, `par'` discards state
  - The parent state is restored, retaining fresh-name branches and used macro scopes
  - Errors wrapped in `Except` so all results are collected

- `parIter` / `parIterWithCancel`
  - Run jobs in parallel, iterate over results in original order
  - Takes `List (MonadM α)`, returns iterator
  - `parIterWithCancel` also returns cancellation hook

- `parIterGreedy` / `parIterGreedyWithCancel`
  - Run jobs in parallel, iterate over results in completion order (greedily)
  - Takes `List (MonadM α)`, returns iterator
  - `parIterGreedyWithCancel` also returns cancellation hook

- `parFirst`
  - Run jobs in parallel, return first successful result (by completion order)
  - Cancels remaining tasks after first success (by default)
  - Throws error if all tasks fail

## Implementation notes

The greedy iterator-based functions use `IO.waitAny'` internally to wait for task completion in any order.
The ordered iterator-based functions process tasks sequentially in the original order.

**State threading in iterators:**
The iterators (`parIter`, `parIterGreedy`, and their `WithCancel` variants) preserve state from each
completed task. When you map over an iterator with a monadic function, the monad state will be that at
the conclusion of the monadic action that produced each value. This means:
- For `parIter`: State is threaded sequentially in the original task order
- For `parIterGreedy`: State is threaded in task completion order

This allows you to observe state changes (like logged messages, modified metavariable contexts, etc.)
as tasks complete, unlike `par`/`par'` which restore the parent state captured after starting the tasks.

Iterators do not have `Finite` instances, as we cannot prove termination from the available
information.
-/

public section

namespace Std.Iterators.Types.Internal

/--
Internal state for an iterator over tasks.
Maintains the list of tasks that haven't completed yet.
-/
structure TaskIterator (α : Type w) where
  private tasks : List (Task α)

private instance {α : Type} : Iterator (TaskIterator α) BaseIO α where
  IsPlausibleStep it
    | .yield it' out => True
    | .skip _ => False
    | .done => it.internalState.tasks = []
  step it := do
    match h : it.internalState.tasks with
    | [] =>
        pure <| .deflate ⟨.done, h⟩
    | task :: rest =>
        have hlen : 0 < (task :: rest).length := by simp
        let (result, remaining) ← IO.waitAny' (task :: rest) hlen
        pure <| .deflate ⟨
          .yield ⟨{ tasks := remaining }⟩ result,
          trivial⟩

end Std.Iterators.Types.Internal

namespace IO

open Std Std.Iterators.Types.Internal

/--
Creates an iterator over a list of tasks that yields results in completion order.

Uses `IO.waitAny'` to wait for the next task to complete (whichever finishes first),
then yields that result and continues with the remaining tasks.

The iterator will terminate once all tasks have completed, but we don't provide a `Finite`
instance since we cannot prove termination from the available information.
In practice, if all tasks eventually complete, the iterator will be finite.

## Example
```lean
let tasks : List (Task Nat) ← [
  IO.asTask (pure 1),
  IO.asTask (pure 2),
  IO.asTask (pure 3)
]
let iter := IO.iterTasks tasks
for result in iter do
  IO.println s!"Got result: {result}"
```
-/
private def iterTasks {α : Type} (tasks : List (Task α)) : IterM (α := TaskIterator α) BaseIO α :=
  ⟨{ tasks }⟩

end IO

namespace Lean.Core.CoreM

open Std.Iterators

/--
Runs a list of CoreM computations in parallel and returns:
* a combined cancellation hook for all tasks, and
* an iterator that yields results in original order.

The iterator runs in CoreM, and as it yields each result, it updates the CoreM state
to reflect the state when that particular task completed. This means the state is
threaded through the iteration in the order of the original list.

Results are wrapped in `Except Exception α` so that errors in individual tasks don't stop
the iteration - you can observe all results including which tasks failed.

The iterator will terminate after all jobs complete (assuming they all do complete).
-/
def parIterWithCancel {α : Type} (jobs : List (CoreM α)) := do
  let (cancels, tasks) := (← jobs.mapM asTask).unzip
  let combinedCancel := cancels.forM id
  let iterWithErrors := tasks.iter.mapM fun (task : Task (CoreM α)) => do
    try
      let result ← task.get
      pure (Except.ok result)
    catch e =>
      pure (Except.error e)
  return (combinedCancel, iterWithErrors)

/--
Runs a list of CoreM computations in parallel (without cancellation hook).

Returns an iterator that yields results in original order, wrapped in `Except Exception α`.
-/
def parIter {α : Type} (jobs : List (CoreM α)) :=
  (·.2) <$> parIterWithCancel jobs

/--
Runs a list of CoreM computations in parallel and returns:
* a combined cancellation hook for all tasks, and
* an iterator that yields results in completion order (greedily).

The iterator runs in CoreM, and as it yields each result, it updates the CoreM state
to reflect the state when that particular task completed. This means the state is
threaded through the iteration in task completion order.

Results are wrapped in `Except Exception α` so that errors in individual tasks don't stop
the iteration - you can observe all results including which tasks failed.

The iterator will terminate after all jobs complete (assuming they all do complete).
-/
def parIterGreedyWithCancel {α : Type} (jobs : List (CoreM α)) := do
  let (cancels, tasks) := (← jobs.mapM asTask).unzip
  let combinedCancel := cancels.forM id
  let baseIter := IO.iterTasks tasks
  -- mapM with error handling - execute each task and catch errors
  let iterWithErrors := baseIter.mapM fun taskMonadic => do
    try
      pure (Except.ok (← taskMonadic))
    catch e =>
      pure (Except.error e)
  return (combinedCancel, iterWithErrors)

/--
Runs a list of CoreM computations in parallel (without cancellation hook).

Returns an iterator that yields results in completion order, wrapped in `Except Exception α`.
-/
def parIterGreedy {α : Type} (jobs : List (CoreM α)) :=
  (·.2) <$> parIterGreedyWithCancel jobs

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_corem_par"]
private opaque parPaperLeanOwned {α : Type} (jobs : List (CoreM α)) :
    CoreM (List (Except Exception (α × Core.SavedState)))

@[noinline] private def parPaperLean {α : Type} (jobs : List (CoreM α))
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) :
    EIO Exception (List (Except Exception (α × Core.SavedState))) :=
  parPaperLeanOwned jobs cctx cs

/--
Runs a list of CoreM computations in parallel and collects results in the original order,
including the saved state after each task completes.

Unlike `parIter`, this waits for all tasks to complete and returns results
in the same order as the input list, not in completion order.

Results are wrapped in `Except Exception (α × Core.SavedState)` so that errors in individual
tasks don't stop the collection - you can observe all results including which tasks failed.

Parent CoreM state is restored after collection, including on exception.
Fresh-name generators retain the parent branch allocated when the tasks were started.
Macro scopes used by successful children remain reserved in the parent.
-/
def par {α : Type} (jobs : List (CoreM α)) : CoreM (List (Except Exception (α × Core.SavedState))) :=
  (PaperLean.nativePath jobs).select (parPaperLean jobs) do
  let initialState ← get
  let tasks ← jobs.mapM asTask'
  let mut results := []
  for task in tasks do
    let resultWithState ← observing do
      let result ← task.get
      pure (result, (← saveState))
    results := resultWithState :: results
  set initialState
  return results.reverse

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_corem_par_prime"]
private opaque par'PaperLeanOwned {α : Type} (jobs : List (CoreM α)) :
    CoreM (List (Except Exception α))

@[noinline] private def par'PaperLean {α : Type} (jobs : List (CoreM α))
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) :
    EIO Exception (List (Except Exception α)) :=
  par'PaperLeanOwned jobs cctx cs

/--
Runs a list of CoreM computations in parallel and collects results in the original order,
discarding state information.

Unlike `par`, this doesn't return state information from tasks.

Parent CoreM state is restored after collection, including on exception.
Fresh-name generators retain the parent branch allocated when the tasks were started.
Macro scopes used by successful children remain reserved in the parent.
-/
def par' {α : Type} (jobs : List (CoreM α)) : CoreM (List (Except Exception α)) :=
  (PaperLean.nativePath jobs).select (par'PaperLean jobs) do
  let initialState ← get
  let tasks ← jobs.mapM asTask'
  let mut results := []
  for task in tasks do
    try
      let result ← task.get
      results := .ok result :: results
    catch e =>
      results := .error e :: results
  set initialState
  return results.reverse

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_corem_par_first"]
private opaque parFirstPaperLeanOwned {α : Type} (jobs : List (CoreM α)) (cancel : Bool) : CoreM α := throwError ""

@[noinline] private def parFirstPaperLean {α : Type} (jobs : List (CoreM α)) (cancel : Bool)
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) : EIO Exception α :=
  parFirstPaperLeanOwned jobs cancel cctx cs

/--
Runs a list of CoreM computations in parallel and returns the first successful result
(by completion order, not list order).

If `cancel := true` (the default), cancels all remaining tasks after the first success.
-/
def parFirst {α : Type} (jobs : List (CoreM α)) (cancel : Bool := true) : CoreM α :=
  (PaperLean.nativePath jobs).select (parFirstPaperLean jobs cancel) do
  let (cancelHook, iter) ← parIterGreedyWithCancel jobs
  for result in iter do
    match result with
    | .ok value =>
      if cancel then cancelHook
      return value
    | .error _ => continue
  throwError "All parallel tasks failed"

end Lean.Core.CoreM

namespace Lean.Meta.MetaM

open Std.Iterators

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_metam_par"]
private opaque parPaperLeanOwned {α : Type} (jobs : List (MetaM α)) :
    MetaM (List (Except Exception (α × Meta.SavedState)))

@[noinline] private def parPaperLean {α : Type} (jobs : List (MetaM α))
    (mctx : @& Meta.Context) (ms : @& IO.Ref Meta.State)
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) :
    EIO Exception (List (Except Exception (α × Meta.SavedState))) :=
  parPaperLeanOwned jobs mctx ms cctx cs

/--
Runs a list of MetaM computations in parallel and collects results in the original order,
including the saved state after each task completes.

Unlike `parIter`, this waits for all tasks to complete and returns results
in the same order as the input list, not in completion order.

Results are wrapped in `Except Exception (α × Meta.SavedState)` so that errors in individual
tasks don't stop the collection - you can observe all results including which tasks failed.

Parent MetaM state is restored after collection, including on exception.
Fresh-name generators retain the parent branch allocated when the tasks were started.
Macro scopes used by successful children remain reserved in the parent.
-/
def par {α : Type} (jobs : List (MetaM α)) : MetaM (List (Except Exception (α × Meta.SavedState))) :=
  (PaperLean.nativePath jobs).select (parPaperLean jobs) do
  let initialState ← get
  let tasks ← jobs.mapM asTask'
  let mut results := []
  for task in tasks do
    let resultWithState ← observing do
      let result ← task.get
      pure (result, (← saveState))
    results := resultWithState :: results
  set initialState
  return results.reverse

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_metam_par_prime"]
private opaque par'PaperLeanOwned {α : Type} (jobs : List (MetaM α)) :
    MetaM (List (Except Exception α))

@[noinline] private def par'PaperLean {α : Type} (jobs : List (MetaM α))
    (mctx : @& Meta.Context) (ms : @& IO.Ref Meta.State)
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) :
    EIO Exception (List (Except Exception α)) :=
  par'PaperLeanOwned jobs mctx ms cctx cs

/--
Runs a list of MetaM computations in parallel and collects results in the original order,
discarding state information.

Unlike `par`, this doesn't return state information from tasks.

Parent MetaM state is restored after collection, including on exception.
Fresh-name generators retain the parent branch allocated when the tasks were started.
Macro scopes used by successful children remain reserved in the parent.
-/
def par' {α : Type} (jobs : List (MetaM α)) : MetaM (List (Except Exception α)) :=
  (PaperLean.nativePath jobs).select (par'PaperLean jobs) do
  let initialState ← get
  let tasks ← jobs.mapM asTask'
  let mut results := []
  for task in tasks do
    try
      let result ← task.get
      results := .ok result :: results
    catch e =>
      results := .error e :: results
  set initialState
  return results.reverse

/--
Runs a list of MetaM computations in parallel and returns:
* a combined cancellation hook for all tasks, and
* an iterator that yields results in original order.

The iterator runs in MetaM, and as it yields each result, it updates the MetaM state
to reflect the state when that particular task completed. This means the state is
threaded through the iteration in the order of the original list.

Results are wrapped in `Except Exception α` so that errors in individual tasks don't stop
the iteration - you can observe all results including which tasks failed.

The iterator will terminate after all jobs complete (assuming they all do complete).
-/
def parIterWithCancel {α : Type} (jobs : List (MetaM α)) := do
  let (cancels, tasks) := (← jobs.mapM asTask).unzip
  let combinedCancel := cancels.forM id
  -- Create iterator that processes tasks sequentially
  let iterWithErrors := tasks.iter.mapM fun (task : Task (MetaM α)) => do
    try
      let result ← task.get
      pure (Except.ok result)
    catch e =>
      pure (Except.error e)
  return (combinedCancel, iterWithErrors)

/--
Runs a list of MetaM computations in parallel (without cancellation hook).

Returns an iterator that yields results in original order, wrapped in `Except Exception α`.
-/
def parIter {α : Type} (jobs : List (MetaM α)) :=
  (·.2) <$> parIterWithCancel jobs

/--
Runs a list of MetaM computations in parallel and returns:
* a combined cancellation hook for all tasks, and
* an iterator that yields results in completion order (greedily).

The iterator runs in MetaM, and as it yields each result, it updates the MetaM state
to reflect the state when that particular task completed. This means the state is
threaded through the iteration in task completion order.

Results are wrapped in `Except Exception α` so that errors in individual tasks don't stop
the iteration - you can observe all results including which tasks failed.

The iterator will terminate after all jobs complete (assuming they all do complete).
-/
def parIterGreedyWithCancel {α : Type} (jobs : List (MetaM α)) := do
  let (cancels, tasks) := (← jobs.mapM asTask).unzip
  let combinedCancel := cancels.forM id
  let baseIter := IO.iterTasks tasks
  -- mapM with error handling - execute each task and catch errors
  let iterWithErrors := baseIter.mapM fun taskMonadic => do
    try
      pure (Except.ok (← taskMonadic))
    catch e =>
      pure (Except.error e)
  return (combinedCancel, iterWithErrors)

/--
Runs a list of MetaM computations in parallel (without cancellation hook).

Returns an iterator that yields results in completion order, wrapped in `Except Exception α`.
-/
def parIterGreedy {α : Type} (jobs : List (MetaM α)) :=
  (·.2) <$> parIterGreedyWithCancel jobs

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_metam_par_first"]
private opaque parFirstPaperLeanOwned {α : Type} (jobs : List (MetaM α)) (cancel : Bool) : MetaM α := throwError ""

@[noinline] private def parFirstPaperLean {α : Type} (jobs : List (MetaM α)) (cancel : Bool)
    (mctx : @& Meta.Context) (ms : @& IO.Ref Meta.State)
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) : EIO Exception α :=
  parFirstPaperLeanOwned jobs cancel mctx ms cctx cs

/--
Runs a list of MetaM computations in parallel and returns the first successful result
(by completion order, not list order).

If `cancel := true` (the default), cancels all remaining tasks after the first success.
-/
def parFirst {α : Type} (jobs : List (MetaM α)) (cancel : Bool := true) : MetaM α :=
  (PaperLean.nativePath jobs).select (parFirstPaperLean jobs cancel) do
  let (cancelHook, iter) ← parIterGreedyWithCancel jobs
  for result in iter do
    match result with
    | .ok value =>
      if cancel then cancelHook
      return value
    | .error _ => continue
  throwError "All parallel tasks failed"

end Lean.Meta.MetaM

namespace Lean.Elab.Term.TermElabM

open Std.Iterators

/--
Runs a list of TermElabM computations in parallel and returns:
* a combined cancellation hook for all tasks, and
* an iterator that yields results in original order.

The iterator runs in TermElabM, and as it yields each result, it updates the TermElabM state
to reflect the state when that particular task completed. This means the state is
threaded through the iteration in the order of the original list.

Results are wrapped in `Except Exception α` so that errors in individual tasks don't stop
the iteration - you can observe all results including which tasks failed.

The iterator will terminate after all jobs complete (assuming they all do complete).
-/
def parIterWithCancel {α : Type} (jobs : List (TermElabM α)) := do
  let (cancels, tasks) := (← jobs.mapM asTask).unzip
  let combinedCancel := cancels.forM id
  -- Create iterator that processes tasks sequentially
  let iterWithErrors := tasks.iter.mapM fun (task : Task (TermElabM α)) => do
    try
      let result ← task.get
      pure (Except.ok result)
    catch e =>
      pure (Except.error e)
  return (combinedCancel, iterWithErrors)

/--
Runs a list of TermElabM computations in parallel (without cancellation hook).

Returns an iterator that yields results in original order, wrapped in `Except Exception α`.
-/
def parIter {α : Type} (jobs : List (TermElabM α)) :=
  (·.2) <$> parIterWithCancel jobs

/--
Runs a list of TermElabM computations in parallel and returns:
* a combined cancellation hook for all tasks, and
* an iterator that yields results in completion order (greedily).

The iterator runs in TermElabM, and as it yields each result, it updates the TermElabM state
to reflect the state when that particular task completed. This means the state is
threaded through the iteration in task completion order.

Results are wrapped in `Except Exception α` so that errors in individual tasks don't stop
the iteration - you can observe all results including which tasks failed.

The iterator will terminate after all jobs complete (assuming they all do complete).
-/
def parIterGreedyWithCancel {α : Type} (jobs : List (TermElabM α)) := do
  let (cancels, tasks) := (← jobs.mapM asTask).unzip
  let combinedCancel := cancels.forM id
  let baseIter := IO.iterTasks tasks
  -- mapM with error handling - execute each task and catch errors
  let iterWithErrors := baseIter.mapM fun taskMonadic => do
    try
      pure (Except.ok (← taskMonadic))
    catch e =>
      pure (Except.error e)
  return (combinedCancel, iterWithErrors)

/--
Runs a list of TermElabM computations in parallel (without cancellation hook).

Returns an iterator that yields results in completion order, wrapped in `Except Exception α`.
-/
def parIterGreedy {α : Type} (jobs : List (TermElabM α)) :=
  (·.2) <$> parIterGreedyWithCancel jobs

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_termelabm_par"]
private opaque parPaperLeanOwned {α : Type} (jobs : List (TermElabM α)) :
    TermElabM (List (Except Exception (α × Term.SavedState)))

@[noinline] private def parPaperLean {α : Type} (jobs : List (TermElabM α))
    (tctx : @& Term.Context) (ts : @& IO.Ref Term.State)
    (mctx : @& Meta.Context) (ms : @& IO.Ref Meta.State)
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) :
    EIO Exception (List (Except Exception (α × Term.SavedState))) :=
  parPaperLeanOwned jobs tctx ts mctx ms cctx cs

/--
Runs a list of TermElabM computations in parallel and collects results in the original order,
including the saved state after each task completes.

Unlike `parIter`, this waits for all tasks to complete and returns results
in the same order as the input list, not in completion order.

Results are wrapped in `Except Exception (α × Term.SavedState)` so that errors in individual
tasks don't stop the collection - you can observe all results including which tasks failed.

Parent TermElabM state is restored after collection, including on exception.
Fresh-name generators retain the parent branch allocated when the tasks were started.
Macro scopes used by successful children remain reserved in the parent.
-/
def par {α : Type} (jobs : List (TermElabM α)) : TermElabM (List (Except Exception (α × Term.SavedState))) :=
  (PaperLean.nativePath jobs).select (parPaperLean jobs) do
  let initialState ← get
  let tasks ← jobs.mapM asTask'
  let mut results := []
  for task in tasks do
    try
      let result ← task.get
      let taskState ← saveState
      results := .ok (result, taskState) :: results
    catch e =>
      results := .error e :: results
  set initialState
  return results.reverse

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_termelabm_par_prime"]
private opaque par'PaperLeanOwned {α : Type} (jobs : List (TermElabM α)) :
    TermElabM (List (Except Exception α))

@[noinline] private def par'PaperLean {α : Type} (jobs : List (TermElabM α))
    (tctx : @& Term.Context) (ts : @& IO.Ref Term.State)
    (mctx : @& Meta.Context) (ms : @& IO.Ref Meta.State)
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) :
    EIO Exception (List (Except Exception α)) :=
  par'PaperLeanOwned jobs tctx ts mctx ms cctx cs

/--
Runs a list of TermElabM computations in parallel and collects results in the original order,
discarding state information.

Unlike `par`, this doesn't return state information from tasks.

Parent TermElabM state is restored after collection, including on exception.
Fresh-name generators retain the parent branch allocated when the tasks were started.
Macro scopes used by successful children remain reserved in the parent.
-/
def par' {α : Type} (jobs : List (TermElabM α)) : TermElabM (List (Except Exception α)) :=
  (PaperLean.nativePath jobs).select (par'PaperLean jobs) do
  let initialState ← get
  let tasks ← jobs.mapM asTask'
  let mut results := []
  for task in tasks do
    try
      let result ← task.get
      results := .ok result :: results
    catch e =>
      results := .error e :: results
  set initialState
  return results.reverse

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_termelabm_par_first"]
private opaque parFirstPaperLeanOwned {α : Type} (jobs : List (TermElabM α)) (cancel : Bool) : TermElabM α := throwError ""

@[noinline] private def parFirstPaperLean {α : Type} (jobs : List (TermElabM α)) (cancel : Bool)
    (tctx : @& Term.Context) (ts : @& IO.Ref Term.State)
    (mctx : @& Meta.Context) (ms : @& IO.Ref Meta.State)
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) : EIO Exception α :=
  parFirstPaperLeanOwned jobs cancel tctx ts mctx ms cctx cs

/--
Runs a list of TermElabM computations in parallel and returns the first successful result
(by completion order, not list order).

If `cancel := true` (the default), cancels all remaining tasks after the first success.
-/
def parFirst {α : Type} (jobs : List (TermElabM α)) (cancel : Bool := true) : TermElabM α :=
  (PaperLean.nativePath jobs).select (parFirstPaperLean jobs cancel) do
  let (cancelHook, iter) ← parIterGreedyWithCancel jobs
  for result in iter do
    match result with
    | .ok value =>
      if cancel then cancelHook
      return value
    | .error _ => continue
  throwError "All parallel tasks failed"

end Lean.Elab.Term.TermElabM

namespace Lean.Elab.Tactic.TacticM

open Std.Iterators

/--
Runs a list of TacticM computations in parallel and returns:
* a combined cancellation hook for all tasks, and
* an iterator that yields results in original order.

The iterator runs in TacticM, and as it yields each result, it updates the TacticM state
to reflect the state when that particular task completed. This means the state is
threaded through the iteration in the order of the original list.

Results are wrapped in `Except Exception α` so that errors in individual tasks don't stop
the iteration - you can observe all results including which tasks failed.

The iterator will terminate after all jobs complete (assuming they all do complete).
-/
def parIterWithCancel {α : Type} (jobs : List (TacticM α)) := do
  let (cancels, tasks) := (← jobs.mapM asTask).unzip
  let combinedCancel := cancels.forM id
  -- Create iterator that processes tasks sequentially
  let iterWithErrors := tasks.iter.mapM fun (task : Task (TacticM α)) => do
    try
      let result ← task.get
      pure (Except.ok result)
    catch e =>
      pure (Except.error e)
  return (combinedCancel, iterWithErrors)

/--
Runs a list of TacticM computations in parallel (without cancellation hook).

Returns an iterator that yields results in original order, wrapped in `Except Exception α`.
-/
def parIter {α : Type} (jobs : List (TacticM α)) :=
  (·.2) <$> parIterWithCancel jobs

/--
Runs a list of TacticM computations in parallel and returns:
* a combined cancellation hook for all tasks, and
* an iterator that yields results in completion order (greedily).

The iterator runs in TacticM, and as it yields each result, it updates the TacticM state
to reflect the state when that particular task completed. This means the state is
threaded through the iteration in task completion order.

Results are wrapped in `Except Exception α` so that errors in individual tasks don't stop
the iteration - you can observe all results including which tasks failed.

The iterator will terminate after all jobs complete (assuming they all do complete).
-/
def parIterGreedyWithCancel {α : Type} (jobs : List (TacticM α)) := do
  let (cancels, tasks) := (← jobs.mapM asTask).unzip
  let combinedCancel := cancels.forM id
  let baseIter := IO.iterTasks tasks
  -- mapM with error handling - execute each task and catch errors
  let iterWithErrors := baseIter.mapM fun taskMonadic => do
    try
      pure (Except.ok (← taskMonadic))
    catch e =>
      pure (Except.error e)
  return (combinedCancel, iterWithErrors)

/--
Runs a list of TacticM computations in parallel (without cancellation hook).

Returns an iterator that yields results in completion order, wrapped in `Except Exception α`.
-/
def parIterGreedy {α : Type} (jobs : List (TacticM α)) :=
  (·.2) <$> parIterGreedyWithCancel jobs

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_tacticm_par"]
private opaque parPaperLeanOwned {α : Type} (jobs : List (TacticM α)) :
    TacticM (List (Except Exception (α × Tactic.SavedState)))

@[noinline] private def parPaperLean {α : Type} (jobs : List (TacticM α))
    (tacCtx : @& Tactic.Context) (tacS : @& IO.Ref Tactic.State)
    (tctx : @& Term.Context) (ts : @& IO.Ref Term.State)
    (mctx : @& Meta.Context) (ms : @& IO.Ref Meta.State)
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) :
    EIO Exception (List (Except Exception (α × Tactic.SavedState))) :=
  parPaperLeanOwned jobs tacCtx tacS tctx ts mctx ms cctx cs

/--
Runs a list of TacticM computations in parallel and collects results in the original order,
including the saved state after each task completes.

Unlike `parIter`, this waits for all tasks to complete and returns results
in the same order as the input list, not in completion order.

Results are wrapped in `Except Exception (α × Tactic.SavedState)` so that errors in individual
tasks don't stop the collection - you can observe all results including which tasks failed.

Parent TacticM state is restored after collection, including on exception.
Fresh-name generators retain the parent branch allocated when the tasks were started.
Macro scopes used by successful children remain reserved in the parent.
-/
def par {α : Type} (jobs : List (TacticM α)) : TacticM (List (Except Exception (α × Tactic.SavedState))) :=
  (PaperLean.nativePath jobs).select (parPaperLean jobs) do
  let initialState ← get
  let tasks ← jobs.mapM asTask'
  let mut results := []
  for task in tasks do
    try
      let result ← task.get
      let taskState ← Tactic.saveState
      results := .ok (result, taskState) :: results
    catch e =>
      results := .error e :: results
  set initialState
  return results.reverse

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_tacticm_par_prime"]
private opaque par'PaperLeanOwned {α : Type} (jobs : List (TacticM α)) :
    TacticM (List (Except Exception α))

@[noinline] private def par'PaperLean {α : Type} (jobs : List (TacticM α))
    (tacCtx : @& Tactic.Context) (tacS : @& IO.Ref Tactic.State)
    (tctx : @& Term.Context) (ts : @& IO.Ref Term.State)
    (mctx : @& Meta.Context) (ms : @& IO.Ref Meta.State)
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) :
    EIO Exception (List (Except Exception α)) :=
  par'PaperLeanOwned jobs tacCtx tacS tctx ts mctx ms cctx cs

/--
Runs a list of TacticM computations in parallel and collects results in the original order,
discarding state information.

Unlike `par`, this doesn't return state information from tasks.

Parent TacticM state is restored after collection, including on exception.
Fresh-name generators retain the parent branch allocated when the tasks were started.
Macro scopes used by successful children remain reserved in the parent.
-/
def par' {α : Type} (jobs : List (TacticM α)) : TacticM (List (Except Exception α)) :=
  (PaperLean.nativePath jobs).select (par'PaperLean jobs) do
  let initialState ← get
  let tasks ← jobs.mapM asTask'
  let mut results := []
  for task in tasks do
    try
      let result ← task.get
      results := .ok result :: results
    catch e =>
      results := .error e :: results
  set initialState
  return results.reverse

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_tacticm_par_first"]
private opaque parFirstPaperLeanOwned {α : Type} (jobs : List (TacticM α)) (cancel : Bool) : TacticM α := throwError ""

@[noinline] private def parFirstPaperLean {α : Type} (jobs : List (TacticM α)) (cancel : Bool)
    (tacCtx : @& Tactic.Context) (tacS : @& IO.Ref Tactic.State)
    (tctx : @& Term.Context) (ts : @& IO.Ref Term.State)
    (mctx : @& Meta.Context) (ms : @& IO.Ref Meta.State)
    (cctx : @& Core.Context) (cs : @& IO.Ref Core.State) : EIO Exception α :=
  parFirstPaperLeanOwned jobs cancel tacCtx tacS tctx ts mctx ms cctx cs

/--
Runs a list of TacticM computations in parallel and returns the first successful result
(by completion order, not list order).

If `cancel := true` (the default), cancels all remaining tasks after the first success.
-/
def parFirst {α : Type} (jobs : List (TacticM α)) (cancel : Bool := true) : TacticM α :=
  (PaperLean.nativePath jobs).select (parFirstPaperLean jobs cancel) do
  let (cancelHook, iter) ← parIterGreedyWithCancel jobs
  for result in iter do
    match result with
    | .ok value =>
      if cancel then cancelHook
      return value
    | .error _ => continue
  throwError "All parallel tasks failed"

end Lean.Elab.Tactic.TacticM

/-! PaperLean implementations (placed at EOF to preserve upstream IR/specialization parity). -/

namespace Lean.Core.CoreM

open Std.Iterators

-- Joining a task installs its whole state, including environment-dependent caches.
-- Restore the whole parent state captured after child name branches were allocated.
-- Macro scopes are monotonic: joining an earlier successful child may have used more than
-- the last child. Its returned names must stay fresh relative to the parent.
private def restoreParent (parent : Core.SavedState) (nextMacroScope : MacroScope) : CoreM Unit :=
  set { parent.toState with nextMacroScope }

private def parPaperLeanImpl {α : Type} (jobs : List (CoreM α)) :
    CoreM (List (Except Exception (α × Core.SavedState))) := do
  let tasks ← jobs.mapM asTask'
  let parent ← Core.saveState
  let nextMacroScope ← IO.mkRef (← getThe Core.State).nextMacroScope
  try
    let mut results := []
    for task in tasks do
      let resultWithState ← observing do
        let result ← task.get
        pure (result, (← saveState))
      results := resultWithState :: results
      let used := (← getThe Core.State).nextMacroScope
      nextMacroScope.modify (max used)
    return results.reverse
  finally
    restoreParent parent (← nextMacroScope.get)

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_corem_par]
private def parPaperLeanExport (jobs : List (CoreM NonScalar)) :
    CoreM (List (Except Exception (NonScalar × Core.SavedState))) :=
  parPaperLeanImpl jobs

private def par'PaperLeanImpl {α : Type} (jobs : List (CoreM α)) :
    CoreM (List (Except Exception α)) := do
  let tasks ← jobs.mapM asTask'
  let parent ← Core.saveState
  let nextMacroScope ← IO.mkRef (← getThe Core.State).nextMacroScope
  try
    let mut results := []
    for task in tasks do
      try
        let result ← task.get
        results := .ok result :: results
      catch e =>
        results := .error e :: results
      let used := (← getThe Core.State).nextMacroScope
      nextMacroScope.modify (max used)
    return results.reverse
  finally
    restoreParent parent (← nextMacroScope.get)

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_corem_par_prime]
private def par'PaperLeanExport (jobs : List (CoreM NonScalar)) :
    CoreM (List (Except Exception NonScalar)) :=
  par'PaperLeanImpl jobs

private def parFirstPaperLeanImpl {α : Type} (jobs : List (CoreM α)) (cancel : Bool) : CoreM α := do
  let (cancels, tasks) := (← jobs.zipIdx.mapM fun (job, i) => asTask do return (i, ← job)).unzip
  let iter := (IO.iterTasks tasks).mapM fun (task : CoreM (Nat × α)) => do
    try pure (Except.ok (← task)) catch e => pure (Except.error e)
  for result in iter do
    match result with
    | .ok (winner, value) =>
      if cancel then
        for (cancelHook, i) in cancels.zipIdx do
          if i != winner then cancelHook
      return value
    | .error _ => continue
  throwError "All parallel tasks failed"

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_corem_par_first]
private def parFirstPaperLeanExport (jobs : List (CoreM NonScalar)) (cancel : Bool) : CoreM NonScalar :=
  parFirstPaperLeanImpl jobs cancel

end Lean.Core.CoreM

namespace Lean.Meta.MetaM

open Std.Iterators

private def restoreParent (parent : Meta.SavedState) (nextMacroScope : MacroScope) : MetaM Unit := do
  Core.CoreM.restoreParent parent.core nextMacroScope
  set parent.meta

private def parPaperLeanImpl {α : Type} (jobs : List (MetaM α)) :
    MetaM (List (Except Exception (α × Meta.SavedState))) := do
  let tasks ← jobs.mapM asTask'
  let parent ← Meta.saveState
  let nextMacroScope ← IO.mkRef (← getThe Core.State).nextMacroScope
  try
    let mut results := []
    for task in tasks do
      let resultWithState ← observing do
        let result ← task.get
        pure (result, (← saveState))
      results := resultWithState :: results
      let used := (← getThe Core.State).nextMacroScope
      nextMacroScope.modify (max used)
    return results.reverse
  finally
    restoreParent parent (← nextMacroScope.get)

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_metam_par]
private def parPaperLeanExport (jobs : List (MetaM NonScalar)) :
    MetaM (List (Except Exception (NonScalar × Meta.SavedState))) :=
  parPaperLeanImpl jobs

private def par'PaperLeanImpl {α : Type} (jobs : List (MetaM α)) :
    MetaM (List (Except Exception α)) := do
  let tasks ← jobs.mapM asTask'
  let parent ← Meta.saveState
  let nextMacroScope ← IO.mkRef (← getThe Core.State).nextMacroScope
  try
    let mut results := []
    for task in tasks do
      try
        let result ← task.get
        results := .ok result :: results
      catch e =>
        results := .error e :: results
      let used := (← getThe Core.State).nextMacroScope
      nextMacroScope.modify (max used)
    return results.reverse
  finally
    restoreParent parent (← nextMacroScope.get)

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_metam_par_prime]
private def par'PaperLeanExport (jobs : List (MetaM NonScalar)) :
    MetaM (List (Except Exception NonScalar)) :=
  par'PaperLeanImpl jobs

private def parFirstPaperLeanImpl {α : Type} (jobs : List (MetaM α)) (cancel : Bool) : MetaM α := do
  let (cancels, tasks) := (← jobs.zipIdx.mapM fun (job, i) => asTask do return (i, ← job)).unzip
  let iter := (IO.iterTasks tasks).mapM fun (task : MetaM (Nat × α)) => do
    try pure (Except.ok (← task)) catch e => pure (Except.error e)
  for result in iter do
    match result with
    | .ok (winner, value) =>
      if cancel then
        for (cancelHook, i) in cancels.zipIdx do
          if i != winner then cancelHook
      return value
    | .error _ => continue
  throwError "All parallel tasks failed"

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_metam_par_first]
private def parFirstPaperLeanExport (jobs : List (MetaM NonScalar)) (cancel : Bool) : MetaM NonScalar :=
  parFirstPaperLeanImpl jobs cancel

end Lean.Meta.MetaM

namespace Lean.Elab.Term.TermElabM

open Std.Iterators

private def restoreParent (parent : Term.SavedState) (nextMacroScope : MacroScope) : TermElabM Unit := do
  Meta.MetaM.restoreParent parent.meta nextMacroScope
  set parent.elab

private def parPaperLeanImpl {α : Type} (jobs : List (TermElabM α)) :
    TermElabM (List (Except Exception (α × Term.SavedState))) := do
  let tasks ← jobs.mapM asTask'
  let parent ← Term.saveState
  let nextMacroScope ← IO.mkRef (← getThe Core.State).nextMacroScope
  try
    let mut results := []
    for task in tasks do
      try
        let result ← task.get
        let taskState ← saveState
        results := .ok (result, taskState) :: results
      catch e =>
        results := .error e :: results
      let used := (← getThe Core.State).nextMacroScope
      nextMacroScope.modify (max used)
    return results.reverse
  finally
    restoreParent parent (← nextMacroScope.get)

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_termelabm_par]
private def parPaperLeanExport (jobs : List (TermElabM NonScalar)) :
    TermElabM (List (Except Exception (NonScalar × Term.SavedState))) :=
  parPaperLeanImpl jobs

private def par'PaperLeanImpl {α : Type} (jobs : List (TermElabM α)) :
    TermElabM (List (Except Exception α)) := do
  let tasks ← jobs.mapM asTask'
  let parent ← Term.saveState
  let nextMacroScope ← IO.mkRef (← getThe Core.State).nextMacroScope
  try
    let mut results := []
    for task in tasks do
      try
        let result ← task.get
        results := .ok result :: results
      catch e =>
        results := .error e :: results
      let used := (← getThe Core.State).nextMacroScope
      nextMacroScope.modify (max used)
    return results.reverse
  finally
    restoreParent parent (← nextMacroScope.get)

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_termelabm_par_prime]
private def par'PaperLeanExport (jobs : List (TermElabM NonScalar)) :
    TermElabM (List (Except Exception NonScalar)) :=
  par'PaperLeanImpl jobs

private def parFirstPaperLeanImpl {α : Type} (jobs : List (TermElabM α)) (cancel : Bool) : TermElabM α := do
  let (cancels, tasks) := (← jobs.zipIdx.mapM fun (job, i) => asTask do return (i, ← job)).unzip
  let iter := (IO.iterTasks tasks).mapM fun (task : TermElabM (Nat × α)) => do
    try pure (Except.ok (← task)) catch e => pure (Except.error e)
  for result in iter do
    match result with
    | .ok (winner, value) =>
      if cancel then
        for (cancelHook, i) in cancels.zipIdx do
          if i != winner then cancelHook
      return value
    | .error _ => continue
  throwError "All parallel tasks failed"

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_termelabm_par_first]
private def parFirstPaperLeanExport (jobs : List (TermElabM NonScalar)) (cancel : Bool) : TermElabM NonScalar :=
  parFirstPaperLeanImpl jobs cancel

end Lean.Elab.Term.TermElabM

namespace Lean.Elab.Tactic.TacticM

open Std.Iterators

private def restoreParent (parent : Tactic.SavedState) (nextMacroScope : MacroScope) : TacticM Unit := do
  Term.TermElabM.restoreParent parent.term nextMacroScope
  set parent.tactic

private def parPaperLeanImpl {α : Type} (jobs : List (TacticM α)) :
    TacticM (List (Except Exception (α × Tactic.SavedState))) := do
  let tasks ← jobs.mapM asTask'
  let parent ← Tactic.saveState
  let nextMacroScope ← IO.mkRef (← getThe Core.State).nextMacroScope
  try
    let mut results := []
    for task in tasks do
      try
        let result ← task.get
        let taskState ← Tactic.saveState
        results := .ok (result, taskState) :: results
      catch e =>
        results := .error e :: results
      let used := (← getThe Core.State).nextMacroScope
      nextMacroScope.modify (max used)
    return results.reverse
  finally
    restoreParent parent (← nextMacroScope.get)

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_tacticm_par]
private def parPaperLeanExport (jobs : List (TacticM NonScalar)) :
    TacticM (List (Except Exception (NonScalar × Tactic.SavedState))) :=
  parPaperLeanImpl jobs

private def par'PaperLeanImpl {α : Type} (jobs : List (TacticM α)) :
    TacticM (List (Except Exception α)) := do
  let tasks ← jobs.mapM asTask'
  let parent ← Tactic.saveState
  let nextMacroScope ← IO.mkRef (← getThe Core.State).nextMacroScope
  try
    let mut results := []
    for task in tasks do
      try
        let result ← task.get
        results := .ok result :: results
      catch e =>
        results := .error e :: results
      let used := (← getThe Core.State).nextMacroScope
      nextMacroScope.modify (max used)
    return results.reverse
  finally
    restoreParent parent (← nextMacroScope.get)

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_tacticm_par_prime]
private def par'PaperLeanExport (jobs : List (TacticM NonScalar)) :
    TacticM (List (Except Exception NonScalar)) :=
  par'PaperLeanImpl jobs

private def parFirstPaperLeanImpl {α : Type} (jobs : List (TacticM α)) (cancel : Bool) : TacticM α := do
  let (cancels, tasks) := (← jobs.zipIdx.mapM fun (job, i) => asTask do return (i, ← job)).unzip
  let iter := (IO.iterTasks tasks).mapM fun (task : TacticM (Nat × α)) => do
    try pure (Except.ok (← task)) catch e => pure (Except.error e)
  for result in iter do
    match result with
    | .ok (winner, value) =>
      if cancel then
        for (cancelHook, i) in cancels.zipIdx do
          if i != winner then cancelHook
      return value
    | .error _ => continue
  throwError "All parallel tasks failed"

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_tacticm_par_first]
private def parFirstPaperLeanExport (jobs : List (TacticM NonScalar)) (cancel : Bool) : TacticM NonScalar :=
  parFirstPaperLeanImpl jobs cancel

end Lean.Elab.Tactic.TacticM
