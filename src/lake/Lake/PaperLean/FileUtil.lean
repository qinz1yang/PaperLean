/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Init.System.IO
import Init.Data.String.TakeDrop
import Init.Data.String.Search
import Init.System.Platform

open System

namespace Lake.PaperLean.FileUtil

@[noinline] public def relPathFrom (root : @& FilePath) (path : FilePath) : FilePath :=
  let rootStr := root.toString
  let pathStr := path.toString
  if pathStr == rootStr then
    ""
  else
    let rootPrefix :=
      if rootStr.endsWith FilePath.pathSeparator.toString then rootStr
      else rootStr ++ FilePath.pathSeparator.toString
    if let some relPath := pathStr.dropPrefix? rootPrefix then
      FilePath.mk relPath.copy
    else
      path

def linkIfNew (tmp path : FilePath) : IO Bool := do
  try IO.FS.hardLink tmp path; return true
  catch
    | .alreadyExists .. => return true
    | _ => return false

def writeNewFileAtomically
  (path : FilePath) (write : IO.FS.Handle → IO Unit) : IO Unit := do
  if (← path.pathExists) then return
  let dir := path.parent.getD "."
  let tmpName := "." ++ path.fileName.getD "tmp" ++ "." ++ toString (← IO.Process.getPID) ++
    "." ++ toString (← IO.monoNanosNow) ++ ".tmp"
  let tmp := dir / tmpName
  let mut linked := false
  try
    IO.FS.withFile tmp .writeNew (fun h => do
      write h
      h.flush)
    linked ← linkIfNew tmp path
  catch _ =>
    pure ()
  try IO.FS.removeFile tmp catch _ => pure ()
  unless linked do
    let h ← try IO.FS.Handle.mk path IO.FS.Mode.writeNew catch
      | .alreadyExists .. => return
      | e => throw e
    write h

@[noinline] public def writeFileIfNew (path : @& FilePath) (content : @& String) : IO Unit :=
  writeNewFileAtomically path fun h => h.putStr content

@[noinline] public def writeBinFileIfNew (path : @& FilePath) (content : @& ByteArray) : IO Unit :=
  writeNewFileAtomically path fun h => h.write content

end Lake.PaperLean.FileUtil
