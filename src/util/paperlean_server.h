/*
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#pragma once

// PaperLean: an exact fork server inside `lean`.
//
// `lean --paperlean-serve <socket>` runs `lean_main` up to the point after `lean_enable_initializer_execution()`
// (the fork point), then serves a unix socket: for a request whose initialization inputs are the same as its own it
// forks a child that installs the request (argv, environment, working directory, umask, resource limits, signal
// state, file descriptors 0, 1 and 2) and goes on exactly as `lean_main` does after the fork point.
// With `PAPERLEAN_LEAN_SERVER=<socket>` set, `lean_main` first asks the server of that socket to run an ordinary
// compile; on any failure before the server has forked, it runs the compile itself as before.
//
// This file declares what `lean_main` (`util/shell.cpp`) calls; the protocol and the exactness argument are in
// `util/paperlean_server.cpp`. Only Linux serves; elsewhere these are stubs that never serve.

namespace lean {
namespace paperlean_server {

// What a forked child continues `lean_main` with.
struct request {
    int argc = 0;
    char ** argv = nullptr;
};

// Client, at the top of `lean_main`, before `lean_initialize`. Without `PAPERLEAN_LEAN_SERVER` it does nothing and
// returns false. Returns true iff a server ran the compile; `rc` is then the exit code `lean_main` returns (a child
// that was killed by a signal makes the client die of that signal instead of returning).
bool client_try(int argc, char ** argv, int & rc);

// Whether the command line is `lean --paperlean-serve <socket>` (exactly that).
bool server_requested(int argc, char ** argv);

// Server, before initialization: records the inputs that initialization reads and checks the socket path. Returns -1 to
// go on with the initialization, or the exit code of the process.
int server_prepare(int argc, char ** argv);

// Server, at the fork point: serves requests. Returns the exit code of the server when it ends, or -1 in a forked
// child, whose request is then installed and `out` set; the child continues with the code after the fork point.
int server_run(request & out);

} // namespace paperlean_server
} // namespace lean
