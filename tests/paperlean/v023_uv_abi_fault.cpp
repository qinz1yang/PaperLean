/* Copyright (c) 2026 PaperLean contributors. Released under the Apache 2.0 license. */
#include "runtime/uv/event_loop.h"

extern "C" int v023_uv_configuration_result(int option);
/* Replace only these two host option calls, after including libuv's declarations.
   The error construction, the loop's lock and the result's ownership are production code. */
#define uv_loop_configure(loop, option, ...) v023_uv_configuration_result(static_cast<int>(option))
#include "runtime/uv/event_loop.cpp"
