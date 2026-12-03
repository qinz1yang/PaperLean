/*
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#pragma once
#include <sstream>
#include <string>
#include "util/name.h"

namespace lean {
/* What `name::to_string()` of earlier Lean versions gave: the components joined by `.`, unescaped, as
   `operator<<` prints a name (Lean v4.36.0 removed `name::to_string`). */
inline std::string paperlean_name_string(name const & n) {
    std::ostringstream out;
    out << n;
    return out.str();
}
}
