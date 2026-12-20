import Lake
open Lake DSL

package mclean

@[default_target]
lean_lib MC where
  roots := #[`MC]

def leanVersion : String := s!"v{Lean.versionString}"

require "leanprover-community" / mathlib @ s!"git#{leanVersion}"
