/-
Copyright (C) 2026 Anthony DeRossi
SPDX-License-Identifier: Apache-2.0
Authors: Anthony DeRossi
-/

namespace Syntax

-- Nameless modal μ-calculus using de Bruijn indices, positive normal form
-- Bradfield2018 §2.1
inductive Form (P A : Type) : Nat → Type
  | var {n : Nat} : Fin n → Form P A n
  | prop {n : Nat} : P → Form P A n
  | nprop {n : Nat} : P → Form P A n
  | or {n : Nat} : Form P A n → Form P A n → Form P A n
  | and {n : Nat} : Form P A n → Form P A n → Form P A n
  | dia {n : Nat} : A → Form P A n → Form P A n
  | box {n : Nat} : A → Form P A n → Form P A n
  | mu {n : Nat} : Form P A (n + 1) → Form P A n
  | nu {n : Nat} : Form P A (n + 1) → Form P A n

prefix:max "#" => Form.var
infixr:30 " ∨ " => Form.or
infixr:35 " ∧ " => Form.and
notation:max "⟨" a "⟩" φ:40 => Form.dia a φ
notation:max "[" a "]" φ:40 => Form.box a φ
notation:max "μ, " φ:40 => Form.mu φ
notation:max "ν, " φ:40 => Form.nu φ

abbrev Sent (P A : Type) := Form P A 0

-- Defined operators
def dual {P A : Type} {n : Nat} : Form P A n → Form P A n
  | .var k => #k
  | .prop p => .nprop p
  | .nprop p => .prop p
  | .or φ ψ => dual φ ∧ dual ψ
  | .and φ ψ => dual φ ∨ dual ψ
  | .dia a φ => [a]dual φ
  | .box a φ => ⟨a⟩dual φ
  | .mu φ => ν, dual φ
  | .nu φ => μ, dual φ

-- N.B. This is only defined for sentences.
def not {P A : Type} : Sent P A → Sent P A :=
  dual

notation:max "¬" φ:40 => not φ
