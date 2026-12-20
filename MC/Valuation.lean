/-
Copyright (C) 2026 Anthony DeRossi
SPDX-License-Identifier: Apache-2.0
Authors: Anthony DeRossi
-/

import MC.Syntax
import Mathlib.Data.Fin.SuccPred

open Syntax

namespace Valuation

variable {S : Type} {n : Nat}

-- Valuations
inductive Val (S : Type) : Nat → Type
  | empty :
    Val S 0
  | extend {n : Nat} (V : Val S n) (X : Set S) :
    Val S (n + 1)

infixl:60 " ▹ " => Val.extend

@[default_instance]
instance : EmptyCollection (Val S 0) := ⟨.empty⟩

def Val.mem {n : Nat} : Val S n → Fin n → Set S
  | extend _ X, 0 => X
  | extend V _, ⟨k + 1, hk⟩ => V.mem ⟨k, Nat.succ_lt_succ_iff.mp hk⟩

def Val.insert {n : Nat} : Val S n → Set S → Fin (n + 1) → Val S (n + 1)
  | V, X, 0 => V ▹ X
  | extend V' X', X, ⟨i + 1, hi⟩ => V'.insert X ⟨i, Nat.succ_lt_succ_iff.mp hi⟩ ▹ X'

notation:max V:arg "[" i "]" => Val.mem V i
notation:max "[" V " << " X "]" i:arg => Val.insert V X i

@[ext]
lemma Val.ext {V W : Val S n} (h : ∀ i, V[i] = W[i]) : V = W := by
  induction n with
  | zero =>
    cases V
    cases W
    rfl
  | succ n ih =>
    cases V with
    | extend V' X =>
      cases W with
      | extend W' Y =>
        congr
        · exact ih fun i => h i.succ
        · exact h 0

lemma Val.mem_extend_zero (V : Val S n) (X : Set S) : (V ▹ X)[0] = X := rfl

lemma Val.mem_extend_succ (V : Val S n) (X : Set S) (i : Fin n) : (V ▹ X)[i.succ] = V[i] := rfl

instance : PartialOrder (Val S n) where
  le V W := ∀ i, V[i] ⊆ W[i]
  le_refl V i := le_rfl
  le_trans V W U hVW hWU i := le_trans (hVW i) (hWU i)
  le_antisymm V W hVW hWV := Val.ext fun i => le_antisymm (hVW i) (hWV i)

instance : HasSubset (Val S n) where
  Subset V W := V ≤ W

lemma Val.extend_mono' {X : Set S} : Monotone (fun (V : Val S n) => V ▹ X) := by
  intro V W hVW i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [Val.mem_extend_succ, Val.mem_extend_succ]
    exact hVW i

lemma Val.extend_mono {V : Val S n} : Monotone (V ▹ ·) := by
  intro X Y hXY i
  cases i using Fin.cases with
  | zero =>
    rw [Val.mem_extend_zero, Val.mem_extend_zero]
    exact hXY
  | succ i => rw [Val.mem_extend_succ, Val.mem_extend_succ]

lemma Val.insert_extend_comm {V : Val S n} {X X' : Set S} {i : Fin (n + 1)} :
    [V << X']i ▹ X = [V ▹ X << X']i.succ := rfl

def Val.compl {n : Nat} : Val S n → Val S n
  | empty => ∅
  | extend V X => V.compl ▹ Xᶜ

instance : HasCompl (Val S n) where
  compl V := V.compl

lemma Val.compl_extend {V : Val S n} {X : Set S} : (V ▹ X)ᶜ = Vᶜ ▹ Xᶜ := rfl

lemma Val.mem_compl {V : Val S n} {i : Fin n} : Vᶜ[i] = V[i]ᶜ := by
  induction V with
  | empty => exact Fin.elim0 i
  | extend V X ih =>
    rw [Val.compl_extend]
    cases i using Fin.cases with
    | zero => rw [Val.mem_extend_zero, Val.mem_extend_zero]
    | succ i =>
      rw [Val.mem_extend_succ, Val.mem_extend_succ]
      exact ih

lemma Val.compl_compl (V : Val S n) : Vᶜᶜ = V := by
  cases V with
  | empty => rfl
  | extend V X =>
    ext1 i
    simp only [Val.mem_compl, _root_.compl_compl]
