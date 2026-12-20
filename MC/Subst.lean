/-
Copyright (C) 2026 Anthony DeRossi
SPDX-License-Identifier: Apache-2.0
Authors: Anthony DeRossi
-/

import MC.Syntax
import MC.Valuation

open Syntax Valuation

namespace Subst

variable {P A S : Type}

-- Substitution
def shift_α {n m : Nat} (α : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (Fin.succ ∘ α)

def rename {n m : Nat} (α : Fin n → Fin m) : Form P A n → Form P A m
  | .var k => #(α k)
  | .prop p => .prop p
  | .nprop p => .nprop p
  | .or φ ψ => rename α φ ∨ rename α ψ
  | .and φ ψ => rename α φ ∧ rename α ψ
  | .dia a φ => ⟨a⟩rename α φ
  | .box a φ => [a]rename α φ
  | .mu φ => μ, rename (shift_α α) φ
  | .nu φ => ν, rename (shift_α α) φ

def shift_σ {n m : Nat} (σ : Fin n → Form P A m) : Fin (n + 1) → Form P A (m + 1) :=
  Fin.cases #0 (rename Fin.succ ∘ σ)

lemma shift_σ_comp_succ {n m : Nat} {σ : Fin n → Form P A m} :
    shift_σ σ ∘ Fin.succ = rename Fin.succ ∘ σ := rfl

def sub {n m : Nat} (σ : Fin n → Form P A m) : Form P A n → Form P A m
  | .var k => σ k
  | .prop p => .prop p
  | .nprop p => .nprop p
  | .or φ ψ => sub σ φ ∨ sub σ ψ
  | .and φ ψ => sub σ φ ∧ sub σ ψ
  | .dia a φ => ⟨a⟩sub σ φ
  | .box a φ => [a]sub σ φ
  | .mu φ => μ, sub (shift_σ σ) φ
  | .nu φ => ν, sub (shift_σ σ) φ

def sub₀_σ {n : Nat} (φ : Form P A n) : Fin (n + 1) → Form P A n :=
  Fin.cases φ .var

def sub₀ {n : Nat} (φ : Form P A n) : Form P A (n + 1) → Form P A n :=
  sub (sub₀_σ φ)

def rename_val {n m : Nat} (α : Fin n → Fin m) (V : Val S m) : Val S n :=
  match n with
  | .zero => ∅
  | .succ _ => rename_val (α ∘ Fin.succ) V ▹ V[α 0]

def rename_val_succ' {n m : Nat} (α : Fin n → Fin m) (V : Val S m) (X : Set S) :
    rename_val (Fin.succ ∘ α) (V ▹ X) = rename_val α V := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [rename_val]
    congr 1
    exact ih fun x => α x.succ

lemma rename_val_succ {n : Nat} (V : Val S n) (X : Set S) : rename_val Fin.succ (V ▹ X) = V := by
  induction V generalizing X with
  | empty => rfl
  | extend V' X' ih =>
    rw [rename_val, rename_val_succ', ih]
    rfl

lemma rename_val_mem {n m : Nat} {α : Fin n → Fin m} {V : Val S m} {i : Fin n} :
    (rename_val α V)[i] = V[α i] := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [rename_val, Val.mem_extend_succ, ih]
      rfl

lemma rename_val_shift_α_extend_comm {n m : Nat} {α : Fin n → Fin m} {V : Val S m} {X : Set S} :
    rename_val (shift_α α) (V ▹ X) = rename_val α V ▹ X := by
  ext1 i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Fin.cases_succ, Function.comp_apply, Val.mem_extend_succ, rename_val_mem, shift_α]

lemma dual_rename {n : Nat} {α : Fin n → Fin n} {φ : Form P A n} :
    dual (rename α φ) = rename α (dual φ) := by
  induction φ with
  | var k
  | prop p
  | nprop p => rfl
  | or φ₁ φ₂ ih₁ ih₂
  | and φ₁ φ₂ ih₁ ih₂ => simp only [dual, ih₁, ih₂, rename]
  | dia a φ ih
  | box a φ ih
  | mu φ ih
  | nu φ ih => simp only [dual, ih, rename]
