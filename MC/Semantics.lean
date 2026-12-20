/-
Copyright (C) 2026 Anthony DeRossi
SPDX-License-Identifier: Apache-2.0
Authors: Anthony DeRossi
-/

import MC.Subst
import MC.Syntax
import MC.Valuation
import Mathlib.Data.Set.Lattice

open Function Set Subst Syntax Valuation

namespace Semantics

variable {P A : Type}

-- Denotational semantics
-- Bradfield2018 §2.1
structure Model (P A : Type) where
  S : Type
  R : A → S → S → Prop
  ρ : P → Set S

variable {M : Model P A}

def denote {n : Nat} (M : Model P A) (V : Val M.S n) : Form P A n → Set M.S
  | .var k => V[k]
  | .prop p => M.ρ p
  | .nprop p => (M.ρ p)ᶜ
  | .or φ ψ => denote M V φ ∪ denote M V ψ
  | .and φ ψ => denote M V φ ∩ denote M V ψ
  | .dia a φ => {s | ∃ s', M.R a s s' ∧ s' ∈ denote M V φ}
  | .box a φ => {s | ∀ s', M.R a s s' → s' ∈ denote M V φ}
  | .mu φ => ⋂₀{S' | denote M (V ▹ S') φ ⊆ S'}
  | .nu φ => ⋃₀{S' | S' ⊆ denote M (V ▹ S') φ}

notation:max M "⟦" φ "⟧" => denote M ∅ φ
notation:max M "⟦" φ "⟧" V:arg => denote M V φ

lemma denote_rename {n m : Nat} {α : Fin n → Fin m} {V : Val M.S m} {φ : Form P A n} :
    M⟦rename α φ⟧V = M⟦φ⟧(rename_val α V) := by
  induction φ generalizing m V with
  | var k => rw [rename, denote, denote, rename_val_mem]
  | prop p
  | nprop p => rfl
  | or φ₁ φ₂ ih₁ ih₂
  | and φ₁ φ₂ ih₁ ih₂ => rw [rename, denote, denote, ih₁, ih₂]
  | dia a φ ih
  | box a φ ih => rw [rename, denote, ih, denote]
  | mu φ ih
  | nu φ ih =>
    rw [rename, denote, denote]
    congr
    ext S'
    rw [ih, rename_val_shift_α_extend_comm]

def denote_sub_val {n m : Nat} (M : Model P A) (V : Val M.S m) (σ : Fin n → Form P A m) :
    Val M.S n :=
  match n with
  | .zero => ∅
  | .succ _ => denote_sub_val M V (σ ∘ Fin.succ) ▹ M⟦σ 0⟧V

lemma denote_sub_val_mem {n m : Nat} {σ : Fin n → Form P A m} {V : Val M.S m} (i : Fin n) :
    (denote_sub_val M V σ)[i] = M⟦σ i⟧V := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [denote_sub_val, Val.mem_extend_succ, ih]
      rfl

lemma denote_sub_val_shift_σ' {n m : Nat} {σ : Fin n → Form P A m} {V : Val M.S m} {X : Set M.S} :
    denote_sub_val M (V ▹ X) (rename Fin.succ ∘ σ) = denote_sub_val M V σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [denote_sub_val, comp_assoc, ih, comp_apply, denote_rename, rename_val_succ]
    rfl

lemma denote_sub_val_shift_σ {n m : Nat} {σ : Fin n → Form P A m} {V : Val M.S m} {X : Set M.S} :
    denote_sub_val M (V ▹ X) (shift_σ σ) = denote_sub_val M V σ ▹ X := by
  ext1 i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Val.mem_extend_succ, denote_sub_val_shift_σ', denote_sub_val, shift_σ_comp_succ]

lemma denote_sub_val_sub₀_σ {n : Nat} {V : Val M.S n} {φ : Form P A n} :
    denote_sub_val M V (sub₀_σ φ) = V ▹ M⟦φ⟧V := by
  ext1 i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [denote_sub_val_mem, sub₀_σ, Val.mem_extend_succ]
    rfl

lemma denote_sub {n m : Nat} {V : Val M.S m} {σ : Fin n → Form P A m} {φ : Form P A n} :
    M⟦sub σ φ⟧V = M⟦φ⟧(denote_sub_val M V σ) := by
  induction φ generalizing m V with
  | var k => rw [sub, denote, denote_sub_val_mem]
  | prop p
  | nprop p => rfl
  | or φ₁ φ₂ ih₁ ih₂
  | and φ₁ φ₂ ih₁ ih₂ => rw [sub, denote, denote, ih₁, ih₂]
  | dia a φ ih
  | box a φ ih => rw [sub, denote, denote, ih]
  | mu φ ih
  | nu φ ih =>
    rw [sub, denote, denote]
    congr
    ext S'
    rw [ih, denote_sub_val_shift_σ]

-- Positivity implies monotonicity
-- Kozen1983 §2.2
-- N.B. The Preorder instance for Set uses classical axioms.
lemma denote_mono {n : Nat} {φ : Form P A n} : Monotone (M⟦φ⟧·) := by
  intro V W hVW
  induction φ with
  | var k => exact hVW k
  | prop p
  | nprop p => rfl
  | or φ₁ φ₂ ih₁ ih₂ => exact union_subset_union (ih₁ hVW) (ih₂ hVW)
  | and φ₁ φ₂ ih₁ ih₂ => exact inter_subset_inter (ih₁ hVW) (ih₂ hVW)
  | dia a φ ih =>
    intro s hs
    obtain ⟨s', hR, hs'⟩ := hs
    exact ⟨s', hR, ih hVW hs'⟩
  | box a φ ih =>
    intro s hs s' hR
    exact ih hVW (hs _ hR)
  | mu φ ih =>
    intro s hs S' hS'
    apply hs
    intro s' hs'
    apply hS' (ih _ hs')
    exact Val.extend_mono' hVW
  | nu φ ih =>
    intro s hs
    obtain ⟨S', hS', hs⟩ := hs
    exists S'
    constructor
    · intro s' hs'
      apply ih _ (hS' hs')
      exact Val.extend_mono' hVW
    · exact hs

-- Bradfield2018 §2.1 Fact 1
-- N.B. This requires classical axioms for double-negation elimination.
lemma denote_dual {n : Nat} {V : Val M.S n} {φ : Form P A n} : M⟦dual φ⟧V = (M⟦φ⟧Vᶜ)ᶜ := by
  induction φ with
  | var k => rw [dual, denote, denote, Val.mem_compl, compl_compl]
  | prop p => rfl
  | nprop p => rw [dual, denote, denote, compl_compl]
  | or φ₁ φ₂ ih₁ ih₂ => rw [dual, denote, denote, ih₁, ih₂, compl_union]
  | and φ₁ φ₂ ih₁ ih₂ => rw [dual, denote, denote, ih₁, ih₂, compl_inter]
  | dia a φ ih
  | box a φ ih => grind only [= mem_compl_iff, usr mem_setOf_eq, denote, dual]
  | mu φ ih
  | nu φ ih =>
    simp only [compl_image_set_of, compl_sInter, compl_sUnion, compl_subset_comm, subset_compl_comm,
      denote, dual, ih]
    rfl

lemma denote_not {φ : Sent P A} : M⟦¬φ⟧ = M⟦φ⟧ᶜ := by
  rw [Syntax.not, denote_dual]
  rfl

notation:max "(" M ", " s ")" " ⊨ " φ:30 => s ∈ M⟦φ⟧
notation:max "(" M ", " s ")" " ⊭ " φ:30 => s ∉ M⟦φ⟧
notation:max "(" M ", " s ", " V ")" " ⊨ " φ:30 => s ∈ M⟦φ⟧V
notation:max "(" M ", " s ", " V ")" " ⊭ " φ:30 => s ∉ M⟦φ⟧V

lemma sat_or {n : Nat} {s : M.S} {V : Val M.S n} {φ ψ : Form P A n} :
    ((M, s, V) ⊨ φ) ∨ (M, s, V) ⊨ ψ ↔ (M, s, V) ⊨ φ ∨ ψ := by
  rw [denote, mem_union]

lemma sat_and {n : Nat} {s : M.S} {V : Val M.S n} {φ ψ : Form P A n} :
    ((M, s, V) ⊨ φ) ∧ (M, s, V) ⊨ ψ ↔ (M, s, V) ⊨ φ ∧ ψ := by
  rw [denote, mem_inter_iff]

lemma not_sat_not {s : M.S} {φ : Sent P A} : (M, s) ⊨ φ ↔ (M, s) ⊭ ¬φ := by
  simp only [denote_not, mem_compl_iff, not_not]
