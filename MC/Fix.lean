/-
Copyright (C) 2026 Anthony DeRossi
SPDX-License-Identifier: Apache-2.0
Authors: Anthony DeRossi
-/

import MC.Hom
import MC.Semantics
import MC.Subst
import MC.Syntax
import MC.Valuation
import Mathlib.Order.FixedPoints

open Semantics Set Subst Syntax Valuation

namespace Fix

variable {P A : Type} {M : Model P A}

-- Bundled monotone functions
def Denote {n : Nat} (φ : Form P A n) : Val M.S n →o Set M.S :=
  ⟨(M⟦φ⟧·), denote_mono⟩

def Extend {n : Nat} : Val M.S n →o Set M.S →o Val M.S (n + 1) :=
  ⟨fun V => ⟨V.extend, Val.extend_mono⟩, fun _ _ hV _ => Val.extend_mono' hV⟩

def F {n : Nat} (φ : Form P A (n + 1)) : Val M.S n →o Set M.S →o Set M.S :=
  ⟨fun V => (Denote φ).comp (Extend V), fun _ _ hV _ => (Denote _).mono (Extend.mono hV _)⟩

def F₂ {n : Nat} (φ : Form P A (n + 2)) : Val M.S n →o Set M.S →o Set M.S →o Set M.S :=
  ⟨fun V =>
    ⟨fun X => (Denote φ).comp (Extend (Extend V X)),
      fun _ _ hXY _ => (Denote _).mono (Extend.mono ((Extend V).mono hXY) _)⟩,
    fun _ _ hV _ _ => (Denote _).mono (Extend.mono (Extend.mono hV _) _)⟩

-- Fixpoint properties
example : M⟦μ, #0⟧ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro s hs
  exact hs ∅ (mem_setOf_eq ▸ by rfl)

example : M⟦ν, #0⟧ = univ := by
  rw [eq_univ_iff_forall]
  intro s
  exact ⟨univ, mem_setOf_eq ▸ by rfl, trivial⟩

lemma mu_eq_lfp {n : Nat} {V : Val M.S n} {φ : Form P A (n + 1)} : M⟦μ, φ⟧V = (F φ V).lfp := rfl

lemma nu_eq_gfp {n : Nat} {V : Val M.S n} {φ : Form P A (n + 1)} : M⟦ν, φ⟧V = (F φ V).gfp := rfl

lemma mu_rec {n : Nat} {V : Val M.S n} {φ : Form P A (n + 1)} :
    M⟦μ, φ⟧V = M⟦sub₀ (μ, φ) φ⟧V := by
  rw [sub₀, denote_sub, denote_sub_val_sub₀_σ, mu_eq_lfp]
  exact (F _ _).map_lfp.symm

lemma nu_rec {n : Nat} {V : Val M.S n} {φ : Form P A (n + 1)} :
    M⟦ν, φ⟧V = M⟦sub₀ (ν, φ) φ⟧V := by
  rw [sub₀, denote_sub, denote_sub_val_sub₀_σ, nu_eq_gfp]
  exact (F _ _).map_gfp.symm

lemma mu_subset_nu {n : Nat} {V : Val M.S n} {φ : Form P A (n + 1)} : M⟦μ, φ⟧V ⊆ M⟦ν, φ⟧V :=
  (F _ _).le_gfp ((F _ _).map_lfp ▸ by rfl)

-- Decrement all variables ≥ 1 in a formula; effectively φ(X, Y) becomes φ(X, X)
def diag_α {n : Nat} : Fin (n + 2) → Fin (n + 1)
  | 0 => 0
  | ⟨k, hk⟩ => ⟨k - 1, by omega⟩

abbrev diag {n : Nat} : Form P A (n + 2) → Form P A (n + 1) := rename diag_α

lemma denote_diag {n : Nat} {V : Val M.S n} {X : Set M.S} {φ : Form P A (n + 2)} :
    M⟦diag φ⟧(V ▹ X) = M⟦φ⟧(V ▹ X ▹ X) := by
  rw [diag, denote_rename]
  congr
  ext1 i
  rw [rename_val_mem]
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [Val.mem_extend_succ]
    rfl

-- Rudiments 1.3.2 "golden lemma"
lemma mu_diag {n : Nat} {V : Val M.S n} {φ : Form P A (n + 2)} : M⟦μ, μ, φ⟧V = M⟦μ, diag φ⟧V := by
  let f := F₂ φ V
  let f' := OrderHom.lfp.comp f
  simp only [denote, denote_diag]
  change f'.lfp = f.onDiag.lfp
  apply le_antisymm
  · apply f'.lfp_le
    apply (f _).lfp_le
    exact f.onDiag.map_lfp.le
  · apply f.onDiag.lfp_le
    change f f'.lfp f'.lfp ≤ _
    rw [← f'.map_lfp, congrArg f f'.map_lfp]
    exact (f _).map_lfp.le

lemma nu_diag {n : Nat} {V : Val M.S n} {φ : Form P A (n + 2)} : M⟦ν, ν, φ⟧V = M⟦ν, diag φ⟧V := by
  let f := F₂ φ V
  let f' := OrderHom.gfp.comp f
  simp only [denote, denote_diag]
  change f'.gfp = f.onDiag.gfp
  apply le_antisymm
  · apply f.onDiag.le_gfp
    change _ ≤ f f'.gfp f'.gfp
    rw [← f'.map_gfp, congrArg f f'.map_gfp]
    exact (f _).map_gfp.symm.le
  · apply f'.le_gfp
    apply (f _).le_gfp
    exact f.onDiag.map_gfp.symm.le

-- Swap the first two free variables in a formula; effectively φ(X, Y) becomes φ(Y, X)
def flip_α {n : Nat} : Fin (n + 2) → Fin (n + 2)
  | 0 => 1
  | 1 => 0
  | k => k

abbrev flip {n : Nat} : Form P A (n + 2) → Form P A (n + 2) := rename flip_α

lemma denote_flip {n : Nat} {V : Val M.S n} {X Y : Set M.S} {φ : Form P A (n + 2)} :
    M⟦flip φ⟧(V ▹ X ▹ Y) = M⟦φ⟧(V ▹ Y ▹ X) := by
  rw [flip, denote_rename]
  congr
  ext1 i
  rw [rename_val_mem]
  exact Fin.cases rfl (Fin.cases rfl fun i => rfl) i

-- Rudiments 1.3.3
lemma mu_nu_eq_mu {n : Nat} {V : Val M.S n} {X : Set M.S} {φ : Form P A (n + 2)} :
    M⟦μ, ν, φ⟧V = X → M⟦μ, flip φ⟧(V ▹ X) = X := by
  let f := F₂ φ V
  let f' := OrderHom.gfp.comp f
  let f'' : Set M.S →o Set M.S := OrderHom.flip f f'.lfp
  simp only [denote, denote_flip]
  intro hX
  rw [← hX]
  change f''.lfp = f'.lfp
  have heq : (f f'.lfp).gfp = f'.lfp := f'.map_lfp
  have hle : f''.lfp ≤ f'.lfp := by
    apply f''.lfp_le
    rw [OrderHom.flip_apply, congrArg (f _) heq.symm, (f _).map_gfp]
    exact heq.le
  apply le_antisymm hle
  apply f'.lfp_le
  apply (f _).gfp_le
  intro x hx
  have hx' := hx.trans (f.mono hle x)
  have hx'' := heq ▸ (f f'.lfp).le_gfp hx'
  apply le_trans' f''.map_lfp.le
  exact le_trans' ((f _).mono hx'') hx

lemma nu_mu_eq_nu {n : Nat} {V : Val M.S n} {X : Set M.S} {φ : Form P A (n + 2)} :
    M⟦ν, μ, φ⟧V = X → M⟦ν, flip φ⟧(V ▹ X) = X := by
  intro hX
  rw [← compl_inj_iff, ← Val.compl_compl (_ ▹ _), ← denote_dual, dual, dual_rename,
    Val.compl_extend, mu_nu_eq_mu]
  rw [← dual, ← dual, denote_dual, Val.compl_compl, hX]

-- Rudiments 1.3.4
lemma lfp_gfp_subset_gfp_lfp {n : Nat} {V : Val M.S n} {φ : Form P A (n + 2)} :
    M⟦μ, ν, φ⟧V ⊆ M⟦ν, μ, flip φ⟧V := by
  generalize hX : M⟦μ, ν, φ⟧V = X
  intro s hs
  exact ⟨X, (mu_nu_eq_mu hX).symm.le, hs⟩
