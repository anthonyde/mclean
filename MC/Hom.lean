/-
Copyright (C) 2026 Anthony DeRossi
SPDX-License-Identifier: Apache-2.0
Authors: Anthony DeRossi
-/

import Mathlib.Order.Hom.Basic

namespace OrderHom

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

def flip (f : α →o β →o γ) : β →o α →o γ :=
  ⟨fun y => ⟨fun x => f x y, fun _ _ h => f.mono h y⟩, fun _ _ h x => (f x).mono h⟩

lemma flip_apply (f : α →o β →o γ) (x : α) (y : β) : flip f y x = f x y := rfl
