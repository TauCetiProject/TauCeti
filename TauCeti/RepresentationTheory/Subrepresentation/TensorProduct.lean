/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Tensor products of filtrations by subrepresentations

Let `Fil` and `Fil'` be `ℤ`-indexed families of subrepresentations of `ρ` and `σ`, such as
filtrations. The sums over `a` of the images of `Fil a ⊗ Fil' (n - a)` in `ρ ⊗ σ` are
subrepresentations of `ρ ⊗ σ`, the steps of the tensor product of the two filtrations. No flatness
is needed, because the images of the tensor products are used.

## Main definitions

* `Subrepresentation.tprodFiltration`: the tensor product of two filtrations by subrepresentations.

## Main results

* `Subrepresentation.tmul_mem_tprodFiltration`: degrees of pure tensors add.
-/

public section

open scoped TensorProduct

namespace Subrepresentation

variable {K G V W : Type*} [CommSemiring K] [Monoid G] [AddCommMonoid V] [Module K V]
  [AddCommMonoid W] [Module K W] {ρ : Representation K G V} {σ : Representation K G W}

/-- The tensor product of two `ℤ`-indexed filtrations by subrepresentations: its step of degree `n`
is the sum over `a` of the images of `Fil a ⊗ Fil' (n - a)`. -/
def tprodFiltration (Fil : ℤ → Subrepresentation ρ) (Fil' : ℤ → Subrepresentation σ) (n : ℤ) :
    Subrepresentation (ρ.tprod σ) where
  toSubmodule := ⨆ a, Submodule.map₂ (TensorProduct.mk K V W) (Fil a).toSubmodule
    (Fil' (n - a)).toSubmodule
  apply_mem_toSubmodule g x hx := by
    rw [← Submodule.mem_comap]
    refine iSup_le (fun a ↦ Submodule.map₂_le.2 fun v hv w hw ↦ ?_) hx
    exact Submodule.mem_iSup_of_mem a <| Submodule.apply_mem_map₂ _
      ((Fil a).apply_mem_toSubmodule g hv) ((Fil' (n - a)).apply_mem_toSubmodule g hw)

variable {Fil : ℤ → Subrepresentation ρ} {Fil' : ℤ → Subrepresentation σ}

/-- The submodule underlying a step of the tensor product of two filtrations. -/
@[simp]
theorem toSubmodule_tprodFiltration (n : ℤ) :
    (tprodFiltration Fil Fil' n).toSubmodule =
      ⨆ a, Submodule.map₂ (TensorProduct.mk K V W) (Fil a).toSubmodule
        (Fil' (n - a)).toSubmodule :=
  (rfl)

/-- The pure tensors `v ⊗ w` with `v` in degree `a` and `w` in degree `b` have degree `a + b`. -/
theorem tmul_mem_tprodFiltration {a b : ℤ} {v : V} {w : W} (hv : v ∈ Fil a) (hw : w ∈ Fil' b) :
    v ⊗ₜ[K] w ∈ tprodFiltration Fil Fil' (a + b) := by
  rw [← mem_toSubmodule, toSubmodule_tprodFiltration]
  refine Submodule.mem_iSup_of_mem a (Submodule.apply_mem_map₂ _ (mem_toSubmodule.2 hv) ?_)
  rwa [add_sub_cancel_left, mem_toSubmodule]

end Subrepresentation
