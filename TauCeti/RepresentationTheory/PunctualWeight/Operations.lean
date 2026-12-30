/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PunctualWeight.Basic

/-!
# Weight filtrations of tensor products and duals

Let `ρ` and `σ` be finite-dimensional representations over a field of characteristic zero with
weight filtrations `Fil` and `Fil'` with respect to a family of elements `Φ x` of degrees `d x`
(`Representation.IsWeightFiltration`). We show that

* `n ↦ ∑ₐ Fil a ⊗ Fil' (n - a)` is a weight filtration of `ρ ⊗ σ`;
* `a ↦ (Fil (-a - 1))^⊥` is a weight filtration of the dual of `ρ`.

For a nonempty family these are the only weight filtrations, so they compute
`Representation.weightFiltration` of these representations.

## Main definitions

* `Subrepresentation.tprodFiltration`: the tensor product of two filtrations by subrepresentations.

## Main results

* `Representation.IsWeightFiltration.tprod`, `Representation.IsWeightFiltration.dual`: the weight
  filtrations of tensor products and duals.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2.
-/

public section

open Module TauCeti

open scoped TensorProduct

namespace Subrepresentation

section TensorProduct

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
  refine Submodule.mem_iSup_of_mem a (Submodule.apply_mem_map₂ _ hv ?_)
  rwa [add_sub_cancel_left]

end TensorProduct

end Subrepresentation

namespace Representation.IsWeightFiltration

variable {K G V W X : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] {q : ℝ}
  {Φ : X → G} {d : X → ℕ+}

section Monoid

variable [Monoid G] {ρ : Representation K G V} {σ : Representation K G W}
  {Fil : ℤ → Subrepresentation ρ} {Fil' : ℤ → Subrepresentation σ}

/-- **Tensor products.** The tensor product of weight filtrations of `ρ` and `σ` is a weight
filtration of `ρ ⊗ σ`. -/
theorem tprod (h : IsWeightFiltration q Φ d Fil) (h' : IsWeightFiltration q Φ d Fil') :
    IsWeightFiltration q Φ d (Subrepresentation.tprodFiltration Fil Fil') where
  monotone m n hmn := by
    simp only [← Subrepresentation.toSubmodule_le_toSubmodule,
      Subrepresentation.toSubmodule_tprodFiltration]
    exact iSup_mono fun a ↦ Submodule.map₂_le_map₂_right (h'.monotone (by omega))
  exists_eq_bot := by
    obtain ⟨a, ha⟩ := h.exists_eq_bot
    obtain ⟨b, hb⟩ := h'.exists_eq_bot
    refine ⟨a + b, Subrepresentation.toSubmodule_injective ?_⟩
    rw [Subrepresentation.toSubmodule_tprodFiltration, Subrepresentation.toSubmodule_bot,
      iSup_eq_bot]
    intro c
    -- In degree `a + b` one of the two factors vanishes.
    rcases le_total c a with hc | hc
    · rw [le_bot_iff.1 ((h.monotone hc).trans ha.le), Subrepresentation.toSubmodule_bot,
        Submodule.map₂_bot_left]
    · rw [le_bot_iff.1 ((h'.monotone (show a + b - c ≤ b by omega)).trans hb.le),
        Subrepresentation.toSubmodule_bot, Submodule.map₂_bot_right]
  exists_eq_top := by
    obtain ⟨a, ha⟩ := h.exists_eq_top
    obtain ⟨b, hb⟩ := h'.exists_eq_top
    refine ⟨a + b, Subrepresentation.toSubmodule_injective (top_unique ?_)⟩
    rw [Subrepresentation.toSubmodule_tprodFiltration]
    refine le_iSup_of_le a ?_
    rw [add_sub_cancel_left, ha, hb, Subrepresentation.toSubmodule_top,
      Subrepresentation.toSubmodule_top, TensorProduct.map₂_mk_top_top_eq_top]
  isGradedPure x := by
    simpa only [Subrepresentation.toSubmodule_tprodFiltration, tprod_apply, add_zero] using
      (h.isGradedPure x).tensorProduct (h'.isGradedPure x)

end Monoid

section Group

variable [Group G] {ρ : Representation K G V} {Fil : ℤ → Subrepresentation ρ}

/-- **Duals.** If `Fil` is a weight filtration of `ρ`, then `a ↦ (Fil (-a - 1))^⊥` is a weight
filtration of the dual of `ρ`. -/
theorem dual (h : IsWeightFiltration q Φ d Fil) :
    IsWeightFiltration q Φ d fun a ↦ (Fil (-a - 1)).dualAnnihilator where
  monotone a b hab := by
    simp only [← Subrepresentation.toSubmodule_le_toSubmodule,
      Subrepresentation.toSubmodule_dualAnnihilator]
    exact Submodule.dualAnnihilator_anti (h.monotone (by omega))
  exists_eq_bot := by
    obtain ⟨b, hb⟩ := h.exists_eq_top
    refine ⟨-b - 1, Subrepresentation.toSubmodule_injective ?_⟩
    rw [Subrepresentation.toSubmodule_dualAnnihilator, show -(-b - 1) - 1 = b by ring, hb,
      Subrepresentation.toSubmodule_top, Submodule.dualAnnihilator_top,
      Subrepresentation.toSubmodule_bot]
  exists_eq_top := by
    obtain ⟨a, ha⟩ := h.exists_eq_bot
    refine ⟨-a - 1, Subrepresentation.toSubmodule_injective ?_⟩
    rw [Subrepresentation.toSubmodule_dualAnnihilator, show -(-a - 1) - 1 = a by ring, ha,
      Subrepresentation.toSubmodule_bot, Submodule.dualAnnihilator_bot,
      Subrepresentation.toSubmodule_top]
  isGradedPure x := by
    simpa only [Subrepresentation.toSubmodule_dualAnnihilator, dual_apply, LinearMap.dualMap_def,
      neg_zero] using
      (h.isGradedPure x).dualMap (ψ := ρ (Φ x)⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one])

end Group

end Representation.IsWeightFiltration
