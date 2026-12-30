/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Topology.ContinuousMap.Bounded.Normed

/-!
# Units of rings of bounded continuous functions

Let `R` be a seminormed ring. A bounded continuous function `g : α →ᵇ R` is a unit of the ring
`α →ᵇ R` exactly when every value `g x` is a unit of `R` and the inverses `(g x)⁻¹` are uniformly
bounded (`BoundedContinuousFunction.isUnit_iff_forall_isUnit_and_bddAbove`). Pointwise
invertibility alone does not suffice: on `ℕ` the family `n ↦ 2⁻ⁿ` of nonzero reals is not a unit,
since its inverses are unbounded. No completeness is needed, because inversion is continuous on
the units of any seminormed ring (`NormedRing.continuousOn_inverse`).

Along the cofinite filter the bound comes for free when the limit is a unit. If `g` tends to a
unit `c` along the cofinite filter, then `g` is a unit as soon as every value is
(`BoundedContinuousFunction.isUnit_iff_forall_isUnit_of_tendsto`). If instead `g` tends to zero
along a nontrivial filter and `‖1‖ = 1`, then `g` is not a unit
(`BoundedContinuousFunction.not_isUnit_of_tendsto_zero`).

These criteria decide which diagonal operators on null-sequence spaces are invertible, and hence
compute their spectra.
-/

public section

open Filter Topology
open scoped BoundedContinuousFunction Ring

namespace BoundedContinuousFunction

variable {α R : Type*} [TopologicalSpace α] [SeminormedRing R]

/-- Every value of a unit of the ring of bounded continuous functions is a unit. -/
theorem isUnit_apply {g : α →ᵇ R} (hg : IsUnit g) (x : α) : IsUnit (g x) :=
  hg.map ((Pi.evalMonoidHom (fun _ ↦ R) x).comp (FunLike.coeMonoidHom (α →ᵇ R)))

/-- **Units of bounded continuous functions.** A bounded continuous function with values in a
seminormed ring is a unit exactly when all its values are units and their inverses are uniformly
bounded. -/
theorem isUnit_iff_forall_isUnit_and_bddAbove {g : α →ᵇ R} :
    IsUnit g ↔ (∀ x, IsUnit (g x)) ∧ BddAbove (Set.range fun x ↦ ‖(g x)⁻¹ʳ‖) := by
  refine ⟨fun hg ↦ ⟨isUnit_apply hg, ‖g⁻¹ʳ‖, ?_⟩, fun ⟨hu, C, hC⟩ ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    simpa only [ringInverse_apply hg] using norm_coe_le_norm g⁻¹ʳ x
  -- The pointwise inverse is continuous, since inversion is continuous on the units.
  have hbound (x : α) : ‖(g x)⁻¹ʳ‖ ≤ C := hC ⟨x, rfl⟩
  let e : α →ᵇ R := mkOfBound ⟨fun x ↦ (g x)⁻¹ʳ,
      NormedRing.continuousOn_inverse.comp_continuous g.continuous hu⟩ (C + C) fun x y ↦
    (dist_le_norm_add_norm _ _).trans (add_le_add (hbound x) (hbound y))
  refine isUnit_iff_exists.2 ⟨e, ext fun x ↦ ?_, ext fun x ↦ ?_⟩
  · simp [e, Ring.mul_inverse_cancel _ (hu x)]
  · simp [e, Ring.inverse_mul_cancel _ (hu x)]

/-- **Bounded functions converging to a unit.** If `g` tends to a unit along the cofinite filter,
then `g` is a unit of the ring of bounded continuous functions exactly when each of its values is
a unit. -/
theorem isUnit_iff_forall_isUnit_of_tendsto {g : α →ᵇ R} {c : R} (hc : IsUnit c)
    (hg : Tendsto g cofinite (𝓝 c)) : IsUnit g ↔ ∀ x, IsUnit (g x) := by
  refine ⟨isUnit_apply, fun hu ↦ isUnit_iff_forall_isUnit_and_bddAbove.2 ⟨hu, ?_⟩⟩
  -- The inverses converge to `c⁻¹`, so their norms are bounded along the cofinite filter.
  have hinv : Tendsto (fun x ↦ (g x)⁻¹ʳ) cofinite (𝓝 c⁻¹ʳ) :=
    (NormedRing.continuousOn_inverse c hc).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hg, .of_forall hu⟩)
  exact hinv.norm.bddAbove_range_of_cofinite

/-- A bounded continuous function tending to zero along a nontrivial filter is not a unit, as
soon as `‖1‖ = 1`. -/
theorem not_isUnit_of_tendsto_zero [NormOneClass R] {l : Filter α} [l.NeBot] {g : α →ᵇ R}
    (hg : Tendsto g l (𝓝 0)) : ¬IsUnit g := by
  intro h
  obtain ⟨hu, C, hC⟩ := isUnit_iff_forall_isUnit_and_bddAbove.1 h
  -- `1 = g x * (g x)⁻¹` has norm at most `‖g x‖ * C`, which tends to zero.
  have hlim : Tendsto (fun x ↦ ‖g x‖ * C) l (𝓝 0) := by
    simpa using (tendsto_norm_zero.comp hg).mul_const C
  obtain ⟨x, hx⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have h1 : ‖(1 : R)‖ ≤ ‖g x‖ * C := by
    rw [← Ring.mul_inverse_cancel _ (hu x)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC ⟨x, rfl⟩) (norm_nonneg _))
  exact (norm_one (α := R) ▸ h1).not_gt hx

end BoundedContinuousFunction
