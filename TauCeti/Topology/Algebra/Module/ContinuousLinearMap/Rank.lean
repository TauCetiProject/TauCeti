/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Rank bounds for continuous linear maps

The rank of a continuous linear map `R` is the rank of its underlying linear map, the dimension of
its range. This file records facts used to work with maps of bounded rank, for instance in the
infimum defining approximation numbers.

* `ContinuousLinearMap.instNonemptyRankLE`: over a nontrivial semiring, for every cardinal `c`,
  some continuous linear map has rank at most `c`, namely the zero map.
* `ContinuousLinearMap.rank_comp_le_of_rank_le`: postcomposition preserves a rank bound by a
  natural number. The bound is a natural number so that the three spaces may lie in different
  universes.
* `ContinuousLinearMap.rank_eq_zero_iff`: over a domain, among maps with torsion-free range, only
  the zero map has rank `0`.
* `ContinuousLinearMap.rank_add_le_of_le`: rank bounds add along a sum of maps.
-/

public section

universe v

namespace ContinuousLinearMap

variable {K E F G : Type*} [Semiring K]
  [TopologicalSpace E] [AddCommMonoid E] [Module K E]
  [TopologicalSpace F] [AddCommMonoid F] [Module K F]
  [TopologicalSpace G] [AddCommMonoid G] [Module K G]

/-- Over a nontrivial semiring, the continuous linear maps of rank at most `c` form a nonempty
type: the zero map has rank `0`. -/
instance instNonemptyRankLE [Nontrivial K] (c : Cardinal) :
    Nonempty {R : E →L[K] F // R.rank ≤ c} :=
  ⟨⟨0, by simp⟩⟩

/-- **Postcomposition preserves a finite rank bound.** If `R` has rank at most `n`, so does
`A ∘ R`, whatever the universes of the three spaces. -/
theorem rank_comp_le_of_rank_le (A : F →L[K] G) {R : E →L[K] F} {n : ℕ} (hR : R.rank ≤ n) :
    (A.comp R).rank ≤ n := by
  rw [toLinearMap_comp]
  exact Cardinal.lift_le_natCast_iff.mp <|
    (LinearMap.lift_rank_comp_le_right _ _).trans (by simpa using hR)

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {K E F : Type*} [Ring K]
  [TopologicalSpace E] [AddCommMonoid E] [Module K E]
  [TopologicalSpace F] [AddCommMonoid F] [Module K F]

/-- Over a domain, a continuous linear map with torsion-free range has rank `0` exactly when it is
the zero map. The range is torsion-free in particular when the target `F` is. -/
@[simp]
theorem rank_eq_zero_iff [IsDomain K] {R : E →L[K] F}
    [Module.IsTorsionFree K (R : E →ₗ[K] F).range] : R.rank = 0 ↔ R = 0 := by
  let := Module.addCommMonoidToAddCommGroup K (M := F)
  rw [LinearMap.rank, rank_zero_iff, Submodule.subsingleton_iff_eq_bot, range_toLinearMap_eq_bot]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {K E : Type*} {F : Type v} [Ring K] [HasRankNullity.{v} K]
  [TopologicalSpace E] [AddCommMonoid E] [Module K E]
  [TopologicalSpace F] [AddCommMonoid F] [Module K F] [ContinuousAdd F]

/-- **Subadditivity of rank bounds.** If `R₁` has rank at most `a` and `R₂` rank at most `b`, then
`R₁ + R₂` has rank at most `a + b`. -/
theorem rank_add_le_of_le {R₁ R₂ : E →L[K] F} {a b : Cardinal} (h₁ : R₁.rank ≤ a)
    (h₂ : R₂.rank ≤ b) : (R₁ + R₂).rank ≤ a + b := by
  let := Module.addCommMonoidToAddCommGroup K (M := E)
  let := Module.addCommMonoidToAddCommGroup K (M := F)
  rw [toLinearMap_add]
  exact (LinearMap.rank_add_le _ _).trans (add_le_add h₁ h₂)

end ContinuousLinearMap

namespace ContinuousLinearMap

variable (R E F : Type*) [CommRing R]
  [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F] [ContinuousAdd F] [ContinuousConstSMul R F]

/-- The pullback of Mathlib's `LinearMap.finiteRange` to continuous linear maps.
Its elements have Noetherian range. Over a Noetherian ring these are exactly the continuous
linear maps with finitely generated range. -/
def finiteRange : Submodule R (E →L[R] F) :=
  (LinearMap.finiteRange R E F).comap (coeLM R)

/-- Membership in the finite-range submodule means that the range is Noetherian. -/
theorem mem_finiteRange_iff_hasNoetherianRange {A : E →L[R] F} :
    A ∈ finiteRange R E F ↔ A.toLinearMap.HasNoetherianRange :=
  LinearMap.mem_finiteRange_iff_hasNoetherianRange

/-- Over a Noetherian ring, membership is equivalent to finite generation of the range. -/
@[simp]
theorem mem_finiteRange_iff_hasFiniteRange [IsNoetherianRing R] {A : E →L[R] F} :
    A ∈ finiteRange R E F ↔ A.toLinearMap.HasFiniteRange :=
  LinearMap.mem_finiteRange_iff_hasFiniteRange

/-- Over a Noetherian ring, a map with free range belongs to the finite-range submodule
exactly when a natural number bounds its rank. In particular this applies over a field. -/
theorem mem_finiteRange_iff_exists_rank_le [IsNoetherianRing R] {A : E →L[R] F}
    [Module.Free R A.toLinearMap.range] : A ∈ finiteRange R E F ↔ ∃ k : ℕ, A.rank ≤ k := by
  rw [mem_finiteRange_iff_hasFiniteRange, LinearMap.hasFiniteRange_iff_range,
    ← Module.Finite.iff_fg, LinearMap.rank]
  constructor
  · intro h
    cases subsingleton_or_nontrivial R with
    | inl hR => exact ⟨1, by simp⟩
    | inr hR => exact ⟨_, (Module.finrank_eq_rank R A.toLinearMap.range).ge⟩
  · rintro ⟨k, hk⟩
    exact Module.finite_of_rank_le_nat hk

end ContinuousLinearMap
