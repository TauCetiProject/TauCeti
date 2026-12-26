/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.RepresentationTheory.Langlands.LParameter.Basic

/-!
# L-parameters of the Weil group of a local field

Let `K` be a nonarchimedean local field with Weil group `W_K` and inertia group `I_K`, let a
discrete group `Q` act on an affine group `G` over a topological ring `R`, and let `η : W_K → Q` be
a continuous homomorphism, for instance the projection to a finite Galois group. This file describes
the L-parameters `TauCeti.LParameter ρ η A` of `W_K` with values in an `R`-algebra `A`.

The group `I_K` is compact and open in `W_K`. So the topological condition on an L-parameter is a
condition on its restriction to `I_K`: each coordinate function on `I_K` has values in a finitely
generated `R`-submodule of `A` and is continuous for its module topology. There is no condition on
a lift of Frobenius, because `W_K / I_K` is discrete.

## Main results

* `TauCeti.CrossedCocycle.isCondensedFamily_iff_inertia`: a crossed cocycle on `W_K` is a condensed
  family, as an L-parameter has to be, if and only if its coordinates are FG-continuous on `I_K`.
* `TauCeti.LParameter.finite_range_inertia`: if each element of `A` has an open annihilator in `R`,
  for instance if `R = ℤ_ℓ` and `A` is an `𝔽_ℓ`-algebra, and `G` is of finite type, then an
  L-parameter takes finitely many values on `I_K`.

The restriction of an L-parameter `φ` to the wild inertia group is
`φ.comap (TauCeti.ClassFieldTheory.wildInertiaToWeil K)`. It commutes with gauge
(`TauCeti.LParameter.comap_smul`) and with change of coefficients (`TauCeti.LParameter.comap_map`).

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open CategoryTheory WithConv
open TauCeti.CommHopfAlgCat (pointsAction)
open TauCeti.ClassFieldTheory

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {R : Type*} [CommRing R] [TopologicalSpace R]
  {H : _root_.CommHopfAlgCat R} {A : Type*} [CommRing A] [Algebra R A]

/-- **A crossed cocycle on the Weil group is a condensed family of points if and only if its
coordinates are FG-continuous on the inertia group.** If `η` is continuous, this is a criterion for
a crossed cocycle to be an L-parameter. -/
theorem CrossedCocycle.isCondensedFamily_iff_inertia [IsTopologicalRing R] {Q : Type*} [Monoid Q]
    {ρ : Q →* Aut H} {η : WeilGroup K →* Q} (c : CrossedCocycle ((pointsAction ρ A).comp η)) :
    IsCondensedFamily c ↔
      ∀ h : H, FGContinuous R fun σ : inertiaSubgroup K ↦ (c (inertiaToWeil K σ)).ofConv h := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  rw [c.isCondensedFamily_iff_of_isOpenEmbedding (isOpenEmbedding_inertiaToWeil K),
    isCondensedFamily_iff]
  simp only [fgContinuousOnCompacts_iff_fgContinuous]

/-- Let `H` be of finite type and let each element of `A` have an open annihilator in `R`; for
`R = ℤ_ℓ` this holds if `A` is an `𝔽_ℓ`-algebra. Then an L-parameter of the Weil group takes
finitely many values on the inertia group. -/
theorem LParameter.finite_range_inertia [ContinuousAdd R] [Algebra.FiniteType R H] {Q : Type*}
    [Group Q] [TopologicalSpace Q] {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q}
    (hA : ∀ a : A, IsOpen (Ideal.torsionOf R A a : Set R)) (φ : LParameter ρ η A) :
    (Set.range fun σ : inertiaSubgroup K ↦ φ (inertiaToWeil K σ)).Finite :=
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  ((φ.isLocallyConstant hA).comp_continuous
    (isOpenEmbedding_inertiaToWeil K).continuous).range_finite

end TauCeti
