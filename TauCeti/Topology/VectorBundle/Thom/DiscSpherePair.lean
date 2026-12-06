/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import TauCeti.Topology.VectorBundle.Thom.Homology

/-!
# The Thom isomorphism of a disc-sphere pair

Let `E → B` be a real vector bundle of rank `r` with a fibre gauge `ρ` (`TauCeti.IsFiberGauge`)
and disc-sphere pair `(D_ρ(E), S_ρ(E))` (`TauCeti.gaugeDiscSpherePair`). For a Thom class `u` of
`E` with coefficients in a commutative ring `K`, the inclusion of the disc-sphere pair into the Thom
pair, an isomorphism on homology (`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`),
followed by the homology Thom isomorphism (`TauCeti.homologyThomIso`) gives the **Thom isomorphism
of the disc-sphere pair** `Hₘ(D_ρ(E), S_ρ(E); K) ≅ Hₚ(B; K)` for `r + p = m`
(`TauCeti.gaugeDiscSpherePairSingularHomologyIso`).

## Main definitions

* `TauCeti.gaugeDiscSpherePairSingularHomologyIso`: the Thom isomorphism
  `Hₘ(D_ρ(E), S_ρ(E); K) ≅ Hₚ(B; K)` of the disc-sphere pair of a fibre gauge.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism).
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module

universe w

namespace TauCeti

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ) {K : Type w} [CommRing K]

/-- **The Thom isomorphism of a disc-sphere pair.** For a fibre gauge `ρ` on a real vector bundle
`E → B` of rank `r` and a Thom class `u` of `E` with coefficients in a commutative ring `K`, the
relative homology of the disc-sphere pair `(D_ρ(E), S_ρ(E))` is the homology of the base shifted
by the rank, `Hₘ(D_ρ(E), S_ρ(E); K) ≅ Hₚ(B; K)` for `r + p = m`, over any base: the inclusion into
the Thom pair followed by the homology Thom isomorphism `x ↦ π_*(x ⌢ u)`. -/
def gaugeDiscSpherePairSingularHomologyIso (p m : ℕ) (h : finrank ℝ F + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F))
    (hu : IsThomClass F E u) :
    (gaugeDiscSpherePair ρ).singularHomology (ModuleCat.of K K) m ≅
      ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (ModuleCat.of K K)).obj (TopCat.of B) :=
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ (ModuleCat.of K K) m
  asIso (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) (ModuleCat.of K K) m) ≪≫
    homologyThomIso F E p m h u hu

/-- The Thom isomorphism of a disc-sphere pair is the inclusion into the Thom pair followed by the
homology Thom map `x ↦ π_*(x ⌢ u)`. -/
@[simp]
theorem gaugeDiscSpherePairSingularHomologyIso_hom (p m : ℕ) (h : finrank ℝ F + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F))
    (hu : IsThomClass F E u) :
    (gaugeDiscSpherePairSingularHomologyIso hρ p m h u hu).hom =
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) (ModuleCat.of K K) m ≫
        homologyThomMap F E (ModuleCat.of K K) (finrank ℝ F) p m h u := by
  simp [gaugeDiscSpherePairSingularHomologyIso]

end TauCeti
