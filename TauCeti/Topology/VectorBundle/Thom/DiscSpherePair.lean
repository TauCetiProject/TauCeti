/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.Pullback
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

For a continuous map `f : B' → B`, the pulled-back gauge on `f*E`
(`TauCeti.IsFiberGauge.comp_pullbackLift`) and the pulled-back Thom class
(`TauCeti.IsThomClass.pullback`) give `Hₘ(D(f*E), S(f*E); K) ≅ Hₚ(B'; K)` over every space `B'`,
with no hypothesis on `f`, and the square

`Hₘ(D(f*E), S(f*E); K) ≅ Hₚ(B'; K)`
`        ↓ f♯_*                ↓ f_*`
`Hₘ(D_ρ(E), S_ρ(E); K) ≅ Hₚ(B; K)`

commutes, where `f♯` is the map of disc-sphere pairs `TauCeti.pullbackGaugeDiscSpherePairMap`
(`TauCeti.gaugeDiscSpherePairSingularHomologyIso_hom_comp_map_pullback`).

## Main definitions

* `TauCeti.gaugeDiscSpherePairSingularHomologyIso`: the Thom isomorphism
  `Hₘ(D_ρ(E), S_ρ(E); K) ≅ Hₚ(B; K)` of the disc-sphere pair of a fibre gauge.

## Main results

* `TauCeti.gaugeDiscSpherePairSingularHomologyIso_hom_comp_map_pullback`: the Thom
  isomorphisms of a disc-sphere pair and of its pullback are compatible with the push-forwards.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill (1966), Chapter 5, Section 7.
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

variable {B' : Type w} [TopologicalSpace B'] (f : C(B', B))

/-- **The Thom isomorphisms of a disc-sphere pair and of its pullback are compatible.** For a
fibre gauge `ρ` on `E`, a Thom class `u` of `E` and a continuous map `f : B' → B`, the Thom
isomorphism `Hₘ(D(f*E), S(f*E); K) ≅ Hₚ(B'; K)` of the pulled-back gauge and the pulled-back Thom
class, followed by `f_*`, is the push-forward along the map of disc-sphere pairs followed by the
Thom isomorphism `Hₘ(D_ρ(E), S_ρ(E); K) ≅ Hₚ(B; K)`. -/
@[reassoc]
theorem gaugeDiscSpherePairSingularHomologyIso_hom_comp_map_pullback (p m : ℕ)
    (h : finrank ℝ F + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F))
    (hu : IsThomClass F E u) :
    (gaugeDiscSpherePairSingularHomologyIso (hρ.comp_pullbackLift f) p m h _ (hu.pullback f)).hom ≫
        ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (ModuleCat.of K K)).map
          (TopCat.ofHom f) =
      TopPair.singularHomologyMap (pullbackGaugeDiscSpherePairMap ρ f) (ModuleCat.of K K) m ≫
        (gaugeDiscSpherePairSingularHomologyIso hρ p m h u hu).hom := by
  -- The pulled-back Thom class lives on the Thom pair of `f*E` with the zero of its fibres taken
  -- from `E`, which agrees with the zero of the additive groups of the fibres only up to unfolding
  -- instances, so the rewrites on the side of `f*E` need `erw`.
  have h₁ := homologyThomMap_pullback (A := ModuleCat.of K K) F E f h u
  have h₂ := congrArg (TopPair.singularHomologyMap · (ModuleCat.of K K) m)
    (pullbackGaugeDiscSpherePairMap_comp_gaugeDiscSpherePairMap hρ f)
  rw [TopPair.singularHomologyMap_comp] at h₂
  rw [gaugeDiscSpherePairSingularHomologyIso_hom hρ, ← Category.assoc, h₂]
  erw [TopPair.singularHomologyMap_comp, gaugeDiscSpherePairSingularHomologyIso_hom]
  exact (Category.assoc _ _ _).trans ((congrArg _ h₁).trans (Category.assoc _ _ _).symm)

end TauCeti
