/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import TauCeti.Topology.VectorBundle.Thom.Homology

/-!
# Disc-sphere pairs of pulled-back fibre gauges and their Thom isomorphism

Let `E → B` be a real vector bundle with a fibre gauge `ρ` (`TauCeti.IsFiberGauge`), and let
`f : B' → B` be a continuous map. The pullback bundle `f*E` over `B'` carries the pulled-back gauge
`ρ ∘ f♯`, where `f♯ : f*E → E` is the canonical map of total spaces (`Bundle.Pullback.lift`)
(`TauCeti.IsFiberGauge.comp_pullbackLift`). Its disc and sphere bundles are the preimages of those
of `ρ`, so `f♯` restricts to a map of disc-sphere pairs
`(D(f*E), S(f*E)) ⟶ (D_ρ(E), S_ρ(E))` covering `f`
(`TauCeti.gaugeDiscSpherePullbackMap`), which commutes with the inclusions into the Thom pairs
(`TauCeti.gaugeDiscSpherePullbackMap_comp_gaugeDiscSpherePairMap`). The pair `(D(f*E), S(f*E))`
is the fibre product of `f` with the disc-sphere pair of `ρ` over `B`: a point of `D(f*E)` is a
point `b'` of `B'` together with a vector of `E` over `f b'` of gauge at most `1`.

For a Thom class `u` of `E` with coefficients in a commutative ring `K`, the inclusion of a
disc-sphere pair into the Thom pair followed by the homology Thom isomorphism gives the **Thom
isomorphism of the disc-sphere pair** `Hₘ(D_ρ(E), S_ρ(E); K) ≅ Hₚ(B; K)` for `r + p = m`, `r` the
rank (`TauCeti.gaugeDiscSpherePairHomologyThomIso`). Applied to the pulled-back gauge and the
pulled-back Thom class (`TauCeti.IsThomClass.pullback`), this gives
`Hₘ(D(f*E), S(f*E); K) ≅ Hₚ(B'; K)` over every space `B'`, with no hypothesis on `f`, and the
square

`Hₘ(D(f*E), S(f*E); K) ≅ Hₚ(B'; K)`
`        ↓ f♯_*                ↓ f_*`
`Hₘ(D_ρ(E), S_ρ(E); K) ≅ Hₚ(B; K)`

commutes (`TauCeti.gaugeDiscSpherePairHomologyThomIso_hom_comp_map_pullback`).

## Main definitions

* `TauCeti.gaugeDiscSpherePullbackMap`: the map `(D(f*E), S(f*E)) ⟶ (D_ρ(E), S_ρ(E))` of the
  disc-sphere pairs of a pulled-back gauge.
* `TauCeti.gaugeDiscSpherePairHomologyThomIso`: the Thom isomorphism
  `Hₘ(D_ρ(E), S_ρ(E); K) ≅ Hₚ(B; K)` of the disc-sphere pair of a fibre gauge.

## Main results

* `TauCeti.IsFiberGauge.comp_pullbackLift`: a fibre gauge pulls back to a fibre gauge.
* `TauCeti.gaugeDiscSpherePairHomologyThomIso_hom_comp_map_pullback`: the Thom
  isomorphisms of a disc-sphere pair and of its pullback are compatible with the push-forwards.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill (1966), Chapter 5, Section 7.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3 (induced bundles) and §10 (the Thom isomorphism).
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module

universe w

namespace TauCeti

section Sets

variable {B B' : Type w} {F : Type*} {E : B → Type w} {ρ : TotalSpace F E → ℝ}

/-- The disc bundle of a pulled-back gauge is the preimage of the disc bundle of the gauge. -/
theorem gaugeDiscBundle_comp_pullbackLift (f : B' → B) :
    gaugeDiscBundle (ρ ∘ Pullback.lift (F := F) (E := E) f) =
      Pullback.lift f ⁻¹' gaugeDiscBundle ρ := by
  ext
  simp [mem_gaugeDiscBundle]

/-- The sphere bundle of a pulled-back gauge is the preimage of the sphere bundle of the gauge. -/
theorem gaugeSphereBundle_comp_pullbackLift (f : B' → B) :
    gaugeSphereBundle (ρ ∘ Pullback.lift (F := F) (E := E) f) =
      Pullback.lift f ⁻¹' gaugeSphereBundle ρ := by
  ext
  simp [mem_gaugeSphereBundle]

end Sets

section Map

variable {B B' : Type w} [TopologicalSpace B] [TopologicalSpace B'] {F : Type*} {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] (ρ : TotalSpace F E → ℝ)

/-- The map `(D(f*E), S(f*E)) ⟶ (D_ρ(E), S_ρ(E))` from the disc-sphere pair of the pulled-back
gauge `ρ ∘ f♯` to that of `ρ`, the restriction of the canonical map `f♯ : f*E → E` of total
spaces. It covers `f`. -/
def gaugeDiscSpherePullbackMap (f : C(B', B)) :
    gaugeDiscSpherePair (ρ ∘ Pullback.lift (F := F) (E := E) f) ⟶ gaugeDiscSpherePair ρ :=
  TopPair.ofInclusionMap _ _
    ⟨fun v ↦ ⟨Pullback.lift f v.val,
        (Set.ext_iff.1 (gaugeDiscBundle_comp_pullbackLift f) v.val).1 v.property⟩,
      ((Pullback.continuous_lift F E f).comp continuous_subtypeVal).subtype_mk _⟩
    fun _ hv ↦ (Set.ext_iff.1 (gaugeSphereBundle_comp_pullbackLift f) _).1 hv

variable {ρ}

@[simp]
theorem gaugeDiscSpherePullbackMap_fst_apply (f : C(B', B))
    (v : gaugeDiscBundle (ρ ∘ Pullback.lift (F := F) (E := E) f)) :
    (TopPair.Hom.fst (gaugeDiscSpherePullbackMap ρ f) v).val = Pullback.lift f v.val := by
  rw [gaugeDiscSpherePullbackMap, TopPair.ofInclusionMap_fst_apply]
  rfl

@[simp]
theorem gaugeDiscSpherePullbackMap_snd_apply (f : C(B', B))
    (v : gaugeSphereBundle (ρ ∘ Pullback.lift (F := F) (E := E) f)) :
    (TopPair.Hom.snd (gaugeDiscSpherePullbackMap ρ f) v).val = Pullback.lift f v.val := by
  rw [gaugeDiscSpherePullbackMap, TopPair.ofInclusionMap_snd_apply]
  rfl

end Map

section Gauge

variable {B B' : Type w} {F : Type*} {E : B → Type w} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace B'] [TopologicalSpace (TotalSpace F E)]
  {ρ : TotalSpace F E → ℝ}

/-- **A fibre gauge pulls back to a fibre gauge.** For a fibre gauge `ρ` on `E` and a map
`f : B' → B`, the function `ρ ∘ f♯` on the total space of the pullback `f*E`, where
`f♯ : f*E → E` is the canonical map of total spaces, is a fibre gauge. -/
theorem IsFiberGauge.comp_pullbackLift (hρ : IsFiberGauge ρ) (f : B' → B) :
    IsFiberGauge (ρ ∘ Pullback.lift (F := F) (E := E) f) where
  continuous := hρ.continuous.comp (Pullback.continuous_lift F E f)
  smul_of_nonneg ht v := hρ.smul_of_nonneg ht (Pullback.lift f v)
  pos hv := hρ.pos hv

variable [TopologicalSpace B]

/-- The map of disc-sphere pairs of a pulled-back gauge is compatible with the inclusions into
the Thom pairs and the map of Thom pairs of the pullback. -/
@[reassoc]
theorem gaugeDiscSpherePullbackMap_comp_gaugeDiscSpherePairMap (hρ : IsFiberGauge ρ)
    (f : C(B', B)) :
    gaugeDiscSpherePullbackMap ρ f ≫ gaugeDiscSpherePairMap hρ =
      gaugeDiscSpherePairMap (hρ.comp_pullbackLift f) ≫ pullbackThomPairMap F E f :=
  TopPair.hom_ext_of_fst _ (by
    ext v
    simp only [TopPair.Hom.fst_comp, TopCat.hom_comp, ContinuousMap.comp_apply]
    refine (gaugeDiscSpherePairMap_fst_apply hρ _).trans ?_
    refine (gaugeDiscSpherePullbackMap_fst_apply f v).trans ?_
    refine .trans ?_ (pullbackThomPairMap_fst_apply F E f _).symm
    exact congrArg (Pullback.lift f) (gaugeDiscSpherePairMap_fst_apply _ v).symm)

end Gauge

section ThomIsomorphism

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ) {K : Type w} [CommRing K]

/-- **The Thom isomorphism of a disc-sphere pair.** For a fibre gauge `ρ` on a real vector bundle
`E → B` of rank `r` and a Thom class `u` of `E` with coefficients in a commutative ring `K`, the
relative homology of the disc-sphere pair `(D_ρ(E), S_ρ(E))` is the homology of the base shifted
by the rank, `Hₘ(D_ρ(E), S_ρ(E); K) ≅ Hₚ(B; K)` for `r + p = m`, over any base: the inclusion into
the Thom pair followed by the homology Thom isomorphism `x ↦ π_*(x ⌢ u)`. -/
def gaugeDiscSpherePairHomologyThomIso (p m : ℕ) (h : finrank ℝ F + p = m)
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
theorem gaugeDiscSpherePairHomologyThomIso_hom (p m : ℕ) (h : finrank ℝ F + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F))
    (hu : IsThomClass F E u) :
    (gaugeDiscSpherePairHomologyThomIso hρ p m h u hu).hom =
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) (ModuleCat.of K K) m ≫
        homologyThomMap F E (ModuleCat.of K K) (finrank ℝ F) p m h u := by
  simp [gaugeDiscSpherePairHomologyThomIso]

variable {B' : Type w} [TopologicalSpace B'] (f : C(B', B))

/-- **The Thom isomorphisms of a disc-sphere pair and of its pullback are compatible.** For a
fibre gauge `ρ` on `E`, a Thom class `u` of `E` and a continuous map `f : B' → B`, the Thom
isomorphism `Hₘ(D(f*E), S(f*E); K) ≅ Hₚ(B'; K)` of the pulled-back gauge and the pulled-back Thom
class, followed by `f_*`, is the push-forward along the map of disc-sphere pairs followed by the
Thom isomorphism `Hₘ(D_ρ(E), S_ρ(E); K) ≅ Hₚ(B; K)`. -/
theorem gaugeDiscSpherePairHomologyThomIso_hom_comp_map_pullback (p m : ℕ)
    (h : finrank ℝ F + p = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F))
    (hu : IsThomClass F E u) :
    (gaugeDiscSpherePairHomologyThomIso (hρ.comp_pullbackLift f) p m h _ (hu.pullback f)).hom ≫
        ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (ModuleCat.of K K)).map
          (TopCat.ofHom f) =
      TopPair.singularHomologyMap (gaugeDiscSpherePullbackMap ρ f) (ModuleCat.of K K) m ≫
        (gaugeDiscSpherePairHomologyThomIso hρ p m h u hu).hom := by
  -- The pulled-back Thom class lives on the Thom pair of `f*E` with the zero of its fibres taken
  -- from `E`, which agrees with the zero of the additive groups of the fibres only up to unfolding
  -- instances, so the rewrites on the side of `f*E` need `erw`.
  have h₁ := homologyThomMap_pullback (A := ModuleCat.of K K) F E f h u
  have h₂ := congrArg (TopPair.singularHomologyMap · (ModuleCat.of K K) m)
    (gaugeDiscSpherePullbackMap_comp_gaugeDiscSpherePairMap hρ f)
  rw [TopPair.singularHomologyMap_comp] at h₂
  rw [gaugeDiscSpherePairHomologyThomIso_hom hρ, ← Category.assoc, h₂]
  erw [TopPair.singularHomologyMap_comp, gaugeDiscSpherePairHomologyThomIso_hom]
  exact (Category.assoc _ _ _).trans ((congrArg _ h₁).trans (Category.assoc _ _ _).symm)

end ThomIsomorphism

end TauCeti
