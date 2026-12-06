/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv

/-!
# Disc-sphere pairs of pulled-back fibre gauges

Let `E → B` be a real vector bundle with a fibre gauge `ρ` (`TauCeti.IsFiberGauge`), and let
`f : B' → B` be a continuous map. The pullback bundle `f*E` over `B'` carries the pulled-back gauge
`ρ ∘ f♯`, where `f♯ : f*E → E` is the canonical map of total spaces (`Bundle.Pullback.lift`)
(`TauCeti.IsFiberGauge.comp_pullbackLift`). The bundle map `f♯` is the identity on every fibre and
carries `ρ ∘ f♯` to `ρ`, so it restricts to a map of disc-sphere pairs
`(D(f*E), S(f*E)) ⟶ (D_ρ(E), S_ρ(E))` covering `f`
(`TauCeti.pullbackGaugeDiscSpherePairMap`, an instance of
`TauCeti.gaugeDiscSpherePairMapOfFiberwise`), which commutes with the inclusions into the Thom
pairs (`TauCeti.pullbackGaugeDiscSpherePairMap_comp_gaugeDiscSpherePairMap`). The pair
`(D(f*E), S(f*E))` is the fibre product of `f` with the disc-sphere pair of `ρ` over `B`: a point
of `D(f*E)` is a point `b'` of `B'` together with a vector of `E` over `f b'` of gauge at most `1`.

The compatibility of the Thom isomorphisms of the two disc-sphere pairs is
`TauCeti.gaugeDiscSpherePairSingularHomologyIso_hom_comp_map_pullback`, in
`TauCeti.Topology.VectorBundle.Thom.DiscSpherePair`.

## Main definitions

* `TauCeti.pullbackGaugeDiscSpherePairMap`: the map `(D(f*E), S(f*E)) ⟶ (D_ρ(E), S_ρ(E))` of the
  disc-sphere pairs of a pulled-back gauge.

## Main results

* `TauCeti.IsFiberGauge.comp_pullbackLift`: a fibre gauge pulls back to a fibre gauge.
* `TauCeti.pullbackGaugeDiscSpherePairMap_comp_gaugeDiscSpherePairMap`: compatibility with the
  inclusions into the Thom pairs.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3 (induced bundles).
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module

universe w

namespace TauCeti

section Map

variable {B B' : Type w} [TopologicalSpace B] [TopologicalSpace B'] {F : Type*} {E : B → Type w}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] (ρ : TotalSpace F E → ℝ)

/-- The map `(D(f*E), S(f*E)) ⟶ (D_ρ(E), S_ρ(E))` from the disc-sphere pair of the pulled-back
gauge `ρ ∘ f♯` to that of `ρ`, the restriction of the canonical map `f♯ : f*E → E` of total
spaces: the map of disc-sphere pairs of the bundle map `f♯`, which is the identity on every fibre.
It covers `f`. -/
def pullbackGaugeDiscSpherePairMap (f : C(B', B)) :
    gaugeDiscSpherePair (ρ ∘ Pullback.lift (F := F) (E := E) f) ⟶ gaugeDiscSpherePair ρ :=
  gaugeDiscSpherePairMapOfFiberwise (F' := F) (E' := (⇑f) *ᵖ E) (g := f)
    (φ := fun _ ↦ ContinuousLinearEquiv.refl ℝ _) (Pullback.continuous_lift F E f) fun _ ↦ rfl

variable {ρ}

@[simp]
theorem pullbackGaugeDiscSpherePairMap_fst_apply (f : C(B', B))
    (v : gaugeDiscBundle (ρ ∘ Pullback.lift (F := F) (E := E) f)) :
    (TopPair.Hom.fst (pullbackGaugeDiscSpherePairMap ρ f) v).val = Pullback.lift f v.val :=
  coe_gaugeDiscSpherePairMapOfFiberwise_fst_apply _ _ v

@[simp]
theorem pullbackGaugeDiscSpherePairMap_snd_apply (f : C(B', B))
    (v : gaugeSphereBundle (ρ ∘ Pullback.lift (F := F) (E := E) f)) :
    (TopPair.Hom.snd (pullbackGaugeDiscSpherePairMap ρ f) v).val = Pullback.lift f v.val :=
  coe_gaugeDiscSpherePairMapOfFiberwise_snd_apply _ _ v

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

variable [TopologicalSpace B] [∀ b, TopologicalSpace (E b)]

/-- The map of Thom pairs of the pullback is the map of Thom pairs of the bundle map `f♯`, which
is the identity on every fibre. -/
private theorem thomPairMapOfFiberwise_refl (f : C(B', B)) :
    thomPairMapOfFiberwise (F' := F) (E' := (⇑f) *ᵖ E) (g := f)
        (φ := fun _ ↦ ContinuousLinearEquiv.refl ℝ _) (Pullback.continuous_lift F E f) =
      pullbackThomPairMap F E f :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦
    (thomPairMapOfFiberwise_fst_apply _ v).trans (pullbackThomPairMap_fst_apply F E f v).symm)

/-- The map of disc-sphere pairs of a pulled-back gauge is compatible with the inclusions into
the Thom pairs and the map of Thom pairs of the pullback. -/
@[reassoc]
theorem pullbackGaugeDiscSpherePairMap_comp_gaugeDiscSpherePairMap (hρ : IsFiberGauge ρ)
    (f : C(B', B)) :
    pullbackGaugeDiscSpherePairMap ρ f ≫ gaugeDiscSpherePairMap hρ =
      gaugeDiscSpherePairMap (hρ.comp_pullbackLift f) ≫ pullbackThomPairMap F E f := by
  rw [← thomPairMapOfFiberwise_refl]
  exact gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMap _ _ hρ
    (hρ.comp_pullbackLift f)

end Gauge

end TauCeti
