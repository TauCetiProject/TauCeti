/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Naturality

/-!
# Disc-sphere pairs, bundle isomorphisms and orientation-twisted homology

Let `E → B` be a real vector bundle of rank `r` and `ρ` a fibre gauge on it
(`TauCeti.IsFiberGauge`), with disc-sphere pair `(D_ρ(E), S_ρ(E))`
(`TauCeti.gaugeDiscSpherePair`). This file compares such pairs along bundle isomorphisms and
identifies their homology, and the homology of the spaces obtained by attaching `D_ρ(E)` along
`S_ρ(E)`, with the homology of the base twisted by the orientation local system `o(E)`
(`TauCeti.VectorBundleOrientationCover.signLocalSystem`), naturally in the bundle.

A family of continuous linear equivalences `φ b' : E'_{b'} ≃ E_{g b'}` over a continuous map
`g : B' → B` with continuous total-space map, which carries a fibre gauge `ρ'` of `E'` to a fibre
gauge `ρ` of `E` (`ρ (φ v) = ρ' v`), maps `D_{ρ'}(E')` into `D_ρ(E)` and `S_{ρ'}(E')` into
`S_ρ(E)`. This is a map of pairs `(D_{ρ'}(E'), S_{ρ'}(E')) ⟶ (D_ρ(E), S_ρ(E))`
(`TauCeti.gaugeDiscSpherePairMapOfFiberwise`). Followed by the inclusion of `(D_ρ(E), S_ρ(E))` into
the Thom pair `(E, E₀)` (`TauCeti.gaugeDiscSpherePairMap`), it is the map of Thom pairs of `φ`
(`TauCeti.thomPairMapOfFiberwise`) composed after the inclusion for `E'`
(`TauCeti.gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMap`).

The inclusion `(D_ρ(E), S_ρ(E)) ⟶ (E, E₀)` is an isomorphism on homology
(`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`), and for every commutative ring `k`,
`ℤ` included, the Thom isomorphism of the Thom class with coefficients in the orientation system
(`TauCeti.twistedThomClass`) identifies `Hₚ₊ᵣ(E, E₀; k)` with `Hₚ(B; o(E) ⊗ k)`
(`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyIsoTwistedHomologyOfClass`). Together
they give

`Hₚ₊ᵣ(D_ρ(E), S_ρ(E); k) ≅ Hₚ(B; o(E) ⊗ k)`

(`TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`), with
no orientation of `E`. Over the identity of `B`, the square

```
Hₚ₊ᵣ(D_{ρ'}(E'), S_{ρ'}(E'); k) ──φ_*──▶ Hₚ₊ᵣ(D_ρ(E), S_ρ(E); k)
            │                                     │
            ▼                                     ▼
     Hₚ(B; o(E') ⊗ k) ────────────────────▶ Hₚ(B; o(E) ⊗ k)
```

commutes, the bottom map being the change of coefficients along the isomorphism `o(E') ≅ o(E)`
induced by `φ` (`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`)
(`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality`). It is the naturality of
the twisted Thom isomorphism along `φ`
(`thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise`)
transported to the disc-sphere pairs.

A map of pairs `ψ : (D_ρ(E), S_ρ(E)) ⟶ (X, A)` which is an isomorphism on homology, such as the
characteristic map of the disc bundle attached along `S_ρ(E)` to a closed subspace `A`, then gives
`Hₚ₊ᵣ(X, A; k) ≅ Hₚ(B; o(E) ⊗ k)`
(`TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair`).
If `ψ' : (D_{ρ'}(E'), S_{ρ'}(E')) ⟶ (X', A')` is another one and a map of pairs
`τ : (X', A') ⟶ (X, A)` satisfies `ψ' ≫ τ = φ_* ≫ ψ` for a bundle isomorphism `φ` as above, then
`τ` corresponds to the change of coefficients along `o(E') ≅ o(E)`
(`singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality`). This is the form in
which a bundle isomorphism, such as the one the differential of a diffeomorphism induces between
the negative normal bundles of corresponding Morse–Bott critical submanifolds, acts on the twisted
description of the homology across a critical level.

## Main definitions

* `TauCeti.gaugeDiscSpherePairMapOfFiberwise`: the map of disc-sphere pairs of a bundle isomorphism
  preserving the fibre gauges.
* `TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`:
  `Hₚ₊ᵣ(D_ρ(E), S_ρ(E); k) ≅ Hₚ(B; o(E) ⊗ k)`.
* `TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair`:
  `Hₚ₊ᵣ(X, A; k) ≅ Hₚ(B; o(E) ⊗ k)` for a map of pairs `(D_ρ(E), S_ρ(E)) ⟶ (X, A)` which is an
  isomorphism on homology.

## Main results

* `TauCeti.gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMap`: the map of disc-sphere
  pairs and the map of Thom pairs of a bundle isomorphism commute with the inclusions.
* `gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality` and
  `singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality`, in the namespace
  `TauCeti.VectorBundleOrientationCover`: naturality of these identifications along bundle
  isomorphisms.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism and bundle maps) and §12 (twisted coefficients).
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle CategoryTheory Module TauCeti.LocalCoefficientSystem

namespace TauCeti

universe w

section Map

variable {B : Type w} {F : Type*} {E : B → Type w} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  {B' : Type w} {F' : Type*} {E' : B' → Type w} [∀ b, AddCommGroup (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace F' E')]
  [TopologicalSpace B] [TopologicalSpace B'] {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
  {ρ : TotalSpace F E → ℝ} {ρ' : TotalSpace F' E' → ℝ}
  (hρ : ∀ v : TotalSpace F' E', ρ (TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) = ρ' v)

/-- **The map of disc-sphere pairs of a bundle isomorphism.** A family of continuous linear
equivalences `φ b' : E'_{b'} ≃ E_{g b'}` over a continuous map `g : B' → B`, whose total-space map
`v ↦ (g (π v), φ (π v) v)` is continuous and carries the function `ρ'` on `E'` to the function `ρ`
on `E`, `ρ (φ v) = ρ' v`, as a map of pairs
`(D_{ρ'}(E'), S_{ρ'}(E')) ⟶ (D_ρ(E), S_ρ(E))` of the disc-sphere pairs `{ρ ≤ 1} ⊇ {ρ = 1}`. -/
def gaugeDiscSpherePairMapOfFiberwise : gaugeDiscSpherePair ρ' ⟶ gaugeDiscSpherePair ρ :=
  TopPair.ofInclusionMap _ _
    ⟨fun v ↦ ⟨TotalSpace.mk' F (g v.val.proj) (φ v.val.proj v.val.snd),
        mem_gaugeDiscBundle.2 ((hρ v.val).trans_le (mem_gaugeDiscBundle.1 v.property))⟩,
      (hφ.comp continuous_subtypeVal).subtype_mk _⟩
    fun v hv ↦ mem_gaugeSphereBundle.2 ((hρ v.val).trans (mem_gaugeSphereBundle.1 hv))

@[simp]
theorem coe_gaugeDiscSpherePairMapOfFiberwise_fst_apply (v : gaugeDiscBundle ρ') :
    (TopPair.Hom.fst (gaugeDiscSpherePairMapOfFiberwise hφ hρ) v).val =
      TotalSpace.mk' F (g v.val.proj) (φ v.val.proj v.val.snd) := by
  simp [gaugeDiscSpherePairMapOfFiberwise]

@[simp]
theorem coe_gaugeDiscSpherePairMapOfFiberwise_snd_apply (v : gaugeSphereBundle ρ') :
    (TopPair.Hom.snd (gaugeDiscSpherePairMapOfFiberwise hφ hρ) v).val =
      TotalSpace.mk' F (g v.val.proj) (φ v.val.proj v.val.snd) := by
  simp [gaugeDiscSpherePairMapOfFiberwise]

/-- The map of disc-sphere pairs of a bundle isomorphism `φ` preserving the fibre gauges, followed
by the inclusion of the disc-sphere pair of `E` into its Thom pair, is the inclusion for `E'`
followed by the map of Thom pairs of `φ`. -/
@[reassoc]
theorem gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMap (hρE : IsFiberGauge ρ)
    (hρE' : IsFiberGauge ρ') :
    gaugeDiscSpherePairMapOfFiberwise hφ hρ ≫ gaugeDiscSpherePairMap hρE =
      gaugeDiscSpherePairMap hρE' ≫ thomPairMapOfFiberwise hφ := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (v : gaugeDiscBundle ρ') ↦ ?_)
  exact ((gaugeDiscSpherePairMap_fst_apply hρE _).trans
    (coe_gaugeDiscSpherePairMapOfFiberwise_fst_apply hφ hρ v)).trans
      ((thomPairMapOfFiberwise_fst_apply hφ v.val).symm.trans
        (congrArg _ (gaugeDiscSpherePairMap_fst_apply hρE' v).symm))

end Map

namespace VectorBundleOrientationCover

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E E' : B → Type w}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
  [TopologicalSpace (TotalSpace F E')] [FiberBundle F E'] [VectorBundle ℝ F E']
  {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F) (k : Type w) [CommRing k]
  (ω : Orientation ℝ F ι) {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ)
  {φ : ∀ b, E' b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
  {ρ' : TotalSpace F E' → ℝ} (hρ' : IsFiberGauge ρ')
  (hρρ' : ∀ v : TotalSpace F E', ρ (TotalSpace.mk' F v.proj (φ v.proj v.snd)) = ρ' v)

section DiscSpherePair

/-- **The homology of a disc-sphere pair with orientation-twisted coefficients.** Let `E → B` be a
real vector bundle of rank `r` with a fibre gauge `ρ`, and `k` a commutative ring, for instance
`ℤ`. Then `Hₚ₊ᵣ(D_ρ(E), S_ρ(E); k) ≅ Hₚ(B; o(E) ⊗ k)`, where `o(E)` is the orientation local system:
the inclusion into the Thom pair `(E, E₀)` followed by the Thom isomorphism of the Thom class with
coefficients in `o(E)` for the orientation `ω` of the model fibre. No orientation of `E` is
assumed. -/
def gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (p : ℕ) :
    (gaugeDiscSpherePair ρ).singularHomology (ModuleCat.of k k) (p + finrank ℝ F) ≅
      twistedHomology (signLocalSystem F E k hι) p :=
  haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ (ModuleCat.of k k) (p + finrank ℝ F)
  asIso (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) (ModuleCat.of k k)
      (p + finrank ℝ F)) ≪≫
    thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k (twistedThomClass F E k hι ω)
      (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p

/-- `gaugeDiscSpherePairSingularHomologyIsoTwistedHomology` is the map induced by the inclusion of
the disc-sphere pair into the Thom pair, followed by the Thom isomorphism of the Thom class with
coefficients in the orientation system. -/
theorem gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom (p : ℕ) :
    (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ p).hom =
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) (ModuleCat.of k k)
          (p + finrank ℝ F) ≫
        (thomPairSingularHomologyIsoTwistedHomologyOfClass F E hι k (twistedThomClass F E k hι ω)
          (isThomClass_thomPairSignCohomologyMap_twistedThomClass hι ω) p).hom :=
  (rfl)

/-- **Naturality of the twisted homology of disc-sphere pairs along bundle isomorphisms.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism of real vector bundles over `B` with continuous
total-space map, carrying a fibre gauge `ρ'` of `E'` to a fibre gauge `ρ` of `E`. Then the map of
disc-sphere pairs of `φ`, followed by `Hₚ₊ᵣ(D_ρ(E), S_ρ(E); k) ≅ Hₚ(B; o(E) ⊗ k)`, is
`Hₚ₊ᵣ(D_{ρ'}(E'), S_{ρ'}(E'); k) ≅ Hₚ(B; o(E') ⊗ k)` followed by the change of coefficients along
the isomorphism `o(E') ≅ o(E)` induced by `φ`, over every commutative ring `k`. -/
@[reassoc]
theorem gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality (p : ℕ) :
    TopPair.singularHomologyMap
        (gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) hφ hρρ')
        (ModuleCat.of k k) (p + finrank ℝ F) ≫
        (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ p).hom =
      (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ' p).hom ≫
        twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  rw [gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom,
    gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom, ← Category.assoc,
    ← TopPair.singularHomologyMap_comp,
    gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMap (g := ContinuousMap.id B) hφ hρρ'
      hρ hρ',
    TopPair.singularHomologyMap_comp, Category.assoc,
    thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise,
    Category.assoc]

end DiscSpherePair

section Attachment

variable {P P' : TopPair.{w}} (ψ : gaugeDiscSpherePair ρ ⟶ P) (ψ' : gaugeDiscSpherePair ρ' ⟶ P')

/-- **The homology of a disc-bundle attachment with orientation-twisted coefficients.** Let `E → B`
be a real vector bundle of rank `r` with a fibre gauge `ρ`, `k` a commutative ring and
`ψ : (D_ρ(E), S_ρ(E)) ⟶ (X, A)` a map of pairs which is an isomorphism on `Hₚ₊ᵣ(-; k)`, such as the
characteristic map of `D_ρ(E)` attached along `S_ρ(E)` to a closed subspace `A`. Then
`Hₚ₊ᵣ(X, A; k) ≅ Hₚ(B; o(E) ⊗ k)`: the inverse of `ψ_*` followed by
`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`. -/
def singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair (p : ℕ)
    [IsIso (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F))] :
    P.singularHomology (ModuleCat.of k k) (p + finrank ℝ F) ≅
      twistedHomology (signLocalSystem F E k hι) p :=
  (asIso (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F))).symm ≪≫
    gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ p

/-- `singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair ψ` is the inverse of `ψ_*` followed by
the twisted homology of the disc-sphere pair. -/
theorem singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom (p : ℕ)
    [IsIso (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F))] :
    (singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair hι k ω hρ ψ p).hom =
      inv (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F)) ≫
        (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ p).hom :=
  (rfl)

/-- `ψ_*` followed by `singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair ψ` is the twisted
homology of the disc-sphere pair. -/
@[reassoc (attr := simp)]
theorem singularHomologyMap_comp_singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom
    (p : ℕ) [IsIso (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F))] :
    TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F) ≫
        (singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair hι k ω hρ ψ p).hom =
      (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hι k ω hρ p).hom := by
  rw [singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom, IsIso.hom_inv_id_assoc]

/-- **Naturality of the twisted homology of disc-bundle attachments along bundle isomorphisms.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism of real vector bundles over `B` with continuous
total-space map, carrying a fibre gauge `ρ'` of `E'` to a fibre gauge `ρ` of `E`, and let
`ψ : (D_ρ(E), S_ρ(E)) ⟶ (X, A)` and `ψ' : (D_{ρ'}(E'), S_{ρ'}(E')) ⟶ (X', A')` be maps of pairs
which are isomorphisms on `Hₚ₊ᵣ(-; k)`. If a map of pairs `τ : (X', A') ⟶ (X, A)` satisfies
`ψ' ≫ τ = φ_* ≫ ψ`, then `τ_*` followed by `Hₚ₊ᵣ(X, A; k) ≅ Hₚ(B; o(E) ⊗ k)` is
`Hₚ₊ᵣ(X', A'; k) ≅ Hₚ(B; o(E') ⊗ k)` followed by the change of coefficients along the isomorphism
`o(E') ≅ o(E)` induced by `φ`, over every commutative ring `k`. -/
@[reassoc]
theorem singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality (τ : P' ⟶ P)
    (hτ : ψ' ≫ τ = gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) hφ hρρ' ≫ ψ)
    (p : ℕ) [IsIso (TopPair.singularHomologyMap ψ (ModuleCat.of k k) (p + finrank ℝ F))]
    [IsIso (TopPair.singularHomologyMap ψ' (ModuleCat.of k k) (p + finrank ℝ F))] :
    TopPair.singularHomologyMap τ (ModuleCat.of k k) (p + finrank ℝ F) ≫
        (singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair hι k ω hρ ψ p).hom =
      (singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair hι k ω hρ' ψ' p).hom ≫
        twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι hφ).inv p := by
  rw [← cancel_epi (TopPair.singularHomologyMap ψ' (ModuleCat.of k k) (p + finrank ℝ F)),
    singularHomologyMap_comp_singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_assoc,
    ← TopPair.singularHomologyMap_comp_assoc, hτ, TopPair.singularHomologyMap_comp, Category.assoc,
    singularHomologyMap_comp_singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom,
    gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality]

end Attachment

end VectorBundleOrientationCover

end TauCeti
