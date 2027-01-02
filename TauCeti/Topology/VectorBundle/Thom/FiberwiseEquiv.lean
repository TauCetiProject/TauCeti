/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
import TauCeti.Topology.VectorBundle.Thom.SegmentHomotopy

/-!
# Thom pairs and Euler classes under fibrewise isomorphisms

Let `E' → B'` and `E → B` be real vector bundles, `g : B' → B` a continuous map, and
`φ b' : E'_{b'} ≃ E_{g b'}` a family of continuous linear equivalences of fibres whose total-space
map `v ↦ (g (π v), φ (π v) v)` is continuous: a bundle map covering `g` which is an isomorphism on
every fibre. Being linear and injective on the fibres, it carries nonzero vectors to nonzero
vectors, so it is a map of Thom pairs `(E', E'₀) ⟶ (E, E₀)` (`TauCeti.thomPairMapOfFiberwise`).
On the fibre over `b'` it is the isomorphism of fibre pairs induced by `φ b'`
(`TauCeti.fiberThomPairMap_comp_thomPairMapOfFiberwise`), it covers `g`
(`TauCeti.thomPairMapOfFiberwise_fst_comp_thomPairProj`), and it carries the zero section over
`g` to the zero section (`TauCeti.zeroSectionHom_comp_thomPairMapOfFiberwise_fst`). Composed with
the map of pairs `(X, X ∖ S) ⟶ (E', E'₀)` of a map `f` nonzero off `S`, it is the map of pairs of
`φ ∘ f` (`TauCeti.thomPairMapOfNeZero_comp_thomPairMapOfFiberwise_of_comp_eq`). Over the identity
of the base, when the total-space map of the inverses `(φ b)⁻¹` is continuous as well, the two maps
of Thom pairs are mutually inverse
(`TauCeti.thomPairMapOfFiberwise_comp_thomPairMapOfFiberwise_symm`,
`TauCeti.thomPairMapOfFiberwise_symm_comp_thomPairMapOfFiberwise`), so they form an isomorphism of
Thom pairs `(E', E'₀) ≅ (E, E₀)` (`TauCeti.thomPairIsoOfFiberwise`).

If `φ` carries a function `ρ'` on `E'` to a function `ρ` on `E`, `ρ (φ v) = ρ' v`, it maps the
disc-sphere pair `(D_{ρ'}(E'), S_{ρ'}(E'))` into `(D_ρ(E), S_ρ(E))`
(`TauCeti.gaugeDiscSpherePairMapOfFiberwise`). For fibre gauges `ρ` and `ρ'`, followed by the
inclusion of `(D_ρ(E), S_ρ(E))` into the Thom pair, this is the inclusion for `E'` followed by the
map of Thom pairs (`TauCeti.gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMap`).
Since the inclusions are isomorphisms on homology, the map of disc-sphere pairs acts on homology as
`ι'_* ≫ φ_* ≫ ι_*⁻¹` (`TauCeti.singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise`).
Over the identity of the base, when `φ⁻¹` carries `ρ` back to `ρ'`, the maps of disc-sphere pairs
of `φ` and of its inverses are mutually inverse
(`TauCeti.gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMapOfFiberwise_symm`,
`TauCeti.gaugeDiscSpherePairMapOfFiberwise_symm_comp_gaugeDiscSpherePairMapOfFiberwise`), so they
form an isomorphism of disc-sphere pairs (`TauCeti.gaugeDiscSpherePairIsoOfFiberwise`).

Hence it pulls Thom classes of `E` back to Thom classes of `E'`
(`TauCeti.IsThomClass.thomPairMapOfFiberwise`), and it intertwines the Euler class maps
`Hⁿ(E, E₀) ⟶ Hⁿ(B)` and `Hⁿ(E', E'₀) ⟶ Hⁿ(B')` with pullback along `g`
(`TauCeti.eulerClass_thomPairMapOfFiberwise`). Over the identity of the base, for an isomorphism of
vector bundles over `B`, the Euler class of the pulled-back class is the Euler class of the
original one (`TauCeti.eulerClass_thomPairMapOfFiberwise_id`). Both are also stated applied to a
class (`TauCeti.eulerClass_thomPairMapOfFiberwise_apply`,
`TauCeti.eulerClass_thomPairMapOfFiberwise_id_apply`).

The pullback map of Thom pairs (`TauCeti.pullbackThomPairMap`) is the case where every `φ b'` is
the identity of `E_{g b'}` (`TauCeti.thomPairMapOfFiberwise_refl_eq_pullbackThomPairMap`). The
oriented statements, for the integral Thom and Euler classes of oriented bundles, are in
`TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv`.

A fibrewise automorphism `A` of `E` over the identity need not preserve a fibre gauge `ρ`. If
instead a self-map `σ` of `(D_ρ(E), S_ρ(E))` sends `v` to `c v • A v` in the fibre of `v`, with
`c v > 0` on `S_ρ(E)`, then `σ` acts on homology as `A` acts on the Thom pair: the inclusion
`ι : (D_ρ(E), S_ρ(E)) ⟶ (E, E₀)` gives `σ_* ≫ ι_* = ι_* ≫ A_*`
(`TauCeti.singularHomologyMap_comp_gaugeDiscSpherePairMap_of_pos_smul`), so
`σ_* = ι_* ≫ A_* ≫ ι_*⁻¹` (`TauCeti.gaugeDiscSpherePair_singularHomologyMap_eq_of_pos_smul`),
and dually `σ^* = (ι^*)⁻¹ ≫ A^* ≫ ι^*`
(`TauCeti.gaugeDiscSpherePair_singularCohomologyMap_eq_of_pos_smul`).

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3 (bundle maps) and §9, Property 9.1 (naturality of the Euler class under
  orientation-preserving bundle maps).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module

universe w v u

namespace TauCeti

section Map

variable {B : Type w} [TopologicalSpace B] {F : Type*} {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] {B' : Type w} [TopologicalSpace B'] {F' : Type*}
  {E' : B' → Type w} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] {g : C(B', B)}
  {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}

/-- **The map of Thom pairs of a fibrewise isomorphism.** A family of continuous linear
equivalences `φ b' : E'_{b'} ≃ E_{g b'}` over a continuous map `g : B' → B`, whose total-space map
`v ↦ (g (π v), φ (π v) v)` is continuous, as a map `(E', E'₀) ⟶ (E, E₀)` of Thom pairs: a linear
equivalence carries nonzero vectors to nonzero vectors. -/
def thomPairMapOfFiberwise
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) :
    thomPair F' E' ⟶ thomPair F E :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨_, hφ⟩) fun v hv ↦
    mem_zeroSectionCompl.2 ((φ v.proj).map_ne_zero_iff.2 (mem_zeroSectionCompl.1 hv))

@[simp]
theorem thomPairMapOfFiberwise_fst_apply
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    (v : TotalSpace F' E') :
    TopPair.Hom.fst (thomPairMapOfFiberwise hφ) v = TotalSpace.mk' F (g v.proj) (φ v.proj v.snd) :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of (TotalSpace F' E')) _ _ v

/-- Composing `thomPairMapOfNeZero f` with the map of Thom pairs of a fibrewise isomorphism `φ`
gives `thomPairMapOfNeZero` of any map equal to `φ ∘ f`. -/
theorem thomPairMapOfNeZero_comp_thomPairMapOfFiberwise_of_comp_eq {X : Type w}
    [TopologicalSpace X] (f : C(X, TotalSpace F' E')) {S : Set X} (h : ∀ x ∉ S, (f x).snd ≠ 0)
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    {f' : C(X, TotalSpace F E)} (hf : (⟨_, hφ⟩ : C(TotalSpace F' E', TotalSpace F E)).comp f = f')
    (h' : ∀ x ∉ S, (f' x).snd ≠ 0) :
    thomPairMapOfNeZero f h ≫ thomPairMapOfFiberwise hφ = thomPairMapOfNeZero f' h' := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ?_)
  simp only [TopPair.Hom.fst_comp, CategoryTheory.comp_apply]
  refine ((thomPairMapOfFiberwise_fst_apply _ _).trans ?_).trans
    (thomPairMapOfNeZero_fst_apply _ _ x).symm
  rw [thomPairMapOfNeZero_fst_apply f h x]
  exact DFunLike.congr_fun hf x

variable [TopologicalSpace F] [TopologicalSpace F'] [FiberBundle F E] [FiberBundle F' E']

/-- On the fibre over `b'`, the map of Thom pairs of a fibrewise isomorphism `φ` is the isomorphism
of fibre pairs `(E'_{b'}, E'_{b'} ∖ {0}) ≅ (E_{g b'}, E_{g b'} ∖ {0})` induced by `φ b'`. -/
theorem fiberThomPairMap_comp_thomPairMapOfFiberwise
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    (b' : B') :
    fiberThomPairMap F' E' b' ≫ thomPairMapOfFiberwise hφ =
      (φ b').complZeroPairIso.hom ≫ fiberThomPairMap F E (g b') := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (x : E' b') ↦ ?_)
  -- Both sides send `x : E'_{b'}` to `(g b', φ b' x)`. The carriers of the pairs agree with the
  -- fibres and the total spaces only up to unfolding, so first split each composite into its
  -- evaluations.
  change TopPair.Hom.fst (thomPairMapOfFiberwise hφ)
      (TopPair.Hom.fst (fiberThomPairMap F' E' b') x) =
    TopPair.Hom.fst (fiberThomPairMap F E (g b')) (TopPair.Hom.fst (φ b').complZeroPairIso.hom x)
  simp only [fiberThomPairMap_fst_apply, thomPairMapOfFiberwise_fst_apply,
    ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply]

/-- The map of Thom pairs of a fibrewise isomorphism over `g` covers `g`. -/
theorem thomPairMapOfFiberwise_fst_comp_thomPairProj
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) :
    TopPair.Hom.fst (thomPairMapOfFiberwise hφ) ≫ thomPairProj F E =
      thomPairProj F' E' ≫ TopCat.ofHom g :=
  TopCat.ext fun v ↦ (thomPairProj_apply F E _).trans <|
    (congrArg TotalSpace.proj (thomPairMapOfFiberwise_fst_apply hφ v)).trans
      (congrArg g (thomPairProj_apply F' E' v).symm)

end Map

section Pullback

variable {B : Type w} [TopologicalSpace B] {F : Type*} {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] {B' : Type w} [TopologicalSpace B']

/-- The map of Thom pairs of the pullback `f*E` is the map of Thom pairs of the bundle map
`f♯ : f*E → E`, which is the identity on every fibre. -/
theorem thomPairMapOfFiberwise_refl_eq_pullbackThomPairMap (f : C(B', B)) :
    thomPairMapOfFiberwise (F' := F) (E' := (⇑f) *ᵖ E) (g := f)
        (φ := fun _ ↦ ContinuousLinearEquiv.refl ℝ _) (Pullback.continuous_lift F E f) =
      pullbackThomPairMap F E f :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦
    (thomPairMapOfFiberwise_fst_apply _ v).trans (pullbackThomPairMap_fst_apply F E f v).symm)

end Pullback

section Iso

variable {B : Type w} [TopologicalSpace B] {F : Type*} {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] {F' : Type*} {E' : B → Type w}
  [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] {φ : ∀ b, E' b ≃L[ℝ] E b}

/-- The maps of Thom pairs of a fibrewise isomorphism `φ` over the identity of `B` and of its
inverses compose to the identity of `(E', E'₀)`. -/
@[reassoc (attr := simp)]
theorem thomPairMapOfFiberwise_comp_thomPairMapOfFiberwise_symm
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd)) :
    thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ ≫
      thomPairMapOfFiberwise (g := ContinuousMap.id B) (φ := fun b ↦ (φ b).symm) hφ' = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ by
    simp only [TopPair.Hom.fst_comp, TopPair.Hom.fst_id, CategoryTheory.comp_apply,
      CategoryTheory.id_apply]
    refine ((congrArg _ (thomPairMapOfFiberwise_fst_apply hφ v)).trans
      (thomPairMapOfFiberwise_fst_apply hφ' _)).trans ?_
    exact congrArg (TotalSpace.mk v.proj) ((φ v.proj).symm_apply_apply v.snd))

/-- The maps of Thom pairs of the inverses of a fibrewise isomorphism `φ` over the identity of `B`
and of `φ` compose to the identity of `(E, E₀)`. -/
@[reassoc (attr := simp)]
theorem thomPairMapOfFiberwise_symm_comp_thomPairMapOfFiberwise
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd)) :
    thomPairMapOfFiberwise (g := ContinuousMap.id B) (φ := fun b ↦ (φ b).symm) hφ' ≫
      thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ = 𝟙 _ := by
  -- The inverses of the inverses are the original isomorphisms.
  have := thomPairMapOfFiberwise_comp_thomPairMapOfFiberwise_symm
    (φ := fun b ↦ (φ b).symm) hφ' (by simpa using hφ)
  simpa using this

/-- **The isomorphism of Thom pairs of a fibrewise isomorphism.** A family of continuous linear
equivalences `φ b : E'_b ≃ E_b` of the fibres of two vector bundles over `B`, whose total-space map
and that of its inverse are both continuous, is an isomorphism of Thom pairs
`(E', E'₀) ≅ (E, E₀)`. Its components are the maps of Thom pairs of `φ` and of the inverses
`(φ b)⁻¹` (`TauCeti.thomPairMapOfFiberwise`). -/
def thomPairIsoOfFiberwise
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd)) :
    thomPair F' E' ≅ thomPair F E where
  hom := thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ
  inv := thomPairMapOfFiberwise (g := ContinuousMap.id B) (φ := fun b ↦ (φ b).symm) hφ'
  hom_inv_id := thomPairMapOfFiberwise_comp_thomPairMapOfFiberwise_symm hφ hφ'
  inv_hom_id := thomPairMapOfFiberwise_symm_comp_thomPairMapOfFiberwise hφ hφ'

@[simp]
theorem thomPairIsoOfFiberwise_hom
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd)) :
    (thomPairIsoOfFiberwise hφ hφ').hom = thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ :=
  (rfl)

@[simp]
theorem thomPairIsoOfFiberwise_inv
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd)) :
    (thomPairIsoOfFiberwise hφ hφ').inv =
      thomPairMapOfFiberwise (g := ContinuousMap.id B) (φ := fun b ↦ (φ b).symm) hφ' :=
  (rfl)

end Iso

section DiscSpherePair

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

end DiscSpherePair

section DiscSpherePairHomology

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {B' : Type w} [TopologicalSpace B'] {F' : Type*} {E' : B' → Type w} [∀ b, AddCommGroup (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace F' E')]
  {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
  {ρ : TotalSpace F E → ℝ} {ρ' : TotalSpace F' E' → ℝ}
  (hρ : ∀ v : TotalSpace F' E', ρ (TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) = ρ' v)

/-- **The map of disc-sphere pairs of a gauge-preserving bundle isomorphism, on homology.** Let
`φ b' : E'_{b'} ≃ E_{g b'}` be a bundle isomorphism over a continuous map `g`, carrying a fibre
gauge `ρ'` of `E'` to a fibre gauge `ρ` of `E`. On relative singular homology with arbitrary
coefficients, its map of disc-sphere pairs `(D_{ρ'}(E'), S_{ρ'}(E')) ⟶ (D_ρ(E), S_ρ(E))` is the map
of Thom pairs of `φ` conjugated by the inclusions `ι, ι'` of the disc-sphere pairs into the Thom
pairs: `ι'_* ≫ φ_* ≫ ι_*⁻¹`. -/
theorem singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise (hρE : IsFiberGauge ρ)
    (hρE' : IsFiberGauge ρ') {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (n : ℕ) :
    haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρE R n
    TopPair.singularHomologyMap (gaugeDiscSpherePairMapOfFiberwise hφ hρ) R n =
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρE') R n ≫
        TopPair.singularHomologyMap (thomPairMapOfFiberwise hφ) R n ≫
          inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρE) R n) := by
  rw [← TopPair.singularHomologyMap_comp_assoc,
    ← gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMap hφ hρ hρE hρE',
    TopPair.singularHomologyMap_comp_assoc, IsIso.hom_inv_id, Category.comp_id]

end DiscSpherePairHomology

section PosSmul

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ) {A : ∀ b, E b ≃L[ℝ] E b}
  (hA : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F v.proj (A v.proj v.snd))
  {σ : gaugeDiscSpherePair ρ ⟶ gaugeDiscSpherePair ρ} {c : gaugeDiscBundle ρ → ℝ}
  (hσ : ∀ v, (TopPair.Hom.fst σ v).val =
    TotalSpace.mk' F v.val.proj (c v • A v.val.proj v.val.snd))
  (hc : ∀ v : (gaugeDiscSpherePair ρ).snd, 0 < c ((gaugeDiscSpherePair ρ).map v))
include hσ hc

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E] hσ hc in
/-- The value of `ι ≫ A` at `v ∈ D_ρ(E)` is `A v`, in the fibre of `v`. -/
private theorem gaugeDiscSpherePairMap_comp_thomPairMapOfFiberwise_fst_apply
    (v : (gaugeDiscSpherePair ρ).fst) :
    TopPair.Hom.fst
        (gaugeDiscSpherePairMap hρ ≫ thomPairMapOfFiberwise (g := ContinuousMap.id B) hA) v =
      TotalSpace.mk' F v.val.proj (A v.val.proj v.val.snd) := by
  rw [TopPair.Hom.fst_comp, TopCat.comp_app]
  exact (congrArg (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hA))
    (gaugeDiscSpherePairMap_fst_apply hρ v)).trans
      (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hA _)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E]
  [VectorBundle ℝ F E] hc in
/-- The value of `σ ≫ ι` at `v ∈ D_ρ(E)` is `c v • A v`, in the fibre of `v`. -/
private theorem comp_gaugeDiscSpherePairMap_fst_apply (v : (gaugeDiscSpherePair ρ).fst) :
    TopPair.Hom.fst (σ ≫ gaugeDiscSpherePairMap hρ) v =
      TotalSpace.mk' F v.val.proj (c v • A v.val.proj v.val.snd) := by
  rw [TopPair.Hom.fst_comp, TopCat.comp_app]
  exact (gaugeDiscSpherePairMap_fst_apply hρ _).trans (hσ v)

/-- **A self-map of a gauge disc-sphere pair rescaling a fibrewise automorphism acts on homology
as the automorphism.** Let `ρ` be a fibre gauge on a real vector bundle `E`, `A` a fibrewise
continuous linear automorphism of `E`, continuous on the total space, and `σ` a self-map of the
disc-sphere pair `(D_ρ(E), S_ρ(E))` with `σ v = c v • A v` in the fibre of `v`, where `c v > 0` for
`v ∈ S_ρ(E)`. Then the inclusion `ι : (D_ρ(E), S_ρ(E)) ⟶ (E, E₀)` intertwines `σ` with the map of
Thom pairs of `A` on relative singular homology: `σ_* ≫ ι_* = ι_* ≫ A_*`. No continuity of `c` is
needed. -/
theorem singularHomologyMap_comp_gaugeDiscSpherePairMap_of_pos_smul
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    TopPair.singularHomologyMap σ R n ≫
        TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n =
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n ≫
        TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hA) R n := by
  rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
  exact (thomPair_singularHomologyMap_eq_of_forall_pos_smul
    (gaugeDiscSpherePairMap_comp_thomPairMapOfFiberwise_fst_apply hρ hA)
    (comp_gaugeDiscSpherePairMap_fst_apply hρ hσ) hc R n).symm

/-- **The action on homology of a self-map of a gauge disc-sphere pair rescaling a fibrewise
automorphism.** Under the hypotheses of
`TauCeti.singularHomologyMap_comp_gaugeDiscSpherePairMap_of_pos_smul`, the map induced by `σ` on
`Hₙ(D_ρ(E), S_ρ(E))` is the map of Thom pairs of `A` on `Hₙ(E, E₀)`, conjugated by the isomorphism
`ι_*` induced by the inclusion: `σ_* = ι_* ≫ A_* ≫ ι_*⁻¹`. -/
theorem gaugeDiscSpherePair_singularHomologyMap_eq_of_pos_smul
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ) :
    haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n
    TopPair.singularHomologyMap σ R n =
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n ≫
        TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hA) R n ≫
          inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n) := by
  rw [← Category.assoc, ← singularHomologyMap_comp_gaugeDiscSpherePairMap_of_pos_smul hρ hA hσ hc,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **The action on cohomology of a self-map of a gauge disc-sphere pair rescaling a fibrewise
automorphism.** Under the hypotheses of
`TauCeti.singularHomologyMap_comp_gaugeDiscSpherePairMap_of_pos_smul`, the map induced by `σ` on
`Hⁿ(D_ρ(E), S_ρ(E))` is the map of Thom pairs of `A` on `Hⁿ(E, E₀)`, conjugated by the
isomorphism `ι^*` induced by the inclusion: `σ^* = (ι^*)⁻¹ ≫ A^* ≫ ι^*`. -/
theorem gaugeDiscSpherePair_singularCohomologyMap_eq_of_pos_smul
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*) [Ring k]
    [Linear k C] (M : C) (n : ℕ) :
    haveI := isIso_singularCohomologyMap_gaugeDiscSpherePairMap hρ R k M n
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) σ n =
      inv (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
          (gaugeDiscSpherePairMap hρ) n) ≫
        TopPair.singularCohomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hA) n ≫
          TopPair.singularCohomologyMap (gaugeDiscSpherePairMap hρ) n := by
  have h := thomPair_singularCohomologyMap_eq_of_forall_pos_smul
    (gaugeDiscSpherePairMap_comp_thomPairMapOfFiberwise_fst_apply hρ hA)
    (comp_gaugeDiscSpherePairMap_fst_apply hρ hσ) hc R k M n
  rw [TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp] at h
  rw [h, IsIso.inv_hom_id_assoc]

end PosSmul

section DiscSpherePairIso

variable {B : Type w} [TopologicalSpace B] {F : Type*} {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] {F' : Type*} {E' : B → Type w}
  [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] {φ : ∀ b, E' b ≃L[ℝ] E b}
  {ρ : TotalSpace F E → ℝ} {ρ' : TotalSpace F' E' → ℝ}

/-- The maps of disc-sphere pairs of a fibrewise isomorphism `φ` over the identity of `B` and of
its inverses compose to the identity of `(D_{ρ'}(E'), S_{ρ'}(E'))`. -/
@[reassoc (attr := simp)]
theorem gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMapOfFiberwise_symm
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd))
    (hρ : ∀ v : TotalSpace F' E', ρ (TotalSpace.mk' F v.proj (φ v.proj v.snd)) = ρ' v)
    (hρ' : ∀ v : TotalSpace F E, ρ' (TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd)) = ρ v) :
    gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) hφ hρ ≫
      gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) (φ := fun b ↦ (φ b).symm)
        hφ' hρ' = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun (v : gaugeDiscBundle ρ') ↦ by
    simp only [TopPair.Hom.fst_comp, TopPair.Hom.fst_id]
    refine Subtype.ext (((coe_gaugeDiscSpherePairMapOfFiberwise_fst_apply hφ' hρ' _).trans
      (congrArg (fun w : TotalSpace F E ↦ TotalSpace.mk' F' w.proj ((φ w.proj).symm w.snd))
        (coe_gaugeDiscSpherePairMapOfFiberwise_fst_apply hφ hρ v))).trans ?_)
    exact congrArg (TotalSpace.mk v.val.proj) ((φ v.val.proj).symm_apply_apply v.val.snd))

/-- The maps of disc-sphere pairs of the inverses of a fibrewise isomorphism `φ` over the identity
of `B` and of `φ` compose to the identity of `(D_ρ(E), S_ρ(E))`. -/
@[reassoc (attr := simp)]
theorem gaugeDiscSpherePairMapOfFiberwise_symm_comp_gaugeDiscSpherePairMapOfFiberwise
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd))
    (hρ : ∀ v : TotalSpace F' E', ρ (TotalSpace.mk' F v.proj (φ v.proj v.snd)) = ρ' v)
    (hρ' : ∀ v : TotalSpace F E, ρ' (TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd)) = ρ v) :
    gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) (φ := fun b ↦ (φ b).symm)
        hφ' hρ' ≫ gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) hφ hρ = 𝟙 _ := by
  -- The inverses of the inverses are the original isomorphisms.
  have := gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMapOfFiberwise_symm
    (φ := fun b ↦ (φ b).symm) hφ' (by simpa using hφ) hρ' (by simpa using hρ)
  simpa using this

/-- **The isomorphism of disc-sphere pairs of a fibrewise isomorphism.** A family of continuous
linear equivalences `φ b : E'_b ≃ E_b` of the fibres over `B`, whose total-space map and that of its
inverse are both continuous and which carries the function `ρ'` on `E'` to the function `ρ` on `E`
and back, is an isomorphism of disc-sphere pairs `(D_{ρ'}(E'), S_{ρ'}(E')) ≅ (D_ρ(E), S_ρ(E))`.
Its components are the maps of disc-sphere pairs of `φ` and of the inverses `(φ b)⁻¹`
(`TauCeti.gaugeDiscSpherePairMapOfFiberwise`). -/
def gaugeDiscSpherePairIsoOfFiberwise
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd))
    (hρ : ∀ v : TotalSpace F' E', ρ (TotalSpace.mk' F v.proj (φ v.proj v.snd)) = ρ' v)
    (hρ' : ∀ v : TotalSpace F E, ρ' (TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd)) = ρ v) :
    gaugeDiscSpherePair ρ' ≅ gaugeDiscSpherePair ρ where
  hom := gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) hφ hρ
  inv := gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) (φ := fun b ↦ (φ b).symm)
    hφ' hρ'
  hom_inv_id :=
    gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMapOfFiberwise_symm hφ hφ' hρ hρ'
  inv_hom_id :=
    gaugeDiscSpherePairMapOfFiberwise_symm_comp_gaugeDiscSpherePairMapOfFiberwise hφ hφ' hρ hρ'

@[simp]
theorem gaugeDiscSpherePairIsoOfFiberwise_hom
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd))
    (hρ : ∀ v : TotalSpace F' E', ρ (TotalSpace.mk' F v.proj (φ v.proj v.snd)) = ρ' v)
    (hρ' : ∀ v : TotalSpace F E, ρ' (TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd)) = ρ v) :
    (gaugeDiscSpherePairIsoOfFiberwise hφ hφ' hρ hρ').hom =
      gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) hφ hρ :=
  (rfl)

@[simp]
theorem gaugeDiscSpherePairIsoOfFiberwise_inv
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (hφ' : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd))
    (hρ : ∀ v : TotalSpace F' E', ρ (TotalSpace.mk' F v.proj (φ v.proj v.snd)) = ρ' v)
    (hρ' : ∀ v : TotalSpace F E, ρ' (TotalSpace.mk' F' v.proj ((φ v.proj).symm v.snd)) = ρ v) :
    (gaugeDiscSpherePairIsoOfFiberwise hφ hφ' hρ hρ').inv =
      gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id B) (φ := fun b ↦ (φ b).symm)
        hφ' hρ' :=
  (rfl)

end DiscSpherePairIso

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {M : C}

section ThomClass

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {B' : Type w}
  [TopologicalSpace B'] {E' : B' → Type w} [TopologicalSpace (TotalSpace F E')]
  [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
  [FiberBundle F E'] {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}

/-- **Thom classes pull back along fibrewise isomorphisms.** The pull-back of a Thom class of `E`
along the map of Thom pairs of a fibrewise isomorphism `E'_{b'} ≃ E_{g b'}` over `g` is a Thom
class of `E'`. -/
theorem IsThomClass.thomPairMapOfFiberwise
    {u : (thomPair F E).singularCohomology R k M (finrank ℝ F)} (hu : IsThomClass F E u)
    (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) :
    IsThomClass F E' (TopPair.singularCohomologyMap (TauCeti.thomPairMapOfFiberwise hφ) _ u) :=
  hu.singularCohomologyMap _ g (fun b' ↦ (φ b').complZeroPairIso)
    (fiberThomPairMap_comp_thomPairMapOfFiberwise hφ)

end ThomClass

section EulerClass

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {B' : Type w} [TopologicalSpace B'] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : B' → Type w} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-- A fibrewise isomorphism `φ` over `g` carries the zero section of `E'` to the zero section of
`E` over `g`, since every `φ b'` is linear. -/
theorem zeroSectionHom_comp_thomPairMapOfFiberwise_fst {g : C(B', B)}
    {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) :
    zeroSectionHom F' E' ≫ TopPair.Hom.fst (thomPairMapOfFiberwise hφ) =
      TopCat.ofHom g ≫ zeroSectionHom F E :=
  TopCat.ext fun b' ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, zeroSectionHom_apply,
      zeroSectionHom_apply, thomPairMapOfFiberwise_fst_apply]
    exact congrArg (TotalSpace.mk' F (g b')) (map_zero (φ b'))

/-- **Naturality of the Euler class under fibrewise isomorphisms.** For a fibrewise isomorphism
`E'_{b'} ≃ E_{g b'}` over `g : B' → B`, pulling a relative class back along the map of Thom pairs
and then taking its Euler class gives the pull-back along `g` of its Euler class. -/
theorem eulerClass_thomPairMapOfFiberwise {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    (n : ℕ) :
    TopPair.singularCohomologyMap (thomPairMapOfFiberwise hφ) n ≫ eulerClass R k M F' E' n =
      eulerClass R k M F E n ≫ TopCat.singularCohomologyMap (TopCat.ofHom g) n :=
  eulerClass_naturality F E _ _ (zeroSectionHom_comp_thomPairMapOfFiberwise_fst hφ) n

/-- The Euler class of the pull-back of a relative class `v` along a fibrewise isomorphism over `g`
is the pull-back along `g` of the Euler class of `v`: `TauCeti.eulerClass_thomPairMapOfFiberwise`
applied to a class. -/
@[simp]
theorem eulerClass_thomPairMapOfFiberwise_apply {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    (n : ℕ) (v : (thomPair F E).singularCohomology R k M n) :
    eulerClass R k M F' E' n (TopPair.singularCohomologyMap (thomPairMapOfFiberwise hφ) n v) =
      TopCat.singularCohomologyMap (TopCat.ofHom g) n (eulerClass R k M F E n v) := by
  rw [← ConcreteCategory.comp_apply, eulerClass_thomPairMapOfFiberwise hφ n,
    ConcreteCategory.comp_apply]

/-- **Isomorphic bundles have the same Euler classes.** For a fibrewise isomorphism `E'_b ≃ E_b`
of vector bundles over the same base, covering the identity, pulling a relative class back along
the map of Thom pairs does not change its Euler class. -/
theorem eulerClass_thomPairMapOfFiberwise_id {E' : B → Type w}
    [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
    [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    {φ : ∀ b, E' b ≃L[ℝ] E b}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd)) (n : ℕ) :
    TopPair.singularCohomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) n ≫
      eulerClass R k M F' E' n = eulerClass R k M F E n := by
  rw [eulerClass_thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ n]
  exact (congrArg (eulerClass R k M F E n ≫ ·) (TopCat.singularCohomologyMap_id _ n)).trans
    (Category.comp_id _)

/-- The Euler class of the pull-back of a relative class `v` along a fibrewise isomorphism over the
identity is the Euler class of `v`: `TauCeti.eulerClass_thomPairMapOfFiberwise_id` applied to a
class. -/
@[simp]
theorem eulerClass_thomPairMapOfFiberwise_id_apply {E' : B → Type w}
    [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
    [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    {φ : ∀ b, E' b ≃L[ℝ] E b}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd)) (n : ℕ)
    (v : (thomPair F E).singularCohomology R k M n) :
    eulerClass R k M F' E' n
        (TopPair.singularCohomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) n v) =
      eulerClass R k M F E n v := by
  rw [← ConcreteCategory.comp_apply, eulerClass_thomPairMapOfFiberwise_id hφ n]

end EulerClass

end TauCeti
