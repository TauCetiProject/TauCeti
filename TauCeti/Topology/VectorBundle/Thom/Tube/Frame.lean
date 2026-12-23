/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.OrientedProduct
public import TauCeti.Topology.VectorBundle.Orientation.ZeroMultiplicity
public import TauCeti.Topology.VectorBundle.Thom.Tube.LocalSign
import TauCeti.Topology.VectorBundle.Orientation.Comap

/-!
# The sign of a tube around a plane bundle, read in a frame

Let `E → B` be an oriented real plane bundle, with Thom class `u ∈ H²(E, E₀; ULift ℤ)`
(`TauCeti.VectorBundleOrientation.thomClass`), and let `φ : W → B` be a map from a real vector
space sending only `0` to `b`, along which `E` has a continuous frame `Ψ w : ℂ ≃ E_(φ w)` carrying
the complex orientation of `ℂ` to the orientation of the fibre over `b`, and so, `W` being
connected, of every fibre (`TauCeti.VectorBundleOrientation.map_frame_eq_of_map_frame_eq`). The
frame gives a map `c : W × ℂ → E`, `(w, v) ↦ Ψ w v`, sending only the origin to the zero vector
`0_b`, so it acts on local homology at the origin.

For a local class `ℓ ∈ Hᵖ(B, B ∖ {b})`, the relative cup product `κ = π^* ℓ ⌣ u` of its
pull-back with the Thom class is a local class of the total space at `0_b`, the one whose pairings
fix the sign of the shriek map of a tube (`TauCeti.tubeShriek`). Read through the frame, `κ`
becomes the cross product of `φ^* ℓ` with the generator of `H²(ℂ, ℂ ∖ {0})` selected by the
complex orientation (`TauCeti.VectorBundleOrientation.`
`singularCohomologyMap_frame_singularRelativeCupPullback_thomClass`), so
on the image under `c` of a local cross product `z × o_ℂ`, with `o_ℂ` the local orientation of
`ℂ`,

`⟨κ, c_*(z × o_ℂ)⟩ = ⟨ℓ, φ_* z⟩`

(`TauCeti.VectorBundleOrientation.singularKronecker_singularRelativeCupPullback_thomClass_frame`),
in every degree `p`: unless `p` is the dimension of `W`, the local homology of `W` at `0` vanishes
in degree `p`, and so do both sides.

**The sign of a tube.** Let moreover `Φ : E → X` be a tube around `f : B → X`, from a closed
connected oriented `p`-manifold into a closed oriented `(p + 2)`-manifold, let `φ` be a map from an
oriented `p`-dimensional space `W`, sending only `0` to `b`, that carries the local orientation of
`W` at `0` to that of `B` at `b`, and suppose the composite `Φ ∘ c` carries the local orientation
`o_W × o_ℂ` of `W × ℂ` at the origin to the local orientation of `X` at `f b`. Then the shriek map
of the tube, for the integral image of the Thom class, sends `[X]_ℤ` to `[B]_ℤ`
(`TauCeti.VectorBundleOrientation.`
`tubeShriek_uliftIntCoeffMap_thomClass_intFundamentalClass_eq_of_frame`). This is the criterion
`TauCeti.tubeShriek_uliftIntCoeffMap_intFundamentalClass_eq_of_singularKronecker` with every
pairing computed: the hypotheses are now orientation conditions at one point, which for smooth
data are conditions on derivatives. For a surface in a four-manifold (`p = 2`), where the
self-intersection formula
`f_*[B]_ℤ · f_*[B]_ℤ = ⟨e(u), i^![X]_ℤ⟩`
(`TauCeti.intersectionPairing_map_intFundamentalClass_self`) applies, it then reads
`f_*[B]_ℤ · f_*[B]_ℤ = ⟨e(u), [B]_ℤ⟩`, with no sign.

## Main results

* `TauCeti.VectorBundleOrientation.`
  `singularCohomologyMap_frame_singularRelativeCupPullback_thomClass`: the frame pulls `π^* ℓ ⌣ u`
  back to the cross product of `φ^* ℓ` with the generator of `H²(ℂ, ℂ ∖ {0})`.
* `TauCeti.VectorBundleOrientation.singularKronecker_singularRelativeCupPullback_thomClass_frame`:
  `⟨π^* ℓ ⌣ u, c_*(z × o_ℂ)⟩ = ⟨ℓ, φ_* z⟩`.
* `TauCeti.VectorBundleOrientation.`
  `tubeShriek_uliftIntCoeffMap_thomClass_intFundamentalClass_eq_of_frame`: a tube whose framed
  chart carries the product local orientation to the local orientation of the ambient manifold
  has shriek image `[B]_ℤ`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6 (the Thom class of a tube as the Poincaré dual of its core, and its local
  orientation).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Set Module AlgebraicTopology Topology

namespace TauCeti

namespace VectorBundleOrientation

variable {B : Type} [TopologicalSpace B] {E : B → Type} [TopologicalSpace (TotalSpace ℂ E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]

section Frame

variable {W : Type} [TopologicalSpace W] [Zero W]

omit [FiberBundle ℂ E] [VectorBundle ℝ ℂ E] in
/-- A frame `Ψ` along a map `φ : W → B` sending only `0` to `b` gives a map
`c : W × ℂ → E`, `(w, v) ↦ Ψ w v`, sending only the origin to the zero vector `0_b`. -/
theorem _root_.TauCeti.preimage_singleton_zeroSection_subset_of_frame (φ : C(W, B)) {b : B}
    (hφb : φ ⁻¹' {b} ⊆ {0}) (Ψ : ∀ w, ℂ ≃L[ℝ] E (φ w))
    (hΨ : Continuous fun q : W × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2)) :
    (⟨_, hΨ⟩ : C(W × ℂ, TotalSpace ℂ E)) ⁻¹' {zeroSection ℂ E b} ⊆ {0} := by
  rintro ⟨w, v⟩ hq
  obtain rfl : w = 0 := hφb (congrArg TotalSpace.proj hq)
  obtain rfl : φ 0 = b := congrArg TotalSpace.proj hq
  exact Prod.ext rfl ((Ψ 0).map_eq_zero_iff.1 (TotalSpace.mk_inj.1 hq))

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- The cross product of `a ∈ Hᵖ(W, W ∖ {0})` with `g ∈ H²(ℂ, ℂ ∖ {0})` is the relative cup product
of the pull-back of `a` with the class of the pair `(W × ℂ, W × (ℂ ∖ {0}))` pulled back from `g`. -/
private theorem singularRelativeCupPullback_fst_prodThomPairSnd [T1Space W] {p : ℕ}
    (a : (TopPair.ofSubset (X := TopCat.of W) ({0}ᶜ : Set W)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (g : (TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hZ : ({0}ᶜ : Set (W × ℂ)) ⊆ (TopCat.ofHom (ContinuousMap.fst : C(W × ℂ, W))) ⁻¹' {0}ᶜ ∪
      (𝟙 (TopCat.of (W × ℂ))) ⁻¹' {q : W × ℂ | q.2 ≠ 0}) :
    TopCat.singularRelativeCupPullback ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom (TopCat.ofHom (ContinuousMap.fst : C(W × ℂ, W)))
        (𝟙 (TopCat.of (W × ℂ))) isOpen_compl_singleton
        (isOpen_ne_fun continuous_snd continuous_const) hZ p 2 (p + 2) rfl a
        (TopPair.singularCohomologyMap (prodThomPairSnd W ℂ) 2 g) =
      complZeroPairCross ℤ W ℂ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom p 2 (p + 2) rfl a g := by
  have hsndm : MapsTo (TopCat.ofHom (ContinuousMap.snd : C(W × ℂ, ℂ))) {q : W × ℂ | q.2 ≠ 0}
      ({0}ᶜ : Set ℂ) := fun _ hq ↦ hq
  have hsnd : prodThomPairSnd W ℂ = TopPair.ofSubsetMap
      (TopCat.ofHom (ContinuousMap.snd : C(W × ℂ, ℂ))) hsndm :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun q ↦ by
      rw [prodThomPairSnd_fst_apply, TopPair.ofSubsetMap_fst_apply]
      rfl)
  have hid : MapsTo (𝟙 (TopCat.of W)) ({0}ᶜ : Set W) ({0}ᶜ) := fun _ h ↦ h
  have e (a' : (TopPair.ofSubset (X := TopCat.of W) ({0}ᶜ : Set W)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p) :
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of W)) hid) p a' = a' := by
    rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id]
    rfl
  conv_lhs => rw [← e a, hsnd]
  rw [TopCat.singularRelativeCupPullback_singularCohomologyMap ℤ
    (f₁ := TopCat.ofHom (ContinuousMap.fst : C(W × ℂ, W))) (f₂ := 𝟙 (TopCat.of (W × ℂ)))
    (g₁ := 𝟙 (TopCat.of W)) (g₂ := TopCat.ofHom (ContinuousMap.snd : C(W × ℂ, ℂ)))
    (hA₁ := isOpen_compl_singleton) (hA₂ := isOpen_compl_singleton)
    (hg₁ := hid) (hg₂ := hsndm) (hZ := hZ) (hZ' := compl_zero_prod_subset W ℂ)]
  rw [complZeroPairCross_def]
  -- The two sides differ by `pr₁ ≫ 𝟙 = pr₁` in the first map of the cross product.
  rfl

/-- **The relative cup product with the Thom class, pulled back along a frame.** Let `o` orient the
plane bundle `E`, let `φ : W → B`, from a connected space with a point `0`, send only `0` to `b`,
and let `Ψ w : ℂ ≃ E_(φ w)` be a continuous frame along `φ` carrying the complex orientation of `ℂ`
to `o` at `0`. The map `c : W × ℂ → E`, `(w, v) ↦ Ψ w v`, sends only the origin to `0_b`, and it
pulls the relative cup product `π^* ℓ ⌣ u` of `ℓ ∈ Hᵖ(B, B ∖ {b}; ULift ℤ)` with the Thom class `u`
of `o` back to the cross product of `φ^* ℓ` with the generator of `H²(ℂ, ℂ ∖ {0}; ULift ℤ)`
selected by the complex orientation. -/
theorem singularCohomologyMap_frame_singularRelativeCupPullback_thomClass
    [T1Space W] [PreconnectedSpace W]
    (o : VectorBundleOrientation ℂ E (Fin 2)) [T1Space B] {b : B} {p : ℕ}
    (φ : C(W, B)) (hφb : φ ⁻¹' {b} ⊆ {0}) (Ψ : ∀ w, ℂ ≃L[ℝ] E (φ w))
    (hΨ : Continuous fun q : W × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2))
    (hoΨ : Complex.orientation.map (Fin 2) (Ψ 0).toLinearEquiv = o (φ 0))
    (ℓ : (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of (W × ℂ)) (B := {0}ᶜ)
        (B' := {zeroSection ℂ E b}ᶜ) (TopCat.ofHom ⟨_, hΨ⟩) fun _ hq h ↦
          hq (preimage_singleton_zeroSection_subset_of_frame φ hφb Ψ hΨ h)) (p + 2)
        (TopCat.singularRelativeCupPullback ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          (ModuleCat.uliftTensorSelfIso ℤ).hom (thomPairProj ℂ E) (𝟙 _) isOpen_compl_singleton
          (isOpen_zeroSectionCompl ℂ E) (compl_singleton_zeroSection_subset_preimage_union ℂ E b)
          p 2 (p + 2) rfl ℓ (o.thomClass Complex.finrank_real_complex)) =
      complZeroPairCross ℤ W ℂ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom p 2 (p + 2) rfl
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of W) (B := {0}ᶜ)
          (B' := {b}ᶜ) (TopCat.ofHom φ) fun _ hw h ↦ hw (hφb h)) p ℓ)
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) := by
  let c : C(W × ℂ, TotalSpace ℂ E) := ⟨_, hΨ⟩
  have hmaps : MapsTo (TopCat.ofHom c) ({0}ᶜ : Set (W × ℂ)) ({zeroSection ℂ E b}ᶜ) :=
    fun _ hq h ↦ hq (preimage_singleton_zeroSection_subset_of_frame φ hφb Ψ hΨ h)
  set u := o.thomClass Complex.finrank_real_complex
  -- The frame pulls the Thom class back to the generator of `H²(ℂ, ℂ ∖ {0})` on the second factor.
  have hu : TopPair.singularCohomologyMap (TopPair.ofSubsetMap (X := TopCat.of (W × ℂ))
      (B := {q | q.2 ≠ 0}) (TopCat.ofHom c)
      fun q hq ↦ mem_zeroSectionCompl.2 ((Ψ q.1).map_ne_zero_iff.2 hq) :
        prodThomPair W ℂ ⟶ thomPair ℂ E) 2 u =
      TopPair.singularCohomologyMap (prodThomPairSnd W ℂ) 2
        (Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :=
    o.singularCohomologyMap_frame_thomClass φ Ψ hΨ
      (map_frame_eq_of_map_frame_eq ((Fintype.card_fin 2).trans Complex.finrank_real_complex.symm) o
        hΨ _ hoΨ)
  have hφm : MapsTo (TopCat.ofHom φ) ({0}ᶜ : Set W) ({b}ᶜ : Set B) := fun w hw h ↦ hw (hφb h)
  -- The projection of the frame is `φ ∘ pr₁`.
  have hfac₁ : TopCat.ofHom c ≫ thomPairProj ℂ E =
      TopCat.ofHom (ContinuousMap.fst : C(W × ℂ, W)) ≫ TopCat.ofHom φ :=
    TopCat.ext fun _ ↦ thomPairProj_apply ℂ E _
  have hfac₂ : TopCat.ofHom c ≫ 𝟙 (thomPair ℂ E).fst = 𝟙 _ ≫ TopCat.ofHom c :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have hZ₁' : ({0}ᶜ : Set (W × ℂ)) ⊆
      (TopCat.ofHom (ContinuousMap.fst : C(W × ℂ, W)) ≫ TopCat.ofHom φ) ⁻¹' {b}ᶜ ∪
        (𝟙 _ ≫ TopCat.ofHom c) ⁻¹' zeroSectionCompl ℂ E := fun q hq ↦
    (compl_zero_prod_subset W ℂ hq).imp (fun h h' ↦ h (hφb h'))
      fun h ↦ mem_zeroSectionCompl.2 ((Ψ q.1).map_ne_zero_iff.2 h)
  have hZ₁ : ({0}ᶜ : Set (W × ℂ)) ⊆ (TopCat.ofHom c ≫ thomPairProj ℂ E) ⁻¹' {b}ᶜ ∪
      (TopCat.ofHom c ≫ 𝟙 (thomPair ℂ E).fst) ⁻¹' zeroSectionCompl ℂ E := by
    rw [hfac₁, hfac₂]
    exact hZ₁'
  have hZ₂ : ({0}ᶜ : Set (W × ℂ)) ⊆ (TopCat.ofHom (ContinuousMap.fst : C(W × ℂ, W))) ⁻¹' {0}ᶜ ∪
      (𝟙 (TopCat.of (W × ℂ))) ⁻¹' {q : W × ℂ | q.2 ≠ 0} :=
    compl_zero_prod_subset W ℂ
  -- Factor `π ∘ c = φ ∘ pr₁` and use the frame on the Thom class.
  change TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom c) hmaps) (p + 2) _ = _
  rw [TopCat.singularCohomologyMap_singularRelativeCupPullback (k := ℤ) (hZ' := hZ₁)]
  rw [TopCat.singularRelativeCupPullback_congr ℤ _ _
    (f₁ := TopCat.ofHom c ≫ thomPairProj ℂ E) (f₂ := TopCat.ofHom c ≫ 𝟙 (thomPair ℂ E).fst)
    (f₁' := TopCat.ofHom (ContinuousMap.fst : C(W × ℂ, W)) ≫ TopCat.ofHom φ)
    (f₂' := 𝟙 _ ≫ TopCat.ofHom c) hfac₁ hfac₂ _ _ _ hZ₁']
  rw [← TopCat.singularRelativeCupPullback_singularCohomologyMap ℤ
    (f₁ := TopCat.ofHom (ContinuousMap.fst : C(W × ℂ, W))) (f₂ := 𝟙 (TopCat.of (W × ℂ)))
    (g₁ := TopCat.ofHom φ) (g₂ := TopCat.ofHom c) (A₁' := ({0}ᶜ : Set W))
    (A₂' := {q : W × ℂ | q.2 ≠ 0}) (hA₁' := isOpen_compl_singleton)
    (hA₂' := isOpen_ne_fun continuous_snd continuous_const) (hg₁ := hφm)
    (hg₂ := fun q hq ↦ mem_zeroSectionCompl.2 ((Ψ q.1).map_ne_zero_iff.2 hq)) (hZ := hZ₂), hu]
  exact singularRelativeCupPullback_fst_prodThomPairSnd _ _ hZ₂

end Frame

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

section Kronecker

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- **The relative cup product with the Thom class, read in a frame.** Let `o` orient the plane
bundle `E`, let `φ : W → B` send only `0` to `b`, and let `Ψ w : ℂ ≃ E_(φ w)` be a continuous
frame along `φ` carrying the complex orientation of `ℂ` to `o` at `0`. The map
`c : W × ℂ → E`, `(w, v) ↦ Ψ w v`, sends only the origin to `0_b`. For
`ℓ ∈ Hᵖ(B, B ∖ {b}; ULift ℤ)` and a local class `z ∈ Hₚ(W, W ∖ {0}; ULift ℤ)`, the relative cup
product `π^* ℓ ⌣ u` with the Thom class `u` of `o` pairs with the image under `c` of the local
cross product `z × o_ℂ` with the local orientation of `ℂ` as `ℓ` pairs with `φ_* z`, in every
degree `p`. -/
theorem singularKronecker_singularRelativeCupPullback_thomClass_frame
    (o : VectorBundleOrientation ℂ E (Fin 2)) [T1Space B] {b : B} {p : ℕ}
    (φ : C(W, B)) (hφb : φ ⁻¹' {b} ⊆ {0}) (Ψ : ∀ w, ℂ ≃L[ℝ] E (φ w))
    (hΨ : Continuous fun q : W × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2))
    (hoΨ : Complex.orientation.map (Fin 2) (Ψ 0).toLinearEquiv = o (φ 0))
    (ℓ : (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (z : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set W) p) :
    (TopPair.ofSubset (X := TopCat.of (TotalSpace ℂ E)) {zeroSection ℂ E b}ᶜ).singularKronecker ℤ
        (p + 2)
        (TopCat.singularRelativeCupPullback ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          (ModuleCat.uliftTensorSelfIso ℤ).hom (thomPairProj ℂ E) (𝟙 _) isOpen_compl_singleton
          (isOpen_zeroSectionCompl ℂ E) (compl_singleton_zeroSection_subset_preimage_union ℂ E b)
          p 2 (p + 2) rfl ℓ (o.thomClass Complex.finrank_real_complex))
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨_, hΨ⟩
          (preimage_singleton_zeroSection_subset_of_frame φ hφb Ψ hΨ) (p + 2)
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
            (singleton_prod_singleton.ge : ({0} : Set (W × ℂ)) ⊆ {0} ×ˢ {0}) (p + 2)
            (localHomologyCross {0} {0} p 2
              (z ⊗ₜ (Complex.orientation.localOrientation Complex.finrank_real_complex).val)))) =
      (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularKronecker ℤ p ℓ
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) φ hφb p z) := by
  -- Outside the dimension of `W`, the local homology of `W` at `0` vanishes, and so do both sides.
  rcases ne_or_eq p (finrank ℝ W) with hW | hW
  · have := ModuleCat.subsingleton_of_isZero (isZero_singularHomology_complSingleton_of_ne
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (OpenPartialHomeomorph.refl W) (mem_univ 0) rfl hW)
    rw [Subsingleton.elim z 0, TensorProduct.zero_tmul, map_zero, map_zero, map_zero, map_zero,
      map_zero, map_zero]
  rw [localHomologyMap_def]
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularKronecker_naturality,
    o.singularCohomologyMap_frame_singularRelativeCupPullback_thomClass φ hφb Ψ hΨ hoΨ]
  rw [singularKronecker_complZeroPairCross_localHomologyCross _ hW.symm
    Complex.finrank_real_complex]
  rw [Orientation.kronecker_localCohomologyClass]
  rw [localHomologyMap_def, ← ConcreteCategory.comp_apply, ← TopPair.singularKronecker_naturality]
  exact (ModuleCat.uliftTensorSelfIso_hom_tmul ℤ _ _).trans (ULift.ext (mul_one _))

end Kronecker

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {f : C(B, X)}
  {Φ : C(TotalSpace ℂ E, X)}
  {EX EB : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [ChartedSpace EX X] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [ChartedSpace EB B] [T2Space B] [CompactSpace B] [ConnectedSpace B]

/-- **The sign of a tube around a plane bundle, read in a framed chart.** Let `Φ : E → X` be a
tube around `f : B → X`, on a plane bundle oriented by `o`, from a closed connected oriented
`(k + 1)`-manifold `B` into a closed oriented `(k + 3)`-manifold `X`. Let `φ : W → B` be a map from
a real vector space oriented by `ω`, sending only `0` to `b = φ 0` and carrying the local
orientation of `W` at `0` to the local orientation of `B` at `b`, and let `Ψ w : ℂ ≃ E_(φ w)` be
a continuous frame along `φ` carrying the complex orientation of `ℂ` to `o` at `0`. If the framed
chart `τ : W × ℂ → X`, `(w, v) ↦ Φ (Ψ w v)`, carries the local cross product `o_W × o_ℂ` of the
local orientations at the origin to the local orientation of `X` at `f b`, then the shriek map of
the tube for the integral image of the Thom class of `o` sends `[X]_ℤ` to `[B]_ℤ`. -/
theorem tubeShriek_uliftIntCoeffMap_thomClass_intFundamentalClass_eq_of_frame
    (o : VectorBundleOrientation ℂ E (Fin 2)) {k : ℕ}
    (oX : HomologicalOrientation X EX (k + 1 + 2)) (hm : finrank ℝ EX = k + 1 + 2)
    (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection ℂ E b) = f b)
    (oB : HomologicalOrientation B EB (k + 1)) (hp : finrank ℝ EB = k + 1)
    (ω : Orientation ℝ W (Fin (k + 1))) (hW : finrank ℝ W = k + 1)
    (φ : C(W, B)) (hφb : φ ⁻¹' {φ 0} ⊆ {0}) (Ψ : ∀ w, ℂ ≃L[ℝ] E (φ w))
    (hΨ : Continuous fun q : W × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2))
    (hoΨ : Complex.orientation.map (Fin 2) (Ψ 0).toLinearEquiv = o (φ 0))
    (hB : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) φ (S := {0}) (T := {φ 0}) hφb (k + 1)
      (ω.localOrientation hW).val = (oB (φ 0)).val)
    (hX : ∀ hτ, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (Φ.comp ⟨_, hΨ⟩) (S := {0})
        (T := {f (φ 0)}) hτ (k + 1 + 2)
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (singleton_prod_singleton.ge : ({0} : Set (W × ℂ)) ⊆ {0} ×ˢ {0}) (k + 1 + 2)
          (localHomologyCross {0} {0} (k + 1) 2 ((ω.localOrientation hW).val ⊗ₜ
            (Complex.orientation.localOrientation Complex.finrank_real_complex).val))) =
        (oX (f (φ 0))).val) :
    tubeShriek ℂ E (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf (isCompact_range f.continuous).isClosed 2 (k + 1)
        (k + 1 + 2) (by omega)
        (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦ letI := L;
          (thomPair ℂ E).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2)
            (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
          ((thomPair ℂ E).uliftIntCoeffMap 2 (o.thomClass Complex.finrank_real_complex)))
        (oX.intFundamentalClass hm) =
      oB.intFundamentalClass hp := by
  set b := φ 0
  have hc := preimage_singleton_zeroSection_subset_of_frame φ hφb Ψ hΨ
  -- The local class at `b` dual to `oB b`, read in a chart of `B` at `b`.
  obtain ⟨ℓ, hℓ⟩ := LocalOrientation.exists_singularKronecker_eq_one (chartAt EB b)
    (mem_chart_source EB b) hp (oB b)
  -- By `hB`, it pairs to `1` with `φ_* o_W`.
  have hpair : (TopPair.ofSubset (X := TopCat.of B) {b}ᶜ).singularKronecker ℤ (k + 1) ℓ
      (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) φ hφb (k + 1)
        (ω.localOrientation hW).val) = ULift.up 1 := by
    rw [hB]
    exact hℓ
  refine tubeShriek_uliftIntCoeffMap_intFundamentalClass_eq_of_singularKronecker oX hm hΦ hΦf
    (isCompact_range f.continuous).isClosed Complex.finrank_real_complex oB hp (by omega)
    (o.isThomClass_thomClass Complex.finrank_real_complex) b ℓ ?_
    (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨_, hΨ⟩ hc (k + 1 + 2)
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_prod_singleton.ge : ({0} : Set (W × ℂ)) ⊆ {0} ×ˢ {0}) (k + 1 + 2)
        (localHomologyCross {0} {0} (k + 1) 2 ((ω.localOrientation hW).val ⊗ₜ
          (Complex.orientation.localOrientation Complex.finrank_real_complex).val)))) ?_ ?_
  · exact congrArg ULift.down hℓ
  · rw [← ConcreteCategory.comp_apply]
    -- `erw`: the criterion states the map of `Φ` with its coefficient module `ULift ℤ` written as a
    -- different, definitionally equal term from the one of the frame map, so the two maps of
    -- local homology compose by `localHomologyMap_comp` only up to unfolding.
    erw [localHomologyMap_comp]
    exact hX _
  · rw [o.singularKronecker_singularRelativeCupPullback_thomClass_frame φ hφb Ψ hΨ hoΨ ℓ,
      hpair]
    simp [pow_mul]

end VectorBundleOrientation

end TauCeti
