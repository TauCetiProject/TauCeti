/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.ZeroClass
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# The relative Euler class of a section vanishing to order `m`

Let `E → B` be an oriented real plane bundle with model fibre `ℂ`, such as a complex line bundle
with its complex orientation, and let `s` be a continuous section nonzero off a set `Z`. Its
relative Euler class is the pull-back `s^* U ∈ H²(B, B ∖ Z; ℤ)` of the Thom class, whose image in
`H²(B; ℤ)` is the Euler class of `E`
(`TauCeti.VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero`). This file
computes it locally, in a linear trivialization `e` reading the orientation of every fibre over a
set `V` as the complex orientation of `ℂ`:

* restricted to `(V, V ∖ Z)`, the relative Euler class of `s` is the zero class
  (`ContinuousMap.zeroClass`) of its fibre coordinate `x ↦ (e (s x)).2`
  (`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord`);
* consequently, if the fibre coordinate of `s` on `V` is `u * g ^ m` for a function `u` vanishing
  nowhere, so that `s` vanishes to order `m` along the zero set of `g`, the restricted relative
  Euler class is `m` times the zero class of `g`
  (`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_nsmul_zeroClass`).

This is the local form of the identification of a line bundle with the line bundle of the weighted
zero divisor of a section, `E ≃ O(Σ mₐ Cₐ)`, equivalently of the first Chern class of `E` with
the class dual to the weighted divisor `Σ mₐ Cₐ`: near a component `Cₐ` cut out by `g`, the relative
Euler class of `s` is `mₐ` times the class of `Cₐ`. The relative Euler class only depends on the
section near `Z`
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_interPairMapOfSubset_thomClass`), which is
how such local computations are assembled over the components of the zero set.

The comparison with the zero class rests on the description of the Thom class over an oriented
trivializing set as the pull-back of the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` along the fibre
coordinate (`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairOver_thomClass`), and
the multiplicity on the multiplicity law of the zero class (`ContinuousMap.zeroClass_mul_pow`).

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §6 and §12 (the Euler class of a section and the Poincaré dual of its zero set).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set

/-- The inclusion of `V` maps the complement of `Z ∩ V` in `V` into the complement of `Z`: the
map of pairs `(V, V ∖ Z) ⟶ (B, B ∖ Z)` restricting relative classes to `V`. -/
theorem Set.mapsTo_subtypeVal_compl_preimage {B : Type*} [TopologicalSpace B] (V Z : Set B) :
    MapsTo (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, B)) (Subtype.val ⁻¹' Z)ᶜ Zᶜ :=
  fun _ hx ↦ hx

namespace TauCeti

namespace VectorBundleOrientation

variable {B : Type} [TopologicalSpace B] {E : B → Type} [TopologicalSpace (TotalSpace ℂ E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle ℂ E] [VectorBundle ℝ ℂ E] (o : VectorBundleOrientation ℂ E (Fin 2))
  {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b))
  (e : Trivialization ℂ (π ℂ E)) [e.IsLinear ℝ]

/-- The section `s` on `V`, as a map of pairs `(V, V ∖ Z) ⟶ (E|_V, E₀|_V)`. -/
private def sectionThomPairOverMap {Z : Set B} (hZ : ∀ b ∉ Z, s b ≠ 0) (V : Set B) :
    TopPair.ofSubset ((Subtype.val ⁻¹' Z)ᶜ : Set (TopCat.of V)) ⟶ thomPairOver ℂ E V :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨TotalSpace.mk' ℂ x.val (s x.val), x.property⟩,
      (hs.comp continuous_subtypeVal).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨TotalSpace.mk' ℂ x.val.val (s x.val.val), x.val.property,
      mem_zeroSectionCompl.2 (hZ x.val.val x.property)⟩,
      ((hs.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)⟩)
    (by ext; rfl)

omit [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ E]
  [VectorBundle ℝ ℂ E] in
private theorem sectionThomPairOverMap_comp {Z : Set B} (hZ : ∀ b ∉ Z, s b ≠ 0) (V : Set B) :
    sectionThomPairOverMap hs hZ V ≫ thomPairOverMap ℂ E (subset_univ V) ≫
        (thomPairOverUnivIso ℂ E).hom =
      TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
          (Set.mapsTo_subtypeVal_compl_preimage V Z) ≫
        thomPairMapOfNeZero ⟨fun b ↦ TotalSpace.mk' ℂ b (s b), hs⟩ hZ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    -- The carriers of the pairs agree with `V` and the subspaces of the total space only up to
    -- unfolding, so `rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]` leaves the
    -- evaluation lemmas unable to match; split the composites into their evaluations instead.
    change TopPair.Hom.fst (thomPairOverUnivIso ℂ E).hom (TopPair.Hom.fst
      (thomPairOverMap ℂ E (subset_univ V))
        (TopPair.Hom.fst (sectionThomPairOverMap hs hZ V) x)) =
      TopPair.Hom.fst (thomPairMapOfNeZero ⟨fun b ↦ TotalSpace.mk' ℂ b (s b), hs⟩ hZ)
        (TopPair.Hom.fst (TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
          (Set.mapsTo_subtypeVal_compl_preimage V Z)) x)
    erw [thomPairOverMap_fst_apply, thomPairOverUnivIso_hom_fst_apply,
      thomPairMapOfNeZero_fst_apply, TopPair.ofSubsetMap_fst_apply]
    rfl)

omit [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ E] [VectorBundle ℝ ℂ E] in
private theorem sectionThomPairOverMap_comp_thomPairOverIso {Z : Set B}
    (hZ : ∀ b ∉ Z, s b ≠ 0) {V : Set B} (hVe : V ⊆ e.baseSet)
    (hVZ : ∀ x ∉ (Subtype.val ⁻¹' Z : Set V), fiberCoord hs e hVe x ≠ 0) :
    sectionThomPairOverMap hs hZ V ≫ (e.thomPairOverIso ℝ hVe).hom ≫ prodThomPairSnd V ℂ =
      TopPair.ofSubsetMap (TopCat.ofHom (fiberCoord hs e hVe))
        ((fiberCoord hs e hVe).mapsTo_compl_compl_zero hVZ) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    -- As above, the composite has to be split into its evaluations.
    change TopPair.Hom.fst (prodThomPairSnd V ℂ) (TopPair.Hom.fst (e.thomPairOverIso ℝ hVe).hom
      (TopPair.Hom.fst (sectionThomPairOverMap hs hZ V) x)) = _
    erw [prodThomPairSnd_fst_apply, TopPair.ofSubsetMap_fst_apply,
      Trivialization.thomPairOverIso_hom_fst_apply]
    exact (fiberCoord_apply hs e hVe x).symm)

/-- **The relative Euler class in a local trivialization is the zero class of the fibre
coordinate.** Let `e` be a linear trivialization of the oriented plane bundle `E` reading the
orientation of every fibre over a set `V` as the complex orientation of `ℂ`, and let `s` be a
continuous section nonzero off `Z`. Restricted to the pair `(V, V ∖ Z)`, the relative Euler class
`s^* U ∈ H²(B, B ∖ Z; ℤ)` is the zero class of the fibre coordinate `x ↦ (e (s x)).2` of `s`. -/
theorem singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord {Z : Set B}
    (hZ : ∀ b ∉ Z, s b ≠ 0) {V : Set B} (hVe : V ⊆ e.baseSet)
    (ho : ∀ b (hb : b ∈ V), e.mapOrientation (Fin 2) (hVe hb) (o b) = Complex.orientation)
    (hVZ : ∀ x ∉ (Subtype.val ⁻¹' Z : Set V), fiberCoord hs e hVe x ≠ 0) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
          (Set.mapsTo_subtypeVal_compl_preimage V Z)) 2
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hZ) 2
          (o.thomClass Complex.finrank_real_complex)) =
      (fiberCoord hs e hVe).zeroClass hVZ := by
  rw [← TopPair.singularCohomologyMap_comp_apply, ← sectionThomPairOverMap_comp hs hZ V,
    TopPair.singularCohomologyMap_comp_apply,
    o.singularCohomologyMap_thomPairOver_thomClass Complex.finrank_real_complex e hVe ho,
    ← TopPair.singularCohomologyMap_comp_apply,
    sectionThomPairOverMap_comp_thomPairOverIso hs e hZ hVe hVZ, ContinuousMap.zeroClass_def]

/-- **The relative Euler class of a section vanishing to order `m`.** Let `e` be a linear
trivialization of the oriented plane bundle `E` reading the orientation of every fibre over a set
`V` as the complex orientation of `ℂ`, and let `s` be a continuous section nonzero off `Z`. If on
`V` the fibre coordinate of `s` is `u * g ^ m`, for continuous functions `u` vanishing nowhere and
`g` nonzero off `Z`, then the relative Euler class `s^* U ∈ H²(B, B ∖ Z; ℤ)`, restricted to the pair
`(V, V ∖ Z)`, is `m` times the zero class of `g`. -/
theorem singularCohomologyMap_thomClass_eq_nsmul_zeroClass {Z : Set B}
    (hZ : ∀ b ∉ Z, s b ≠ 0) {V : Set B} (hVe : V ⊆ e.baseSet)
    (ho : ∀ b (hb : b ∈ V), e.mapOrientation (Fin 2) (hVe hb) (o b) = Complex.orientation)
    (u g : C(V, ℂ)) (hu : ∀ x, u x ≠ 0) (hgZ : ∀ x ∉ (Subtype.val ⁻¹' Z : Set V), g x ≠ 0)
    (m : ℕ) (hsug : ∀ x : V, (e (TotalSpace.mk' ℂ x.val (s x.val))).2 = u x * g x ^ m) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
          (Set.mapsTo_subtypeVal_compl_preimage V Z)) 2
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hZ) 2
          (o.thomClass Complex.finrank_real_complex)) =
      m • g.zeroClass hgZ := by
  have hfib : fiberCoord hs e hVe = u * g ^ m := ContinuousMap.ext fun x ↦ by simp [hsug]
  have hVZ : ∀ x ∉ (Subtype.val ⁻¹' Z : Set V), fiberCoord hs e hVe x ≠ 0 := fun x hx ↦
    (fiberCoord_eq_zero_iff hs e hVe x).not.2 (hZ x.val hx)
  rw [o.singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord hs e hZ hVe ho hVZ]
  have hVZ' : ∀ x ∉ (Subtype.val ⁻¹' Z : Set V), (u * g ^ m) x ≠ 0 := hfib ▸ hVZ
  simp_rw [hfib]
  exact ContinuousMap.zeroClass_mul_pow u g hu hgZ m hVZ'

end VectorBundleOrientation

end TauCeti
