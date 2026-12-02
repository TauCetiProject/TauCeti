/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.ZeroClass
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Disjoint

/-!
# The relative Euler class of a section vanishing to order `m`

Let `E → B` be an oriented real plane bundle with model fibre `ℂ`, such as a complex line bundle
with its complex orientation, and let `s` be a continuous section nonzero off a set `Z`. Its
relative Euler class is the pull-back `s^* U ∈ H²(B, B ∖ Z; ℤ)` of the Thom class, whose image in
`H²(B; ℤ)` is the Euler class of `E`
(`TauCeti.VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero`). This file
computes it locally, in a linear trivialization `e` reading the orientation of every fibre over a
set `V` as the complex orientation of `ℂ`, and then globally, from the components of the zero set.

**Locally.** Let `Z'` be a set with `V ∩ Z ⊆ Z'`, for instance `Z` itself, or the part of `Z`
lying near a given component.

* Restricted to `(V, V ∖ Z')`, the relative Euler class of `s` is the zero class
  (`ContinuousMap.zeroClass`) of its fibre coordinate `x ↦ (e (s x)).2`
  (`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord`).
* Consequently, if the fibre coordinate of `s` on `V` is `u * g ^ m` for a function `u` vanishing
  nowhere, so that `s` vanishes to order `m` along the zero set of `g`, the restricted relative
  Euler class is `m` times the zero class of `g`
  (`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_nsmul_zeroClass`).

**Globally.** Let the zeros of `s` lie in the union of finitely many pairwise disjoint closed sets
`Z i`, each with an open neighbourhood `V i` meeting the union of the `Z j` only in `Z i`, over
which `s` has the local form `u i * g i ^ m i`. By excision the zero class of `g i` on
`(V i, V i ∖ Z i)` is the restriction of a unique class `c i ∈ H²(B, B ∖ Z i; ℤ)`. Then the
relative Euler class of `s` is `∑ i, m i • c i`
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_sum_nsmul`), and the Euler
class of `E` is the image of this sum in `H²(B; ℤ)`
(`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul`). The local pieces are added by the
splitting of relative classes supported on disjoint closed sets
(`TopCat.eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint`).

So the Euler class of `E` is the weighted sum of the classes `c i` extending the zero classes of
the defining functions `g i` of the components. This is one step towards the identity
`c₁(E) = PD(Σ mₐ Cₐ)` for a complex line bundle with a section vanishing to order `mₐ` along
components `Cₐ`. Two steps are not done here: identifying each class `c i` with the class dual
to the corresponding component, and passing from the first Chern class to the identification
`E ≃ O(Σ mₐ Cₐ)` of line bundles.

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

open Bundle CategoryTheory Function Module Set

namespace TauCeti

namespace VectorBundleOrientation

variable {B : Type} [TopologicalSpace B] {E : B → Type} [TopologicalSpace (TotalSpace ℂ E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle ℂ E] [VectorBundle ℝ ℂ E] (o : VectorBundleOrientation ℂ E (Fin 2))
  {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b))
  (e : Trivialization ℂ (π ℂ E)) [e.IsLinear ℝ]

/-- **The relative Euler class in a local trivialization is the zero class of the fibre
coordinate.** Let `e` be a linear trivialization of the oriented plane bundle `E` reading the
orientation of every fibre over a set `V` as the complex orientation of `ℂ`, and let `s` be a
continuous section nonzero off `Z`. For a set `Z'` with `V ∩ Z ⊆ Z'`, the relative Euler class
`s^* U ∈ H²(B, B ∖ Z; ℤ)`, restricted to the pair `(V, V ∖ Z')`, is the zero class of the fibre
coordinate `x ↦ (e (s x)).2` of `s`. The case `Z' = Z` is the restriction along the excision map
`(V, V ∖ Z) ⟶ (B, B ∖ Z)`; a smaller `Z'` isolates the zeros of `s` lying in `V`. -/
theorem singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord {Z : Set B}
    (hZ : ∀ b ∉ Z, s b ≠ 0) {V Z' : Set B} (hVZ : V ∩ Z'ᶜ ⊆ Zᶜ) (hVe : V ⊆ e.baseSet)
    (ho : ∀ b (hb : b ∈ V), e.mapOrientation (Fin 2) (hVe hb) (o b) = Complex.orientation) :
    TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset (X := TopCat.of B) hVZ) 2
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hZ) 2
          (o.thomClass Complex.finrank_real_complex)) =
      (fiberCoord hs e hVe).zeroClass (Z := Subtype.val ⁻¹' Z') fun x hx ↦
        (fiberCoord_eq_zero_iff hs e hVe x).not.2 (hZ x.val (hVZ ⟨x.property, hx⟩)) := by
  have hVZ' : ∀ x ∉ (Subtype.val ⁻¹' Z' : Set V), s x.val ≠ 0 :=
    fun x hx ↦ hZ x.val (hVZ ⟨x.property, hx⟩)
  -- The inclusion of `(V, V ∖ Z')` is the map of pairs induced by `Subtype.val`.
  have hinc : TopPair.interPairMapOfSubset (X := TopCat.of B) hVZ =
      TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
        fun x hx ↦ hVZ ⟨x.property, hx⟩ :=
    TopPair.hom_ext_of_fst _
      ((TopPair.interPairMapOfSubset_fst hVZ).trans (TopPair.ofSubsetMap_fst _ _).symm)
  -- Restricted to `V`, the section is the section `s` on `V`, as a map of pairs into `(E, E₀)`.
  have hcomp : TopPair.interPairMapOfSubset (X := TopCat.of B) hVZ ≫
      thomPairMapOfNeZero ⟨_, hs⟩ hZ =
        thomPairMapOfNeZero ⟨fun x : V ↦ TotalSpace.mk' ℂ x.val (s x.val),
          hs.comp continuous_subtypeVal⟩ hVZ' := by
    rw [hinc]
    exact ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq ⟨_, hs⟩ hZ
      ⟨Subtype.val, continuous_subtypeVal⟩ _ (f' := ⟨fun x : V ↦ TotalSpace.mk' ℂ x.val (s x.val),
        hs.comp continuous_subtypeVal⟩) rfl hVZ'
  rw [← TopPair.singularCohomologyMap_comp_apply, hcomp,
    o.singularCohomologyMap_thomPairMapOfNeZero_thomClass Complex.finrank_real_complex hs e hVe ho
      hVZ', ContinuousMap.zeroClass_def]

/-- **The relative Euler class of a section vanishing to order `m`.** Let `e` be a linear
trivialization of the oriented plane bundle `E` reading the orientation of every fibre over a set
`V` as the complex orientation of `ℂ`, and let `s` be a continuous section nonzero off `Z`. Let
`Z'` be a set with `V ∩ Z ⊆ Z'`. If on `V` the fibre coordinate of `s` is `u * g ^ m`, for
continuous functions `u` vanishing nowhere and `g` nonzero off `Z'`, then the relative Euler class
`s^* U ∈ H²(B, B ∖ Z; ℤ)`, restricted to the pair `(V, V ∖ Z')`, is `m` times the zero class of
`g`. -/
theorem singularCohomologyMap_thomClass_eq_nsmul_zeroClass {Z : Set B}
    (hZ : ∀ b ∉ Z, s b ≠ 0) {V Z' : Set B} (hVZ : V ∩ Z'ᶜ ⊆ Zᶜ) (hVe : V ⊆ e.baseSet)
    (ho : ∀ b (hb : b ∈ V), e.mapOrientation (Fin 2) (hVe hb) (o b) = Complex.orientation)
    (u g : C(V, ℂ)) (hu : ∀ x, u x ≠ 0) (hgZ : ∀ x ∉ (Subtype.val ⁻¹' Z' : Set V), g x ≠ 0)
    (m : ℕ) (hsug : ∀ x : V, (e (TotalSpace.mk' ℂ x.val (s x.val))).2 = u x * g x ^ m) :
    TopPair.singularCohomologyMap (TopPair.interPairMapOfSubset (X := TopCat.of B) hVZ) 2
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hZ) 2
          (o.thomClass Complex.finrank_real_complex)) =
      m • g.zeroClass hgZ := by
  have hfib : fiberCoord hs e hVe = u * g ^ m := ContinuousMap.ext fun x ↦ by simp [hsug]
  rw [o.singularCohomologyMap_thomClass_eq_zeroClass_fiberCoord hs e hZ hVZ hVe ho]
  simp_rw [hfib]
  exact ContinuousMap.zeroClass_mul_pow u g hu hgZ m

/-! ### Assembly over the components of the zero set -/

/-- **The relative Euler class of a section is the weighted sum of the zero classes of its
components.** Let `s` be a continuous section of the oriented plane bundle `E`, nonzero off the
union of finitely many pairwise disjoint closed sets `Z i`. Suppose that each `Z i` has an open
neighbourhood `V i` meeting the union of the `Z j` only in `Z i`, with a linear trivialization
`e i` over `V i` reading the orientation as the complex one, in which the fibre coordinate of `s`
is `u i * g i ^ m i`, for `u i` vanishing nowhere and `g i` nonzero off `Z i`. Let
`c i ∈ H²(B, B ∖ Z i; ℤ)` be the class restricting to the zero class of `g i` on
`(V i, V i ∖ Z i)`; it exists and is unique by excision
(`TopPair.surjective_singularCohomologyMap_excisionMap_of_isClosed_subset`,
`TopPair.injective_singularCohomologyMap_excisionMap_of_isClosed_subset`). Then the relative Euler
class `s^* U ∈ H²(B, B ∖ ⋃ i, Z i; ℤ)` is `∑ i, m i • c i`, each `c i` restricted to
`H²(B, B ∖ ⋃ i, Z i; ℤ)`. -/
theorem singularCohomologyMap_thomClass_eq_sum_nsmul {ι : Type*} [Fintype ι] {Z : ι → Set B}
    (hZc : ∀ i, IsClosed (Z i)) (hZd : Pairwise (Disjoint on Z)) (hZ : ∀ b ∉ ⋃ i, Z i, s b ≠ 0)
    {V : ι → Set B} (hV : ∀ i, IsOpen (V i)) (hZV : ∀ i, Z i ⊆ V i)
    (hVZ : ∀ i, V i ∩ (Z i)ᶜ ⊆ (⋃ j, Z j)ᶜ) (e : ι → Trivialization ℂ (π ℂ E))
    [∀ i, (e i).IsLinear ℝ] (hVe : ∀ i, V i ⊆ (e i).baseSet)
    (ho : ∀ i b (hb : b ∈ V i),
      (e i).mapOrientation (Fin 2) (hVe i hb) (o b) = Complex.orientation)
    (u g : ∀ i, C(V i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hg : ∀ i, ∀ x ∉ (Subtype.val ⁻¹' Z i : Set (V i)), g i x ≠ 0) (m : ι → ℕ)
    (hsug : ∀ i (x : V i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (c : ∀ i, (TopPair.ofSubset ((Z i)ᶜ : Set (TopCat.of B))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hc : ∀ i, TopPair.singularCohomologyMap
        (TopPair.excisionMap (X := TopCat.of B) (V i) (Z i)ᶜ) 2 (c i) =
      (g i).zeroClass (hg i)) :
    TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hZ) 2
        (o.thomClass Complex.finrank_real_complex) =
      ∑ i, m i • TopCat.singularCohomologyComplRestrict _ ℤ _ (Set.subset_iUnion Z i) 2 (c i) := by
  simp_rw [← map_nsmul]
  refine TopCat.eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint hZc hZd hV hZV hVZ _ _
    fun i ↦ ?_
  rw [map_nsmul, hc i, o.singularCohomologyMap_thomClass_eq_nsmul_zeroClass hs (e i) hZ (hVZ i)
    (hVe i) (ho i) (u i) (g i) (hu i) (hg i) (m i) (hsug i)]

/-- **The Euler class of a plane bundle is the weighted sum of the zero classes of a section.**
Under the hypotheses of
`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomClass_eq_sum_nsmul`, the Euler class of
`E` is `∑ i, m i • c i`, each `c i ∈ H²(B, B ∖ Z i; ℤ)` mapped to `H²(B; ℤ)`: the Euler class is
computed by the zeros of a section, counted with their multiplicities, one component of the zero
set at a time. -/
theorem eulerClass_eq_sum_nsmul (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b)) {ι : Type*}
    [Fintype ι] {Z : ι → Set B} (hZc : ∀ i, IsClosed (Z i)) (hZd : Pairwise (Disjoint on Z))
    (hZ : ∀ b ∉ ⋃ i, Z i, s b ≠ 0)
    {V : ι → Set B} (hV : ∀ i, IsOpen (V i)) (hZV : ∀ i, Z i ⊆ V i)
    (hVZ : ∀ i, V i ∩ (Z i)ᶜ ⊆ (⋃ j, Z j)ᶜ) (e : ι → Trivialization ℂ (π ℂ E))
    [∀ i, (e i).IsLinear ℝ] (hVe : ∀ i, V i ⊆ (e i).baseSet)
    (ho : ∀ i b (hb : b ∈ V i),
      (e i).mapOrientation (Fin 2) (hVe i hb) (o b) = Complex.orientation)
    (u g : ∀ i, C(V i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hg : ∀ i, ∀ x ∉ (Subtype.val ⁻¹' Z i : Set (V i)), g i x ≠ 0) (m : ι → ℕ)
    (hsug : ∀ i (x : V i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (c : ∀ i, (TopPair.ofSubset ((Z i)ᶜ : Set (TopCat.of B))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hc : ∀ i, TopPair.singularCohomologyMap
        (TopPair.excisionMap (X := TopCat.of B) (V i) (Z i)ᶜ) 2 (c i) =
      (g i).zeroClass (hg i)) :
    o.eulerClass Complex.finrank_real_complex =
      ∑ i, m i • (TopPair.ofSubset ((Z i)ᶜ : Set (TopCat.of B))).singularCohomologyπ _ ℤ _ 2
        (c i) := by
  rw [o.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero Complex.finrank_real_complex hs hZ,
    o.singularCohomologyMap_thomClass_eq_sum_nsmul hs hZc hZd hZ hV hZV hVZ e hVe ho u g hu hg m
      hsug c hc, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_nsmul]
  -- The map to `H²(B; ℤ)` is taken in degree `1 + 1`, the restriction in degree `2`.
  exact congrArg (m i • ·) (TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply
    (Set.subset_iUnion Z i) 2 (c i))

end VectorBundleOrientation

end TauCeti
