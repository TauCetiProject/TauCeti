/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Cardinality
public import TauCeti.RepresentationTheory.Homological.GroupHomology.FactorSwap
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Configuration
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Transgression
public import TauCeti.RingTheory.BlochGroup.Basic
public import TauCeti.RingTheory.BlochGroup.BoundaryLift
public import TauCeti.RingTheory.BlochGroup.ConfigurationHomology
import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.ProjectiveLine.Basic

/-!
# The rank-two Bloch map

Let `F` be an infinite field. This file constructs the homomorphism `ψ : H₃(GL₂(F), ℤ) → B(F)` onto
the Bloch group and proves that it is surjective.

The group `GL₂(F)` acts on the complex `C_*` of ordered configurations of points of the projective
line. As this complex resolves `ℤ`, the homology `H₃(GL₂(F), ℤ)` is the hyperhomology
`H₃(GL₂(F); C_*)`, which maps to the homology in degree three of the coinvariants of `C_*`. The
latter is the pre-Bloch group `P(F)`, by the cross-ratio, and `ψ` is this map. The point is that its
image is the kernel `B(F)` of the Bloch boundary `∂[a] = a ∧ (1 - a)`.

A class of `P(F)` comes from hyperhomology if and only if a class in `H₂(GL₂(F), C_0)`, the end of
a zigzag of chains which starts at the given class, comes from `H₂(GL₂(F), C_1)`
(`mem_range_groupHyperhomologyToCoinvariants_three_iff_of_mem_transgressionThree`, in the namespace
`TauCeti.configurationComplex`). For `[a]` the zigzag and its end are explicit
(`TauCeti.rankTwoLiftCycle`), so every class `x` of `P(F)` has a zigzag, and the image of its end in
`H₂(Fˣ × Fˣ, ℤ)`, modulo the exchange of the two factors of the torus, is a pair in
`⋀²Fˣ × antisymSquare ℤ Fˣ` with second component `-∂x` and first component the image of `∂x`
(`TauCeti.preBloch.exists_mem_transgressionThree`). The image of `H₂(GL₂(F), C_1)` lies in the
kernel of the map to these pairs, and is equal to it for infinite `F`
(`TauCeti.mem_range_homologyDifferential_one_two_projectiveLine_iff`), so the obstruction then
vanishes if and only if `∂x = 0`.

That the image lies in `B(F)` holds for hyperhomology over every field, also a finite one. The field
is assumed to be infinite where `C_*` has to resolve `ℤ`, and where the group of upper triangular
matrices has to have the homology of its torus.

## Main definitions

* `TauCeti.rankTwoGroupHyperhomologyToBlochGroup`: the map `H₃(GL₂(F); C_*) → B(F)`, for every
  field.
* `TauCeti.rankTwoGroupHomologyToBlochGroup`: the rank-two Bloch map `H₃(GL₂(F), ℤ) → B(F)`, for an
  infinite field.

## Main results

* `ofMulActionStabilizerEquivIso_inv_comp_homologyDifferential_one_comp_rankTwoPointsToTorus`,
  in the namespace `TauCeti`: on the homology of the torus, the differential from the pairs of
  points to the points is `1 - σ_*`.
* `TauCeti.preBloch.exists_mem_transgressionThree`: every class `x` of `P(F)` has a zigzag, whose
  end has the invariants `(∂x, -∂x)`.
* `TauCeti.mem_range_homologyDifferential_one_two_projectiveLine_iff`: for an infinite field,
  the image of `H₂(GL₂(F), C_1)` in `H₂(GL₂(F), C_0)` is the kernel of the map to these pairs.
* `TauCeti.coe_rankTwoGroupHomologyToBlochGroup`: the composite of the rank-two Bloch map with the
  inclusion of `B(F)` in `P(F)` is the canonical map to the homology of the coinvariants.
* `TauCeti.rankTwoGroupHomologyToBlochGroup_surjective`: the rank-two Bloch map is surjective.

## References

* A. A. Suslin, *K₃ of a field and the Bloch group*, Proc. Steklov Inst. Math. 183 (1991),
  217–239, Section 2.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section VI.5, Theorem 5.7 and the paragraph after it.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex MulAction TauCeti.Projectivization TauCeti.groupHomology
  TauCeti.configurationComplex
open _root_.groupHomology (map π)
open scoped LinearAlgebra.Projectivization MatrixGroups

universe u

namespace TauCeti

section Torus

variable (k : Type u) [CommRing k] (F : Type u) [Field F]

/-- On the homology of the torus, the differential from the pairs of points to the points is
`1 - σ_*`, for the exchange `σ` of the two factors. -/
theorem ofMulActionStabilizerEquivIso_inv_comp_homologyDifferential_one_comp_rankTwoPointsToTorus
    (q : ℕ) :
    (ofMulActionStabilizerEquivIso (inftyZeroEmbedding F) (stabilizerInftyZeroEquiv F) q).inv ≫
        homologyDifferential k (GL (Fin 2) F) (ℙ F (Fin 2 → F)) 1 q ≫ rankTwoPointsToTorus F k q =
      (swapShortComplex k Fˣ k q).g := by
  have h :=
    ofMulActionStabilizerEquivIso_inv_comp_homologyDifferential_one_comp_hom_projectiveLine k
      (F := F) q
  rw [← Category.assoc, ← Iso.eq_comp_inv] at h
  rw [← Category.assoc, h, Category.assoc, Category.assoc,
    map_torusHom_comp_inv_comp_rankTwoPointsToTorus, Category.comp_id]

end Torus

variable {F : Type} [Field F]

/-- For `a + b = 1`, the class on the torus at the end of the zigzag of `[a]`, modulo the exchange
of the two factors, is given by the Bloch boundary of `[a]`. -/
private lemma toCoinvariants_rankTwoLiftCycle {a b : Fˣ} (h : (a : F) + b = 1) :
    h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ
        (rankTwoPointsToTorus F ℤ 2 (π _ 2 (rankTwoLiftCycle ℤ h))) =
      (antisymSquare.toExterior ℤ _ (preBloch.boundary F (preBlochSymbol (a : F))),
        -preBloch.boundary F (preBlochSymbol (a : F))) := by
  rw [h2ProdSelfToExteriorSquareProdAntisymSquare_apply, antisymSquare.lift_mk_eq_mkQ]
  refine Prod.ext ?_ (quotientMk_h2ProdEquiv_rankTwoPointsToTorus_rankTwoLiftCycle h)
  rw [h2ProdEquiv_rankTwoPointsToTorus_rankTwoLiftCycle,
    preBloch.toExterior_boundary_preBlochSymbol_coe h]
  simp

/-- For `a + b = 1`, the chains `y` and `u` of `TauCeti.rankTwoLiftOne` and
`TauCeti.rankTwoLiftTwo` join the class `[a]` to the class of the cycle `∂ u`. -/
private lemma mk_rankTwoLiftCycle_mem_transgressionThree {a b : Fˣ} (h : (a : F) + b = 1) :
    ((coinvariantsHomologyThreeEquivPreBloch F).symm (preBlochSymbol (a : F)),
        π _ 2 (rankTwoLiftCycle ℤ h)) ∈
      transgressionThree ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F)) := by
  refine mk_mem_groupHyperhomologyTransgressionThree_iff.2 ⟨_, rankTwoLiftOne ℤ a b,
    rankTwoLiftTwo ℤ a b, _, moduleCatCyclesToKer _ 2 1 (rankTwoLiftCycle ℤ h),
    d_rankTwoLiftOne ℤ h, rankTwo_d3_lift ℤ h, ?_, ?_,
    (coinvariantsHomologyThreeEquivPreBloch_symm_preBlochSymbol F
      ⟨(a : F), coe_mem_compl_zero_one_of_add_eq_one h⟩).symm, ?_⟩
  · exact (zeroChainsToCoinvariants_homogeneousChain _ _).symm
  · exact (coe_moduleCatCyclesToKer ..).trans (iCycles_rankTwoLiftCycle ℤ h)
  · exact moduleCatKerHomologyClass_moduleCatCyclesToKer _ _ _

/-- **The zigzag of a class of the pre-Bloch group.** Every `x ∈ P(F)` is the start of a zigzag
whose end is a class of `H₂(GL₂(F), ℤ[ℙ¹(F)])` with image `(∂x, -∂x)` in
`⋀²Fˣ × antisymSquare ℤ Fˣ`, the homology of the torus in degree two modulo the exchange of the two
factors. -/
theorem preBloch.exists_mem_transgressionThree (x : preBloch F) :
    ∃ θ, ((coinvariantsHomologyThreeEquivPreBloch F).symm x, θ) ∈
        transgressionThree ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F)) ∧
      h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ (rankTwoPointsToTorus F ℤ 2 θ) =
        (antisymSquare.toExterior ℤ _ (preBloch.boundary F x), -preBloch.boundary F x) := by
  have hx : x ∈ AddSubgroup.closure (preBlochSymbol '' exceptionalUnits F) :=
    closure_preBlochSymbol_image_exceptionalUnits (A := F) ▸ AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨⟨a, rfl⟩, b, hb⟩ := mem_exceptionalUnits.1 ha
    have h : (a : F) + b = 1 := by rw [hb, add_sub_cancel]
    exact ⟨_, mk_rankTwoLiftCycle_mem_transgressionThree h, toCoinvariants_rankTwoLiftCycle h⟩
  | zero => exact ⟨0, by rw [map_zero]; exact zero_mem _, by simp only [map_zero, neg_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨θ, h, e⟩ := hx
    obtain ⟨θ', h', e'⟩ := hy
    exact ⟨θ + θ', by rw [map_add]; exact add_mem h h', by
      rw [map_add, map_add, e, e', map_add, map_add, Prod.mk_add_mk, neg_add]⟩
  | neg x _ hx =>
    obtain ⟨θ, h, e⟩ := hx
    exact ⟨-θ, by rw [map_neg]; exact neg_mem h, by
      rw [map_neg, map_neg, e, map_neg, map_neg, Prod.neg_mk]⟩

/-- For every field `F`, a class in `H₂(GL₂(F), ℤ[ℙ¹(F)])` which comes from the pairs of points goes
to zero in `⋀²Fˣ × antisymSquare ℤ Fˣ`, the homology of the torus in degree two modulo the exchange
of the two factors. -/
theorem h2ProdSelfToExteriorSquareProdAntisymSquare_rankTwoPointsToTorus_homologyDifferential
    (η : groupHomology (Rep.ofMulAction ℤ (GL (Fin 2) F) (Fin 2 ↪ ℙ F (Fin 2 → F))) 2) :
    h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ
      (rankTwoPointsToTorus F ℤ 2 (homologyDifferential ℤ _ _ 1 2 η)) = 0 := by
  obtain ⟨ζ, rfl⟩ := (ModuleCat.epi_iff_surjective (ofMulActionStabilizerEquivIso (k := ℤ)
    (inftyZeroEmbedding F) (stabilizerInftyZeroEquiv F) 2).inv).1 inferInstance η
  exact (exact_swap_h2ProdSelfToExteriorSquareProdAntisymSquare _).2 ⟨ζ, (ConcreteCategory.congr_hom
    (ofMulActionStabilizerEquivIso_inv_comp_homologyDifferential_one_comp_rankTwoPointsToTorus
      ℤ F 2) ζ).symm⟩

/-- **The image of the pairs of points in degree two.** For an infinite field `F`, a class in
`H₂(GL₂(F), ℤ[ℙ¹(F)])` comes from the pairs of points if and only if it goes to zero in
`⋀²Fˣ × antisymSquare ℤ Fˣ`, the homology of the torus in degree two modulo the exchange of the two
factors. -/
theorem mem_range_homologyDifferential_one_two_projectiveLine_iff [Infinite F]
    {θ : groupHomology (Rep.ofMulAction ℤ (GL (Fin 2) F) (Fin 1 ↪ ℙ F (Fin 2 → F))) 2} :
    θ ∈ LinearMap.range (homologyDifferential ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F)) 1 2).hom ↔
      h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ (rankTwoPointsToTorus F ℤ 2 θ) = 0 := by
  constructor
  · rintro ⟨η, rfl⟩
    exact h2ProdSelfToExteriorSquareProdAntisymSquare_rankTwoPointsToTorus_homologyDifferential η
  · intro hθ
    obtain ⟨ζ, hζ⟩ := (exact_swap_h2ProdSelfToExteriorSquareProdAntisymSquare _).1 hθ
    refine ⟨(ofMulActionStabilizerEquivIso (inftyZeroEmbedding F)
        (stabilizerInftyZeroEquiv F) 2).inv ζ,
      (ModuleCat.mono_iff_injective (rankTwoPointsToTorus F ℤ 2)).1 inferInstance ?_⟩
    exact (ConcreteCategory.congr_hom
      (ofMulActionStabilizerEquivIso_inv_comp_homologyDifferential_one_comp_rankTwoPointsToTorus
        ℤ F 2) ζ).trans hζ

variable (F) in
/-- **The rank-two Bloch map on hyperhomology.** For every field `F`, the map from the
hyperhomology `H₃(GL₂(F); C_*(ℙ¹(F)))` of the complex of ordered configurations to the homology
`P(F)` of its coinvariants takes its values in the Bloch group `B(F)`. -/
def rankTwoGroupHyperhomologyToBlochGroup :
    (configurationComplex ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F))).groupHyperhomology 3 →+
      blochGroup F :=
  AddMonoidHom.codRestrict
    ((coinvariantsHomologyThreeEquivPreBloch F).toLinearMap ∘ₗ
      (groupHyperhomologyToCoinvariants _ 3).hom).toAddMonoidHom (blochGroup F) fun y ↦ by
    obtain ⟨θ, hθ, h⟩ := preBloch.exists_mem_transgressionThree
      (coinvariantsHomologyThreeEquivPreBloch F
        ((configurationComplex ℤ (GL (Fin 2) F) _).groupHyperhomologyToCoinvariants 3 y))
    obtain ⟨η, rfl⟩ :=
      (mem_range_groupHyperhomologyToCoinvariants_three_iff_of_mem_transgressionThree
        (exact_homologyDifferential_three_two_projectiveLine ℤ F 1) hθ).1
        ⟨y, by rw [LinearEquiv.symm_apply_apply]⟩
    rw [mem_blochGroup, ← neg_eq_zero]
    exact (congrArg Prod.snd h).symm.trans (congrArg Prod.snd
      (h2ProdSelfToExteriorSquareProdAntisymSquare_rankTwoPointsToTorus_homologyDifferential η))

/-- In the pre-Bloch group, the rank-two Bloch map on hyperhomology is the map to the homology of
the coinvariants. -/
@[simp]
theorem coe_rankTwoGroupHyperhomologyToBlochGroup
    (y : (configurationComplex ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F))).groupHyperhomology 3) :
    (rankTwoGroupHyperhomologyToBlochGroup F y : preBloch F) =
      coinvariantsHomologyThreeEquivPreBloch F
        ((configurationComplex ℤ (GL (Fin 2) F) _).groupHyperhomologyToCoinvariants 3 y) :=
  (rfl)

variable (F) in
/-- For an infinite field, every element of the Bloch group comes from the hyperhomology of the
complex of ordered configurations. -/
theorem rankTwoGroupHyperhomologyToBlochGroup_surjective [Infinite F] :
    Function.Surjective (rankTwoGroupHyperhomologyToBlochGroup F) := by
  rintro ⟨x, hx⟩
  obtain ⟨θ, hθ, h⟩ := preBloch.exists_mem_transgressionThree x
  rw [mem_blochGroup.1 hx, map_zero, neg_zero] at h
  obtain ⟨y, hy⟩ := (mem_range_groupHyperhomologyToCoinvariants_three_iff_of_mem_transgressionThree
      (exact_homologyDifferential_three_two_projectiveLine ℤ F 1) hθ).2
    (mem_range_homologyDifferential_one_two_projectiveLine_iff.2 h)
  exact ⟨y, Subtype.ext ((LinearEquiv.eq_symm_apply _).1 hy)⟩

section Infinite

variable [Infinite F]

variable (F) in
/-- **The rank-two Bloch map** `H₃(GL₂(F), ℤ) → B(F)` of an infinite field `F` (Weibel, K-book,
Theorem VI.5.7). A class of `H₃(GL₂(F), ℤ)` is read in the hyperhomology of the complex of ordered
configurations of points of `ℙ¹(F)`, which resolves `ℤ`, and is sent to the homology `P(F)` of the
coinvariants of that complex, see `TauCeti.coe_rankTwoGroupHomologyToBlochGroup`. -/
def rankTwoGroupHomologyToBlochGroup :
    groupHomology (Rep.trivial ℤ (GL (Fin 2) F) ℤ) 3 →+ blochGroup F :=
  (rankTwoGroupHyperhomologyToBlochGroup F).comp
    (inv (groupHyperhomologyAugmentation ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F)) 3)).hom.toAddMonoidHom

/-- The rank-two Bloch map is the map on hyperhomology, read through the augmentation. -/
@[simp]
theorem rankTwoGroupHomologyToBlochGroup_groupHyperhomologyAugmentation
    (y : (configurationComplex ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F))).groupHyperhomology 3) :
    rankTwoGroupHomologyToBlochGroup F (groupHyperhomologyAugmentation ℤ (GL (Fin 2) F) _ 3 y) =
      rankTwoGroupHyperhomologyToBlochGroup F y :=
  congrArg (rankTwoGroupHyperhomologyToBlochGroup F)
    (ConcreteCategory.congr_hom (IsIso.hom_inv_id (groupHyperhomologyAugmentation ℤ _ _ 3)) y)

/-- Followed by the inclusion of the Bloch group in the pre-Bloch group, the rank-two Bloch map is
the canonical map to the homology in degree three of the configurations of `ℙ¹(F)` modulo
`GL₂(F)`, identified with `P(F)` by the cross-ratio. -/
@[simp]
theorem coe_rankTwoGroupHomologyToBlochGroup
    (y : groupHomology (Rep.trivial ℤ (GL (Fin 2) F) ℤ) 3) :
    (rankTwoGroupHomologyToBlochGroup F y : preBloch F) =
      coinvariantsHomologyThreeEquivPreBloch F
        (groupHomologyToCoinvariants ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F)) 3 y) := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective
    (groupHyperhomologyAugmentation ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F)) 3)).1 inferInstance y
  rw [rankTwoGroupHomologyToBlochGroup_groupHyperhomologyAugmentation,
    coe_rankTwoGroupHyperhomologyToBlochGroup,
    groupHyperhomologyAugmentation_comp_groupHomologyToCoinvariants_apply]

variable (F) in
/-- **The rank-two Bloch map is surjective**: for an infinite field `F`, every element of the Bloch
group comes from `H₃(GL₂(F), ℤ)`. -/
theorem rankTwoGroupHomologyToBlochGroup_surjective :
    Function.Surjective (rankTwoGroupHomologyToBlochGroup F) := fun x ↦
  have ⟨y, hy⟩ := rankTwoGroupHyperhomologyToBlochGroup_surjective F x
  ⟨_, (rankTwoGroupHomologyToBlochGroup_groupHyperhomologyAugmentation y).trans hy⟩

end Infinite

end TauCeti
