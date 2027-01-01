/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ConfigurationComplex.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.HomogeneousChains
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Coinvariants
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.SpectralSequence
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Transgression
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Permutation
import TauCeti.Algebra.Homology.Single.Cokernel
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Hyperhomology of the complex of ordered configurations

Let a group `G` act on a set `X`, and let `C_*(X)` be the complex of ordered configurations of `X`
(`TauCeti.configurationComplex`), whose term in degree `n` is the permutation representation on the
injective words of length `n + 1`. The augmentation of `C_*(X)` by the trivial representation `k`
induces a map `H_n(G; C_*(X)) ⟶ H_n(G, k)` from group hyperhomology to group homology
(`TauCeti.configurationComplex.groupHyperhomologyAugmentation`). For infinite `X` the complex
resolves `k`, and this map is an isomorphism. Composing its inverse with the map from hyperhomology
to the homology of the coinvariants gives a map

`H_n(G, k) ⟶ H_n(C_*(X)_G)`

(`TauCeti.configurationComplex.groupHomologyToCoinvariants`), which turns classes in the homology
of `G` into classes of configurations of points of `X` modulo `G`. For the general linear group of
rank two acting on the projective line it is the map from which the comparison with the pre-Bloch
group is built.

Both maps are natural for a group homomorphism `φ : G →* H` and an injection `X → Y` equivariant
along `φ`. In degree `0` the second one is an isomorphism, and followed by the augmentation
`H_0(C_*(X)_G) ⟶ k_G` it is the canonical isomorphism `H_0(G, k) ≅ k_G`, whether or not the action
is transitive.

For finite `X` the augmentation need not be an isomorphism: for the trivial group and a set with
two points `x` and `y`, `H_1(C_*(X))` is free of rank one on `(x, y) + (y, x)`, while `H_1(G, k)`
vanishes.

The hyperhomology of `C_*(X)` is the abutment of a spectral sequence with first page
`E¹_(p,q) = H_q(G, C_p(X))`. If `G` acts transitively on the injective words of length `p + 1`, then
`E¹_(p,q)` is the homology `H_q(Stab x, k)` of the stabilizer of any such word `x`
(`TauCeti.configurationComplex.spectralSequenceFirstPageXIso`). For words `x` and `y` of lengths
`p + 2` and `p + 1`, the first differential is `(-1)^q` times the map
`H_q(G, C_(p+1)(X)) ⟶ H_q(G, C_p(X))` induced by the differential of `C_*(X)`
(`TauCeti.configurationComplex.homologyDifferential`,
`TauCeti.configurationComplex.spectralSequence_page_two_d`). Write the `i`-th face of `x` as
`gᵢ • y`. Then that map is `∑ᵢ (-1)ⁱ (φᵢ)_*`, where `φᵢ : Stab x → Stab y` is `s ↦ gᵢ⁻¹ s gᵢ`
(`ofMulActionStabilizerEquivIso_inv_comp_homologyDifferential_comp_hom`, in the same namespace).

A class of `H_3(C_*(X)_G)` which a zigzag of chains joins to a class of `H_2(G, C_0(X))` comes from
`H_3(G; C_*(X))` if and only if the latter class comes from `H_2(G, C_1(X))`, provided that
`H_1(G, C_3(X)) ⟶ H_1(G, C_2(X)) ⟶ H_1(G, C_1(X))` is exact. This is the case of `C_*(X)` of the
criterion for complexes of representations, which has the same name in the namespace
`HomologicalComplex`.

## Main definitions

* `TauCeti.configurationComplex.homologyDifferential`: the maps
  `H_q(G, C_n(X)) ⟶ H_q(G, C_(n-1)(X))` induced by the differential of `C_*(X)`.
* `TauCeti.configurationComplex.groupHyperhomologyAugmentation`: the map
  `H_n(G; C_*(X)) ⟶ H_n(G, k)`.
* `TauCeti.configurationComplex.groupHomologyToCoinvariants`: for infinite `X`, the map
  `H_n(G, k) ⟶ H_n(C_*(X)_G)`.
* `TauCeti.configurationComplex.homologyZeroCoinvariantsAugmentation`: the augmentation
  `H_0(C_*(X)_G) ⟶ k_G`.
* `TauCeti.configurationComplex.transgressionThree`: the pairs of a class of `H_3(C_*(X)_G)` and a
  class of `H_2(G, C_0(X))` which are joined by a zigzag.
* `TauCeti.configurationComplex.spectralSequenceFirstPageXIso`: the terms of the first page as the
  homology of stabilizers of words.

## Main results

* `TauCeti.configurationComplex.isIso_groupHyperhomologyAugmentation`: for infinite `X`,
  `H_n(G; C_*(X)) ≅ H_n(G, k)`.
* `TauCeti.configurationComplex.groupHomologyMap_configurationComplex_d` and
  `TauCeti.configurationComplex.groupHomologyMap_configurationComplex_map_f`: the maps induced on
  group homology by the differential and by the chain map of an equivariant injection, on words.
* `TauCeti.configurationComplex.groupHyperhomologyMap_comp_groupHyperhomologyAugmentation` and
  `TauCeti.configurationComplex.groupHomologyMap_comp_groupHomologyToCoinvariants`: naturality.
* `groupHomologyToCoinvariants_zero_comp_homologyZeroCoinvariantsAugmentation` and
  `isIso_groupHomologyToCoinvariants_zero`, in the namespace `TauCeti.configurationComplex`: the
  map in degree `0`.
* `TauCeti.configurationComplex.homologyZeroCoinvariantsAugmentation_apply`: for nonempty `X`, the
  augmentation `H_0(C_*(X)_G) ⟶ k_G` is the isomorphism
  `TauCeti.configurationComplex.coinvariantsHomologyZeroEquiv` with `k` followed by `k → k_G`.
* `mem_range_groupHyperhomologyToCoinvariants_three_iff_of_mem_transgressionThree`, in the namespace
  `TauCeti.configurationComplex`: the criterion for lifting a class to hyperhomology.
* `TauCeti.configurationComplex.exists_mk_mem_transgressionThree_iff`: if `X` has more than three
  points, the classes at the end of a zigzag are the kernel of `H_2(G, C_0(X)) ⟶ H_2(G, k)`.
* `ofMulActionStabilizerEquivIso_inv_comp_homologyDifferential_comp_hom`, in the namespace
  `TauCeti.configurationComplex`: the maps `homologyDifferential` as alternating sums of maps
  between the homology of stabilizers.
* `TauCeti.configurationComplex.spectralSequence_page_two_d`: the first differential of the spectral
  sequence is, up to sign, the map `homologyDifferential`.
* `TauCeti.groupHomology.chainsMap_configurationDifferential_homogeneousChain`: the map on
  inhomogeneous chains induced by the differential of `C_*(X)`, on a homogeneous tuple.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Sections VII.7 and VII.8 (equivariant homology, and the computation of `d¹`).
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Definition VI.5.5, Lemma VI.5.5.1 and Corollary VI.5.5.2.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace TauCeti.configurationComplex

variable (k : Type u) [CommRing k] (G : Type u) [Group G] (X : Type u) [MulAction G X]

/-- The map induced on the group homology `H_q(G, -)` by the differential of the complex of ordered
configurations, from the words of length `n + 1` to those of length `n`. -/
abbrev homologyDifferential (n q : ℕ) :
    groupHomology (Rep.ofMulAction k G (Fin (n + 1) ↪ X)) q ⟶
      groupHomology (Rep.ofMulAction k G (Fin n ↪ X)) q :=
  groupHomology.map (MonoidHom.id G) (configurationDifferential k G X n) q

/-- The map induced on group homology by the differential of the complex of ordered configurations
is `homologyDifferential`, up to the identifications of the terms. -/
@[reassoc]
lemma groupHomologyMap_configurationComplex_d (n q : ℕ) :
    groupHomology.map (MonoidHom.id G) ((configurationComplex k G X).d (n + 1) n) q =
      eqToHom (congrArg (groupHomology · q) (configurationComplex_X k G X (n + 1))) ≫
        homologyDifferential k G X (n + 1) q ≫
          eqToHom (congrArg (groupHomology · q) (configurationComplex_X k G X n).symm) := by
  rw [homologyDifferential, configurationComplex_d, groupHomology.map_id_comp,
    groupHomology.map_id_comp, ← groupHomology.functor_map, ← groupHomology.functor_map,
    ← groupHomology.functor_map, eqToHom_map, eqToHom_map]

/-- The maps induced on group homology by two successive differentials of the complex of ordered
configurations compose to zero. -/
@[reassoc (attr := simp)]
lemma homologyDifferential_comp_homologyDifferential (n q : ℕ) :
    homologyDifferential k G X (n + 1) q ≫ homologyDifferential k G X n q = 0 := by
  rw [homologyDifferential, homologyDifferential, ← groupHomology.map_id_comp,
    configurationDifferential_comp_configurationDifferential, ← groupHomology.functor_map,
    Functor.map_zero]

/-- The map `H_n(G; C_*(X)) ⟶ H_n(G, k)` induced by the augmentation of the complex of ordered
configurations. -/
def groupHyperhomologyAugmentation (n : ℕ) :
    (configurationComplex k G X).groupHyperhomology n ⟶ groupHomology (Rep.trivial k G k) n :=
  (groupHyperhomologyFunctor k G n).map (εToSingle₀ k G X) ≫
    (Rep.groupHyperhomologySingleIso (Rep.trivial k G k) n).hom

/-- The augmentation of the hyperhomology of the complex of ordered configurations is the map
induced by `configurationComplex.εToSingle₀`, followed by the identification of the hyperhomology
of `k` placed in degree `0` with group homology. -/
lemma groupHyperhomologyAugmentation_def (n : ℕ) :
    groupHyperhomologyAugmentation k G X n =
      (groupHyperhomologyFunctor k G n).map (εToSingle₀ k G X) ≫
        (Rep.groupHyperhomologySingleIso (Rep.trivial k G k) n).hom :=
  (rfl)

/-- **Hyperhomology of the complex of ordered configurations of an infinite set** (Weibel, K-book,
Corollary VI.5.5.2). For infinite `X`, the augmentation identifies `H_n(G; C_*(X))` with
`H_n(G, k)`. -/
instance isIso_groupHyperhomologyAugmentation [Infinite X] (n : ℕ) :
    IsIso (groupHyperhomologyAugmentation k G X n) := by
  rw [groupHyperhomologyAugmentation_def]
  infer_instance

/-- For infinite `X`, the map `H_n(G, k) ⟶ H_n(C_*(X)_G)` from the homology of `G` to the homology
of the ordered configurations of `X` modulo `G`: the inverse of the augmentation
`H_n(G; C_*(X)) ⟶ H_n(G, k)`, followed by the map from hyperhomology to coinvariants. -/
def groupHomologyToCoinvariants [Infinite X] (n : ℕ) :
    groupHomology (Rep.trivial k G k) n ⟶ (coinvariants k G X).homology n :=
  inv (groupHyperhomologyAugmentation k G X n) ≫
    (configurationComplex k G X).groupHyperhomologyToCoinvariants n

/-- The map `H_n(G, k) ⟶ H_n(C_*(X)_G)` is the map from hyperhomology to coinvariants, read through
the augmentation. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma groupHyperhomologyAugmentation_comp_groupHomologyToCoinvariants [Infinite X] (n : ℕ) :
    groupHyperhomologyAugmentation k G X n ≫ groupHomologyToCoinvariants k G X n =
      (configurationComplex k G X).groupHyperhomologyToCoinvariants n := by
  rw [groupHomologyToCoinvariants, IsIso.hom_inv_id_assoc]

/-- The augmentation `H_0(C_*(X)_G) ⟶ k_G`, sending the class of a point to the class of `1`. -/
def homologyZeroCoinvariantsAugmentation :
    (coinvariants k G X).homology 0 ⟶ (Rep.coinvariantsFunctor k G).obj (Rep.trivial k G k) :=
  homologyMap (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).map (εToSingle₀ k G X)) 0 ≫
    homologyMap ((singleMapHomologicalComplex (Rep.coinvariantsFunctor k G) _ 0).hom.app
      (Rep.trivial k G k)) 0 ≫ (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom

/-- The augmentation of `H_0(C_*(X)_G)` is induced by the augmentation of the permutation
representation on the words of length `1`, which sends every word to `1`. -/
lemma pOpcycles_comp_homologyZeroCoinvariantsAugmentation :
    (coinvariants k G X).pOpcycles 0 ≫
        (ChainComplex.isoHomologyι₀ _).inv ≫ homologyZeroCoinvariantsAugmentation k G X =
      (Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X 0) ≫
        permutationAugmentation k G (Fin 1 ↪ X)) := by
  rw [homologyZeroCoinvariantsAugmentation, ChainComplex.isoHomologyι₀_inv_naturality_assoc,
    p_opcyclesMap_assoc, ChainComplex.isoHomologyι₀_inv_naturality_assoc, p_opcyclesMap_assoc,
    ← homologyι_singleObjOpcyclesSelfIso_inv]
  simp only [Functor.comp_obj, isoHomologyι_inv_hom_id_assoc,
    pOpcycles_singleObjOpcyclesSelfIso_inv]
  simp

/-- The augmentation `H_0(C_*(X)_G) ⟶ k_G` is the isomorphism `H_0(C_*(X)_G) ≃ k` of
`configurationComplex.coinvariantsHomologyZeroEquiv` followed by the projection `k → k_G`. -/
lemma homologyZeroCoinvariantsAugmentation_apply [Nonempty X]
    (x : (coinvariants k G X).homology 0) :
    (homologyZeroCoinvariantsAugmentation k G X).hom x =
      Representation.Coinvariants.mk (Rep.trivial k G k).ρ
        (coinvariantsHomologyZeroEquiv k G X x) := by
  obtain ⟨z, rfl⟩ := (coinvariants k G X).moduleCatKerHomologyClass_surjective
    ChainComplex.next_nat_zero x
  have h : (coinvariants k G X).homologyπ 0 ≫ homologyZeroCoinvariantsAugmentation k G X =
      (coinvariants k G X).iCycles 0 ≫ (Rep.coinvariantsFunctor k G).map
        (eqToHom (configurationComplex_X k G X 0) ≫ permutationAugmentation k G (Fin 1 ↪ X)) := by
    rw [ChainComplex.homologyπ_zero_eq_iCycles_comp_pOpcycles_comp_isoHomologyι₀_inv,
      Category.assoc, Category.assoc, pOpcycles_comp_homologyZeroCoinvariantsAugmentation]
  have hw : ((Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X 0) ≫
      permutationAugmentation k G (Fin 1 ↪ X))).hom =
      Representation.Coinvariants.mk (Rep.trivial k G k).ρ ∘ₗ
        coinvariantsDesc G (fun _ ↦ (1 : k)) (fun _ _ ↦ rfl) := by
    refine coinvariants_X_hom_ext fun w ↦ ?_
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      coinvariantsFunctor_map_eqToHom_coinvariantsWord]
    simp
  rw [coinvariantsHomologyZeroEquiv_moduleCatKerHomologyClass, moduleCatKerHomologyClass_apply]
  refine (ConcreteCategory.congr_hom h _).trans ?_
  -- without the exclusions, `simp` would rewrite the map in `hw` before it can use `hw`
  simp [hw, -Functor.map_comp, -Rep.coinvariantsFunctor_map_hom]

/-- The map to coinvariants in degree `0`, followed by the augmentation of `H_0(C_*(X)_G)`, is the
augmentation `H_0(G; C_*(X)) ⟶ H_0(G, k)`, up to the canonical isomorphism `H_0(G, k) ≅ k_G`. -/
@[reassoc]
lemma groupHyperhomologyToCoinvariants_zero_comp_homologyZeroCoinvariantsAugmentation :
    (configurationComplex k G X).groupHyperhomologyToCoinvariants 0 ≫
        homologyZeroCoinvariantsAugmentation k G X =
      groupHyperhomologyAugmentation k G X 0 ≫ (groupHomology.H0Iso (Rep.trivial k G k)).hom := by
  rw [homologyZeroCoinvariantsAugmentation, groupHyperhomologyAugmentation_def,
    ← groupHyperhomologyFunctor_map_comp_groupHyperhomologyToCoinvariants_assoc,
    Rep.groupHyperhomologyToCoinvariants_single_zero, Category.assoc]

/-- **The map `H_n(G, k) ⟶ H_n(C_*(X)_G)` in degree `0`**: followed by the augmentation of
`H_0(C_*(X)_G)`, it is the canonical isomorphism `H_0(G, k) ≅ k_G`. -/
@[reassoc (attr := simp)]
lemma groupHomologyToCoinvariants_zero_comp_homologyZeroCoinvariantsAugmentation [Infinite X] :
    groupHomologyToCoinvariants k G X 0 ≫ homologyZeroCoinvariantsAugmentation k G X =
      (groupHomology.H0Iso (Rep.trivial k G k)).hom := by
  rw [← cancel_epi (groupHyperhomologyAugmentation k G X 0),
    groupHyperhomologyAugmentation_comp_groupHomologyToCoinvariants_assoc,
    groupHyperhomologyToCoinvariants_zero_comp_homologyZeroCoinvariantsAugmentation]

/-- For infinite `X`, the map `H_0(G, k) ⟶ H_0(C_*(X)_G)` is an isomorphism, since coinvariants are
right exact. -/
instance isIso_groupHomologyToCoinvariants_zero [Infinite X] :
    IsIso (groupHomologyToCoinvariants k G X 0) := by
  have : QuasiIsoAt (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).map
      (εToSingle₀ k G X) ≫ (singleMapHomologicalComplex (Rep.coinvariantsFunctor k G) _ 0).hom.app
        (Rep.trivial k G k)) 0 :=
    ChainComplex.quasiIsoAt₀_of_map _ (εToSingle₀ k G X) _ _ (by simp)
  have : IsIso (homologyZeroCoinvariantsAugmentation k G X) := by
    rw [homologyZeroCoinvariantsAugmentation, ← homologyMap_comp_assoc]
    infer_instance
  have : IsIso (groupHomologyToCoinvariants k G X 0 ≫
      homologyZeroCoinvariantsAugmentation k G X) := by
    rw [groupHomologyToCoinvariants_zero_comp_homologyZeroCoinvariantsAugmentation]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (homologyZeroCoinvariantsAugmentation k G X)

section Transgression

variable {k G X}

/-- The chain `(g) ⊗ [w]` goes to the class of the word `w`. -/
lemma zeroChainsToCoinvariants_homogeneousChain {n : ℕ} (g : Fin 1 → G) (w : Fin (n + 1) ↪ X) :
    ((configurationComplex k G X).zeroChainsToCoinvariants
        (fun p ↦ eqToIso (configurationComplex_X k G X p)) n).hom
      (TauCeti.groupHomology.homogeneousChain (Rep.ofMulAction k G _) g
        (MonoidAlgebra.single w 1)) = coinvariantsWord k G w := by
  rw [← coinvariantsWord_smul k (g 0) w, coinvariantsWord_def, zeroChainsToCoinvariants_def,
    eqToIso.inv]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 2
  exact (TauCeti.groupHomology.chainsIso₀_hom_homogeneousChain g _).trans
    (Representation.ofMulAction_single _ _ _)

variable (k G X) in
/-- The transgression of the complex of ordered configurations: the pairs of a class of
`H₃(C_*(X)_G)` and a class of `H₂(G, C_0(X))` which are joined by a zigzag, see
`HomologicalComplex.groupHyperhomologyTransgressionThree`. -/
abbrev transgressionThree : Submodule k ((coinvariants k G X).homology 3 ×
    groupHomology (Rep.ofMulAction k G (Fin 1 ↪ X)) 2) :=
  (configurationComplex k G X).groupHyperhomologyTransgressionThree
    (fun p ↦ eqToIso (configurationComplex_X k G X p))
    (fun p ↦ configurationDifferential k G X (p + 1))

/-- **The obstruction to lifting classes of configurations to hyperhomology.** Suppose that
`H₁(G, C_3(X)) ⟶ H₁(G, C_2(X)) ⟶ H₁(G, C_1(X))` is exact, and let a zigzag join a class `x` of
`H₃(C_*(X)_G)` to a class `θ` of `H₂(G, C_0(X))`. Then `x` comes from `H₃(G; C_*(X))` if and only if
`θ` comes from `H₂(G, C_1(X))`. -/
theorem mem_range_groupHyperhomologyToCoinvariants_three_iff_of_mem_transgressionThree
    (hex : Function.Exact (homologyDifferential k G X 3 1).hom (homologyDifferential k G X 2 1).hom)
    {x : (coinvariants k G X).homology 3} {θ : groupHomology (Rep.ofMulAction k G (Fin 1 ↪ X)) 2}
    (h : (x, θ) ∈ transgressionThree k G X) :
    x ∈ LinearMap.range
        ((configurationComplex k G X).groupHyperhomologyToCoinvariants 3).hom ↔
      θ ∈ LinearMap.range (homologyDifferential k G X 1 2).hom :=
  HomologicalComplex.mem_range_groupHyperhomologyToCoinvariants_three_iff_of_mem_transgressionThree
    (C := configurationComplex k G X) (M := fun p ↦ Rep.ofMulAction k G (Fin (p + 1) ↪ X))
    (e := fun p ↦ eqToIso (configurationComplex_X k G X p))
    (δ := fun p ↦ configurationDifferential k G X (p + 1)) (fun p ↦ by simp) hex h

/-- **The kernel of the augmentation in degree two.** If `X` has more than three points, a class of
`H₂(G, C_0(X))`, where `C_0(X)` is spanned by the words of length `1`, goes to zero in `H₂(G, k)` if
and only if a zigzag joins a class of `H₃(C_*(X)_G)` to it. -/
theorem exists_mk_mem_transgressionThree_iff (hX : 3 < ENat.card X)
    {θ : groupHomology (Rep.ofMulAction k G (Fin 1 ↪ X)) 2} :
    (∃ x, (x, θ) ∈ transgressionThree k G X) ↔
      (groupHomology.map (B := Rep.trivial k G k) (MonoidHom.id G)
        (permutationAugmentation k G (Fin 1 ↪ X)) 2).hom θ = 0 :=
  have : Nonempty X := (ENat.card_pos_iff_nonempty X).1 (pos_of_gt hX)
  have : Nonempty (Fin 1 ↪ X) :=
    ⟨⟨fun _ ↦ Classical.arbitrary X, Function.injective_of_subsingleton _⟩⟩
  HomologicalComplex.exists_mk_mem_groupHyperhomologyTransgressionThree_iff
    (C := configurationComplex k G X) (M := fun p ↦ Rep.ofMulAction k G (Fin (p + 1) ↪ X))
    (e := fun p ↦ eqToIso (configurationComplex_X k G X p))
    (δ := fun p ↦ configurationDifferential k G X (p + 1)) (fun p ↦ by simp)
    ((Rep.epi_iff_surjective _).1 (permutationAugmentation_epi k G _))
    (exact_configurationDifferential_permutationAugmentation k G X)
    (exact_configurationDifferential k G X (lt_trans (by norm_num) hX))
    (exact_configurationDifferential k G X (by exact_mod_cast hX))

end Transgression

section FirstPage

open _root_.MulAction

variable {k G X} {H K : Type u} [Group H] [Group K]

/-- **The first page of the spectral sequence of the complex of ordered configurations.** If `G`
acts transitively on the injective words of length `p + 1` in `X` and `e` identifies the stabilizer
of such a word `x` with a group `H`, then `E¹_(p,q) = H_q(G, C_p(X))` is `H_q(H, k)`. In Mathlib's
numbering of the pages this is the term at `(-q - 2p, p)` of the page `2`. -/
def spectralSequenceFirstPageXIso {p : ℕ} [IsMultiplyPretransitive G X (p + 1)]
    (x : Fin (p + 1) ↪ X) (e : stabilizer G x ≃* H) (q : ℕ) :
    ((configurationComplex k G X).groupHyperhomologySpectralSequence.page 2).X
        (-(q : ℤ) - 2 * p, p) ≅ groupHomology (Rep.trivial k H k) q :=
  groupHyperhomologySpectralSequenceFirstPageXIso _ p q ≪≫
    (groupHomology.functor k G q).mapIso (eqToIso (configurationComplex_X k G X p)) ≪≫
      groupHomology.ofMulActionStabilizerEquivIso x e q

/-- The inverse of `TauCeti.configurationComplex.spectralSequenceFirstPageXIso`: the map induced by
the inclusion of the stabilizer and by `r ↦ r • [x]`, followed by the identification of
`H_q(G, C_p(X))` with the term of the first page. -/
lemma spectralSequenceFirstPageXIso_inv {p : ℕ} [IsMultiplyPretransitive G X (p + 1)]
    (x : Fin (p + 1) ↪ X) (e : stabilizer G x ≃* H) (q : ℕ) :
    (spectralSequenceFirstPageXIso (k := k) x e q).inv =
      groupHomology.map (e.symm : H →* stabilizer G x) (Rep.isIntertwiningMap_trivial k _).toRes q ≫
        groupHomology.map (stabilizer G x).subtype (stabilizerSingleHom k G x) q ≫
          (groupHomology.functor k G q).map (eqToHom (configurationComplex_X k G X p).symm) ≫
            (groupHyperhomologySpectralSequenceFirstPageXIso _ p q).inv := by
  simp only [spectralSequenceFirstPageXIso, Iso.trans_inv, Category.assoc, Functor.mapIso_inv,
    eqToIso.inv, groupHomology.ofMulActionStabilizerEquivIso_inv]

/-- The map induced on homology by the differential of the complex of ordered configurations is the
alternating sum of the maps induced by the faces. -/
private lemma homologyDifferential_eq_sum (n q : ℕ) :
    homologyDifferential k G X n q =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • groupHomology.map (MonoidHom.id G)
          ((configurationFace G X i).toRepRes (φ := MonoidHom.id G) :
            Rep.ofMulAction k G (Fin (n + 1) ↪ X) ⟶ Rep.ofMulAction k G (Fin n ↪ X)) q := by
  rw [homologyDifferential, configurationDifferential_def, ← groupHomology.functor_map,
    Functor.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Functor.map_zsmul _

/-- The map of permutation representations induced by a face, on a basis vector. -/
private lemma toRepRes_configurationFace_hom_single {n : ℕ} (i : Fin (n + 1))
    (x : Fin (n + 1) ↪ X) :
    (dsimp% only ((((configurationFace G X i).toRepRes (φ := MonoidHom.id G) :
          Rep.ofMulAction k G (Fin (n + 1) ↪ X) ⟶ Rep.ofMulAction k G (Fin n ↪ X))).hom
        (MonoidAlgebra.single x 1))) = MonoidAlgebra.single (configurationFace G X i x) 1 :=
  MulActionHom.toRepRes_hom_single _ x 1

/-- The map between the homology of the stabilizers of a word `x` and of a word `y` which
corresponds to a face, when that face of `x` is `g • y`. -/
private lemma inv_comp_map_configurationFace_comp_hom {n : ℕ} [IsMultiplyPretransitive G X n]
    [IsMultiplyPretransitive G X (n + 1)] {x : Fin (n + 1) ↪ X} {y : Fin n ↪ X}
    (e : stabilizer G x ≃* H) (f : stabilizer G y ≃* K) {i : Fin (n + 1)} {g : G} {φ : H →* K}
    (hg : configurationFace G X i x = g • y)
    (hφ : ∀ h, (f.symm (φ h) : G) = g⁻¹ * e.symm h * g) (q : ℕ) :
    (groupHomology.ofMulActionStabilizerEquivIso (k := k) x e q).inv ≫
      groupHomology.map (MonoidHom.id G) ((configurationFace G X i).toRepRes (φ := MonoidHom.id G) :
          Rep.ofMulAction k G (Fin (n + 1) ↪ X) ⟶ Rep.ofMulAction k G (Fin n ↪ X)) q ≫
        (groupHomology.ofMulActionStabilizerEquivIso y f q).hom =
      groupHomology.map φ (Rep.isIntertwiningMap_trivial k φ).toRes q := by
  have hF := toRepRes_configurationFace_hom_single (k := k) (G := G) i x
  rw [hg] at hF
  exact groupHomology.ofMulActionStabilizerEquivIso_inv_comp_map_comp_hom _ e f g φ hF hφ q

/-- **The differential of the complex of ordered configurations on the homology of stabilizers.**
Let `x` and `y` be words of lengths `n + 1` and `n`, with stabilizers identified with `H` and `K`.
If the `i`-th face of `x` is `gᵢ • y`, and `φᵢ : H →* K` is the homomorphism which
`s ↦ gᵢ⁻¹ s gᵢ` becomes under the identifications, then the map
`H_q(G, C_n(X)) ⟶ H_q(G, C_(n-1)(X))` induced by the differential is `∑ᵢ (-1)ⁱ (φᵢ)_*` under
Shapiro's isomorphisms with `H_q(H, k)` and `H_q(K, k)`. -/
theorem ofMulActionStabilizerEquivIso_inv_comp_homologyDifferential_comp_hom {n : ℕ}
    [IsMultiplyPretransitive G X n] [IsMultiplyPretransitive G X (n + 1)] {x : Fin (n + 1) ↪ X}
    {y : Fin n ↪ X} (e : stabilizer G x ≃* H) (f : stabilizer G y ≃* K) (g : Fin (n + 1) → G)
    (φ : Fin (n + 1) → H →* K) (hg : ∀ i, configurationFace G X i x = g i • y)
    (hφ : ∀ i h, (f.symm (φ i h) : G) = (g i)⁻¹ * e.symm h * g i) (q : ℕ) :
    (groupHomology.ofMulActionStabilizerEquivIso x e q).inv ≫
      homologyDifferential k G X n q ≫
        (groupHomology.ofMulActionStabilizerEquivIso y f q).hom =
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
      groupHomology.map (φ i) (Rep.isIntertwiningMap_trivial k (φ i)).toRes q := by
  rw [homologyDifferential_eq_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg _ (inv_comp_map_configurationFace_comp_hom e f (hg i) (hφ i) q)

/-- **The first differential of the spectral sequence of the complex of ordered configurations.**
Let `x` and `y` be words of lengths `p + 2` and `p + 1`, with stabilizers identified with `H` and
`K`. Then the differential `E¹_(p+1,q) ⟶ E¹_(p,q)` is `(-1)^q` times the map
`H_q(G, C_(p+1)(X)) ⟶ H_q(G, C_p(X))` induced by the differential of the complex, read through
Shapiro's isomorphisms. That map is computed in
`ofMulActionStabilizerEquivIso_inv_comp_homologyDifferential_comp_hom`. -/
theorem spectralSequence_page_two_d {p : ℕ} [IsMultiplyPretransitive G X (p + 1)]
    [IsMultiplyPretransitive G X (p + 1 + 1)] (x : Fin (p + 1 + 1) ↪ X) (y : Fin (p + 1) ↪ X)
    (e : stabilizer G x ≃* H) (f : stabilizer G y ≃* K) (q : ℕ) :
    (spectralSequenceFirstPageXIso x e q).inv ≫
      ((configurationComplex k G X).groupHyperhomologySpectralSequence.page 2).d
        (-(q : ℤ) - 2 * ((p + 1 : ℕ) : ℤ), (p + 1 : ℕ)) (-(q : ℤ) - 2 * p, p) ≫
      (spectralSequenceFirstPageXIso y f q).hom =
    ((-1 : ℤ) ^ q) • (groupHomology.ofMulActionStabilizerEquivIso x e q).inv ≫
      homologyDifferential k G X (p + 1) q ≫
        (groupHomology.ofMulActionStabilizerEquivIso y f q).hom := by
  have hd := (configurationComplex k G X).groupHyperhomologySpectralSequence_page_two_d_of_iso
    (eqToIso (configurationComplex_X k G X (p + 1))) (eqToIso (configurationComplex_X k G X p))
    (configurationDifferential k G X (p + 1)) (by simp [configurationComplex_d]) q
  rw [spectralSequenceFirstPageXIso, spectralSequenceFirstPageXIso, ← Iso.trans_assoc,
    ← Iso.trans_assoc, Iso.trans_inv, Iso.trans_hom, Category.assoc, reassoc_of% hd,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]

end FirstPage

section Naturality

variable {k G X} {H : Type u} [Group H] {Y : Type u} [MulAction H Y] {φ : G →* H}

/-- The map induced on homology by a term of the chain map of an equivariant injection `f` is the
map induced by `f` on words, up to the identifications of the terms. -/
lemma groupHomologyMap_configurationComplex_map_f (f : X →ₑ[φ] Y) (hf : Function.Injective f)
    (p n : ℕ) :
    groupHomology.map φ ((configurationComplex.map k f hf).f p) n =
      eqToHom (congrArg (groupHomology · n) (configurationComplex_X k G X p)) ≫
        groupHomology.map φ (configurationMap k (p + 1) f hf) n ≫
          eqToHom (congrArg (groupHomology · n) (configurationComplex_X k H Y p).symm) := by
  have h {A A' : Rep k G} {B B' : Rep k H} (hA : A = A') (hB : B' = B) (F : A' ⟶ Rep.res φ B') :
      groupHomology.map φ (eqToHom hA ≫ F ≫ eqToHom (congrArg (Rep.res φ) hB)) n =
        eqToHom (congrArg (groupHomology · n) hA) ≫ groupHomology.map φ F n ≫
          eqToHom (congrArg (groupHomology · n) hB) := by
    subst hA hB
    simp
  rw [map_f]
  exact h _ (configurationComplex_X k H Y p).symm _

/-- The augmentation `H_n(G; C_*(X)) ⟶ H_n(G, k)` is natural for a group homomorphism `φ : G →* H`
and an injection `f : X → Y` equivariant along `φ`. -/
@[reassoc]
lemma groupHyperhomologyMap_comp_groupHyperhomologyAugmentation (f : X →ₑ[φ] Y)
    (hf : Function.Injective f) (n : ℕ) :
    φ.groupHyperhomologyMap (configurationComplex.map k f hf) n ≫
        groupHyperhomologyAugmentation k H Y n =
      groupHyperhomologyAugmentation k G X n ≫
        groupHomology.map φ (𝟙 (Rep.trivial k G k)) n := by
  have h : configurationComplex.map k f hf ≫
      ((Rep.resFunctor φ).mapHomologicalComplex _).map (εToSingle₀ k H Y) =
        εToSingle₀ k G X ≫ (single _ (ComplexShape.down ℕ) 0).map (𝟙 (Rep.trivial k G k)) ≫
          (singleMapHomologicalComplex (Rep.resFunctor φ) _ 0).inv.app (Rep.trivial k H k) :=
    calc
      _ = εToSingle₀ k G X ≫
          (singleMapHomologicalComplex (Rep.resFunctor φ) _ 0).inv.app (Rep.trivial k H k) :=
        (Iso.eq_comp_inv ((singleMapHomologicalComplex (Rep.resFunctor φ) _ 0).app _)).2
          (by simpa using map_comp_εToSingle₀ f hf)
      _ = _ := by
        rw [CategoryTheory.Functor.map_id]
        -- The trivial representation of `G` is by definition the restriction of that of `H`.
        exact congrArg _ (Category.id_comp _).symm
  rw [groupHyperhomologyAugmentation_def, groupHyperhomologyAugmentation_def,
    MonoidHom.groupHyperhomologyMap_comp_groupHyperhomologyFunctor_map_assoc, h,
    ← MonoidHom.groupHyperhomologyFunctor_map_comp_groupHyperhomologyMap, Category.assoc,
    Category.assoc]
  exact congrArg _ (Rep.groupHyperhomologySingleIso_hom_naturality (B := Rep.trivial k H k) φ
    (𝟙 (Rep.trivial k G k)) n)

/-- **Naturality of the map `H_n(G, k) ⟶ H_n(C_*(X)_G)`** for a group homomorphism `φ : G →* H` and
an injection `f : X → Y` equivariant along `φ`. -/
@[reassoc]
lemma groupHomologyMap_comp_groupHomologyToCoinvariants [Infinite X] [Infinite Y] (f : X →ₑ[φ] Y)
    (hf : Function.Injective f) (n : ℕ) :
    groupHomology.map φ (𝟙 (Rep.trivial k G k)) n ≫ groupHomologyToCoinvariants k H Y n =
      groupHomologyToCoinvariants k G X n ≫
        homologyMap (φ.coinvariantsMap (configurationComplex.map k f hf)) n := by
  rw [← cancel_epi (groupHyperhomologyAugmentation k G X n),
    ← groupHyperhomologyMap_comp_groupHyperhomologyAugmentation_assoc f hf,
    groupHyperhomologyAugmentation_comp_groupHomologyToCoinvariants,
    groupHyperhomologyAugmentation_comp_groupHomologyToCoinvariants_assoc,
    MonoidHom.groupHyperhomologyMap_comp_groupHyperhomologyToCoinvariants]

end Naturality

end TauCeti.configurationComplex

namespace TauCeti.groupHomology

open _root_.groupHomology

/-- The map on chains induced by the differential of the complex of ordered configurations sends
`(g₀, …, gₙ) ⊗ [x]` to the alternating sum of the chains `(g₀, …, gₙ) ⊗ [∂ᵢ x]`. -/
theorem chainsMap_configurationDifferential_homogeneousChain {k G X : Type u} [CommRing k]
    [Group G] [MulAction G X] {m n : ℕ}
    (g : Fin (n + 1) → G) (x : Fin (m + 1) ↪ X) (r : k) :
    (chainsMap (MonoidHom.id G) (configurationDifferential k G X m)).f n
        (homogeneousChain (Rep.ofMulAction k G _) g (MonoidAlgebra.single x r)) =
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) •
        homogeneousChain (Rep.ofMulAction k G _) g
          (MonoidAlgebra.single (configurationFace G X i x) r) := by
  rw [chainsMap_f_homogeneousChain, configurationDifferential_single, map_sum]
  simp only [map_zsmul, MonoidHom.coe_id, Function.id_comp]

end TauCeti.groupHomology
