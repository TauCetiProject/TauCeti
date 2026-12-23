/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.ConfigurationComplex
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Coinvariants
import TauCeti.Algebra.Homology.Single.Cokernel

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

## Main definitions

* `TauCeti.configurationComplex.groupHyperhomologyAugmentation`: the map
  `H_n(G; C_*(X)) ⟶ H_n(G, k)`.
* `TauCeti.configurationComplex.groupHomologyToCoinvariants`: for infinite `X`, the map
  `H_n(G, k) ⟶ H_n(C_*(X)_G)`.
* `TauCeti.configurationComplex.homologyZeroCoinvariantsAugmentation`: the augmentation
  `H_0(C_*(X)_G) ⟶ k_G`.

## Main results

* `TauCeti.configurationComplex.isIso_groupHyperhomologyAugmentation`: for infinite `X`,
  `H_n(G; C_*(X)) ≅ H_n(G, k)`.
* `TauCeti.configurationComplex.groupHyperhomologyMap_comp_groupHyperhomologyAugmentation` and
  `TauCeti.configurationComplex.groupHomologyMap_comp_groupHomologyToCoinvariants`: naturality.
* `groupHomologyToCoinvariants_zero_comp_homologyZeroCoinvariantsAugmentation` and
  `isIso_groupHomologyToCoinvariants_zero`, in the namespace `TauCeti.configurationComplex`: the
  map in degree `0`.
* `TauCeti.configurationComplex.homologyZeroCoinvariantsAugmentation_apply`: for nonempty `X`, the
  augmentation `H_0(C_*(X)_G) ⟶ k_G` is the isomorphism
  `TauCeti.configurationComplex.coinvariantsHomologyZeroEquiv` with `k` followed by `k → k_G`.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Definition VI.5.5, Lemma VI.5.5.1 and Corollary VI.5.5.2.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace TauCeti.configurationComplex

variable (k : Type u) [CommRing k] (G : Type u) [Group G] (X : Type u) [MulAction G X]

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
    groupHomology (Rep.trivial k G k) n ⟶
      (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj
        (configurationComplex k G X)).homology n :=
  inv (groupHyperhomologyAugmentation k G X n) ≫
    (configurationComplex k G X).groupHyperhomologyToCoinvariants n

/-- The map `H_n(G, k) ⟶ H_n(C_*(X)_G)` is the map from hyperhomology to coinvariants, read through
the augmentation. -/
@[reassoc (attr := simp)]
lemma groupHyperhomologyAugmentation_comp_groupHomologyToCoinvariants [Infinite X] (n : ℕ) :
    groupHyperhomologyAugmentation k G X n ≫ groupHomologyToCoinvariants k G X n =
      (configurationComplex k G X).groupHyperhomologyToCoinvariants n := by
  rw [groupHomologyToCoinvariants, IsIso.hom_inv_id_assoc]

/-- The augmentation `H_0(C_*(X)_G) ⟶ k_G`, sending the class of a point to the class of `1`. -/
def homologyZeroCoinvariantsAugmentation :
    (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj
        (configurationComplex k G X)).homology 0 ⟶
      (Rep.coinvariantsFunctor k G).obj (Rep.trivial k G k) :=
  homologyMap (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).map (εToSingle₀ k G X)) 0 ≫
    homologyMap ((singleMapHomologicalComplex (Rep.coinvariantsFunctor k G) _ 0).hom.app
      (Rep.trivial k G k)) 0 ≫ (singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom

/-- The augmentation of `H_0(C_*(X)_G)` is induced by the augmentation of the permutation
representation on the words of length `1`, which sends every word to `1`. -/
lemma pOpcycles_comp_homologyZeroCoinvariantsAugmentation :
    (((Rep.coinvariantsFunctor k G).mapHomologicalComplex _).obj
        (configurationComplex k G X)).pOpcycles 0 ≫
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
    have hπ (K : ChainComplex (ModuleCat k) ℕ) {M : ModuleCat k} (f : K.homology 0 ⟶ M) :
        K.homologyπ 0 ≫ f = K.iCycles 0 ≫ K.pOpcycles 0 ≫ K.isoHomologyι₀.inv ≫ f := by
      rw [← homology_π_ι_assoc]
      simp
    exact (hπ _ _).trans
      (congrArg _ (pOpcycles_comp_homologyZeroCoinvariantsAugmentation k G X))
  have hw : ((Rep.coinvariantsFunctor k G).map (eqToHom (configurationComplex_X k G X 0) ≫
      permutationAugmentation k G (Fin 1 ↪ X))).hom =
      Representation.Coinvariants.mk (Rep.trivial k G k).ρ ∘ₗ
        coinvariantsDesc G (fun _ ↦ (1 : k)) (fun _ _ ↦ rfl) := by
    refine coinvariants_X_hom_ext fun w ↦ ?_
    rw [LinearMap.comp_apply, coinvariantsDesc_coinvariantsWord, coinvariantsWord_def,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Rep.coinvariantsFunctor_map_hom,
      Representation.Coinvariants.map_mk]
    exact congrArg _ ((permutationAugmentation_apply k G _ _).trans
      (by rw [← MonoidAlgebra.basis_apply, Module.Basis.sumCoords_self_apply]))
  rw [coinvariantsHomologyZeroEquiv_moduleCatKerHomologyClass, moduleCatKerHomologyClass_apply,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, h, ModuleCat.hom_comp, hw, LinearMap.comp_apply,
    LinearMap.comp_apply, iCycles_moduleCatCyclesMk]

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

section Naturality

variable {k G X} {H : Type u} [Group H] {Y : Type u} [MulAction H Y] {φ : G →* H}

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
