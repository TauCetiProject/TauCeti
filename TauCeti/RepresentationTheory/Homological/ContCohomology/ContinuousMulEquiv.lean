/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import TauCeti.RepresentationTheory.Continuous.TopRep.Res
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Continuous cohomology along an isomorphism of topological groups

For an isomorphism of topological groups `e : H ≃ₜ* G` and a topological representation `X` of
`G`, the compatible pair `(e, 𝟙)` induces an isomorphism

```text
Hⁿ(G, X) ≅ Hⁿ(H, Res_e X),
```

whose inverse is the compatible pair `(e⁻¹, 𝟙)`: restricting along `e` and then along `e⁻¹` gives
back `X` (`TopRep.res_symm_res`). This is how a cohomology group computed for one model of a
profinite group, such as an open subgroup of an absolute Galois group, is read for another, such as
the absolute Galois group of the corresponding finite extension.

## Main definitions

* `ContinuousMulEquiv.continuousCohomologyIso`: the isomorphism `Hⁿ(G, X) ≅ Hⁿ(H, Res_e X)`.

## Main results

* `ContinuousMulEquiv.continuousCohomologyIso_hom`,
  `ContinuousMulEquiv.continuousCohomologyIso_inv`: it is the map of the compatible pair
  `(e, 𝟙)`, with inverse that of `(e⁻¹, 𝟙)`.
* `ContinuousMulEquiv.natCard_continuousCohomology_res`: the two cohomology groups have the same
  cardinality.
* `TauCeti.ContinuousCohomology.resLE_comp_continuousCohomologyIso_hom`: for subgroups `T ≤ S`, the
  restriction to `T` as a subgroup of `S` is the restriction to `T` followed by the isomorphism for
  `T.subgroupOf S ≃ₜ* T`. So a class vanishes on the one exactly when it vanishes on the other
  (`TauCeti.ContinuousCohomology.res_subgroupOf_eq_zero_iff`).
* `TauCeti.ContinuousCohomology.resMap_eq_zero_iff_res_range_eq_zero`: an injective continuous
  homomorphism `φ : H → G` from a compact group to a Hausdorff group is an isomorphism of
  topological groups onto its image, so a class vanishes along `φ` exactly when it vanishes on the
  subgroup `φ(H)`. This is how restriction to the absolute Galois group of a finite extension is
  read as restriction to an open subgroup.
-/

public section

open CategoryTheory

namespace ContinuousMulEquiv

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- **Continuous cohomology along an isomorphism of topological groups.** For `e : H ≃ₜ* G`, the
compatible pair `(e, 𝟙)` induces `Hⁿ(G, X) ≅ Hⁿ(H, Res_e X)`, with inverse the compatible pair of
`e⁻¹` and the identity of `X`. -/
noncomputable def continuousCohomologyIso (e : H ≃ₜ* G) (X : TopRep R G) (n : ℕ) :
    continuousCohomology n X ≅
      continuousCohomology n (TopRep.res (e.toContinuousMonoidHom : H →* G) X) where
  hom := ContinuousCohomology.resMap e.toContinuousMonoidHom (𝟙 _) n
  inv := ContinuousCohomology.resMap e.symm.toContinuousMonoidHom
    (eqToHom (TopRep.res_symm_res e.toMulEquiv X)) n
  hom_inv_id := by
    refine (ContinuousCohomology.resMap_comp _ _ _ _ n).symm.trans
      ((TauCeti.ContinuousCohomology.map_congr
        (ContinuousMonoidHom.ext e.apply_symm_apply) ?_ n).trans
          (ContinuousCohomology.resMap_id _ n))
    exact (heq_of_eq ((congrArg (· ≫ eqToHom _) ((TopRep.resFunctor _).map_id _)).trans
      (Category.id_comp _))).trans (eqToHom_heq_id_cod _ _ _)
  inv_hom_id := by
    refine (ContinuousCohomology.resMap_comp _ _ _ _ n).symm.trans
      ((TauCeti.ContinuousCohomology.map_congr
        (ContinuousMonoidHom.ext e.symm_apply_apply) ?_ n).trans
          (ContinuousCohomology.resMap_id _ n))
    exact (heq_of_eq ((Category.comp_id _).trans (eqToHom_map _ _))).trans
      (eqToHom_heq_id_cod _ _ _)

/-- `continuousCohomologyIso` is the map of the compatible pair `(e, 𝟙)`. -/
@[simp]
theorem continuousCohomologyIso_hom (e : H ≃ₜ* G) (X : TopRep R G) (n : ℕ) :
    (e.continuousCohomologyIso X n).hom =
      ContinuousCohomology.resMap e.toContinuousMonoidHom (𝟙 _) n :=
  (rfl)

/-- The inverse of `continuousCohomologyIso` is the map of the compatible pair `(e⁻¹, 𝟙)`, the
identity being transported along `TopRep.res_symm_res`. -/
@[simp]
theorem continuousCohomologyIso_inv (e : H ≃ₜ* G) (X : TopRep R G) (n : ℕ) :
    (e.continuousCohomologyIso X n).inv =
      ContinuousCohomology.resMap e.symm.toContinuousMonoidHom
        (eqToHom (TopRep.res_symm_res e.toMulEquiv X)) n :=
  (rfl)

/-- Restriction along an isomorphism of topological groups does not change the cardinality of
continuous cohomology. -/
theorem natCard_continuousCohomology_res (e : H ≃ₜ* G) (X : TopRep R G) (n : ℕ) :
    Nat.card (continuousCohomology n (TopRep.res (e.toContinuousMonoidHom : H →* G) X)) =
      Nat.card (continuousCohomology n X) :=
  (Nat.card_congr (e.continuousCohomologyIso X n).toContinuousLinearEquiv.toEquiv).symm

end ContinuousMulEquiv

namespace TauCeti.ContinuousCohomology

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- For subgroups `T ≤ S` of `G`, the restriction from `S` to `T`, followed by the isomorphism of
the cohomology of `T` with that of `T` as a subgroup of `S`, is the restriction to that subgroup. -/
theorem resLE_comp_continuousCohomologyIso_hom {S T : Subgroup G} (hTS : T ≤ S) (X : TopRep R G)
    (n : ℕ) :
    resLE hTS X n ≫ ((Subgroup.subgroupOfContinuousMulEquivOfLe hTS).continuousCohomologyIso
        (TopRep.res (T.subtype : T →* G) X) n).hom =
      res (T.subgroupOf S) (TopRep.res (S.subtype : S →* G) X) n := by
  have h : (ContinuousMonoidHom.subgroupInclusion hTS).comp
      (Subgroup.subgroupOfContinuousMulEquivOfLe hTS).toContinuousMonoidHom =
        ContinuousMonoidHom.subgroupSubtype (T.subgroupOf S) :=
    ContinuousMonoidHom.ext fun _ ↦ rfl
  rw [ContinuousMulEquiv.continuousCohomologyIso_hom, res_def, resLE_def]
  refine (_root_.ContinuousCohomology.resMap_comp (X := TopRep.res (S.subtype : S →* G) X)
    (ContinuousMonoidHom.subgroupInclusion hTS)
    (Subgroup.subgroupOfContinuousMulEquivOfLe hTS).toContinuousMonoidHom (𝟙 _) (𝟙 _)
    n).symm.trans ?_
  -- Both coefficient maps are the identity of the module of `X`.
  exact map_congr_of_hom_apply h _ _ (fun _ ↦ rfl) n

/-- For subgroups `T ≤ S` of `G`, a class of `Hⁿ(S, X)` vanishes on `T` exactly when it vanishes on
`T` as a subgroup of `S`. -/
theorem res_subgroupOf_eq_zero_iff {S T : Subgroup G} (hTS : T ≤ S) {X : TopRep R G} {n : ℕ}
    {x : continuousCohomology n (TopRep.res (S.subtype : S →* G) X)} :
    (res (T.subgroupOf S) (TopRep.res (S.subtype : S →* G) X) n).hom x = 0 ↔
      (resLE hTS X n).hom x = 0 := by
  rw [← resLE_comp_continuousCohomologyIso_hom hTS]
  exact ((Subgroup.subgroupOfContinuousMulEquivOfLe hTS).continuousCohomologyIso
    (TopRep.res (T.subtype : T →* G) X) n).toContinuousLinearEquiv.map_eq_zero_iff

/-- **Restriction along an embedding is restriction to its image.** Let `φ : H →ₜ* G` be an
injective continuous homomorphism from a compact group to a Hausdorff group. A class of `Hⁿ(G, X)`
vanishes along `φ` exactly when it vanishes on the subgroup `φ(H)` of `G`: `φ` is an isomorphism of
topological groups onto its image, as a continuous bijection from a compact space to a Hausdorff
space. -/
theorem resMap_eq_zero_iff_res_range_eq_zero {H : Type v} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space G] {φ : H →ₜ* G}
    (hφ : Function.Injective φ) {X : TopRep R G} {n : ℕ} {x : continuousCohomology n X} :
    (_root_.ContinuousCohomology.resMap φ (𝟙 _) n).hom x = 0 ↔
      (res (φ : H →* G).range X n).hom x = 0 := by
  -- `φ` is an isomorphism `e` of topological groups onto its image `S`, followed by the inclusion
  obtain ⟨S, hS, e, h⟩ : ∃ S : Subgroup G, (φ : H →* G).range = S ∧
      ∃ e : H ≃ₜ* S, (ContinuousMonoidHom.subgroupSubtype S).comp e.toContinuousMonoidHom = φ :=
    ⟨_, rfl, φ.equivRangeOfIsEmbedding (φ.continuous.isClosedEmbedding hφ).isEmbedding,
      ContinuousMonoidHom.ext fun y ↦
        congrArg Subtype.val (φ.equivRangeOfIsEmbedding_apply _ y)⟩
  rw [hS]
  clear hS
  subst h
  -- restriction along `φ` is restriction to the image followed by the isomorphism along `e`
  have hcomp : res S X n ≫ (e.continuousCohomologyIso (TopRep.res (S.subtype : S →* G) X) n).hom =
      _root_.ContinuousCohomology.resMap
        ((ContinuousMonoidHom.subgroupSubtype S).comp e.toContinuousMonoidHom) (𝟙 _) n := by
    rw [ContinuousMulEquiv.continuousCohomologyIso_hom, res_def]
    refine (_root_.ContinuousCohomology.resMap_comp (X := X)
      (ContinuousMonoidHom.subgroupSubtype S) e.toContinuousMonoidHom (𝟙 _) (𝟙 _)
      n).symm.trans ?_
    -- Both coefficient maps are the identity of the module of `X`.
    exact map_congr_of_hom_apply rfl _ _ (fun _ ↦ rfl) n
  -- The two cohomology groups of `H` agree only by unfolding `TopRep.res`, so the evaluated
  -- composite is read off by `congrArg` rather than by rewriting with
  -- `ConcreteCategory.comp_apply`.
  have hx : (e.continuousCohomologyIso _ n).hom.hom ((res S X n).hom x) =
      (_root_.ContinuousCohomology.resMap
        ((ContinuousMonoidHom.subgroupSubtype S).comp e.toContinuousMonoidHom) (𝟙 _) n).hom x :=
    congrArg (fun f ↦ f.hom x) hcomp
  rw [← hx]
  exact (e.continuousCohomologyIso _ n).toContinuousLinearEquiv.map_eq_zero_iff

end TauCeti.ContinuousCohomology
