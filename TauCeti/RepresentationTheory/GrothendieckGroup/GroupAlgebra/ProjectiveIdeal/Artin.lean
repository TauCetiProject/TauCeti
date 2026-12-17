/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.ProjectiveCover
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.ProjectiveIdeal.Basic

import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.ProjectiveIdeal.Induction
import TauCeti.RepresentationTheory.Induction.Artin.Spanning

/-!
# Artin annihilation of the Cartan cokernel and injectivity of the Cartan map

For a field `k` of arbitrary characteristic and a finite group `G`, this module proves that the
Cartan homomorphism `TauCeti.cartanMap k[G] : K₀(proj k[G]) →+ G₀(k[G])` is injective
(`TauCeti.cartanMap_groupAlgebra_injective`).

The argument runs through the Cartan ideal `TauCeti.cartanIdealK0 k G`. When `|G|` is invertible
in `k`, `k[G]` is semisimple and `cartanMap k[G]` is bijective
(`TauCeti.cartanMap_bijective_of_isSemisimpleRing`); hence induction from a subgroup of
order invertible in `k` lands in the Cartan ideal, because induction commutes with the Cartan map.
Modular Artin induction then gives `Nat.card G • 1 ∈ cartanIdealK0 k G` over every field, so
`|G|` annihilates the cokernel of `cartanMap k[G]`. In matrix terms, the Cartan matrix `C` satisfies
`C * M = |G| • 1` for some integer matrix `M`, so `det C` divides a power of `|G|` and is nonzero;
then `M * C = |G| • 1` as well, which forces `cartanMap k[G]` to be injective.

This file is ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/ProjectiveIdeal/Artin.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license (its first section only).

## Main declarations

- `TauCeti.cartanIdealK0_eq_top_of_neZero_natCard`,
  `Subgroup.indK0_mem_cartanIdealK0_of_neZero_natCard`,
  `TauCeti.natCard_nsmul_one_mem_cartanIdealK0`, `TauCeti.natCard_nsmul_mem_range_cartanMap`
- `TauCeti.det_cartanMatrix_dvd_natCard_pow`, `TauCeti.det_cartanMatrix_ne_zero`,
  `TauCeti.cartanMap_groupAlgebra_injective`
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u v

section ArtinAnnihilationAndInjectivity

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- When `|G|` is nonzero in `k`, the Cartan ideal fills all of `G₀(k[G])`. -/
@[simp, grind =]
theorem cartanIdealK0_eq_top_of_neZero_natCard [NeZero (Nat.card G : k)] :
    cartanIdealK0 k G = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr <| mem_cartanIdealK0_iff.mpr <|
    (cartanMap_bijective_of_isSemisimpleRing k[G]).surjective 1

/-- **Induction from a subgroup of coprime order lands in the Cartan ideal**: over any field `k`,
if `D ≤ G` satisfies `[NeZero (Nat.card D : k)]`, then `indK0 k D y ∈ cartanIdealK0 k G` for all
`y : G₀(k[D])`. -/
theorem _root_.Subgroup.indK0_mem_cartanIdealK0_of_neZero_natCard (D : Subgroup G)
    [NeZero (Nat.card D : k)]
    (y : ExactK0.{u} (finiteModulesExactStructure k[D])) :
    indK0 k D y ∈ cartanIdealK0 k G := by
  rw [mem_cartanIdealK0_iff]
  obtain ⟨w, rfl⟩ := (cartanMap_bijective_of_isSemisimpleRing k[D]).2 y
  exact ⟨projIndK0 k D w, cartanMap_projIndK0 k D w⟩

/-- **Artin annihilation of the identity in `coker(cartanMap k[G])`**: over every field `k` of
arbitrary characteristic, `Nat.card G • 1` belongs to `cartanIdealK0 k G`. -/
theorem natCard_nsmul_one_mem_cartanIdealK0 :
    Nat.card G • (1 : ExactK0.{u} (finiteModulesExactStructure k[G])) ∈ cartanIdealK0 k G := by
  obtain ⟨a, ha⟩ := exists_linearCombination_indK0_resK0_eq_natCard_nsmul (k := k) (G := G)
    (ringChar k)
  rw [← ha 1, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem (cartanIdealK0 k G) fun D _ ↦ ?_
  have : NeZero (Nat.card D.val : k) :=
    ⟨(CharP.cast_eq_zero_iff k (ringChar k) (Nat.card D.val)).not.mpr D.property.2⟩
  exact (cartanIdealK0 k G).toAddSubgroup.zsmul_mem
    (Subgroup.indK0_mem_cartanIdealK0_of_neZero_natCard D.val _) (a D)

/-- **Characteristic-free `|G|`-annihilation of `coker(cartanMap k[G])`**: over every field `k`
and for every virtual class `x : G₀(k[G])`, `Nat.card G • x` lies in `(cartanMap k[G]).range`. -/
theorem natCard_nsmul_mem_range_cartanMap (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    Nat.card G • x ∈ (cartanMap k[G]).range := by
  rw [← mem_cartanIdealK0_iff]
  have hx : Nat.card G • x = x * (Nat.card G • 1) := by rw [mul_smul_comm, mul_one]
  rw [hx]
  exact (cartanIdealK0 k G).mul_mem_left x natCard_nsmul_one_mem_cartanIdealK0

/-- Auxiliary construction for the Cartan-determinant arguments: for any `ℤ`-basis `bS` of
`G₀(k[G])` there is an integer linear map `L` from `G₀(k[G])` to `K₀(proj k[G])` whose composite
with the Cartan homomorphism is `|G| • id`, since `|G|` annihilates the cokernel of the Cartan
map (every `|G| • x` lies in the range of the Cartan map). -/
private theorem exists_cartanMap_comp_linearMap_eq_smul_id {I : Type v}
    (bS : Module.Basis I ℤ (ExactK0.{u} (finiteModulesExactStructure k[G]))) :
    ∃ L : (ExactK0.{u} (finiteModulesExactStructure k[G])) →ₗ[ℤ]
        ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]),
      (cartanMap k[G]).toIntLinearMap.comp L = (Nat.card G : ℤ) • LinearMap.id := by
  choose u hu using fun j : I ↦ natCard_nsmul_mem_range_cartanMap (k := k) (G := G) (bS j)
  exact ⟨bS.constr ℤ u, bS.ext fun j ↦ by simp [hu j]⟩

/-- **Cartan determinant divisibility for finite group algebras**: over every field `k`, for any
exhaustive pairwise-nonisomorphic families of indecomposable projectives `P` and simples `S` of
`k[G]` indexed by `I`, `det C` divides `|G| ^ |I|` in `ℤ`. -/
theorem det_cartanMatrix_dvd_natCard_pow {I : Type v} [Fintype I]
    [DecidableEq I]
    (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) :
    letI : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ∣
      (Nat.card G : ℤ) ^ Fintype.card I := by
  let : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  -- The conclusion's `cartanMatrix` is elaborated under the statement-local `letI`
  -- instance, which is this same term `IsArtinianRing.of_finite k k[G]`; the `change`
  -- restates the goal under the locally installed instance so that the `cartanMatrix`
  -- terms below (and the divisibility witness `hdvd` in the companion proof) refer to
  -- one and the same instance.
  change (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ∣
    (Nat.card G : ℤ) ^ Fintype.card I
  let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  obtain ⟨L, hCL⟩ := exists_cartanMap_comp_linearMap_eq_smul_id bS
  have hmat := congrArg (LinearMap.toMatrix bS bS) hCL
  rw [LinearMap.toMatrix_comp bS bP bS, ← cartanMatrix_eq_toMatrix, map_smul,
    LinearMap.toMatrix_id] at hmat
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  exact ⟨(LinearMap.toMatrix bS bP L).det, hdet.symm⟩

/-- **Nonvanishing of the Cartan determinant of a finite group algebra** over every field `k`. -/
theorem det_cartanMatrix_ne_zero {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) :
    letI : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  let : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  -- As in `det_cartanMatrix_dvd_natCard_pow`: the `change` restates the goal, whose
  -- `cartanMatrix` was elaborated under the statement-local `letI`, under the locally
  -- installed instance of the same term, so the appeal to
  -- `det_cartanMatrix_dvd_natCard_pow` below typechecks against a single instance.
  change (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0
  intro hzero
  have hdvd : (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ∣
      (Nat.card G : ℤ) ^ Fintype.card I :=
    det_cartanMatrix_dvd_natCard_pow P S hind hPnoniso hPexhaustive hSnoniso
      hSexhaustive
  rw [hzero, zero_dvd_iff] at hdvd
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hdvd

/-- **Unconditional injectivity of the Cartan map of a finite group algebra**: over every field `k`
(of arbitrary characteristic `0` or `p`), `cartanMap k[G] : K₀(proj k[G]) →+ G₀(k[G])` is
injective. -/
theorem cartanMap_groupAlgebra_injective : Function.Injective (cartanMap k[G]) := by
  let : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  obtain ⟨n, P, S, hS, _π, _hπ, hind, hPnoniso, hPexhaustive, hSnoniso, hSexhaustive⟩ :=
    exists_exhaustiveProjectiveSimpleSystem k[G]
  let : ∀ i, IsSimpleModule k[G] (S i) := hS
  let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  have hCdet : (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 :=
    det_cartanMatrix_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  rw [← AddMonoidHom.ker_eq_bot_iff]
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun v hv ↦ ?_
  have hCv : cartanMap k[G] v = 0 := AddMonoidHom.mem_ker.mp hv
  have hmat : (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).mulVec
      (bP.repr v) = 0 := by
    rw [cartanMatrix_eq_toMatrix, LinearMap.toMatrix_mulVec_repr,
      AddMonoidHom.coe_toIntLinearMap, hCv, map_zero, FunLike.coe_zero]
  have hrepr : (bP.repr v : Fin n → ℤ) = (0 : Fin n →₀ ℤ) :=
    Matrix.mulVec_injective_of_det_ne_zero hCdet (hmat.trans (Matrix.mulVec_zero _).symm)
  exact bP.repr.map_eq_zero_iff.mp (Finsupp.ext (congrFun hrepr))

end ArtinAnnihilationAndInjectivity

end TauCeti
