/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Basic

import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.Algebra.Module.ProjectiveCover.Multiplicity
import TauCeti.RepresentationTheory.GrothendieckGroup.Artinian
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Artin
import TauCeti.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Induction
import TauCeti.RepresentationTheory.Induction.Artin.Modular
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Artin annihilation of the Cartan cokernel and injectivity of the Cartan map

For a field `k` of arbitrary characteristic and a finite group `G`, this module proves that the
Cartan homomorphism `TauCeti.cartanMap k[G] : K₀(proj k[G]) →+ G₀(k[G])` is injective
(`TauCeti.cartanMap_groupAlgebra_injective`).

The argument runs through the Cartan ideal `TauCeti.cartanIdealK0 k G`. When `|G|` is invertible
in `k`, `k[G]` is semisimple and `cartanMap k[G]` is bijective
(`TauCeti.cartanMap_groupAlgebra_bijective_of_neZero_natCard`); hence induction from a subgroup of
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

- `TauCeti.cartanMap_groupAlgebra_bijective_of_neZero_natCard`,
  `TauCeti.cartanIdealK0_eq_top_of_neZero_natCard`,
  `TauCeti.indK0_mem_cartanIdealK0_of_neZero_natCard`,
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

omit [Finite G] in
/-- **Maschke bijectivity of the Cartan map**: when `|G|` is invertible in `k`, `k[G]` is
semisimple and `cartanMap k[G]` is bijective. -/
theorem cartanMap_groupAlgebra_bijective_of_neZero_natCard [NeZero (Nat.card G : k)] :
    Function.Bijective (cartanMap k[G]) :=
  cartanMap_bijective_of_isSemisimpleRing k[G]

/-- When `|G|` is nonzero in `k`, the Cartan ideal fills all of `G₀(k[G])`. -/
@[simp, grind =]
theorem cartanIdealK0_eq_top_of_neZero_natCard [NeZero (Nat.card G : k)] :
    cartanIdealK0 k G = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr <| mem_cartanIdealK0_iff.mpr <|
    cartanMap_groupAlgebra_bijective_of_neZero_natCard.surjective 1

/-- **Induction from a subgroup of coprime order lands in the Cartan ideal**: over any field `k`,
if `D ≤ G` satisfies `[NeZero (Nat.card D : k)]`, then `indK0 k D y ∈ cartanIdealK0 k G` for all
`y : G₀(k[D])`. -/
theorem indK0_mem_cartanIdealK0_of_neZero_natCard (D : Subgroup G) [NeZero (Nat.card D : k)]
    (y : ExactK0.{u} (finiteModulesExactStructure k[D])) :
    indK0 k D y ∈ cartanIdealK0 k G := by
  rw [mem_cartanIdealK0_iff]
  obtain ⟨w, rfl⟩ := (cartanMap_groupAlgebra_bijective_of_neZero_natCard (k := k) (G := D)).2 y
  exact ⟨projIndK0 k D w, cartanMap_projIndK0 k D w⟩

/-- **Artin annihilation of the identity in `coker(cartanMap k[G])`**: over every field `k` of
arbitrary characteristic, `Nat.card G • 1` belongs to `cartanIdealK0 k G`. -/
theorem natCard_nsmul_one_mem_cartanIdealK0 :
    Nat.card G • (1 : ExactK0.{u} (finiteModulesExactStructure k[G])) ∈ cartanIdealK0 k G := by
  rcases CharP.exists' k with _ | ⟨p, -, _⟩
  · have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    rw [cartanIdealK0_eq_top_of_neZero_natCard]; exact Submodule.mem_top
  · obtain ⟨a, ha⟩ := exists_linearCombination_indK0_resK0_eq_sum_artinCoeff (k := k) (G := G) p
    rw [(natCard_nsmul_eq_sum_artinCoeff_indK0_resK0 k G 1).trans (ha 1).symm,
      Finsupp.linearCombination_apply]
    refine Submodule.sum_mem (cartanIdealK0 k G) fun D _ ↦ ?_
    have : NeZero (Nat.card D.val : k) :=
      ⟨(CharP.cast_eq_zero_iff k p (Nat.card D.val)).not.mpr D.property.2⟩
    exact (cartanIdealK0 k G).toAddSubgroup.zsmul_mem
      (indK0_mem_cartanIdealK0_of_neZero_natCard D.val _) (a D)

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
private theorem exists_linearMap_comp_cartanMap_eq_smul_id {I : Type v}
    (bS : Module.Basis I ℤ (ExactK0.{u} (finiteModulesExactStructure k[G]))) :
    ∃ L : (ExactK0.{u} (finiteModulesExactStructure k[G])) →ₗ[ℤ]
        ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]),
      (cartanMap k[G]).toIntLinearMap.comp L = (Nat.card G : ℤ) • LinearMap.id := by
  choose u hu using fun j : I ↦ natCard_nsmul_mem_range_cartanMap (k := k) (G := G) (bS j)
  exact ⟨bS.constr ℤ u, bS.ext fun j ↦ by simp [hu j]⟩

/-- **Cartan determinant divisibility for finite group algebras**: over every field `k`, for any
exhaustive pairwise-nonisomorphic families of indecomposable projectives `P` and simples `S` of
`k[G]` indexed by `I`, `det C` divides `|G| ^ |I|` in `ℤ`. -/
theorem det_cartanMatrix_dvd_natCard_pow [IsArtinianRing k[G]] {I : Type v} [Fintype I]
    [DecidableEq I]
    (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ∣
      (Nat.card G : ℤ) ^ Fintype.card I := by
  let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  obtain ⟨L, hCL⟩ := exists_linearMap_comp_cartanMap_eq_smul_id bS
  have hmat := congrArg (LinearMap.toMatrix bS bS) hCL
  rw [LinearMap.toMatrix_comp bS bP bS, ← cartanMatrix_eq_toMatrix, map_smul,
    LinearMap.toMatrix_id] at hmat
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  exact ⟨(LinearMap.toMatrix bS bP L).det, hdet.symm⟩

/-- **Nonvanishing of the Cartan determinant of a finite group algebra** over every field `k`. -/
theorem det_cartanMatrix_ne_zero [IsArtinianRing k[G]] {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
    (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  intro hzero
  have hdvd := det_cartanMatrix_dvd_natCard_pow P S hind hPnoniso hPexhaustive hSnoniso
    hSexhaustive
  rw [hzero, zero_dvd_iff] at hdvd
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hdvd

/-- Projective covers of pairwise nonisomorphic simple modules over a finite-dimensional algebra
are pairwise nonisomorphic. -/
private theorem pairwise_isEmpty_linearEquiv_of_isProjectiveCover {A : Type u} [Ring A]
    [Algebra k A] [Module.Finite k A] {n : ℕ}
    {P : Fin n → (finiteProjectiveModules A).FullSubcategory} {S : Fin n → FGModuleCat.{u} A}
    [∀ i, IsSimpleModule A (S i)] {π : ∀ i, (P i).obj →ₗ[A] (S i).obj}
    (hπ : ∀ i, IsProjectiveCover (π i))
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j)) :
    Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj) := by
  intro i j hij
  refine ⟨fun e ↦ ?_⟩
  let : Module k (S i).obj := Module.restrictScalars k A (S i).obj
  have : IsScalarTower k A (S i).obj := IsScalarTower.restrictScalars k A (S i).obj
  have : Module.Finite A (S i).obj := (ModuleCat.isFG_iff (S i).obj).mp (S i).property
  have : Module.Finite k (S i).obj := Module.Finite.trans A (S i).obj
  have hpos : 0 < Module.finrank k (Module.End A (S i).obj) :=
    finrank_end_pos (k := k) (A := A) (S := (S i).obj)
  have hi : Module.finrank k ((P i).obj →ₗ[A] (S i).obj) =
      Module.finrank k (Module.End A (S i).obj) :=
    (hπ i).finrank_linearMap_eq_finrank_end (k := k) (LinearEquiv.refl A (S i).obj)
  have hj : Module.finrank k ((P j).obj →ₗ[A] (S i).obj) = 0 :=
    (hπ j).finrank_linearMap_eq_zero (k := k) (hSnoniso hij)
  have heq : Module.finrank k ((P i).obj →ₗ[A] (S i).obj) =
      Module.finrank k ((P j).obj →ₗ[A] (S i).obj) :=
    (LinearEquiv.congrLeft (S i).obj k e).finrank_eq
  omega

/-- Over an Artinian ring, projective covers of an exhaustive family of simple modules form an
exhaustive family of indecomposable projectives. -/
private theorem isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover {A : Type u}
    [Ring A] [IsArtinianRing A] {n : ℕ} {P : Fin n → (finiteProjectiveModules A).FullSubcategory}
    {S : Fin n → FGModuleCat.{u} A} {π : ∀ i, (P i).obj →ₗ[A] (S i).obj}
    (hπ : ∀ i, IsProjectiveCover (π i)) (hSexhaustive : IsExhaustiveSimpleFamily S) :
    IsExhaustiveIndecomposableProjectiveFamily P := by
  rw [isExhaustiveIndecomposableProjectiveFamily_iff]
  intro X hX
  have hfin : IsFiniteLength A X.obj :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hhead : IsSimpleModule A (X.obj ⧸ Ring.jacobson A • (⊤ : Submodule A X.obj)) :=
    hX.isSimpleModule_quotient_jacobson_smul_top hfin
  obtain ⟨i, ⟨eS⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive
    (FGModuleCat.of A (X.obj ⧸ Ring.jacobson A • (⊤ : Submodule A X.obj))) hhead
  have hmkQ : IsProjectiveCover (Ring.jacobson A • (⊤ : Submodule A X.obj)).mkQ :=
    isProjectiveCover_mkQ_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent
  have heS_ker : IsSuperfluous (LinearMap.ker eS.toLinearMap) := by
    rw [LinearEquiv.ker]; exact isSuperfluous_bot
  obtain ⟨eP, -⟩ := (hmkQ.comp eS.surjective heS_ker).exists_linearEquiv (hπ i)
  exact ⟨i, ⟨eP⟩⟩

/-- A finite-dimensional algebra has exhaustive, pairwise nonisomorphic families of
indecomposable projectives and of simple modules, indexed by the same `Fin n`. -/
private theorem exists_exhaustiveProjectiveSimpleSystem (A : Type u) [Ring A] [Algebra k A]
    [Module.Finite k A] :
    let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
    ∃ (n : ℕ) (P : Fin n → (finiteProjectiveModules A).FullSubcategory)
      (S : Fin n → FGModuleCat.{u} A) (_ : ∀ i, IsSimpleModule A (S i)),
      (∀ i, IsIndecomposableModule A (P i).obj) ∧
      (Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj)) ∧
      IsExhaustiveIndecomposableProjectiveFamily P ∧
      (Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j)) ∧
      IsExhaustiveSimpleFamily S := by
  let : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨n, S, hS, hSnoniso, hSexhaustive⟩ := exists_isExhaustiveSimpleFamily A
  let : ∀ i, IsSimpleModule A (S i) := hS
  choose Psub hcov using fun i : Fin n ↦ exists_isProjectiveCover_of_finite k A (S i).obj
  let P : Fin n → (finiteProjectiveModules A).FullSubcategory := fun i ↦
    have : Module.Finite A (S i).obj := (ModuleCat.isFG_iff (S i).obj).mp (S i).property
    ⟨ModuleCat.of A ↥(Psub i),
      finiteProjectiveModules_iff.mpr ⟨(hcov i).finite, (hcov i).projective⟩⟩
  let π : ∀ i, (P i).obj →ₗ[A] (S i).obj := fun i ↦
    Finsupp.linearCombination A id ∘ₗ (Psub i).subtype
  have hπ : ∀ i, IsProjectiveCover (π i) := fun i ↦
    ⟨(finiteProjectiveModules_iff.mp (P i).property).2, (hcov i).surjective,
      (hcov i).isSuperfluous_ker⟩
  exact ⟨n, P, S, hS, fun i ↦ (hπ i).isIndecomposableModule,
    pairwise_isEmpty_linearEquiv_of_isProjectiveCover (k := k) hπ hSnoniso,
    isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover hπ hSexhaustive, hSnoniso,
    hSexhaustive⟩

private theorem matrix_mul_comm_of_mul_eq_smul_one {n : ℕ} {C M : Matrix (Fin n) (Fin n) ℤ} {d : ℤ}
    (hCdet : C.det ≠ 0) (hCM : C * M = d • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    M * C = d • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have hM : C.det • M = d • C.adjugate := by
    calc C.det • M = (C.adjugate * C) * M := by rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
      _ = d • C.adjugate := by rw [Matrix.mul_assoc, hCM, Matrix.mul_smul, mul_one]
  refine smul_right_injective (Matrix (Fin n) (Fin n) ℤ) hCdet ?_
  calc C.det • (M * C) = (C.det • M) * C := (Matrix.smul_mul _ _ _).symm
    _ = C.det • (d • 1) := by rw [hM, Matrix.smul_mul, Matrix.adjugate_mul, smul_comm]

/-- **Unconditional injectivity of the Cartan map of a finite group algebra**: over every field `k`
(of arbitrary characteristic `0` or `p`), `cartanMap k[G] : K₀(proj k[G]) →+ G₀(k[G])` is
injective. -/
theorem cartanMap_groupAlgebra_injective : Function.Injective (cartanMap k[G]) := by
  let : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  obtain ⟨n, P, S, hS, hind, hPnoniso, hPexhaustive, hSnoniso, hSexhaustive⟩ :=
    exists_exhaustiveProjectiveSimpleSystem (k := k) k[G]
  let : ∀ i, IsSimpleModule k[G] (S i) := hS
  let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  let C := cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  have hCdet : C.det ≠ 0 :=
    det_cartanMatrix_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  obtain ⟨L, hCL⟩ := exists_linearMap_comp_cartanMap_eq_smul_id bS
  let M := LinearMap.toMatrix bS bP L
  have hCM : C * M = (Nat.card G : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    have hmat := congrArg (LinearMap.toMatrix bS bS) hCL
    rwa [LinearMap.toMatrix_comp bS bP bS, ← cartanMatrix_eq_toMatrix, map_smul,
      LinearMap.toMatrix_id] at hmat
  have hLC : L.comp (cartanMap k[G]).toIntLinearMap = (Nat.card G : ℤ) • LinearMap.id :=
    (LinearMap.toMatrix bP bP).injective (by
      rw [LinearMap.toMatrix_comp bP bS bP, ← cartanMatrix_eq_toMatrix,
        matrix_mul_comm_of_mul_eq_smul_one hCdet hCM, map_smul, LinearMap.toMatrix_id])
  have hd_ne : (Nat.card G : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← AddMonoidHom.ker_eq_bot_iff]
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun v hv ↦ bP.repr.injective (Finsupp.ext fun i ↦ ?_)
  have hv0 : L ((cartanMap k[G]).toIntLinearMap v) = 0 := by
    change L (cartanMap k[G] v) = 0; rw [AddMonoidHom.mem_ker.mp hv, map_zero]
  have hsmul : (Nat.card G : ℤ) • v = 0 := by simpa using (LinearMap.congr_fun hLC v).symm.trans hv0
  have hi := congrArg (fun f : Fin n →₀ ℤ ↦ f i) (bP.repr.map_smul (Nat.card G : ℤ) v)
  rw [hsmul, map_zero, Finsupp.zero_apply, Finsupp.smul_apply, smul_eq_mul] at hi
  simpa [Finsupp.zero_apply] using (mul_eq_zero.mp hi.symm).resolve_left hd_ne

end ArtinAnnihilationAndInjectivity

end TauCeti
