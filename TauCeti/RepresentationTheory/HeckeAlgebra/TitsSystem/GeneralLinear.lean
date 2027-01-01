/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.TitsSystem
public import TauCeti.RepresentationTheory.HeckeAlgebra.TitsSystem.Presentation

/-!
# The Iwahori–Hecke algebra of `GL_n` and its index formula

Let `K` be a field with a surjective valuation `v : K → ℤᵐ⁰`, and let `q` be the order of its
residue field, or `0` if the residue field is infinite. Let `I` be the Iwahori subgroup of
`GL_(n+1)(K)`, and let `G₁` be the group of the matrices whose determinant has order zero. The pair
`(I, N)`, with `N` the monomial matrices in `G₁`, is the affine Tits system
`Valuation.glAffineTitsSystem`, and its Weyl group is the affine Weyl group.

This file computes the parameters of its Hecke algebra: the double coset of every simple reflection
consists of `q` left cosets of `I`. So, if the residue field is finite, `G₁` commensurates `I`, and
the double coset of an element `w` of the affine Weyl group consists of `q ^ ℓ w` left cosets. The
general results on Tits systems then describe the Hecke algebra of `(G₁, I)`: it has the basis
`T_w`, with the relations `T_s * T_s = (q - 1) T_s + q` and the braid relations.

The index formula extends to the monomial matrices of any determinant. These are the products of a
matrix in `N` and a monomial matrix of length zero, which normalizes `I`. Completeness of `K` is not
assumed. For dominant diagonal matrices, a formula in terms of the exponents is in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Degree`.

## Main results

* `Valuation.cellIndex_glAffineTitsSystem_of_mem_simple`: the cell of a simple reflection consists
  of `q` left cosets.
* `Valuation.isHeckeTriple_glAffineTitsSystem`: if the residue field is finite, then `G₁`
  commensurates the Iwahori subgroup.
* `Valuation.cellIndex_glAffineTitsSystem`: the cell of `w` consists of `q ^ ℓ w` left cosets.
* `Valuation.relIndex_toConjAct_smul_map_iwahori`: `[I m I : I] = q ^ ℓ(m)` for every monomial
  matrix `m`, where `ℓ` is the length on the Iwahori–Weyl group.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §§2--3.
-/

public section

open Matrix TauCeti TauCeti.GeneralLinear
open WithZero (exp)
open scoped WithZero Pointwise

namespace Valuation

universe u

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {n : ℕ}

local notation "I[" v ", " n "]" => Subgroup.map
  (GeneralLinearGroup.map (algebraMap (Valuation.valuationSubring v) K))
  (iwahori (Fin n) (Valuation.valuationSubring v))
local notation "G₁[" v ", " n "]" => MonoidHom.ker (GeneralLinearGroup.kottwitzHom (ι := Fin n) v)

section Hecke

variable (hv : Function.Surjective v) (n)

variable {n} in
/-- The number of left cosets in the cell of `g ∈ G₁` is the index of `I ∩ g I g⁻¹` in the Iwahori
subgroup `I`, computed in `GL_(n+1)(K)`. -/
theorem cellIndex_glAffineTitsSystem_eq_relIndex {q : (v.glAffineTitsSystem hv n).WeylGroup}
    {g : G₁[v, n + 1]} (hg : g ∈ (v.glAffineTitsSystem hv n).bruhatCell q) :
    (v.glAffineTitsSystem hv n).cellIndex q =
      (ConjAct.toConjAct (g : GL (Fin (n + 1)) K) • I[v, n + 1]).relIndex I[v, n + 1] := by
  rw [TitsSystem.cellIndex_eq_relIndex _ hg, glAffineTitsSystem_subgroupB,
    ← Subgroup.relIndex_subgroupOf (v.map_iwahori_le_ker_kottwitzHom (n + 1))]
  congr 1
  ext x
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, Subgroup.coe_mul, Subgroup.coe_inv]

/-- **The parameters of the affine Tits system of `GL_(n+1)`**: the cell of every simple reflection
consists of `q` left cosets of the Iwahori subgroup, where `q` is the order of the residue field, or
`0` if the residue field is infinite. -/
theorem cellIndex_glAffineTitsSystem_of_mem_simple
    {q : (v.glAffineTitsSystem hv n).WeylGroup} (hq : q ∈ (v.glAffineTitsSystem hv n).simple) :
    (v.glAffineTitsSystem hv n).cellIndex q =
      Nat.card (IsLocalRing.ResidueField v.valuationSubring) := by
  rw [← (v.glAffineTitsSystem hv n).inv_simple hq]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨hn, s, hs⟩ := (v.mk_mem_glAffineTitsSystem_simple_iff hv).1 hq
  rw [← v.relIndex_toConjAct_inv_smul_map_iwahori_of_eq_affineSimpleReflection hs hn,
    ← QuotientGroup.mk_inv,
    v.cellIndex_glAffineTitsSystem_eq_relIndex hv (TitsSystem.coe_mem_bruhatCell_mk _ _)]
  simp only [Subgroup.coe_inv]

variable {n}

/-- If the residue field is finite, the matrices whose determinant has order zero commensurate the
Iwahori subgroup. -/
instance isHeckeTriple_glAffineTitsSystem [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    IsHeckeTriple (⊤ : Submonoid G₁[v, n + 1]) (v.glAffineTitsSystem hv n).subgroupB
      (v.glAffineTitsSystem hv n).subgroupB :=
  TitsSystem.isHeckeTriple_of_cellIndex_ne_zero _ fun _ hq ↦ by
    rw [v.cellIndex_glAffineTitsSystem_of_mem_simple n hv hq]
    exact Nat.card_pos.ne'

/-- **The index formula for the affine Weyl group**: the cell of `w` consists of `q ^ ℓ w` left
cosets of the Iwahori subgroup, where `q` is the order of the residue field. -/
theorem cellIndex_glAffineTitsSystem (w : (v.glAffineTitsSystem hv n).WeylGroup) :
    (v.glAffineTitsSystem hv n).cellIndex w =
      Nat.card (IsLocalRing.ResidueField v.valuationSubring) ^
        (v.glAffineTitsSystem hv n).simpleGenerators.wordLength w :=
  TitsSystem.cellIndex_eq_pow _ (fun _ hq ↦ v.cellIndex_glAffineTitsSystem_of_mem_simple n hv hq) w

-- The Iwahori–Hecke algebra of `GL_(n+1)`, if the residue field has order `u ^ 2` for a unit `u`.
noncomputable example [Finite (IsLocalRing.ResidueField v.valuationSubring)] {A : Type*}
    [CommRing A] (u : Aˣ)
    (hu : (Nat.card (IsLocalRing.ResidueField v.valuationSubring) : A) = (u : A) ^ 2) :
    (v.glAffineTitsSystem hv n).coxeterMatrix.HeckeAlgebra ((u : A) - ↑u⁻¹) ≃ₐ[A]
      (v.glAffineTitsSystem hv n).subgroupB.HeckeFunctionAlgebra A :=
  (v.glAffineTitsSystem hv n).heckeAlgebraEquiv u fun _ hq ↦ by
    rw [v.cellIndex_glAffineTitsSystem_of_mem_simple n hv hq, hu]

section ExtendedIndex

variable [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]

include hv in
/-- Every monomial matrix has a multiple, by a monomial matrix of length zero, whose determinant has
order zero. -/
private theorem exists_length_eq_zero_and_mul_mem_ker_kottwitzHom (m : monomialGL K (n + 1)) :
    ∃ h : monomialGL K (n + 1), (diagonalRootBase n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (monomialToIwahoriWeyl v h)) = 0 ∧
      ((m * h : monomialGL K (n + 1)) : GL (Fin (n + 1)) K) ∈ G₁[v, n + 1] := by
  let E := (diagonalRootDatum.{u} (n + 1)).componentAlcoveStabilizerMulEquiv (diagonalRootBase n)
  let D := diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1)
  obtain ⟨x, hx⟩ := E.surjective (D (monomialToIwahoriWeyl v m))
  obtain ⟨h, hh⟩ := v.monomialToIwahoriWeyl_surjective hv (D.symm (E (.inr x.right))⁻¹)
  refine ⟨h, ?_, v.coe_monomialGL_mem_ker_kottwitzHom_iff.2
    ((coe_diagonalExtendedAffineWeylGroupMulEquiv_mem_affineWeylGroup_iff.{u} _).1 ?_)⟩
  · rw [hh, MulEquiv.apply_symm_apply, RootPairing.Base.iwahoriWeylLength_inv,
      RootPairing.Base.iwahoriWeylLength_mulEquiv, SemidirectProduct.left_inr,
      CoxeterSystem.length_one]
  · rw [map_mul, map_mul, hh, MulEquiv.apply_symm_apply, ← hx]
    simp [E]

include hv in
/-- **The Iwahori–Matsumoto index formula for `GL_(n+1)`.** Let `I` be the Iwahori subgroup and let
`m` be a monomial matrix, of any determinant, over a field with normalized discrete valuation. Let
`q` be the order of the residue field, or `0` if it is infinite. Then the double coset
`I m I` consists of `[I : I ∩ m I m⁻¹] = q ^ ℓ(m)` left cosets of `I`, where `ℓ(m)` is the length of
the coordinates of `m` in the Iwahori–Weyl group. -/
theorem relIndex_toConjAct_smul_map_iwahori (m : monomialGL K (n + 1)) :
    (ConjAct.toConjAct (m : GL (Fin (n + 1)) K) • I[v, n + 1]).relIndex I[v, n + 1] =
      Nat.card (IsLocalRing.ResidueField v.valuationSubring) ^
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (monomialToIwahoriWeyl v m)) := by
  obtain ⟨h, hh, hmem⟩ := v.exists_length_eq_zero_and_mul_mem_ker_kottwitzHom.{u} hv m
  let g : (v.glAffineTitsSystem hv n).subgroupN := ⟨⟨_, hmem⟩,
    (v.glAffineTitsSystem_subgroupN hv n).ge (Subgroup.mem_subgroupOf.2 (m * h).property)⟩
  have hconj : ConjAct.toConjAct (m : GL (Fin (n + 1)) K) • I[v, n + 1] =
      ConjAct.toConjAct (g.val.val : GL (Fin (n + 1)) K) • I[v, n + 1] := by
    rw [show (g.val.val : GL (Fin (n + 1)) K) = m * h from rfl, -- by the definition of `g`
      map_mul, mul_smul,
      Subgroup.conjAct_pointwise_smul_eq_self
        (v.mem_normalizer_map_iwahori_of_iwahoriWeylLength_eq_zero hh)]
  rw [hconj, ← v.cellIndex_glAffineTitsSystem_eq_relIndex hv
      (TitsSystem.coe_mem_bruhatCell_mk _ g), cellIndex_glAffineTitsSystem,
    wordLength_glAffineTitsSystem_mk.{u}]
  rw [← RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _
    (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (monomialToIwahoriWeyl v m)) hh, ← map_mul,
    ← map_mul]

end ExtendedIndex

end Hecke

end Valuation
