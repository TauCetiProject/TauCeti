/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.NormSplit.Higman
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.End.Idempotent
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.RepresentationTheory.TorsionBy

/-!
# Counting equivariant maps into a Higman-projective module

Let `Δ` be a finite group and `V` a finite `R[Δ]`-module killed by a prime `ℓ` that satisfies
Higman's criterion (`TauCeti.IsHigmanProjective`): some additive `τ` has
`∑ g, g • τ (g⁻¹ • x) = x`. This file shows that the number of `Δ`-equivariant additive maps from a
lattice with an action of `Δ` to `V` is invariant under conjugacy over a commutative ring of
characteristic zero: it only depends on the lattice after extending scalars to such a ring.

The proof averages with `τ`. On additive maps `f` from a lattice `L` to `V`, the operator
`f ↦ (x ↦ ∑ g, g • τ (f (g⁻¹ • x)))` is an idempotent whose fixed points are the equivariant maps.
In a basis of `L` and a basis of `V` over `ZMod ℓ`, the matrix of `1` minus this operator is the
reduction modulo `ℓ` of the integral matrix `1 - ∑ g, ρ(g⁻¹)ᵀ ⊗ₖ s g`, where `ρ` gives the action
on `L` and `s g` lifts the matrix of `x ↦ g • τ x`. If two integral actions `ρ` and `ρ'` are
conjugate after base change to a commutative ring of characteristic zero, then so are their
averaging matrices, after the same base change. Their integral characteristic polynomials therefore
agree, and so do the reductions of these polynomials modulo `ℓ`. The kernel of an idempotent is its
generalized `0`-eigenspace (`Module.End.maxGenEigenspace_zero_eq_ker_of_isIdempotentElem`), so its
dimension over `ZMod ℓ` is the multiplicity of `0` as a root of the reduced characteristic
polynomial (`LinearMap.finrank_maxGenEigenspace_eq`), and the number of equivariant maps does not
change either.

The main application compares a finitely generated abelian group `A` with an action of `Δ`, taken
modulo its torsion, with the permutation lattice of a finite `Δ`-set `Z`. Linearly independent
additive forms `Λ z` on `A`, for `z ∈ Z`, with values in a field of characteristic zero and
permuted by `Δ` as `Z` is, identify the two lattices after extending scalars, provided the rank of
`A` is at most the size of `Z`. This is the shape in which Dirichlet's unit theorem, with the
logarithmic embeddings as forms, enters counts of Galois cocycles.

## Main results

Both in the namespace `TauCeti`:

* `IsHigmanProjective.natCard_matrixEquivariant_eq`: two actions of `Δ` on `ℤ^ι` by
  integral matrices that are conjugate over a commutative ring of characteristic zero have equally
  many equivariant families `ι → V`.
* `IsHigmanProjective.natCard_equivariant_addMonoidHom_torsion_le_ker_eq_natCard_equivariant`:
  given linearly independent forms `Λ z` on `A` permuted by `Δ` as `Z` is, and `rank A ≤ #Z`, the
  equivariant additive maps `A → V` killing the torsion of `A` are as many as the equivariant maps
  `Z → V`.

## References

* The statement and the method follow the folder `grh` of https://github.com/lsernau/grh-lean at
  commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, file
  `src/Lib/ClassField/GaloisCohomology/TateIndexFormula.lean`: the count of maps from a lattice
  follows `New.card_hom_lattice_eq_card_equivariant`, the averaging argument identifying the
  equivariant maps with the fixed points of a norm follows `New.card_invariants_linHom`, and the
  conjugation of the averaging matrices by a Kronecker product follows
  `New.charpoly_sum_kronecker_eq_of_perm`.
-/

noncomputable section

public section

open scoped MonoidAlgebra Kronecker
open Matrix Module

namespace TauCeti

variable {R Δ V : Type*} [Semiring R] [Group Δ] [Fintype Δ] [AddCommGroup V] [Module R[Δ] V]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace EquivariantCount

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The action of `Δ` on `ℤ^ι` by the integral matrices `a`. -/
private def matrixRep (a : Δ →* Matrix ι ι ℤ) : Representation ℤ Δ (ι → ℤ) :=
  (Matrix.toLinAlgEquiv'.toRingEquiv : Matrix ι ι ℤ ≃+* Module.End ℤ (ι → ℤ)).toMonoidHom.comp a

omit [Fintype Δ] in
private theorem matrixRep_apply (a : Δ →* Matrix ι ι ℤ) (g : Δ) (x : ι → ℤ) :
    matrixRep a g x = a g *ᵥ x :=
  rfl

variable (R) in
/-- The action of `Δ` on `V` through `R[Δ]`, as a representation over `ℤ`. -/
private def smulRep : Representation ℤ Δ V :=
  (Module.toModuleEnd ℤ (S := R[Δ]) V).toMonoidHom.comp (MonoidAlgebra.of R Δ)

omit [Fintype Δ] in
private theorem smulRep_apply (g : Δ) (x : V) : smulRep R g x = MonoidAlgebra.of R Δ g • x :=
  rfl

/-- Averaging over `Δ` with `τ`, in the coordinates given by an integral matrix action `a`: the
norm, for the action of `Δ` on linear maps `ℤ^ι → V`, of the composite with `τ`, transported to
families `ι → V` through the standard basis of `ℤ^ι`. -/
private def average (R : Type*) [Semiring R] [Module R[Δ] V] (τ : V →+ V)
    (a : Δ →* Matrix ι ι ℤ) : Module.End ℤ (ι → V) :=
  ((Pi.basisFun ℤ ι).constr ℤ).symm.conj
    ((Representation.linHom (matrixRep a) (smulRep R)).norm ∘ₗ
      LinearMap.llcomp ℤ (ι → ℤ) V V τ.toIntLinearMap)

private theorem average_apply_eq_norm (τ : V →+ V) (a : Δ →* Matrix ι ι ℤ) (v : ι → V)
    (j : ι) :
    average R τ a v j = (Representation.linHom (matrixRep a) (smulRep R)).norm
      (τ.toIntLinearMap ∘ₗ (Pi.basisFun ℤ ι).constr ℤ v) (Pi.single j 1) := by
  simp [average, LinearEquiv.conj_apply, LinearMap.llcomp_apply']

/-- The `j`-th coordinate of the average of `v` is `∑ g, g • τ (∑ i, a g⁻¹ i j • v i)`. -/
private theorem average_apply (τ : V →+ V) (a : Δ →* Matrix ι ι ℤ) (v : ι → V) (j : ι) :
    average R τ a v j = ∑ g, MonoidAlgebra.of R Δ g • τ (∑ i, a g⁻¹ i j • v i) := by
  rw [average_apply_eq_norm, Representation.norm_linHom_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [matrixRep_apply, smulRep_apply, Basis.constr_apply_fintype, mulVec_single, Finset.smul_sum,
    fun (n : ℤ) (x : V) ↦ smul_comm (MonoidAlgebra.single g (1 : R)) n x]

private theorem average_mem (τ : V →+ V) (a : Δ →* Matrix ι ι ℤ) (v : ι → V) (h : Δ) (j : ι) :
    ∑ i, a h i j • average R τ a v i =
      MonoidAlgebra.of R Δ h • average R τ a v j := by
  simp_rw [average_apply_eq_norm]
  set ρ := Representation.linHom (matrixRep a) (smulRep R : Representation ℤ Δ V)
  set N := ρ.norm (τ.toIntLinearMap ∘ₗ (Pi.basisFun ℤ ι).constr ℤ v)
  have hN : (matrixRep a).IsIntertwiningMap (smulRep R) N :=
    (Representation.mem_linHom_invariants_iff_isIntertwining N).1 fun g ↦ ρ.self_norm_apply g _
  calc ∑ i, a h i j • N (Pi.single i 1) = N (matrixRep a h (Pi.single j 1)) := by
        rw [(Pi.basisFun ℤ ι).apply_eq_sum_repr_zsmul N]
        simp [matrixRep_apply, mulVec_single]
    _ = MonoidAlgebra.of R Δ h • N (Pi.single j 1) := by
        rw [hN.isIntertwining h, smulRep_apply]

private theorem average_eq_self (τ : V →+ V)
    (hτ : ∀ x : V, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x)
    (a : Δ →* Matrix ι ι ℤ) {w : ι → V}
    (hw : ∀ g j, ∑ i, a g i j • w i = MonoidAlgebra.of R Δ g • w j) :
    average R τ a w = w := by
  ext j
  simp only [average_apply, hw]
  exact hτ (w j)

/-- The matrix `1 - ∑ g, (a g⁻¹)ᵀ ⊗ₖ s g`. For an integral matrix action `a` and integral lifts
`s g` of the matrices of `x ↦ g • τ x`, it lifts the matrix of `1` minus the averaging operator. -/
private def avgMatrix {S : Type*} [CommRing S] (a : Δ → Matrix ι ι S) (s : Δ → Matrix κ κ S) :
    Matrix (ι × κ) (ι × κ) S :=
  1 - ∑ g, (a g⁻¹)ᵀ ⊗ₖ s g

omit [Fintype ι] [Fintype κ] in
private theorem avgMatrix_map [Finite ι] [Finite κ] {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T)
    (a : Δ → Matrix ι ι S) (s : Δ → Matrix κ κ S) :
    (avgMatrix a s).map f = avgMatrix (fun g ↦ (a g).map f) (fun g ↦ (s g).map f) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [← RingHom.mapMatrix_apply, avgMatrix, avgMatrix, map_sub, map_one, map_sum]
  simp only [RingHom.mapMatrix_apply, map_kronecker, transpose_map]

/-- Integral matrix actions conjugate over a commutative ring of characteristic zero give
`avgMatrix` the same characteristic polynomial: conjugating `a` by `P` conjugates
`avgMatrix a s` by `Pᵀ⁻¹ ⊗ₖ 1`. -/
private theorem charpoly_avgMatrix_eq_of_intertwining {S : Type*} [CommRing S] [CharZero S]
    (a a' : Δ →* Matrix ι ι ℤ) (s : Δ → Matrix κ κ ℤ) {P : Matrix ι ι S} (hP : IsUnit P)
    (h : ∀ g, P * (a g).map (Int.castRingHom S) = (a' g).map (Int.castRingHom S) * P) :
    (avgMatrix (a ·) s).charpoly = (avgMatrix (a' ·) s).charpoly := by
  obtain ⟨u, rfl⟩ := hP
  let U : GL (ι × κ) S :=
    GeneralLinearGroup.kroneckerHom ((GeneralLinearGroup.transposeMulEquiv ι u).unop, 1)
  have hU : (U : Matrix (ι × κ) (ι × κ) S) = (↑u : Matrix ι ι S)ᵀ ⊗ₖ 1 := by
    simp [U, GeneralLinearGroup.coe_kroneckerHom]
  have hU' : (↑U⁻¹ : Matrix (ι × κ) (ι × κ) S) = (↑u⁻¹ : Matrix ι ι S)ᵀ ⊗ₖ 1 := by
    simp [U, ← map_inv, GeneralLinearGroup.coe_kroneckerHom, ← MulOpposite.unop_inv]
  -- Conjugation by `U` carries each summand for `a'` to the summand for `a`.
  have ha (g : Δ) (t : Matrix κ κ S) :
      GeneralLinearGroup.innerAut U (((a' g).map (Int.castRingHom S))ᵀ ⊗ₖ t) =
        ((a g).map (Int.castRingHom S))ᵀ ⊗ₖ t := by
    have hg : (a g).map (Int.castRingHom S) =
        (↑u⁻¹ : Matrix ι ι S) * ((a' g).map (Int.castRingHom S) * (u : Matrix ι ι S)) :=
      (Units.eq_inv_mul_iff_mul_eq u).2 (h g)
    rw [GeneralLinearGroup.innerAut_apply, hU, hU', ← mul_kronecker_mul, ← mul_kronecker_mul,
      one_mul, mul_one, hg, transpose_mul, transpose_mul, mul_assoc]
  refine charpoly_eq_of_map_eq_conj (RingHom.injective_int (Int.castRingHom S)) (P := U) ?_
  rw [← GeneralLinearGroup.innerAut_apply, avgMatrix_map, avgMatrix_map, avgMatrix, avgMatrix,
    map_sub, map_one, map_sum]
  simp only [ha]

section ZMod

variable {ℓ : ℕ} [Module (ZMod ℓ) V]

variable (R ℓ) in
/-- The averaging operator as a `ZMod ℓ`-linear endomorphism. -/
private def averageLin (τ : V →+ V) (a : Δ →* Matrix ι ι ℤ) : Module.End (ZMod ℓ) (ι → V) :=
  (average R τ a).toAddMonoidHom.toZModLinearMap ℓ

private theorem averageLin_apply (τ : V →+ V) (a : Δ →* Matrix ι ι ℤ) (v : ι → V) :
    averageLin R ℓ τ a v = average R τ a v := by
  rw [averageLin, AddMonoidHom.coe_toZModLinearMap, LinearMap.toAddMonoidHom_coe]

private theorem mem_ker_one_sub_averageLin_iff {τ : V →+ V}
    (hτ : ∀ x : V, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x)
    (a : Δ →* Matrix ι ι ℤ) (v : ι → V) :
    v ∈ LinearMap.ker (1 - averageLin R ℓ τ a) ↔
      ∀ g j, ∑ i, a g i j • v i = MonoidAlgebra.of R Δ g • v j := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm,
    averageLin_apply]
  refine ⟨fun hv g j ↦ ?_, fun hv ↦ average_eq_self τ hτ a hv⟩
  rw [← hv]
  exact average_mem τ a v g j

private theorem isIdempotentElem_one_sub_averageLin {τ : V →+ V}
    (hτ : ∀ x : V, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x)
    (a : Δ →* Matrix ι ι ℤ) : IsIdempotentElem (1 - averageLin R ℓ τ a) := by
  refine IsIdempotentElem.one_sub (LinearMap.ext fun v ↦ ?_)
  simp only [mul_apply_eq_comp, averageLin_apply]
  exact average_eq_self τ hτ a (average_mem τ a v)

/-- In the basis of `ι → V` built from a basis `c` of `V`, the matrix of `1` minus the averaging
operator is the reduction of `avgMatrix a s`, for integral lifts `s g` of the matrices of
`x ↦ g • τ x`. -/
private theorem toMatrix_one_sub_averageLin (τ : V →+ V) (a : Δ →* Matrix ι ι ℤ)
    (c : Basis κ (ZMod ℓ) V) (s : Δ → Matrix κ κ ℤ)
    (hs : ∀ g k k', (s g k' k : ZMod ℓ) = c.repr (MonoidAlgebra.of R Δ g • τ (c k)) k') :
    LinearMap.toMatrix ((Pi.basis fun _ : ι ↦ c).reindex (Equiv.sigmaEquivProd ι κ))
        ((Pi.basis fun _ : ι ↦ c).reindex (Equiv.sigmaEquivProd ι κ))
        (1 - averageLin R ℓ τ a) =
      (avgMatrix (a ·) s).map (Int.castRingHom (ZMod ℓ)) := by
  rw [avgMatrix_map, avgMatrix, map_sub, LinearMap.toMatrix_one]
  congr 1
  ext ⟨j, k'⟩ ⟨i, k⟩
  simp [LinearMap.toMatrix_apply, averageLin_apply, average_apply, Pi.single_apply,
    Matrix.sum_apply]
  simp [hs, fun (r : R[Δ]) (n : ℤ) (x : V) ↦ smul_comm r n x]

/-- The fixed vectors of the averaging operator form a space whose dimension is the multiplicity of
`0` as a root of the characteristic polynomial of `avgMatrix a s`, after reducing its coefficients
to `ZMod ℓ`. -/
private theorem finrank_ker_one_sub_averageLin [Fact ℓ.Prime] {τ : V →+ V}
    (hτ : ∀ x : V, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x)
    (a : Δ →* Matrix ι ι ℤ) (c : Basis κ (ZMod ℓ) V) (s : Δ → Matrix κ κ ℤ)
    (hs : ∀ g k k', (s g k' k : ZMod ℓ) = c.repr (MonoidAlgebra.of R Δ g • τ (c k)) k') :
    finrank (ZMod ℓ) (LinearMap.ker (1 - averageLin R ℓ τ a)) =
      ((avgMatrix (a ·) s).charpoly.map (Int.castRingHom (ZMod ℓ))).rootMultiplicity 0 := by
  have : Module.Finite (ZMod ℓ) V := Module.Finite.of_basis c
  rw [← Module.End.maxGenEigenspace_zero_eq_ker_of_isIdempotentElem _
      (isIdempotentElem_one_sub_averageLin hτ a), LinearMap.finrank_maxGenEigenspace_eq,
    ← LinearMap.charpoly_toMatrix _ ((Pi.basis fun _ : ι ↦ c).reindex (Equiv.sigmaEquivProd ι κ)),
    toMatrix_one_sub_averageLin τ a c s hs, charpoly_map]

end ZMod

/-- The count of equivariant families in terms of a Higman witness `τ`, for a `ZMod ℓ`-module
structure on `V`. -/
private theorem natCard_matrixEquivariant_eq_aux {ℓ : ℕ} [Fact ℓ.Prime] [Module (ZMod ℓ) V]
    [Module.Finite (ZMod ℓ) V] {τ : V →+ V}
    (hτ : ∀ x : V, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x)
    {S : Type*} [CommRing S] [CharZero S] (a a' : Δ →* Matrix ι ι ℤ) {P : Matrix ι ι S}
    (hP : IsUnit P)
    (h : ∀ g, P * (a g).map (Int.castRingHom S) = (a' g).map (Int.castRingHom S) * P) :
    Nat.card {v : ι → V // ∀ g j, ∑ i, a g i j • v i = MonoidAlgebra.of R Δ g • v j} =
      Nat.card {v : ι → V // ∀ g j, ∑ i, a' g i j • v i = MonoidAlgebra.of R Δ g • v j} := by
  let c := Module.finBasis (ZMod ℓ) V
  let s : Δ → Matrix (Fin (finrank (ZMod ℓ) V)) (Fin (finrank (ZMod ℓ) V)) ℤ :=
    fun g k' k ↦ ((c.repr (MonoidAlgebra.of R Δ g • τ (c k)) k').val : ℤ)
  have hs (g : Δ) (k k') : (s g k' k : ZMod ℓ) = c.repr (MonoidAlgebra.of R Δ g • τ (c k)) k' := by
    simp [s]
  have hcard (b : Δ →* Matrix ι ι ℤ) :
      Nat.card {v : ι → V // ∀ g j, ∑ i, b g i j • v i = MonoidAlgebra.of R Δ g • v j} =
        Nat.card (LinearMap.ker (1 - averageLin R ℓ τ b)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ (mem_ker_one_sub_averageLin_iff hτ b v).symm)
  rw [hcard, hcard]
  refine Nat.card_congr (LinearEquiv.ofFinrankEq (R := ZMod ℓ) _ _ ?_).toEquiv
  rw [finrank_ker_one_sub_averageLin hτ a c s hs, finrank_ker_one_sub_averageLin hτ a' c s hs,
    charpoly_avgMatrix_eq_of_intertwining a a' s hP h]

end EquivariantCount

open EquivariantCount in
/-- Let `V` be a finite Higman-projective `R[Δ]`-module killed by a prime `ℓ`, and let `a` and
`a'` be two actions of `Δ` on `ℤ^ι` by integral matrices that become conjugate over a commutative
ring of characteristic zero. Then the families `v : ι → V` that are equivariant for `a`, in the
sense that `∑ i, a g i j • v i = g • v j`, are as many as those equivariant for `a'`.

Such a family is the image of the standard basis under a `Δ`-equivariant additive map from the
lattice `ℤ^ι` with the action `a` to `V`. -/
theorem IsHigmanProjective.natCard_matrixEquivariant_eq {ℓ : ℕ} [Fact ℓ.Prime] [Finite V]
    (hℓ : ∀ v : V, ℓ • v = 0) (hV : IsHigmanProjective R Δ V) {S : Type*} [CommRing S]
    [CharZero S] (a a' : Δ →* Matrix ι ι ℤ) {P : Matrix ι ι S} (hP : IsUnit P)
    (h : ∀ g, P * (a g).map (Int.castRingHom S) = (a' g).map (Int.castRingHom S) * P) :
    Nat.card {v : ι → V // ∀ g j, ∑ i, a g i j • v i = MonoidAlgebra.of R Δ g • v j} =
      Nat.card {v : ι → V // ∀ g j, ∑ i, a' g i j • v i = MonoidAlgebra.of R Δ g • v j} := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  -- A hypothesis rather than a `let`: instance search for `Module.Free` gets stuck on a `let`-bound
  -- module structure.
  obtain ⟨_⟩ : Nonempty (Module (ZMod ℓ) V) := ⟨AddCommGroup.zmodModule hℓ⟩
  obtain ⟨τ, hτ⟩ := (isHigmanProjective_iff R Δ V).1 hV
  exact natCard_matrixEquivariant_eq_aux (ℓ := ℓ) hτ a a' hP h

namespace EquivariantCount

section Lattice

variable {L : Type*} [AddCommGroup L]

/-- The integral matrices of an action of `Δ` on a lattice `L`, in a basis `b` of `L`. -/
private def latticeMatrix (ρ : Δ →* Module.End ℤ L) (b : Basis ι ℤ L) : Δ →* Matrix ι ι ℤ :=
  (LinearMap.toMatrixAlgEquiv b : Module.End ℤ L →* Matrix ι ι ℤ).comp ρ

omit [Fintype Δ] in
private theorem latticeMatrix_apply (ρ : Δ →* Module.End ℤ L) (b : Basis ι ℤ L) (g : Δ)
    (i j : ι) : latticeMatrix ρ b g i j = b.repr (ρ g (b j)) i := by
  simp [latticeMatrix, LinearMap.toMatrixAlgEquiv_apply]

omit [Fintype Δ] in
/-- A family `v` is equivariant for the matrices of `ρ` in the basis `b` exactly when the
`ℤ`-linear map sending `b` to `v` is equivariant. -/
private theorem forall_latticeMatrix_iff (ρ : Δ →* Module.End ℤ L) (b : Basis ι ℤ L)
    (v : ι → V) :
    (∀ g j, ∑ i, latticeMatrix ρ b g i j • v i = MonoidAlgebra.of R Δ g • v j) ↔
      ∀ g x, b.constr ℤ v (ρ g x) = MonoidAlgebra.of R Δ g • b.constr ℤ v x := by
  have key (g : Δ) (j : ι) : b.constr ℤ v (ρ g (b j)) = ∑ i, latticeMatrix ρ b g i j • v i := by
    simp [Basis.constr_apply_fintype, latticeMatrix_apply]
  refine ⟨fun hv g ↦ LinearMap.congr_fun (b.ext (f₁ := (b.constr ℤ v).comp (ρ g))
    (f₂ := smulRep R g ∘ₗ b.constr ℤ v) fun j ↦ ?_), fun hf g j ↦ ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, key, hv, Basis.constr_basis, smulRep_apply]
  · rw [← key, hf, Basis.constr_basis]

omit [Fintype Δ] in
/-- Equivariant `ℤ`-linear maps from a lattice with a basis `b` are equivariant families for the
matrices of the action in the basis `b`. -/
private def equivariantLinearMapEquiv (ρ : Δ →* Module.End ℤ L) (b : Basis ι ℤ L) :
    {f : L →ₗ[ℤ] V // ∀ g x, f (ρ g x) = MonoidAlgebra.of R Δ g • f x} ≃
      {v : ι → V // ∀ g j, ∑ i, latticeMatrix ρ b g i j • v i = MonoidAlgebra.of R Δ g • v j} :=
  ((b.constr ℤ).toEquiv.subtypeEquiv fun v ↦ forall_latticeMatrix_iff ρ b v).symm

end Lattice

section Torsion

variable {A : Type*} [AddCommGroup A] [DistribMulAction Δ A]

omit [Fintype Δ] [DistribMulAction Δ A] in
private theorem torsion_le_ker_toIntLinearMap {f : A →+ V}
    (hf : ∀ a, IsOfFinAddOrder a → f a = 0) :
    Submodule.torsion ℤ A ≤ LinearMap.ker f.toIntLinearMap :=
  fun x hx ↦ hf x (mem_torsion_int_iff.1 hx)

/-- Equivariant additive maps from `A` killing the torsion of `A` are the equivariant `ℤ`-linear
maps from the quotient of `A` by its torsion. -/
private def torsionEquiv :
    {f : A →+ V // (∀ (g : Δ) a, f (g • a) = MonoidAlgebra.of R Δ g • f a) ∧
        ∀ a, IsOfFinAddOrder a → f a = 0} ≃
      {f : (A ⧸ Submodule.torsion ℤ A) →ₗ[ℤ] V //
        ∀ g x, f ((Representation.ofDistribMulAction ℤ Δ A).quotientTorsion g x) =
          MonoidAlgebra.of R Δ g • f x} where
  toFun f := ⟨(Submodule.torsion ℤ A).liftQ f.val.toIntLinearMap
    (torsion_le_ker_toIntLinearMap f.property.2), fun g x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H a =>
        rw [Representation.quotientTorsion_mk, Representation.ofDistribMulAction_apply_apply,
          Submodule.liftQ_apply, Submodule.liftQ_apply, AddMonoidHom.coe_toIntLinearMap]
        exact f.property.1 g a⟩
  invFun f := ⟨(f.val ∘ₗ (Submodule.torsion ℤ A).mkQ).toAddMonoidHom,
    fun g a ↦ by
      have h := f.property g (Submodule.Quotient.mk a)
      rw [Representation.quotientTorsion_mk, Representation.ofDistribMulAction_apply_apply] at h
      rwa [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearMap.comp_apply,
        Submodule.mkQ_apply, Submodule.mkQ_apply],
    fun a ha ↦ by
      simp [(Submodule.Quotient.mk_eq_zero _).2 (mem_torsion_int_iff.2 ha)]⟩
  left_inv f := Subtype.ext <| AddMonoidHom.ext fun a ↦ by
    dsimp only
    rw [LinearMap.toAddMonoidHom_coe, Submodule.liftQ_mkQ, AddMonoidHom.coe_toIntLinearMap]
  right_inv f := Subtype.ext <| Submodule.linearMap_qext _ <| by
    dsimp only
    rw [Submodule.liftQ_mkQ]
    exact LinearMap.ext fun a ↦ by
      rw [AddMonoidHom.coe_toIntLinearMap, LinearMap.toAddMonoidHom_coe]

end Torsion

section Forms

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K] [CharZero K]

/-- An additive form on `A` with values in a field of characteristic zero, as a form on the
quotient of `A` by its torsion. -/
private def torsionForm (φ : A →+ K) : (A ⧸ Submodule.torsion ℤ A) →ₗ[ℤ] K :=
  (Submodule.torsion ℤ A).liftQ φ.toIntLinearMap φ.toIntLinearMap.torsion_le_ker

private theorem torsionForm_mk (φ : A →+ K) (a : A) :
    torsionForm φ (Submodule.Quotient.mk a) = φ a := by
  rw [torsionForm, Submodule.liftQ_apply, AddMonoidHom.coe_toIntLinearMap]

omit [Fintype Δ] in
private theorem torsionForm_quotientTorsion [DistribMulAction Δ A] {Z : Type*} [MulAction Δ Z]
    {Λ : Z → A →+ K} (hΛg : ∀ (g : Δ) z a, Λ (g • z) (g • a) = Λ z a) (g : Δ) (z : Z)
    (x : A ⧸ Submodule.torsion ℤ A) :
    torsionForm (Λ z) ((Representation.ofDistribMulAction ℤ Δ A).quotientTorsion g x) =
      torsionForm (Λ (g⁻¹ • z)) x := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    rw [Representation.quotientTorsion_mk, Representation.ofDistribMulAction_apply_apply,
      torsionForm_mk, torsionForm_mk, ← hΛg g (g⁻¹ • z) a, smul_inv_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- Linearly independent forms on `A` give linearly independent rows of values on a basis of the
quotient of `A` by its torsion. -/
private theorem linearIndependent_torsionForm [Finite ι] {Z : Type*} (Λ : Z → A →+ K)
    (hΛ : LinearIndependent K fun z ↦ ⇑(Λ z)) (b : Basis ι ℤ (A ⧸ Submodule.torsion ℤ A)) :
    LinearIndependent K fun z (i : ι) ↦ torsionForm (Λ z) (b i) := by
  have := Fintype.ofFinite ι
  let φ : (ι → K) →ₗ[K] (A → K) := LinearMap.pi fun a ↦
    ∑ i, ((b.repr (Submodule.Quotient.mk a) i : ℤ) : K) • LinearMap.proj i
  refine LinearIndependent.of_comp φ ?_
  convert hΛ using 1
  funext z a
  simp only [φ, Function.comp_apply, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, LinearMap.coe_proj, Function.eval, smul_eq_mul]
  rw [← torsionForm_mk, b.apply_eq_sum_repr_zsmul (torsionForm (Λ z)) (Submodule.Quotient.mk a)]
  simp only [zsmul_eq_mul]

end Forms

end EquivariantCount

open EquivariantCount in
/-- `IsHigmanProjective.natCard_equivariant_addMonoidHom_torsion_le_ker_eq_natCard_equivariant` for
forms with values in a field. -/
private theorem IsHigmanProjective.natCard_equivariant_addMonoidHom_torsion_le_ker_aux {ℓ : ℕ}
    [Fact ℓ.Prime] [Finite V] (hℓ : ∀ v : V, ℓ • v = 0) (hV : IsHigmanProjective R Δ V)
    {Z : Type*} [Fintype Z] [MulAction Δ Z] {A : Type*} [AddCommGroup A] [DistribMulAction Δ A]
    [Module.Finite ℤ A]
    (hA : finrank ℤ A ≤ Fintype.card Z) {K : Type*} [Field K] [CharZero K] (Λ : Z → A →+ K)
    (hΛ : LinearIndependent K fun z ↦ ⇑(Λ z)) (hΛg : ∀ (g : Δ) z a, Λ (g • z) (g • a) = Λ z a) :
    Nat.card {f : A →+ V // (∀ (g : Δ) a, f (g • a) = MonoidAlgebra.of R Δ g • f a) ∧
        ∀ a, IsOfFinAddOrder a → f a = 0} =
      Nat.card {f : Z → V // ∀ (g : Δ) z, f (g • z) = MonoidAlgebra.of R Δ g • f z} := by
  classical
  let b₀ := Module.Free.chooseBasis ℤ (A ⧸ Submodule.torsion ℤ A)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (A ⧸ Submodule.torsion ℤ A)) =
      Fintype.card Z := by
    refine le_antisymm ?_ ?_
    · rw [← Module.finrank_eq_card_chooseBasisIndex, finrank_quotient_eq_of_le_torsion le_rfl]
      exact hA
    · simpa using (linearIndependent_torsionForm Λ hΛ b₀).fintype_card_le_finrank
  let b := b₀.reindex (Fintype.equivOfCardEq hcard)
  let P : Matrix Z Z K := Matrix.of fun z y ↦ torsionForm (Λ z) (b y)
  have hP : IsUnit P := Matrix.linearIndependent_row_iff_isUnit.1
    (linearIndependent_torsionForm Λ hΛ b)
  have hPg (g : Δ) : P * (latticeMatrix (Representation.ofDistribMulAction ℤ Δ A).quotientTorsion
      b g).map (Int.castRingHom K) =
      ((permMatrixHom (R := ℤ)).comp (MulAction.toPermHom Δ Z) g).map (Int.castRingHom K) * P := by
    ext z j
    trans torsionForm (Λ (g⁻¹ • z)) (b j)
    · rw [Matrix.mul_apply, ← torsionForm_quotientTorsion hΛg, b.apply_eq_sum_repr_zsmul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [P, Matrix.of_apply, Matrix.map_apply, latticeMatrix_apply, eq_intCast,
        zsmul_eq_mul]
      exact mul_comm _ _
    · simp [Matrix.mul_apply, P]
  rw [Nat.card_congr torsionEquiv,
    Nat.card_congr
      (equivariantLinearMapEquiv (Representation.ofDistribMulAction ℤ Δ A).quotientTorsion b),
    hV.natCard_matrixEquivariant_eq hℓ _ _ hP hPg]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp [ite_smul, inv_smul_eq_iff])


/-- **Counting equivariant maps from a lattice into a Higman-projective module.** Let `V` be a
finite Higman-projective `R[Δ]`-module killed by a prime `ℓ`, let `Z` be a finite `Δ`-set, and let
`A` be a finitely generated abelian group with an action of `Δ`, of rank at most the size of `Z`.
Suppose that `A` carries linearly independent additive forms `Λ z`, for `z ∈ Z`, with values in a
domain of characteristic zero, permuted by `Δ` as `Z` is: `Λ (g • z) (g • a) = Λ z a`. Then the
equivariant additive maps `A → V` killing the torsion of `A` are as many as the equivariant maps
`Z → V`. -/
theorem IsHigmanProjective.natCard_equivariant_addMonoidHom_torsion_le_ker_eq_natCard_equivariant
    {ℓ : ℕ} [Fact ℓ.Prime] [Finite V] (hℓ : ∀ v : V, ℓ • v = 0) (hV : IsHigmanProjective R Δ V)
    {Z : Type*} [Fintype Z] [MulAction Δ Z] {A : Type*} [AddCommGroup A] [DistribMulAction Δ A]
    [Module.Finite ℤ A]
    (hA : finrank ℤ A ≤ Fintype.card Z) {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] (Λ : Z → A →+ K)
    (hΛ : LinearIndependent K fun z ↦ ⇑(Λ z)) (hΛg : ∀ (g : Δ) z a, Λ (g • z) (g • a) = Λ z a) :
    Nat.card {f : A →+ V // (∀ (g : Δ) a, f (g • a) = MonoidAlgebra.of R Δ g • f a) ∧
        ∀ a, IsOfFinAddOrder a → f a = 0} =
      Nat.card {f : Z → V // ∀ (g : Δ) z, f (g • z) = MonoidAlgebra.of R Δ g • f z} := by
  -- Over a domain, pass to the forms with values in its fraction field.
  let F := FractionRing K
  have hinj : Function.Injective (algebraMap K F) := IsFractionRing.injective K F
  have : CharZero F := charZero_of_injective_algebraMap hinj
  refine hV.natCard_equivariant_addMonoidHom_torsion_le_ker_aux hℓ hA
    (fun z ↦ (algebraMap K F).toAddMonoidHom.comp (Λ z)) ?_ fun g z a ↦ by simp [hΛg]
  exact (LinearIndependent.iff_fractionRing K F).1
    (hΛ.map' (LinearMap.compLeft (Algebra.linearMap K F) A)
      (LinearMap.ker_eq_bot.2 hinj.comp_left))

end TauCeti
