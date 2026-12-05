/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.RepresentationTheory.NormSplit.Higman
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Charpoly.Idempotent

/-!
# Counting equivariant maps into a Higman-projective module

Let `Δ` be a finite group and `V` a finite `R[Δ]`-module killed by a prime `ℓ` that satisfies
Higman's criterion (`TauCeti.IsHigmanProjective`): some additive `τ` has
`∑ g, g • τ (g⁻¹ • x) = x`. This file shows that the number of `Δ`-equivariant additive maps from a
lattice with an action of `Δ` to `V` only depends on the lattice after extending scalars to a ring
of characteristic zero.

The proof averages with `τ`. On additive maps `f` from a lattice `L` to `V`, the operator
`f ↦ (x ↦ ∑ g, g • τ (f (g⁻¹ • x)))` is an idempotent whose fixed points are the equivariant maps.
In a basis of `L` and a basis of `V` over `ZMod ℓ`, the matrix of `1` minus this operator is the
reduction modulo `ℓ` of the integral matrix `1 - ∑ g, ρ(g⁻¹)ᵀ ⊗ₖ s g`, where `ρ` gives the action
on `L` and `s g` lifts the matrix of `x ↦ g • τ x`. Conjugating `ρ` over a ring of characteristic
zero conjugates this integral matrix, so its characteristic polynomial, and hence the reduction of
that polynomial modulo `ℓ`, does not change. The kernel of an idempotent has dimension the
multiplicity of `0` as a root of its characteristic polynomial
(`Module.End.finrank_ker_eq_rootMultiplicity_zero_charpoly_of_isIdempotentElem`), so the number of
equivariant maps does not change either.

The main application compares a finitely generated abelian group `A` with an action of `Δ`, taken
modulo its torsion, with the permutation lattice of a finite `Δ`-set `Z`. Linearly independent
additive forms `Λ z` on `A`, for `z ∈ Z`, with values in a field of characteristic zero and
permuted by `Δ` as `Z` is, identify the two lattices after extending scalars, provided the rank of
`A` is at most the size of `Z`. This is the shape in which Dirichlet's unit theorem, with the
logarithmic embeddings as forms, enters counts of Galois cocycles.

## Main results

* `TauCeti.IsHigmanProjective.natCard_matrixEquivariant_eq`: two actions of `Δ` on `ℤ^ι` by
  integral matrices that are conjugate over a commutative ring of characteristic zero have equally
  many equivariant families `ι → V`.
* `TauCeti.IsHigmanProjective.natCard_equivariant_addMonoidHom_eq_natCard_equivariant`: given
  linearly independent forms `Λ z` on `A` permuted by `Δ` as `Z` is, and `rank A ≤ #Z`, the
  equivariant additive maps `A → V` killing the torsion of `A` are as many as the equivariant maps
  `Z → V`.

## References

* The statement and the method follow the folder `grh` of https://github.com/lsernau/grh-lean at
  commit 72fead102f663d5c7a407964a13dc0cf9d977207 (`New.card_hom_lattice_eq_card_equivariant`),
  Apache 2.0.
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

/-- The additive map `x ↦ g • τ x`. -/
private def smulComp (R : Type*) [Semiring R] [Module R[Δ] V] (τ : V →+ V) (g : Δ) : V →+ V :=
  (DistribSMul.toAddMonoidHom V (MonoidAlgebra.of R Δ g)).comp τ

omit [Fintype Δ] in
private theorem smulComp_apply (τ : V →+ V) (g : Δ) (x : V) :
    smulComp R τ g x = MonoidAlgebra.of R Δ g • τ x := rfl

/-- Averaging over `Δ` with `τ`, in the coordinates given by an integral matrix action `a`: the
`j`-th coordinate of the image of `v` is `∑ g, g • τ (∑ i, a g⁻¹ i j • v i)`. -/
private def average (R : Type*) [Semiring R] [Module R[Δ] V] (τ : V →+ V)
    (a : Δ →* Matrix ι ι ℤ) : (ι → V) →+ (ι → V) where
  toFun v j := ∑ g, smulComp R τ g (∑ i, a g⁻¹ i j • v i)
  map_zero' := by ext; simp
  map_add' v w := by ext j; simp [smul_add, Finset.sum_add_distrib]

private theorem average_apply (τ : V →+ V) (a : Δ →* Matrix ι ι ℤ) (v : ι → V) (j : ι) :
    average R τ a v j = ∑ g, smulComp R τ g (∑ i, a g⁻¹ i j • v i) :=
  rfl

omit [DecidableEq ι] in
private theorem sum_smul_sum_smul (a b : Matrix ι ι ℤ) (v : ι → V) (j : ι) :
    ∑ i, b i j • ∑ m, a m i • v m = ∑ m, (a * b) m j • v m := by
  simp_rw [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

private theorem average_mem (τ : V →+ V) (a : Δ →* Matrix ι ι ℤ) (v : ι → V) (h : Δ) (j : ι) :
    ∑ i, a h i j • average R τ a v i =
      MonoidAlgebra.of R Δ h • average R τ a v j := by
  have h1 (g : Δ) : ∑ i, a h i j • smulComp R τ g (∑ m, a g⁻¹ m i • v m) =
      smulComp R τ g (∑ m, a (g⁻¹ * h) m j • v m) := by
    rw [map_mul, ← sum_smul_sum_smul, map_sum]
    simp_rw [map_zsmul]
  calc ∑ i, a h i j • average R τ a v i
      = ∑ g, ∑ i, a h i j • smulComp R τ g (∑ m, a g⁻¹ m i • v m) := by
        simp_rw [average_apply, Finset.smul_sum]
        exact Finset.sum_comm
    _ = ∑ g, smulComp R τ g (∑ m, a (g⁻¹ * h) m j • v m) := Finset.sum_congr rfl fun g _ ↦ h1 g
    _ = ∑ g, MonoidAlgebra.of R Δ h • smulComp R τ g (∑ m, a g⁻¹ m j • v m) :=
        Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ by
          simp only [smulComp_apply, smul_smul, ← map_mul, Equiv.coe_mulLeft,
            mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv]
    _ = MonoidAlgebra.of R Δ h • average R τ a v j := by
        rw [average_apply, Finset.smul_sum]

private theorem average_eq_self (τ : V →+ V)
    (hτ : ∀ x : V, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x)
    (a : Δ →* Matrix ι ι ℤ) {w : ι → V}
    (hw : ∀ g j, ∑ i, a g i j • w i = MonoidAlgebra.of R Δ g • w j) :
    average R τ a w = w := by
  ext j
  simp only [average_apply, hw, smulComp_apply]
  exact hτ (w j)

/-- The matrix `1 - ∑ g, (a g⁻¹)ᵀ ⊗ₖ s g`. For an integral matrix action `a` and integral lifts
`s g` of the matrices of `x ↦ g • τ x`, it lifts the matrix of `1` minus the averaging operator. -/
private def avgMatrix {S : Type*} [CommRing S] (a : Δ → Matrix ι ι S) (s : Δ → Matrix κ κ S) :
    Matrix (ι × κ) (ι × κ) S :=
  1 - ∑ g, (a g⁻¹)ᵀ ⊗ₖ s g

omit [Fintype ι] [Fintype κ] in
private theorem avgMatrix_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (a : Δ → Matrix ι ι S) (s : Δ → Matrix κ κ S) :
    (avgMatrix a s).map f = avgMatrix (fun g ↦ (a g).map f) (fun g ↦ (s g).map f) := by
  ext p q
  simp [avgMatrix, Matrix.sub_apply, Matrix.one_apply, Matrix.sum_apply, apply_ite f]

/-- Conjugating the matrix action `a` by an invertible matrix conjugates `avgMatrix a s`, so its
characteristic polynomial does not change. -/
private theorem charpoly_avgMatrix_eq {S : Type*} [CommRing S] (a a' : Δ → Matrix ι ι S)
    (s : Δ → Matrix κ κ S) {P : Matrix ι ι S} (hP : IsUnit P) (h : ∀ g, P * a g = a' g * P) :
    (avgMatrix a s).charpoly = (avgMatrix a' s).charpoly := by
  obtain ⟨u, rfl⟩ := hP
  set U : Matrix (ι × κ) (ι × κ) S := (↑u⁻¹ : Matrix ι ι S)ᵀ ⊗ₖ 1
  set W : Matrix (ι × κ) (ι × κ) S := (↑u : Matrix ι ι S)ᵀ ⊗ₖ 1
  have hUW : U * W = 1 := by
    rw [← mul_kronecker_mul, ← transpose_mul, u.mul_inv, transpose_one, mul_one, one_kronecker_one]
  have hWU : W * U = 1 := by
    rw [← mul_kronecker_mul, ← transpose_mul, u.inv_mul, transpose_one, mul_one, one_kronecker_one]
  have ha' (g : Δ) (t : Matrix κ κ S) : (a' g)ᵀ ⊗ₖ t = U * ((a g)ᵀ ⊗ₖ t) * W := by
    have : a' g = u.val * a g * u⁻¹.val := by rw [h, mul_assoc, u.mul_inv, mul_one]
    rw [this, transpose_mul, transpose_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul,
      mul_one, mul_assoc]
  have hconj : avgMatrix a' s = U * avgMatrix a s * W := by
    simp only [avgMatrix, ha']
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_sub, sub_mul, mul_one, hUW]
  rw [hconj, charpoly_mul_comm, ← mul_assoc, hWU, one_mul]

/-- Integral matrix actions conjugate over a commutative ring of characteristic zero give
`avgMatrix` the same characteristic polynomial. -/
private theorem charpoly_avgMatrix_eq_of_intertwining {S : Type*} [CommRing S] [CharZero S]
    (a a' : Δ →* Matrix ι ι ℤ) (s : Δ → Matrix κ κ ℤ) {P : Matrix ι ι S} (hP : IsUnit P)
    (h : ∀ g, P * (a g).map (Int.castRingHom S) = (a' g).map (Int.castRingHom S) * P) :
    (avgMatrix (a ·) s).charpoly = (avgMatrix (a' ·) s).charpoly := by
  refine Polynomial.map_injective (Int.castRingHom S) (RingHom.injective_int _) ?_
  rw [← charpoly_map, ← charpoly_map, avgMatrix_map, avgMatrix_map]
  exact charpoly_avgMatrix_eq _ _ _ hP h

section ZMod

variable {ℓ : ℕ} [Module (ZMod ℓ) V]

variable (R ℓ) in
/-- The averaging operator as a `ZMod ℓ`-linear endomorphism. -/
private def averageLin (τ : V →+ V) (a : Δ →* Matrix ι ι ℤ) : Module.End (ZMod ℓ) (ι → V) :=
  (average R τ a).toZModLinearMap ℓ

private theorem mem_ker_one_sub_averageLin_iff {τ : V →+ V}
    (hτ : ∀ x : V, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x)
    (a : Δ →* Matrix ι ι ℤ) (v : ι → V) :
    v ∈ LinearMap.ker (1 - averageLin R ℓ τ a) ↔
      ∀ g j, ∑ i, a g i j • v i = MonoidAlgebra.of R Δ g • v j := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]
  refine ⟨fun hv g j ↦ ?_, fun hv ↦ average_eq_self τ hτ a hv⟩
  rw [averageLin, AddMonoidHom.coe_toZModLinearMap] at hv
  rw [← hv]
  exact average_mem τ a v g j

private theorem isIdempotentElem_one_sub_averageLin {τ : V →+ V}
    (hτ : ∀ x : V, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x)
    (a : Δ →* Matrix ι ι ℤ) : IsIdempotentElem (1 - averageLin R ℓ τ a) := by
  refine IsIdempotentElem.one_sub (LinearMap.ext fun v ↦ ?_)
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
  simp [LinearMap.toMatrix_apply, averageLin, average_apply, Pi.single_apply, Matrix.sum_apply]
  simp [smulComp_apply, hs]

/-- The fixed vectors of the averaging operator form a space whose dimension is read off from
the characteristic polynomial of `avgMatrix a s`. -/
private theorem finrank_ker_one_sub_averageLin [Fact ℓ.Prime] [Module.Finite (ZMod ℓ) V]
    {τ : V →+ V}
    (hτ : ∀ x : V, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x)
    (a : Δ →* Matrix ι ι ℤ) (c : Basis κ (ZMod ℓ) V) (s : Δ → Matrix κ κ ℤ)
    (hs : ∀ g k k', (s g k' k : ZMod ℓ) = c.repr (MonoidAlgebra.of R Δ g • τ (c k)) k') :
    finrank (ZMod ℓ) (LinearMap.ker (1 - averageLin R ℓ τ a)) =
      ((avgMatrix (a ·) s).charpoly.map (Int.castRingHom (ZMod ℓ))).rootMultiplicity 0 := by
  have hid : IsIdempotentElem (1 - averageLin R ℓ τ a) := isIdempotentElem_one_sub_averageLin hτ a
  rw [Module.End.finrank_ker_eq_rootMultiplicity_zero_charpoly_of_isIdempotentElem hid]
  rw [← LinearMap.charpoly_toMatrix _ ((Pi.basis fun _ : ι ↦ c).reindex (Equiv.sigmaEquivProd ι κ)),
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

omit [DecidableEq ι] in
/-- Expanding a vector in a basis and applying a linear form. -/
private theorem sum_repr_mul {K : Type*} [Ring K] (b : Basis ι ℤ L) (f : L →ₗ[ℤ] K) (x : L) :
    ∑ i, (b.repr x i : K) * f (b i) = f x := by
  calc ∑ i, (b.repr x i : K) * f (b i) = f (∑ i, b.repr x i • b i) := by
        simp only [map_sum, map_zsmul, zsmul_eq_mul]
    _ = f x := by rw [b.sum_repr]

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
    (f₂ := (DistribSMul.toAddMonoidHom V (MonoidAlgebra.of R Δ g)).toIntLinearMap.comp
      (b.constr ℤ v)) fun j ↦ ?_), fun hf g j ↦ ?_⟩
  · simp [key, hv]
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
private theorem mem_torsion_int_iff {x : A} :
    x ∈ Submodule.torsion ℤ A ↔ IsOfFinAddOrder x := by
  rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int, AddCommGroup.mem_torsion]

omit [Fintype Δ] in
private theorem smul_mem_torsion (g : Δ) {x : A} (hx : x ∈ Submodule.torsion ℤ A) :
    g • x ∈ Submodule.torsion ℤ A := by
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff x).1 hx
  refine (Submodule.mem_torsion_iff _).2 ⟨n, ?_⟩
  rw [Submonoid.smul_def] at hn ⊢
  rw [← smul_comm, hn, smul_zero]

variable (Δ A) in
/-- The action of `Δ` on the quotient of `A` by its torsion. -/
private def torsionQuotRep : Δ →* Module.End ℤ (A ⧸ Submodule.torsion ℤ A) where
  toFun g := (Submodule.torsion ℤ A).mapQ _ (DistribSMul.toLinearMap ℤ A g)
    fun _ hx ↦ smul_mem_torsion g hx
  map_one' := by
    ext x
    change Submodule.Quotient.mk ((1 : Δ) • x) = Submodule.Quotient.mk x
    rw [one_smul]
  map_mul' g h := by
    ext x
    change Submodule.Quotient.mk ((g * h) • x) = Submodule.Quotient.mk (g • h • x)
    rw [mul_smul]

omit [Fintype Δ] in
private theorem torsionQuotRep_mk (g : Δ) (a : A) :
    torsionQuotRep Δ A g (Submodule.Quotient.mk a) = Submodule.Quotient.mk (g • a) :=
  rfl

/-- Equivariant additive maps from `A` killing the torsion of `A` are the equivariant `ℤ`-linear
maps from the quotient of `A` by its torsion. -/
private def torsionEquiv :
    {f : A →+ V // (∀ (g : Δ) a, f (g • a) = MonoidAlgebra.of R Δ g • f a) ∧
        ∀ a, IsOfFinAddOrder a → f a = 0} ≃
      {f : (A ⧸ Submodule.torsion ℤ A) →ₗ[ℤ] V //
        ∀ g x, f (torsionQuotRep Δ A g x) = MonoidAlgebra.of R Δ g • f x} where
  toFun f := ⟨(Submodule.torsion ℤ A).liftQ f.val.toIntLinearMap
    fun x hx ↦ f.property.2 x (mem_torsion_int_iff.1 hx), fun g x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H a => exact f.property.1 g a⟩
  invFun f := ⟨(f.val.comp (Submodule.torsion ℤ A).mkQ).toAddMonoidHom,
    fun g a ↦ by simpa [torsionQuotRep_mk] using f.property g (Submodule.Quotient.mk a),
    fun a ha ↦ by
      simp [(Submodule.Quotient.mk_eq_zero _).2 (mem_torsion_int_iff.2 ha)]⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl

end Torsion

section Forms

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K] [CharZero K]

omit [Fintype Δ] in
private theorem map_eq_zero_of_mem_torsion (φ : A →+ K) {x : A}
    (hx : x ∈ Submodule.torsion ℤ A) : φ x = 0 := by
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff x).1 hx
  have h : (n : ℤ) • φ x = 0 := by rw [← map_zsmul, ← Submonoid.smul_def, hn, map_zero]
  rw [zsmul_eq_mul, mul_eq_zero] at h
  exact h.resolve_left (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero n))

/-- An additive form on `A` with values in a field of characteristic zero, as a form on the
quotient of `A` by its torsion. -/
private def torsionForm (φ : A →+ K) : (A ⧸ Submodule.torsion ℤ A) →ₗ[ℤ] K :=
  (Submodule.torsion ℤ A).liftQ φ.toIntLinearMap fun _ hx ↦ map_eq_zero_of_mem_torsion φ hx

omit [Fintype Δ] in
private theorem torsionForm_torsionQuotRep [DistribMulAction Δ A] {Z : Type*} [MulAction Δ Z]
    {Λ : Z → A →+ K} (hΛg : ∀ (g : Δ) z a, Λ (g • z) (g • a) = Λ z a) (g : Δ) (z : Z)
    (x : A ⧸ Submodule.torsion ℤ A) :
    torsionForm (Λ z) (torsionQuotRep Δ A g x) = torsionForm (Λ (g⁻¹ • z)) x := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    change Λ z (g • a) = Λ (g⁻¹ • z) a
    rw [← hΛg g (g⁻¹ • z) a, smul_inv_smul]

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
  exact sum_repr_mul b (torsionForm (Λ z)) (Submodule.Quotient.mk a)

end Forms

variable (Δ) in
/-- The permutation matrices of an action of `Δ` on a finite set `Z`. -/
private def permHom (Z : Type*) [MulAction Δ Z] [Fintype Z] [DecidableEq Z] :
    Δ →* Matrix Z Z ℤ where
  toFun g := Matrix.of fun z y ↦ if z = g • y then 1 else 0
  map_one' := by ext z y; simp [Matrix.one_apply]
  map_mul' g h := by ext z y; simp [Matrix.mul_apply, mul_smul]

end EquivariantCount

open EquivariantCount in
/-- **Counting equivariant maps from a lattice into a Higman-projective module.** Let `V` be a
finite Higman-projective `R[Δ]`-module killed by a prime `ℓ`, let `Z` be a finite `Δ`-set, and let
`A` be a finitely generated abelian group with an action of `Δ`, of rank at most the size of `Z`.
Suppose that `A` carries linearly independent additive forms `Λ z`, for `z ∈ Z`, with values in a
field of characteristic zero, permuted by `Δ` as `Z` is: `Λ (g • z) (g • a) = Λ z a`. Then the
equivariant additive maps `A → V` killing the torsion of `A` are as many as the equivariant maps
`Z → V`.

The forms identify `A` with the permutation lattice `ℤ^Z` after extending scalars to `K`: the
quotient of `A` by its torsion and `ℤ^Z` are lattices whose actions become conjugate over `K`, and
Higman's criterion makes the count of equivariant maps depend only on this conjugacy class. -/
theorem IsHigmanProjective.natCard_equivariant_addMonoidHom_eq_natCard_equivariant {ℓ : ℕ}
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
  have hPg (g : Δ) : P * (latticeMatrix (torsionQuotRep Δ A) b g).map (Int.castRingHom K) =
      (permHom Δ Z g).map (Int.castRingHom K) * P := by
    ext z j
    trans torsionForm (Λ (g⁻¹ • z)) (b j)
    · rw [Matrix.mul_apply, ← torsionForm_torsionQuotRep hΛg, ← sum_repr_mul b]
      simp [P, latticeMatrix_apply, mul_comm]
    · simp [Matrix.mul_apply, permHom, P, ← inv_smul_eq_iff (a := z)]
  rw [Nat.card_congr torsionEquiv,
    Nat.card_congr (equivariantLinearMapEquiv (torsionQuotRep Δ A) b),
    hV.natCard_matrixEquivariant_eq hℓ _ (permHom Δ Z) hP hPg]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp [permHom, ite_smul])

end TauCeti
