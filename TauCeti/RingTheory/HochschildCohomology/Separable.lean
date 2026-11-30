/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.HochschildCohomology.Bimodule
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Hochschild cohomology of a separable algebra vanishes in positive degree

A separability idempotent for an `R`-algebra `A` is an element `e = ∑ᵢ xᵢ ⊗ yᵢ` of `A ⊗[R] A`
with `∑ᵢ xᵢ yᵢ = 1` and `(a ⊗ 1) e = e (1 ⊗ a)` for every `a : A`. For such an `e` and any
`A`-bimodule `M`, every Hochschild cocycle `ψ` of positive degree `n + 1` is the coboundary of
the `n`-cochain `(a₁, …, aₙ) ↦ ∑ᵢ xᵢ ψ(yᵢ, a₁, …, aₙ)`. Hence `HHⁿ⁺¹(A, M) = 0`.

The ground ring `R` (with `e = 1 ⊗ 1`) and the matrix algebras `Matrix ι ι R` (with
`e = ∑ⱼ Eⱼᵣ ⊗ Eᵣⱼ` for a fixed index `r`) have separability idempotents. This gives the Check of
the DGAInfinity roadmap, §8.1, that `R` and `M₂(R)` both have `HH^{≥1} = 0`, with `HH⁰(A, A)` the
centre (`TauCeti.mem_hochschildBimoduleCocycles_zero_iff`).

## Main definitions

* `TauCeti.IsSeparabilityIdempotent`: `e ∈ A ⊗[R] A` with `∑ᵢ xᵢ yᵢ = 1` and
  `(a ⊗ 1) e = e (1 ⊗ a)`.

## Main results

* `TauCeti.IsSeparabilityIdempotent.hochschildBimoduleCocycles_le_coboundaries`: in positive
  degree every cocycle is a coboundary.
* `TauCeti.hochschildBimoduleCohomology.subsingleton_succ_of_isSeparabilityIdempotent`:
  `HHⁿ⁺¹(A, M) = 0`.
* `TauCeti.isSeparabilityIdempotent_one_tmul_one`,
  `TauCeti.isSeparabilityIdempotent_matrix_sum_single`: separability idempotents for `R` and
  for matrix algebras over `R`.
-/

public section

noncomputable section

open MulOpposite TensorProduct

namespace TauCeti

section Idempotent

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- An element `e = ∑ᵢ xᵢ ⊗ yᵢ` of `A ⊗[R] A` is a separability idempotent when its product
`∑ᵢ xᵢ yᵢ` is `1` and `(a ⊗ 1) e = e (1 ⊗ a)` for every `a : A`. -/
def IsSeparabilityIdempotent (e : A ⊗[R] A) : Prop :=
  LinearMap.mul' R A e = 1 ∧ ∀ a : A, (a ⊗ₜ[R] (1 : A)) * e = e * ((1 : A) ⊗ₜ[R] a)

/-- The ground ring has the separability idempotent `1 ⊗ 1`. -/
theorem isSeparabilityIdempotent_one_tmul_one :
    IsSeparabilityIdempotent R R ((1 : R) ⊗ₜ[R] (1 : R)) := by
  refine ⟨by simp, fun a ↦ ?_⟩
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [show a ⊗ₜ[R] (1 : R) = (a • (1 : R)) ⊗ₜ[R] (1 : R) by rw [smul_eq_mul, mul_one], smul_tmul,
    smul_eq_mul, mul_one]

end Idempotent

section Vanishing

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

omit [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] in
/-- The contracting cochain `(a₁, …, aₙ) ↦ ∑ᵢ xᵢ ψ(yᵢ, a₁, …, aₙ)` of a finite family. -/
private def separabilityCochain {ι : Type*} (s : Finset ι) (x y : ι → A) {n : ℕ}
    (ψ : (Fin (n + 1) → A) →ₘₗ[R] M) : (Fin n → A) →ₘₗ[R] M :=
  ∑ i ∈ s, x i • ψ.curryLeft (y i)

omit [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] in
private theorem separabilityCochain_apply {ι : Type*} (s : Finset ι) (x y : ι → A) {n : ℕ}
    (ψ : (Fin (n + 1) → A) →ₘₗ[R] M) (a : Fin n → A) :
    separabilityCochain s x y ψ a = ∑ i ∈ s, x i • ψ (Fin.cons (y i) a) := by
  simp [separabilityCochain]

private theorem init_cons {α : Type*} {n : ℕ} (z : α) (a : Fin (n + 1) → α) :
    Fin.init (Fin.cons z a : Fin (n + 2) → α) = Fin.cons z (Fin.init a) := by
  funext k
  cases k using Fin.cases with
  | zero => rfl
  | succ k => rfl

omit [SMulCommClass A Aᵐᵒᵖ M] in
/-- The cocycle identity at `(yᵢ, a₀, …, aₙ)`, in the form used by the contraction. -/
private theorem coboundary_cons_eq {n : ℕ} (ψ : (Fin (n + 1) → A) →ₘₗ[R] M) (z : A)
    (a : Fin (n + 1) → A) :
    hochschildBimoduleCoboundary R A M (n + 1) ψ (Fin.cons z a) =
      z • ψ a - ψ (Fin.cons (z * a 0) (Fin.tail a)) -
        (∑ k : Fin n, (-1 : ℤ) ^ ((k : ℕ) + 1) •
          ψ (Fin.cons z (Fin.contractNth k.castSucc (· * ·) a))) -
        (-1 : ℤ) ^ (n + 1) • op (a (Fin.last n)) • ψ (Fin.cons z (Fin.init a)) := by
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.castSucc_zero, Fin.val_zero, zero_add, pow_one,
    neg_one_zsmul, Fin.contractNth_zero_cons, Fin.val_succ, ← Fin.succ_castSucc,
    Fin.contractNth_succ_cons, init_cons, ← Fin.succ_last, Fin.cons_succ]
  simp only [pow_succ, mul_neg_one, neg_zsmul, Finset.sum_neg_distrib]
  abel

/-- For a finite family with `∑ᵢ xᵢ yᵢ = 1` and `∑ᵢ a xᵢ ⊗ yᵢ = ∑ᵢ xᵢ ⊗ yᵢ a` (tested against
every bilinear map), the contracting cochain of a positive-degree cocycle has that cocycle as its
coboundary. -/
private theorem hochschildBimoduleCoboundary_separabilityCochain {ι : Type*} (s : Finset ι)
    (x y : ι → A) (hxy : ∑ i ∈ s, x i * y i = 1)
    (hcomm : ∀ (a : A) (T : A →ₗ[R] A →ₗ[R] M),
      ∑ i ∈ s, T (a * x i) (y i) = ∑ i ∈ s, T (x i) (y i * a))
    {n : ℕ} (ψ : (Fin (n + 1) → A) →ₘₗ[R] M)
    (hψ : hochschildBimoduleCoboundary R A M (n + 1) ψ = 0) :
    hochschildBimoduleCoboundary R A M n (separabilityCochain s x y ψ) = ψ := by
  ext a
  -- The bilinear map `(u, v) ↦ u • ψ(v, b)`.
  let T (b : Fin n → A) : A →ₗ[R] A →ₗ[R] M :=
    LinearMap.mk₂ R (fun u v ↦ u • ψ (Fin.cons v b)) (fun u u' v ↦ add_smul u u' _)
      (fun r u v ↦ by simp [smul_assoc]) (fun u v v' ↦ by rw [MultilinearMap.cons_add, smul_add])
      (fun r u v ↦ by rw [MultilinearMap.cons_smul, smul_comm, RingHom.id_apply])
  have hleft : ∑ i ∈ s, x i • ψ (Fin.cons (y i * a 0) (Fin.tail a)) =
      a 0 • ∑ i ∈ s, x i • ψ (Fin.cons (y i) (Fin.tail a)) := by
    have h := (hcomm (a 0) (T (Fin.tail a))).symm
    simp only [T, LinearMap.mk₂_apply, mul_smul] at h
    rw [h, Finset.smul_sum]
  have hunit : ∑ i ∈ s, x i • y i • ψ a = ψ a := by
    simp only [← mul_smul, ← Finset.sum_smul, hxy, one_smul]
  have hsum := congrArg (fun m ↦ m) (Finset.sum_congr rfl fun i (_ : i ∈ s) ↦
    congrArg (x i • ·) (congrArg (fun φ ↦ φ (Fin.cons (y i) a)) hψ))
  simp only [zero_apply, smul_zero, Finset.sum_const_zero, coboundary_cons_eq, smul_sub,
    Finset.sum_sub_distrib, Finset.smul_sum, smul_comm (x _) ((-1 : ℤ) ^ _),
    smul_comm (x _) (op _)] at hsum
  rw [hunit, hleft, Finset.sum_comm, Finset.smul_sum, sub_sub, sub_sub, sub_eq_zero] at hsum
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add]
  simp only [separabilityCochain_apply, Finset.smul_sum]
  rw [hsum, add_assoc]

variable (R A M) in
/-- **Separable algebras have no Hochschild cohomology in positive degree.** For a separability
idempotent `e`, every Hochschild cocycle of degree `n + 1` with coefficients in any bimodule is a
coboundary. -/
theorem IsSeparabilityIdempotent.hochschildBimoduleCocycles_le_coboundaries {e : A ⊗[R] A}
    (he : IsSeparabilityIdempotent R A e) (n : ℕ) :
    hochschildBimoduleCocycles R A M (n + 1) ≤ hochschildBimoduleCoboundaries R A M (n + 1) := by
  intro ψ hψ
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset e
  obtain ⟨hmul, hcomm⟩ := he
  rw [mem_hochschildBimoduleCoboundaries_succ_iff]
  refine ⟨separabilityCochain S Prod.fst Prod.snd ψ,
    hochschildBimoduleCoboundary_separabilityCochain S Prod.fst Prod.snd ?_ ?_ ψ
      (mem_hochschildBimoduleCocycles_iff.mp hψ)⟩
  · simpa [map_sum] using hmul
  · intro a T
    have h := congrArg (TensorProduct.lift T) (hcomm a)
    simpa [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sum] using h

end Vanishing

namespace hochschildBimoduleCohomology

variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

variable (M) in
/-- **`HHⁿ⁺¹(A, M) = 0` for a separable algebra `A`** and every `A`-bimodule `M`. -/
theorem subsingleton_succ_of_isSeparabilityIdempotent {e : A ⊗[R] A}
    (he : IsSeparabilityIdempotent R A e) (n : ℕ) :
    Subsingleton (hochschildBimoduleCohomology R A M (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨ψ, rfl⟩ := mk_surjective R A M (n + 1) z
  rw [mk_eq_zero_iff]
  exact he.hochschildBimoduleCocycles_le_coboundaries R A M n ψ.property

end hochschildBimoduleCohomology

section Matrix

variable (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem mul_single_one_eq_sum (a : Matrix ι ι R) (j r : ι) :
    a * Matrix.single j r (1 : R) = ∑ k, Matrix.single k r (a k j) := by
  ext u v
  by_cases h : r = v <;> simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, h]

private theorem single_one_mul_eq_sum (a : Matrix ι ι R) (r j : ι) :
    Matrix.single r j (1 : R) * a = ∑ l, Matrix.single r l (a j l) := by
  ext u v
  by_cases h : r = u <;> simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, h]

/-- For a fixed index `r`, `∑ⱼ Eⱼᵣ ⊗ Eᵣⱼ` is a separability idempotent of the matrix algebra. -/
theorem isSeparabilityIdempotent_matrix_sum_single (r : ι) :
    IsSeparabilityIdempotent R (Matrix ι ι R)
      (∑ j, Matrix.single j r (1 : R) ⊗ₜ[R] Matrix.single r j (1 : R)) := by
  refine ⟨?_, fun a ↦ ?_⟩
  · simp only [map_sum, LinearMap.mul'_apply, Matrix.single_mul_single_same, mul_one]
    exact Matrix.sum_single_one
  · simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, mul_single_one_eq_sum, single_one_mul_eq_sum, sum_tmul, tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_one (a j l), ← smul_eq_mul, ← Matrix.smul_single, ← Matrix.smul_single, smul_tmul]

end Matrix

end TauCeti
