/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.NumberTheory.DedekindDomain.RelNorm
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Norms on a Kummer cover as products of conjugates

Let `A` be a domain containing a primitive `e`-th root of unity `ζ`, let `f ∈ A` be nonzero, and
let `σ` be the `A`-algebra automorphism `y ↦ ζ y` of the standard cover `S = A[y] ⧸ (y ^ e - f)`,
which `TauCeti.standardTameCoverAut` provides. The norm from `S` to `A` is the product of the
`e` conjugates `σ ^ i`: `N(r) = r · σ r ⋯ σ ^ (e - 1) r` in `S`. No Galois theory is needed. If
`M` is the matrix of multiplication by `r` in the basis `1, y, …, y ^ (e - 1)` and `V` is the
Vandermonde matrix of `y, ζ y, …, ζ ^ (e - 1) y`, applying `σ ^ i` to the identity
`r y ^ j = ∑ₖ M k j y ^ k` gives `V M = diag(σ ^ i r) V`. The determinant of `V` is a product of
the nonzerodivisors `(ζ ^ j - ζ ^ i) y`, so it cancels.

When `A` and `S` are Dedekind domains, the same holds for ideals: `∏ i < e, σ ^ i (I)` is the
extension of the relative norm of `I`. When `A` is moreover a principal ideal domain this
extension is principal, so the automorphism of `Cl(S)` induced by `σ` satisfies
`1 + σ + ⋯ + σ ^ (e - 1) = 0`. For the cyclic cover `y ^ p = f(x)` over `A = K[x]`, this is the
relation `1 + ζ + ⋯ + ζ ^ (p - 1) = 0` satisfied by the automorphism `ζ` of the Jacobian, read on
`Cl(K[x, y] ⧸ (y ^ p - f(x)))`.

## Main results

* `TauCeti.algebraMap_norm_standardTameCover_eq_prod`: `N(r) = ∏ i < e, σ ^ i r`.
* `TauCeti.prod_map_standardTameCover_eq_map_relNorm`: `∏ i < e, σ ^ i (I)` is the extension of
  `Ideal.relNorm A I`.
* `TauCeti.prod_classGroup_mulEquiv_standardTameCover_eq_one`: over a principal ideal domain,
  `∏ i < e, σ ^ i [I] = 1` in the class group of `S`.

## References

* E. F. Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*,
  Math. Ann. 310 (1998), 447–471, Section 3.
-/

public section

open Polynomial

namespace TauCeti

variable {A : Type*} [CommRing A] {f : A} {e : ℕ} {ζ : A}
  {σ : standardTameCover A f e ≃ₐ[A] standardTameCover A f e}

/-- The power `σ ^ i` of `y ↦ ζ y` is `y ↦ ζ ^ i y`. -/
private theorem pow_apply_root
    (hσ : σ (AdjoinRoot.root _) = algebraMap A _ ζ * AdjoinRoot.root _) (i : ℕ) :
    (σ ^ i) (AdjoinRoot.root _) = algebraMap A _ (ζ ^ i) * AdjoinRoot.root _ := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, hσ, pow_succ,
      map_mul, mul_assoc]

/-- A nonzero scalar multiple of a nonzerodivisor of the cover is a nonzerodivisor: the cover is
free, hence flat, over the domain `A`. -/
private theorem smul_mem_nonZeroDivisors_of_ne_zero [IsDomain A] [NeZero e] {a : A} (ha : a ≠ 0)
    {s : standardTameCover A f e} (hs : s ∈ nonZeroDivisors (standardTameCover A f e)) :
    a • s ∈ nonZeroDivisors (standardTameCover A f e) := by
  have := (monic_X_pow_sub_C f (NeZero.ne e)).free_adjoinRoot
  have hreg : IsSMulRegular (standardTameCover A f e) a :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
  refine mem_nonZeroDivisors_iff_right.mpr fun y hy ↦ hreg (?_ : a • y = a • 0)
  rw [smul_zero]
  refine mem_nonZeroDivisors_iff_right.mp hs _ ?_
  rw [smul_mul_assoc, ← mul_smul_comm, hy]

/-- **The norm on a Kummer cover is the product of the conjugates.** If `ζ` is a primitive
`e`-th root of unity in the domain `A`, `f ≠ 0`, and `σ` is the automorphism `y ↦ ζ y` of
`A[y] ⧸ (y ^ e - f)`, then the norm of `r` to `A` is `r · σ r ⋯ σ ^ (e - 1) r`. -/
theorem algebraMap_norm_standardTameCover_eq_prod [IsDomain A] [NeZero e]
    (hζ : IsPrimitiveRoot ζ e) (hf : f ≠ 0)
    (hσ : σ (AdjoinRoot.root _) = algebraMap A _ ζ * AdjoinRoot.root _)
    (r : standardTameCover A f e) :
    algebraMap A _ (Algebra.norm A r) = ∏ i ∈ Finset.range e, (σ ^ i) r := by
  classical
  let b := AdjoinRoot.basisXPowSubC e f
  let y : standardTameCover A f e := AdjoinRoot.root _
  let V := Matrix.vandermonde fun i : Fin e ↦ ζ ^ (i : ℕ) • y
  -- `V i j = σ ^ i (y ^ j)`
  have hV : ∀ i j, V i j = (σ ^ (i : ℕ)) (b j) := fun i j ↦ by
    simp [V, b, y, map_pow, pow_apply_root hσ, Algebra.smul_def]
  -- applying `σ ^ i` to `r y ^ j = ∑ₖ M k j y ^ k` gives `V M = diag(σ ^ i r) V`
  have hVM : V * (Algebra.leftMulMatrix b r).map (algebraMap A _) =
      Matrix.diagonal (fun i : Fin e ↦ (σ ^ (i : ℕ)) r) * V := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul, hV]
    conv_rhs => rw [← map_mul, ← b.sum_repr (r * b j), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hV, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.smul_def,
      map_mul (σ ^ (i : ℕ)), AlgEquiv.commutes, mul_comm]
  -- `det V = ∏_{i < j} (ζ ^ j - ζ ^ i) y` is a nonzerodivisor
  have hdet : V.det ∈ nonZeroDivisors (standardTameCover A f e) := by
    rw [Matrix.det_vandermonde]
    refine Submonoid.prod_mem _ fun i _ ↦ Submonoid.prod_mem _ fun j hj ↦ ?_
    rw [← sub_smul]
    refine smul_mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr fun h ↦ ?_)
      ((standardTameCover_root_mem_nonZeroDivisors_iff (NeZero.ne e)).mpr
        (mem_nonZeroDivisors_of_ne_zero hf))
    exact (Finset.mem_Ioi.mp hj).ne' (Fin.ext (hζ.pow_inj j.isLt i.isLt h))
  have hM : ((Algebra.leftMulMatrix b r).map (algebraMap A (standardTameCover A f e))).det =
      algebraMap A (standardTameCover A f e) (Algebra.leftMulMatrix b r).det :=
    (RingHom.map_det _ _).symm
  have h := congrArg Matrix.det hVM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hM, ← Algebra.norm_eq_matrix_det,
    mul_comm _ V.det, mul_cancel_left_mem_nonZeroDivisors hdet] at h
  rw [h, Fin.prod_univ_eq_prod_range (fun i ↦ (σ ^ i) r)]

/-- **The product of the conjugates of an ideal is its extended norm.** If `ζ` is a primitive
`e`-th root of unity, `f ≠ 0`, `A` and `S = A[y] ⧸ (y ^ e - f)` are Dedekind domains and `σ` is
`y ↦ ζ y`, then `I · σ I ⋯ σ ^ (e - 1) I` is the extension to `S` of `Ideal.relNorm A I`. -/
theorem prod_map_standardTameCover_eq_map_relNorm [NeZero e] [IsDedekindDomain A]
    [IsDedekindDomain (standardTameCover A f e)] (hζ : IsPrimitiveRoot ζ e) (hf : f ≠ 0)
    (hσ : σ (AdjoinRoot.root _) = algebraMap A _ ζ * AdjoinRoot.root _)
    (I : Ideal (standardTameCover A f e)) :
    ∏ i ∈ Finset.range e, I.map (σ ^ i) = (Ideal.relNorm A I).map (algebraMap A _) := by
  have := (monic_X_pow_sub_C f (NeZero.ne e)).free_adjoinRoot
  refine Ideal.prod_map_algEquiv_eq_map_relNorm ?_ (fun x ↦ ?_) I
  · rw [Finset.card_range, (standardTameCover_free A f e NeZero.one_le).2]
  · rw [Algebra.intNorm_eq_norm, algebraMap_norm_standardTameCover_eq_prod hζ hf hσ]

/-- **`1 + σ + ⋯ + σ ^ (e - 1)` kills the class group.** If moreover `A` is a principal ideal
domain, then for every ideal class `c` of `S = A[y] ⧸ (y ^ e - f)`, the product of its images
under the automorphisms `σ ^ i`, `i < e`, of `Cl(S)` is trivial. -/
theorem prod_classGroup_mulEquiv_standardTameCover_eq_one [NeZero e] [IsDomain A]
    [IsPrincipalIdealRing A] [IsDedekindDomain (standardTameCover A f e)]
    (hζ : IsPrimitiveRoot ζ e) (hf : f ≠ 0)
    (hσ : σ (AdjoinRoot.root _) = algebraMap A _ ζ * AdjoinRoot.root _)
    (c : ClassGroup (standardTameCover A f e)) :
    ∏ i ∈ Finset.range e, ClassGroup.mulEquiv (σ ^ i).toRingEquiv c = 1 := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  simp only [ClassGroup.mulEquiv_mk0]
  rw [← map_prod, ClassGroup.mk0_eq_one_iff, Submonoid.coe_finsetProd]
  -- the class of `∏ σ ^ i (I)` is that of the extension of the principal ideal `relNorm A I`
  have key : ∀ i, Ideal.map (σ ^ i).toRingEquiv (I : Ideal (standardTameCover A f e)) =
      Ideal.map (σ ^ i) (I : Ideal (standardTameCover A f e)) := fun i ↦ by
    ext y
    simp [Ideal.mem_map_of_equiv]
  simp only [key]
  rw [prod_map_standardTameCover_eq_map_relNorm hζ hf hσ]
  have : (Ideal.relNorm A (I : Ideal (standardTameCover A f e))).IsPrincipal :=
    IsPrincipalIdealRing.principal _
  infer_instance

end TauCeti
