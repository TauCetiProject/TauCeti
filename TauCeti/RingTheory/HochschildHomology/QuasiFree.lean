/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildHomology.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Vanishing of Hochschild homology for quasi-free algebras

Let `A` be an algebra over a commutative ring `k`. Suppose that `δ : A → A ⊗ A ⊗ A` is a `k`-linear
derivation, for the outer `A`-bimodule structure, such that `δ x` is sent to `x ⊗ 1 - 1 ⊗ x` by
`a ⊗ b ⊗ c ↦ a b ⊗ c - a ⊗ b c` (`TauCeti.tensorMulDiff`). That map takes values in the bimodule
`Ω¹A` of noncommutative differentials, the kernel of the multiplication `A ⊗ A → A`, and
`x ↦ x ⊗ 1 - 1 ⊗ x` is, up to sign, the universal derivation. So `δ` amounts to a bimodule splitting
of `A ⊗ A ⊗ A → Ω¹A`. When `A` is projective over `k`, such a splitting exists exactly when `Ω¹A` is
a projective bimodule, that is, when `A` is quasi-free in the sense of Cuntz and Quillen.

This file proves that `HHₙ(A, M) = 0` for every `A`-bimodule `M` and every `n ≥ 2` as soon as `δ`
exists, with no hypothesis on `A` as a `k`-module. The proof is an explicit contraction: with
`H (m ⊗ x ⊗ t) = m δ(x) ⊗ t` and `s₀` the degeneracy inserting `1` next to the coefficient, one has
`b H + H b = s₀ d₀ - 1` in degrees at least two and `b s₀ + s₀ b = s₀ d₀` in positive degrees, where
`d₀` is the zeroth face. So `s₀ - H` contracts the Hochschild complex in degrees at least two.

## Main definitions

* `TauCeti.tensorMulDiff`: the map `a ⊗ b ⊗ c ↦ a b ⊗ c - a ⊗ b c`.

## Main results

* `TauCeti.range_hochschildBoundary_eq_ker_of_derivation`: if `δ` exists, Hochschild cycles of
  degree at least two are boundaries.
* `TauCeti.isZero_hochschildHomology_add_two_of_derivation`: if `δ` exists, `HHₙ₊₂(A, M) = 0`.

## References

* J. Cuntz, D. Quillen, *Algebra extensions and nonsingularity*, J. Amer. Math. Soc. 8 (1995),
  §3 (quasi-free algebras).
* J.-L. Loday, *Cyclic Homology*, §3.1 (the case of tensor algebras).
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]

/-- The map `a ⊗ b ⊗ c ↦ a b ⊗ c - a ⊗ b c`. -/
noncomputable def tensorMulDiff : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
  LinearMap.rTensor A (LinearMap.mul' k A) ∘ₗ (TensorProduct.assoc k A A A).symm.toLinearMap -
    LinearMap.lTensor A (LinearMap.mul' k A)

variable {k A} in
/-- The value of `tensorMulDiff` on pure tensors. -/
@[simp]
theorem tensorMulDiff_tmul (a b c : A) :
    tensorMulDiff k A (a ⊗ₜ (b ⊗ₜ c)) = (a * b) ⊗ₜ c - a ⊗ₜ (b * c) := by
  simp [tensorMulDiff]

variable {k A} in
/-- `tensorMulDiff` is linear for the left multiplication of `A` on the first tensor factor. -/
theorem tensorMulDiff_tmul_mul (a : A) (w : A ⊗[k] (A ⊗[k] A)) :
    tensorMulDiff k A (a ⊗ₜ (1 ⊗ₜ 1) * w) = a ⊗ₜ 1 * tensorMulDiff k A w := by
  induction w with
  | add w w' h h' => simp only [mul_add, map_add, h, h']
  | tmul b w =>
    induction w with
    | add w w' h h' => simp only [TensorProduct.tmul_add, mul_add, map_add, h, h']
    | tmul c d => simp [mul_sub, mul_assoc]

/-- Prepending an entry to a tensor power, as a bilinear map. -/
private noncomputable def prepend (n : ℕ) : A →ₗ[k] ⨂[k]^n A →ₗ[k] ⨂[k]^(n + 1) A :=
  TensorProduct.curry (finConsEquiv k fun _ : Fin (n + 1) ↦ A).toLinearMap

variable [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]

/-- The map `a ⊗ w ↦ (m ⊗ t ↦ m a ⊗ f w t)`. -/
private noncomputable def insertVia {W : Type u} [AddCommGroup W] [Module k W] {n p : ℕ}
    (f : W →ₗ[k] ⨂[k]^n A →ₗ[k] ⨂[k]^p A) :
    A ⊗[k] W →ₗ[k] hochschildChains k A M n →ₗ[k] hochschildChains k A M p :=
  TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id k) M (⨂[k]^n A) M (⨂[k]^p A) ∘ₗ
    (Algebra.lsmul k k M).toLinearMap ∘ₗ (opLinearEquiv k (M := A)).toLinearMap).compl₂ f)

/-- The map `a ⊗ b ↦ (m ⊗ t ↦ m a ⊗ b ⊗ t)`. -/
private noncomputable def insertPair (n : ℕ) :
    A ⊗[k] A →ₗ[k] hochschildChains k A M n →ₗ[k] hochschildChains k A M (n + 1) :=
  insertVia k A M (prepend k A n)

/-- The map `a ⊗ b ⊗ c ↦ (m ⊗ t ↦ m a ⊗ b ⊗ c ⊗ t)`. -/
private noncomputable def insertTriple (n : ℕ) :
    A ⊗[k] (A ⊗[k] A) →ₗ[k] hochschildChains k A M n →ₗ[k] hochschildChains k A M (n + 2) :=
  insertVia k A M (TensorProduct.lift
    ((LinearMap.llcomp k _ _ _ ∘ₗ prepend k A (n + 1)).compl₂ (prepend k A n)))

variable {k A M} {n : ℕ}

@[simp]
private theorem insertPair_tmul (a b : A) (m : M) (t : Fin n → A) :
    insertPair k A M n (a ⊗ₜ b) (m ⊗ₜ tprod k t) =
      (op a • m) ⊗ₜ tprod k (Fin.cons b t : Fin (n + 1) → A) := by
  simp [insertPair, insertVia, prepend, finConsEquiv_tmul]

@[simp]
private theorem insertTriple_tmul (a b c : A) (m : M) (t : Fin n → A) :
    insertTriple k A M n (a ⊗ₜ (b ⊗ₜ c)) (m ⊗ₜ tprod k t) =
      (op a • m) ⊗ₜ tprod k (Fin.cons b (Fin.cons c t : Fin (n + 1) → A) : Fin (n + 2) → A) := by
  simp [insertTriple, insertVia, prepend, finConsEquiv_tmul]

/-- The map `m ⊗ x ⊗ t ↦ m a ⊗ b ⊗ c ⊗ t`, where `δ x = a ⊗ b ⊗ c`. -/
private noncomputable def insertDer (δ : A →ₗ[k] A ⊗[k] (A ⊗[k] A)) (n : ℕ) :
    hochschildChains k A M (n + 1) →ₗ[k] hochschildChains k A M (n + 2) :=
  TensorProduct.lift (insertTriple k A M n ∘ₗ δ) ∘ₗ
    (TensorProduct.leftComm k M A (⨂[k]^n A)).toLinearMap ∘ₗ
      LinearMap.lTensor M (finConsEquiv k fun _ : Fin (n + 1) ↦ A).symm.toLinearMap

@[simp]
private theorem insertDer_tmul_tprod (δ : A →ₗ[k] A ⊗[k] (A ⊗[k] A)) (m : M)
    (a : Fin (n + 1) → A) : insertDer δ n (m ⊗ₜ tprod k a) =
      insertTriple k A M n (δ (a 0)) (m ⊗ₜ tprod k (Fin.tail a)) := by
  simp [insertDer, finConsEquiv_symm_tprod]

variable [Module A M] [IsScalarTower k A M]

/-- The first two faces of `m a ⊗ b ⊗ c ⊗ t` differ by `m (a b) ⊗ c ⊗ t - m a ⊗ b c ⊗ t`. -/
private theorem face_zero_sub_face_one_insertTriple (w : A ⊗[k] (A ⊗[k] A)) (m : M)
    (t : Fin n → A) :
    hochschildChainFace k A M (n + 1) 0 (insertTriple k A M n w (m ⊗ₜ tprod k t)) -
        hochschildChainFace k A M (n + 1) 1 (insertTriple k A M n w (m ⊗ₜ tprod k t)) =
      insertPair k A M n (tensorMulDiff k A w) (m ⊗ₜ tprod k t) := by
  induction w with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, ← hx, ← hy]; abel
  | tmul a w =>
    induction w with
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ← hx, ← hy]; abel
    | tmul b c =>
      have h := hochschildChainFace_castSucc_succ_tmul_tprod (k := k) (0 : Fin (n + 1)) (op a • m)
        (Fin.cons b (Fin.cons c t : Fin (n + 1) → A) : Fin (n + 2) → A)
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.contractNth_zero_cons,
        Fin.cons_zero, Fin.tail_cons] at h
      simp [h, mul_smul]

/-- The third face of `m a ⊗ b ⊗ c ⊗ x ⊗ t` is `m a ⊗ b ⊗ c x ⊗ t`. -/
private theorem face_two_insertTriple (w : A ⊗[k] (A ⊗[k] A)) (m : M) (t : Fin (n + 1) → A) :
    hochschildChainFace k A M (n + 2) 2 (insertTriple k A M (n + 1) w (m ⊗ₜ tprod k t)) =
      insertTriple k A M n (w * 1 ⊗ₜ (1 ⊗ₜ t 0)) (m ⊗ₜ tprod k (Fin.tail t)) := by
  induction w with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_mul]
  | tmul a w =>
    induction w with
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hx, hy, add_mul]
    | tmul b c =>
      have h := hochschildChainFace_castSucc_succ_tmul_tprod (k := k) (1 : Fin (n + 2)) (op a • m)
        (Fin.cons b (Fin.cons c t : Fin (n + 2) → A) : Fin (n + 3) → A)
      rw [← Fin.succ_zero_eq_one, ← Fin.succ_castSucc, Fin.contractNth_succ_cons,
        Fin.castSucc_zero, Fin.contractNth_zero_cons] at h
      simpa using h

omit [Module A M] [IsScalarTower k A M] in
/-- Multiplying the first entry of `a ⊗ b ⊗ c` on the left by `x` acts by `x` on the coefficient on
the right. -/
private theorem insertTriple_mul (x : A) (w : A ⊗[k] (A ⊗[k] A)) (m : M) (t : Fin n → A) :
    insertTriple k A M n (x ⊗ₜ (1 ⊗ₜ 1) * w) (m ⊗ₜ tprod k t) =
      insertTriple k A M n w ((op x • m) ⊗ₜ tprod k t) := by
  induction w with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  | tmul a w =>
    induction w with
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hx, hy, mul_add]
    | tmul b c => simp [mul_smul]

/-- The faces of `m a ⊗ b ⊗ c ⊗ t` from the fourth on are the nonzero faces of `m ⊗ t`. -/
private theorem face_succ_succ_succ_insertTriple [SMulCommClass A Aᵐᵒᵖ M]
    (w : A ⊗[k] (A ⊗[k] A)) (i : Fin (n + 1)) (z : hochschildChains k A M (n + 1)) :
    hochschildChainFace k A M (n + 2) i.succ.succ.succ (insertTriple k A M (n + 1) w z) =
      insertTriple k A M n w (hochschildChainFace k A M n i.succ z) := by
  suffices h : hochschildChainFace k A M (n + 2) i.succ.succ.succ ∘ₗ insertTriple k A M (n + 1) w =
      insertTriple k A M n w ∘ₗ hochschildChainFace k A M n i.succ from LinearMap.congr_fun h z
  refine hochschildChains_hom_ext fun m t ↦ ?_
  simp only [LinearMap.comp_apply]
  induction w with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a w =>
    induction w with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hx, hy]
    | tmul b c =>
      induction i using Fin.lastCases with
      | last => simp [Fin.succ_last, Fin.init_cons, smul_comm]
      | cast j =>
        have h := hochschildChainFace_castSucc_succ_tmul_tprod (k := k) j.succ.succ (op a • m)
          (Fin.cons b (Fin.cons c t : Fin (n + 2) → A) : Fin (n + 3) → A)
        rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons, ← Fin.succ_castSucc,
          Fin.contractNth_succ_cons] at h
        simpa using h

/-- The faces of `m a ⊗ b ⊗ c ⊗ t`, with `δ x = a ⊗ b ⊗ c`, from the fourth on are obtained in the
same way from the faces of `m ⊗ x ⊗ t` from the third on. -/
private theorem face_succ_succ_succ_insertDer [SMulCommClass A Aᵐᵒᵖ M]
    (δ : A →ₗ[k] A ⊗[k] (A ⊗[k] A)) (i : Fin (n + 1)) (z : hochschildChains k A M (n + 2)) :
    hochschildChainFace k A M (n + 2) i.succ.succ.succ (insertDer δ (n + 1) z) =
      insertDer δ n (hochschildChainFace k A M (n + 1) i.succ.succ z) := by
  suffices h : hochschildChainFace k A M (n + 2) i.succ.succ.succ ∘ₗ insertDer δ (n + 1) =
      insertDer δ n ∘ₗ hochschildChainFace k A M (n + 1) i.succ.succ from LinearMap.congr_fun h z
  refine hochschildChains_hom_ext fun m a ↦ ?_
  induction a using Fin.consCases with | cons x t => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, insertDer_tmul_tprod,
    face_succ_succ_succ_insertTriple, Fin.cons_zero, Fin.tail_cons]
  induction i using Fin.lastCases with
  | last => simp [Fin.succ_last, Fin.init_cons]
  | cast j =>
    have h := hochschildChainFace_castSucc_succ_tmul_tprod (k := k) j.succ m
      (Fin.cons x t : Fin (n + 2) → A)
    rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons] at h
    rw [h]
    simp

section Homotopy

variable (δ : A →ₗ[k] A ⊗[k] (A ⊗[k] A))

/-- If `δ x` lifts `x ⊗ 1 - 1 ⊗ x`, the difference of the first two faces of `m δ(x) ⊗ t` is
`m x ⊗ 1 ⊗ t - m ⊗ x ⊗ t`. -/
private theorem face_zero_sub_face_one_insertDer
    (hδ : ∀ x, tensorMulDiff k A (δ x) = x ⊗ₜ 1 - 1 ⊗ₜ x) (z : hochschildChains k A M (n + 1)) :
    hochschildChainFace k A M (n + 1) 0 (insertDer δ n z) -
        hochschildChainFace k A M (n + 1) 1 (insertDer δ n z) =
      hochschildChainDegeneracy k A M n 0 (hochschildChainFace k A M n 0 z) - z := by
  suffices h : hochschildChainFace k A M (n + 1) 0 ∘ₗ insertDer δ n -
        hochschildChainFace k A M (n + 1) 1 ∘ₗ insertDer δ n =
      hochschildChainDegeneracy k A M n 0 ∘ₗ hochschildChainFace k A M n 0 - LinearMap.id from
    LinearMap.congr_fun h z
  refine hochschildChains_hom_ext fun m a ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, insertDer_tmul_tprod,
    face_zero_sub_face_one_insertTriple, hδ, map_sub, insertPair_tmul]
  simp [Fin.insertNth_zero']

/-- If `δ` is a derivation, `m δ(x y) ⊗ t - m x δ(y) ⊗ t` is the third face of `m δ(x) ⊗ y ⊗ t`. -/
private theorem insertDer_face_one
    (hmul : ∀ x y, δ (x * y) = x ⊗ₜ (1 ⊗ₜ 1) * δ y + δ x * 1 ⊗ₜ (1 ⊗ₜ y))
    (z : hochschildChains k A M (n + 2)) :
    insertDer δ n (hochschildChainFace k A M (n + 1) 1 z) =
      insertDer δ n (hochschildChainFace k A M (n + 1) 0 z) +
        hochschildChainFace k A M (n + 2) 2 (insertDer δ (n + 1) z) := by
  suffices h : insertDer δ n ∘ₗ hochschildChainFace k A M (n + 1) 1 =
      insertDer δ n ∘ₗ hochschildChainFace k A M (n + 1) 0 +
        hochschildChainFace k A M (n + 2) 2 ∘ₗ insertDer δ (n + 1) from LinearMap.congr_fun h z
  refine hochschildChains_hom_ext fun m a ↦ ?_
  induction a using Fin.consCases with | cons x t => ?_
  have h := hochschildChainFace_castSucc_succ_tmul_tprod (k := k) (0 : Fin (n + 1)) m
    (Fin.cons x t : Fin (n + 2) → A)
  rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.contractNth_zero_cons] at h
  simp only [LinearMap.add_apply, LinearMap.comp_apply, h, insertDer_tmul_tprod,
    hochschildChainFace_zero_tmul_tprod, Fin.cons_zero, Fin.tail_cons, hmul, map_add,
    insertTriple_mul, face_two_insertTriple]

variable (hδ : ∀ x, tensorMulDiff k A (δ x) = x ⊗ₜ 1 - 1 ⊗ₜ x)
  (hmul : ∀ x y, δ (x * y) = x ⊗ₜ (1 ⊗ₜ 1) * δ y + δ x * 1 ⊗ₜ (1 ⊗ₜ y))

include hδ hmul in
/-- `b H + H b = s₀ d₀ - id` for the map `H : m ⊗ x ⊗ t ↦ m δ(x) ⊗ t`, in degrees at least two. -/
private theorem hochschildBoundary_insertDer_add [SMulCommClass A Aᵐᵒᵖ M]
    (z : hochschildChains k A M (n + 2)) :
    hochschildBoundary k A M (n + 2) (insertDer δ (n + 1) z) +
        insertDer δ n (hochschildBoundary k A M (n + 1) z) =
      hochschildChainDegeneracy k A M (n + 1) 0 (hochschildChainFace k A M (n + 1) 0 z) - z := by
  rw [← face_zero_sub_face_one_insertDer δ hδ]
  simp only [hochschildBoundary_apply, Fin.sum_univ_succ (n := n + 3),
    Fin.sum_univ_succ (n := n + 2), Fin.sum_univ_succ (n := n + 1), map_add, map_neg, map_sum,
    map_zsmul, face_succ_succ_succ_insertDer, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    insertDer_face_one δ hmul, Fin.val_zero, Fin.val_succ, pow_succ,
    pow_zero, mul_neg, mul_one, neg_neg, neg_smul, one_smul, Finset.sum_neg_distrib]
  abel

/-- `b s₀ + s₀ b = s₀ d₀` for the zeroth degeneracy `s₀`, in positive degrees. -/
private theorem hochschildBoundary_degeneracy_zero_add (z : hochschildChains k A M (n + 1)) :
    hochschildBoundary k A M (n + 1) (hochschildChainDegeneracy k A M (n + 1) 0 z) +
        hochschildChainDegeneracy k A M n 0 (hochschildBoundary k A M n z) =
      hochschildChainDegeneracy k A M n 0 (hochschildChainFace k A M n 0 z) := by
  have h₀ := LinearMap.congr_fun
    (hochschildChainFace_castSucc_comp_hochschildChainDegeneracy (k := k) (A := A) (M := M)
      (0 : Fin (n + 2))) z
  have h₁ := LinearMap.congr_fun
    (hochschildChainFace_succ_comp_hochschildChainDegeneracy (k := k) (A := A) (M := M)
      (0 : Fin (n + 2))) z
  have h (i : Fin (n + 1)) := LinearMap.congr_fun
    (hochschildChainFace_comp_hochschildChainDegeneracy_of_gt (k := k) (A := A) (M := M)
      (i := i.succ) (j := (0 : Fin (n + 1))) (by simp)) z
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Fin.castSucc_zero] at h₀ h₁ h
  simp only [hochschildBoundary_apply, Fin.sum_univ_succ (n := n + 2),
    Fin.sum_univ_succ (n := n + 1), map_add, map_neg, map_sum, map_zsmul, h₀, h₁, h,
    Fin.val_zero, Fin.val_succ, pow_succ, pow_zero, mul_neg, mul_one, neg_neg, neg_smul, one_smul,
    Finset.sum_neg_distrib]
  abel

include hδ hmul in
/-- If the derivation `δ : A → A ⊗ A ⊗ A` lifts `x ↦ x ⊗ 1 - 1 ⊗ x`, every Hochschild cycle of
degree at least two is a boundary. -/
theorem range_hochschildBoundary_eq_ker_of_derivation [SMulCommClass A Aᵐᵒᵖ M] (n : ℕ) :
    LinearMap.range (hochschildBoundary k A M (n + 2)) =
      LinearMap.ker (hochschildBoundary k A M (n + 1)) := by
  refine le_antisymm (LinearMap.range_le_ker_iff.2 (hochschildBoundary_comp_hochschildBoundary _))
    fun z hz ↦ ⟨hochschildChainDegeneracy k A M (n + 2) 0 z - insertDer δ (n + 1) z, ?_⟩
  have h₁ := hochschildBoundary_insertDer_add δ hδ hmul z
  have h₂ := hochschildBoundary_degeneracy_zero_add z
  rw [LinearMap.mem_ker.1 hz, map_zero, add_zero] at h₁ h₂
  rw [map_sub, h₁, h₂, sub_sub_cancel]

include hδ hmul in
/-- **The Hochschild homology of a quasi-free algebra vanishes above degree one**: if the derivation
`δ : A → A ⊗ A ⊗ A` lifts `x ↦ x ⊗ 1 - 1 ⊗ x`, then `HHₙ₊₂(A, M) = 0` for every bimodule `M`. -/
theorem isZero_hochschildHomology_add_two_of_derivation [SMulCommClass A Aᵐᵒᵖ M] (n : ℕ) :
    Limits.IsZero (hochschildHomology k A M (n + 2)) := by
  have hd (p : ℕ) : ((hochschildChainComplex k A M).d (p + 1) p).hom = hochschildBoundary k A M p :=
    congrArg ModuleCat.Hom.hom (hochschildChainComplex_d k A M p)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (hochschildChainComplex k A M).exactAt_iff_range_eq_ker (ChainComplex.prev ℕ (n + 2))
      (ChainComplex.next_nat_succ (n + 1)), hd, hd]
  exact range_hochschildBoundary_eq_ker_of_derivation δ hδ hmul n

end Homotopy

end TauCeti
