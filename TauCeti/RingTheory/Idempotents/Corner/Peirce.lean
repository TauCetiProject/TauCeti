/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Matrix.Mul
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.LinearIndependent

/-!
# The two-sided Peirce decomposition

Let `e₁, …, eₙ` be a complete family of orthogonal idempotents in a semiring `A` that is a module
over a semiring `k` compatibly with multiplication. Every `x ∈ A` is the sum `∑ᵢ ∑ⱼ eᵢ x eⱼ`, and
this decomposition is unique: `A` is the internal direct sum of the corners `eᵢ A eⱼ`
(`TauCeti.cornerSubmodule k (e i) (e j)`), indexed by pairs `(i, j)`. The component of `x` at
`(i, j)` is `eᵢ x eⱼ`.

This is the decomposition in which a generalized matrix algebra is written as a matrix of blocks,
and in which the trace of a block matrix is read off from the diagonal. The one-sided version, the
decomposition `M = ⨁ᵢ eᵢ M` of a module, is `TauCeti.isInternal_smul_top`.

## Main definitions

* `TauCeti.blockLinear`: the linear map `x ↦ (eᵢ x eⱼ)_{i, j}` cutting an element into the matrix of
  its blocks.

## Main results

* `TauCeti.sum_sum_mul_mul_eq_self`: if `∑ᵢ eᵢ = 1`, then `x = ∑ᵢ ∑ⱼ eᵢ x eⱼ`.
* `TauCeti.blockLinear_mul_blockLinear`: for idempotents summing to `1`, cutting into blocks turns
  multiplication in `A` into matrix multiplication.
* `OrthogonalIdempotents.mul_coeLinearMap_cornerSubmodule_mul`: cutting a sum of elements
  `zᵢⱼ ∈ eᵢ A eⱼ` down by `eₖ` on the left and `eₗ` on the right recovers `zₖₗ`.
* `CompleteOrthogonalIdempotents.isInternal_cornerSubmodule`: **the two-sided Peirce
  decomposition** `A = ⨁_{(i, j)} eᵢ A eⱼ`.
* `CompleteOrthogonalIdempotents.coe_ofBijective_coeLinearMap_cornerSubmodule_symm_apply`: the
  component of `x` at `(i, j)` is `eᵢ x eⱼ`.
* `TauCeti.sum_ite_idem_mul_prod_ofFn`: for idempotents summing to `1`, summing over the paths of
  idempotents ending at `u'` the products of the blocks of `f₀, …, fₖ₋₁` along the path gives
  `f₀ ⋯ fₖ₋₁ e u'`.
* `CompleteOrthogonalIdempotents.sum_ite_mul_prod_ofFn_mul`: summing over paths of idempotents,
  the products of the blocks of `f₀, …, fₖ₋₁` along the path give the block of `f₀ ⋯ fₖ₋₁`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, §21.
-/

public section

open scoped DirectSum

namespace OrthogonalIdempotents

variable {k A ι : Type*} [Semiring k] [Semiring A] [Module k A] [SMulCommClass k A A]
  [IsScalarTower k A A] {e : ι → A}

/-- **Cutting a sum down to one corner reads off a component**: if `z` is a family of elements
`zᵢⱼ ∈ eᵢ A eⱼ`, then `eₖ (∑ zᵢⱼ) eₗ = zₖₗ`. This is what makes the two-sided Peirce
decomposition direct. -/
theorem mul_coeLinearMap_cornerSubmodule_mul [DecidableEq ι] (he : OrthogonalIdempotents e)
    (z : ⨁ p : ι × ι, TauCeti.cornerSubmodule k (e p.1) (e p.2)) (i j : ι) :
    e i * DirectSum.coeLinearMap (fun p : ι × ι ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2)) z *
      e j = (z (i, j) : A) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of p x =>
    obtain ⟨i', j'⟩ := p
    obtain ⟨x, hx⟩ := x
    rw [DirectSum.coeLinearMap_of,
      he.mul_mul_eq_ite (TauCeti.mul_eq_self_of_mem_cornerSubmodule (he.idem i') hx)
        (TauCeti.mul_eq_self_of_mem_cornerSubmodule_right (he.idem j') hx)]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ fun h' ↦ h (Prod.mk.inj h'), ZeroMemClass.coe_zero]
  | add z w hz hw =>
    rw [map_add, mul_add, add_mul, hz, hw, DFinsupp.add_apply, Submodule.coe_add]

end OrthogonalIdempotents

/-- Every element is the sum of its cuts by a finite family summing to `1`, such as a complete
family of orthogonal idempotents: `x = ∑ᵢ ∑ⱼ eᵢ x eⱼ`. -/
theorem TauCeti.sum_sum_mul_mul_eq_self {A ι : Type*} [NonAssocSemiring A] [Fintype ι] {e : ι → A}
    (he : ∑ i, e i = 1) (x : A) : ∑ i, ∑ j, e i * x * e j = x := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, he, one_mul, mul_one]

namespace CompleteOrthogonalIdempotents

variable {k A ι : Type*} [Semiring k] [Semiring A] [Module k A] [SMulCommClass k A A]
  [IsScalarTower k A A] [Fintype ι] {e : ι → A}

variable [DecidableEq ι]

/-- **The two-sided Peirce decomposition.** A complete family of orthogonal idempotents decomposes
`A` as the internal direct sum `A = ⨁_{(i, j)} eᵢ A eⱼ` of its corners. -/
theorem isInternal_cornerSubmodule (he : CompleteOrthogonalIdempotents e) :
    DirectSum.IsInternal fun p : ι × ι ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2) := by
  -- Injectivity: each component is recovered by cutting down to its corner. Surjectivity: the
  -- terms of `x = ∑ᵢ ∑ⱼ eᵢ x eⱼ` lie in the corners. `DirectSum.IsInternal` is stated with
  -- `DirectSum.coeAddMonoidHom`, which is definitionally the underlying map of
  -- `DirectSum.coeLinearMap`; Mathlib has no lemma relating the two, so both halves restate the
  -- hypothesis or goal with `coeLinearMap` to use its linear-map API.
  refine ⟨fun z w hzw ↦ DFinsupp.ext fun p ↦ Subtype.ext ?_, ?_⟩
  · replace hzw : DirectSum.coeLinearMap
        (fun p : ι × ι ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2)) z =
        DirectSum.coeLinearMap (fun p : ι × ι ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2)) w :=
      hzw
    rw [← he.toOrthogonalIdempotents.mul_coeLinearMap_cornerSubmodule_mul z p.1 p.2,
      ← he.toOrthogonalIdempotents.mul_coeLinearMap_cornerSubmodule_mul w p.1 p.2, hzw]
  · refine (LinearMap.range_eq_top (f := DirectSum.coeLinearMap
      fun p : ι × ι ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2))).1 ?_
    rw [DirectSum.range_coeLinearMap, eq_top_iff]
    intro x _
    rw [← TauCeti.sum_sum_mul_mul_eq_self he.complete x]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.mem_iSup_of_mem (i, j) (TauCeti.mul_mul_mem_cornerSubmodule k _ _ x)

/-- **The `(i, j)` component of `x` in the two-sided Peirce decomposition is `eᵢ x eⱼ`.** The
isomorphism `⨁_{(i, j)} eᵢ A eⱼ ≃ₗ[k] A` is the canonical
`LinearEquiv.ofBijective (DirectSum.coeLinearMap _)` of an internal direct sum. -/
@[simp]
theorem coe_ofBijective_coeLinearMap_cornerSubmodule_symm_apply
    (he : CompleteOrthogonalIdempotents e) (x : A) (p : ι × ι) :
    (((LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun p : ι × ι ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2))
      he.isInternal_cornerSubmodule).symm x p : TauCeti.cornerSubmodule k (e p.1) (e p.2)) : A) =
      e p.1 * x * e p.2 := by
  -- `LinearEquiv.ofBijective f _` has `f` as its underlying function.
  have h : DirectSum.coeLinearMap (fun p : ι × ι ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2))
      ((LinearEquiv.ofBijective
        (DirectSum.coeLinearMap fun p : ι × ι ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2))
        he.isInternal_cornerSubmodule).symm x) = x :=
    (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun p : ι × ι ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2))
      he.isInternal_cornerSubmodule).apply_symm_apply x
  rw [← he.toOrthogonalIdempotents.mul_coeLinearMap_cornerSubmodule_mul _ p.1 p.2, h]

end CompleteOrthogonalIdempotents

/-! ### The matrix of blocks -/

namespace TauCeti

variable {R A S : Type*} [Semiring R] [Semiring A] [Module R A] [SMulCommClass R A A]
  [IsScalarTower R A A] {ι : S → A}

variable (ι) in
/-- The map `a ↦ (ι s * a * ι t)_{s, t}` cutting an element of `A` into its idempotent blocks. -/
noncomputable def blockLinear : A →ₗ[R] Matrix S S A where
  toFun a := Matrix.of fun s t => ι s * a * ι t
  map_add' a b := by ext; simp [mul_add, add_mul]
  map_smul' r a := by ext; simp [mul_smul_comm, smul_mul_assoc]

variable (ι) in
@[simp]
theorem blockLinear_apply (a : A) (s t : S) : blockLinear (R := R) ι a s t = ι s * a * ι t :=
  (rfl)

/-- **Products of blocks.** For idempotents `ι s` summing to `1`,
`∑ u, (ι s * a * ι u) * (ι u * a' * ι t) = ι s * (a * a') * ι t`. -/
theorem blockLinear_mul_blockLinear [Fintype S] (hιι : ∀ s, ι s * ι s = ι s)
    (hsum : ∑ s, ι s = 1) (a a' : A) :
    blockLinear (R := R) ι a * blockLinear (R := R) ι a' = blockLinear (R := R) ι (a * a') := by
  ext s t
  simp only [Matrix.mul_apply, blockLinear_apply]
  calc ∑ u, ι s * a * ι u * (ι u * a' * ι t)
      = ι s * a * (∑ u, ι u * ι u) * a' * ι t := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = ι s * (a * a') * ι t := by simp only [hιι, hsum, mul_one, mul_assoc]

section PathSum

variable {A ι : Type*} [Semiring A] [Fintype ι] [DecidableEq ι] {e : ι → A}

/-- **Summing over paths of idempotents ending at `u'`.** Summing over the paths
`v₀ → v₁ → ⋯ → v_k = u'` of idempotents, the products `e v₀ (e v₀ f₀ e v₁) ⋯ (e vₖ₋₁ fₖ₋₁ e vₖ)`
add up to `f₀ ⋯ fₖ₋₁ e u'`, for idempotents summing to `1`; orthogonality is not needed. -/
theorem sum_ite_idem_mul_prod_ofFn (hιι : ∀ u, e u * e u = e u)
    (hsum : ∑ u, e u = 1) (u' : ι) :
    ∀ {k : ℕ} (f : Fin k → A),
      ∑ v : Fin (k + 1) → ι, (if v (Fin.last k) = u' then
          e (v 0) * (List.ofFn fun t : Fin k => e (v t.castSucc) * f t * e (v t.succ)).prod
        else 0) = (List.ofFn f).prod * e u'
  | 0, f => by
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp
  | k + 1, f => by
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    have ih := sum_ite_idem_mul_prod_ofFn hιι hsum u' (fun t => f t.succ)
    simp only [Fin.consEquiv_apply, ← Fin.succ_last, Fin.cons_succ, Fin.cons_zero,
      List.ofFn_succ, List.prod_cons, Fin.castSucc_zero, ← Fin.succ_castSucc]
    -- The first factor absorbs `e v₀`, and the rest is the sum over the shorter paths.
    calc _ = ∑ a, e a * f 0 * ∑ v : Fin (k + 1) → ι, (if v (Fin.last k) = u' then
          e (v 0) * (List.ofFn fun t : Fin k =>
            e (v t.castSucc) * f t.succ * e (v t.succ)).prod else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs
          · simp only [← mul_assoc, hιι]
          · rw [mul_zero]
      _ = _ := by
          rw [ih, ← Finset.sum_mul, ← Finset.sum_mul, hsum, one_mul, mul_assoc]

end PathSum

end TauCeti

namespace CompleteOrthogonalIdempotents

variable {A ι : Type*} [Semiring A] [Fintype ι] [DecidableEq ι] {e : ι → A}

/-- **Summing over paths of idempotents.** For a complete family of orthogonal idempotents `e`,
the sum over the paths `u = v₀ → v₁ → ⋯ → v_k = u'` of the products
`e u (e v₀ f₀ e v₁) ⋯ (e vₖ₋₁ fₖ₋₁ e vₖ) e u'` is `e u f₀ ⋯ fₖ₋₁ e u'`: the entry from `u` to `u'`
of a product of matrices of blocks is the block of the product. -/
theorem sum_ite_mul_prod_ofFn_mul (he : CompleteOrthogonalIdempotents e) {k : ℕ}
    (f : Fin k → A) (u u' : ι) :
    ∑ v : Fin (k + 1) → ι, (if v 0 = u ∧ v (Fin.last k) = u' then
        e u * (List.ofFn fun t : Fin k => e (v t.castSucc) * f t * e (v t.succ)).prod * e u'
      else 0) = e u * (List.ofFn f).prod * e u' := by
  calc _ = (∑ v : Fin (k + 1) → ι, if v 0 = u ∧ v (Fin.last k) = u' then
          e u * (List.ofFn fun t : Fin k => e (v t.castSucc) * f t * e (v t.succ)).prod
        else 0) * e u' := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by rw [ite_mul, zero_mul]
    _ = e u * (∑ v : Fin (k + 1) → ι, if v (Fin.last k) = u' then
          e (v 0) * (List.ofFn fun t : Fin k => e (v t.castSucc) * f t * e (v t.succ)).prod
        else 0) * e u' := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        -- `e u * e v₀` is `e u` when `v₀ = u` and `0` otherwise.
        by_cases hv : v 0 = u
        · simp only [hv, true_and, ← mul_assoc, (he.idem u).eq, mul_ite, mul_zero]
        · simp only [hv, false_and, ite_false, ← mul_assoc, he.ortho (Ne.symm hv), zero_mul,
            mul_ite, mul_zero, ite_self]
    _ = _ := by
        rw [TauCeti.sum_ite_idem_mul_prod_ofFn (fun u => (he.idem u).eq) he.complete u' f,
          mul_assoc, mul_assoc, (he.idem u').eq, mul_assoc]

end CompleteOrthogonalIdempotents
