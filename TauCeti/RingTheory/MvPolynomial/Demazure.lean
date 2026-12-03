/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Demazure operators on polynomial rings

For two variables `X i`, `X j` of the polynomial ring `MvPolynomial σ k` over a commutative ring
`k`, the **Demazure operator** (polynomial divided difference)

`∂ᵢⱼ f = (f - sᵢⱼ f) / (X i - X j)`

is defined, where `sᵢⱼ` exchanges the variables `X i` and `X j`. The quotient is exact: `X i - X j`
divides `f - sᵢⱼ f`, and it is a nonzerodivisor for `i ≠ j`, so the quotient is unique. For
`σ = Fin n` and adjacent variables these are the operators `∂_r` that generate, together with the
multiplications by the variables, the nilHecke algebra, and through which the KLR algebras act on
polynomials.

The operator is obtained from the divided difference `SymmetricAlgebra.dividedDifference` on the
symmetric algebra of the free module `σ →₀ k`, transported along
`SymmetricAlgebra.equivMvPolynomial`; afterwards everything is derived from its defining identity
`(X i - X j) * ∂ᵢⱼ f = f - sᵢⱼ f` and the regularity of `X i - X j`.

## Main definitions

* `MvPolynomial.demazure i j`: the Demazure operator `∂ᵢⱼ`, a `k`-linear endomorphism of
  `MvPolynomial σ k`; it is `0` when `i = j`.

## Main results

* `MvPolynomial.X_sub_X_mul_demazure`: the defining identity `(X i - X j) * ∂ᵢⱼ f = f - sᵢⱼ f`,
  and `MvPolynomial.demazure_eq_iff`, which characterises `∂ᵢⱼ f` by it for `i ≠ j`.
* `MvPolynomial.demazure_mul`: the twisted Leibniz rule `∂ᵢⱼ (f g) = ∂ᵢⱼ f · g + sᵢⱼ f · ∂ᵢⱼ g`,
  and `MvPolynomial.demazure_mul_of_rename_eq`: `∂ᵢⱼ` is linear over the `sᵢⱼ`-invariants.
* `MvPolynomial.demazure_eq_zero_iff` and `MvPolynomial.rename_swap_demazure`: `∂ᵢⱼ` kills
  exactly the `sᵢⱼ`-invariants, and its image consists of `sᵢⱼ`-invariants.
* `MvPolynomial.rename_demazure`: the operators are equivariant under injective renamings.
* `MvPolynomial.demazure_sq`: `∂ᵢⱼ² = 0`.
* `MvPolynomial.commute_demazure`: Demazure operators on disjoint pairs of variables commute.
* `MvPolynomial.demazure_braid`: the braid relation `∂ᵢⱼ ∂ⱼₗ ∂ᵢⱼ = ∂ⱼₗ ∂ᵢⱼ ∂ⱼₗ`.
* `MvPolynomial.X_mul_demazure_sub_demazure_X_mul` and
  `MvPolynomial.demazure_X_mul_sub_X_mul_demazure`: the nilHecke relations
  `X i ∂ᵢⱼ - ∂ᵢⱼ X j = 1 = ∂ᵢⱼ X i - X j ∂ᵢⱼ`, and `MvPolynomial.demazure_X_mul_of_ne`:
  `∂ᵢⱼ X t = X t ∂ᵢⱼ` for `t ≠ i, j`.
* `MvPolynomial.demazure_X_pow`: `∂ᵢⱼ (X i ^ m) = ∑_{a < m} X i ^ a X j ^ (m - 1 - a)`.

## References

* M. Demazure, *Désingularisation des variétés de Schubert généralisées*, Ann. Sci. École Norm.
  Sup. (4) 7 (1974), 53–88.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, § 2.2.
-/

public section

namespace MvPolynomial

open Finset Function

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

omit [DecidableEq σ] in
/-- Under `SymmetricAlgebra.equivMvPolynomial`, the difference of the basis vectors `i`, `j`
of `σ →₀ k` becomes `X i - X j`. -/
private theorem equivMvPolynomial_ι_single_sub_single (i j : σ) :
    SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (R := k) (ι := σ))
        (SymmetricAlgebra.ι k (σ →₀ k) (Finsupp.single i 1 - Finsupp.single j 1)) =
      X i - X j := by
  have hι := SymmetricAlgebra.equivMvPolynomial_ι_apply (Finsupp.basisSingleOne (R := k) (ι := σ))
  simp only [Finsupp.coe_basisSingleOne] at hι
  simp [hι]

omit [DecidableEq σ] in
/-- For `i ≠ j`, the difference of the basis vectors `i`, `j` of `σ →₀ k` is a nonzerodivisor in
its symmetric algebra, since it corresponds to `X i - X j`. -/
private theorem isLeftRegular_ι_single_sub_single {i j : σ} (h : i ≠ j) :
    IsLeftRegular (SymmetricAlgebra.ι k (σ →₀ k) (Finsupp.single i 1 - Finsupp.single j 1)) :=
  fun p q hpq ↦ (SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne).injective <|
    (TauCeti.isRegular_X_sub_X (R := k) h).left <| by
      simpa only [map_mul, equivMvPolynomial_ι_single_sub_single] using
        congrArg (SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne) hpq

/-- Exchanging the coordinates `i`, `j` of `m : σ →₀ k` changes it by a multiple of
`single i 1 - single j 1`. -/
private theorem sub_mapDomain_swap_mem_span (i j : σ) (m : σ →₀ k) :
    m - Finsupp.lmapDomain k k (Equiv.swap i j) m ∈
      k ∙ (Finsupp.single i 1 - Finsupp.single j 1) := by
  refine Submodule.mem_span_singleton.2 ⟨m i - m j, ?_⟩
  ext l
  by_cases hli : l = i
  · subst hli
    by_cases hlj : l = j
    · subst hlj
      simp
    · simp [Finsupp.mapDomain_equiv_apply, Ne.symm hlj]
  by_cases hlj : l = j
  · subst hlj
    simp [Finsupp.mapDomain_equiv_apply, hli]
  · simp [Finsupp.mapDomain_equiv_apply, Equiv.swap_apply_of_ne_of_ne, hli, hlj]

/-- The **Demazure operator** `∂ᵢⱼ f = (f - sᵢⱼ f) / (X i - X j)` on `MvPolynomial σ k`, where
`sᵢⱼ` exchanges the variables `X i` and `X j`; the quotient is exact. It is the divided difference
`SymmetricAlgebra.dividedDifference` on the symmetric algebra of `σ →₀ k`, for the transposition
of the basis vectors `i`, `j` and their difference, transported along
`SymmetricAlgebra.equivMvPolynomial`. For `i = j` it is `0`. It is characterized by
`MvPolynomial.X_sub_X_mul_demazure` (see `MvPolynomial.demazure_eq_iff`). -/
noncomputable def demazure (i j : σ) : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  if h : i = j then 0 else
    (SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basisSingleOne (R := k) (ι := σ))).toLinearEquiv.conj
      (SymmetricAlgebra.dividedDifference (Finsupp.lmapDomain k k (Equiv.swap i j))
        (Finsupp.single i 1 - Finsupp.single j 1) (sub_mapDomain_swap_mem_span i j)
        (isLeftRegular_ι_single_sub_single h))

variable {i j : σ} {f g : MvPolynomial σ k}

/-- The Demazure operator `∂ᵢᵢ` is `0`. -/
@[simp]
theorem demazure_self (i : σ) : demazure i i = (0 : MvPolynomial σ k →ₗ[k] _) := by
  simp [demazure]

/-- The defining identity of the Demazure operator: `(X i - X j) * ∂ᵢⱼ f = f - sᵢⱼ f`. -/
@[simp]
theorem X_sub_X_mul_demazure (i j : σ) (f : MvPolynomial σ k) :
    (X i - X j) * demazure i j f = f - rename (Equiv.swap i j) f := by
  obtain rfl | h := eq_or_ne i j
  · simp
  let e := SymmetricAlgebra.equivMvPolynomial (Finsupp.basisSingleOne (R := k) (ι := σ))
  have hι := SymmetricAlgebra.equivMvPolynomial_ι_apply (Finsupp.basisSingleOne (R := k) (ι := σ))
  simp only [Finsupp.coe_basisSingleOne] at hι
  -- The symmetric-algebra map of the transposition corresponds to renaming the variables.
  have hσ : e.toAlgHom.comp ((SymmetricAlgebra.map k (Finsupp.lmapDomain k k (Equiv.swap i j))).comp
      e.symm.toAlgHom) = rename (Equiv.swap i j) := by
    refine algHom_ext fun l ↦ ?_
    simp [e, hι, Finsupp.mapDomain_single]
  simp only [demazure, h, ↓reduceDIte, LinearEquiv.conj_apply_apply,
    AlgEquiv.coe_symm_toLinearEquiv, AlgEquiv.toLinearEquiv_apply]
  rw [← equivMvPolynomial_ι_single_sub_single, ← map_mul, SymmetricAlgebra.ι_mul_dividedDifference,
    map_sub, e.apply_symm_apply]
  exact congrArg (f - ·) (AlgHom.congr_fun hσ f)

/-- For `i ≠ j`, the Demazure operator `∂ᵢⱼ f` is the unique `g` with
`(X i - X j) * g = f - sᵢⱼ f`. -/
theorem demazure_eq_iff (h : i ≠ j) :
    demazure i j f = g ↔ (X i - X j) * g = f - rename (Equiv.swap i j) f :=
  ⟨fun hg ↦ hg ▸ X_sub_X_mul_demazure i j f, fun hg ↦
    (TauCeti.isRegular_X_sub_X h).left (by simp only [X_sub_X_mul_demazure, hg])⟩

/-- Exchanging the two indices changes the sign of the Demazure operator: `∂ⱼᵢ = -∂ᵢⱼ`. -/
theorem demazure_anticomm (i j : σ) :
    demazure j i = -(demazure i j : MvPolynomial σ k →ₗ[k] _) := by
  obtain rfl | h := eq_or_ne i j
  · simp
  refine LinearMap.ext fun f ↦ (demazure_eq_iff h.symm).2 ?_
  rw [LinearMap.neg_apply, Equiv.swap_comm, ← X_sub_X_mul_demazure i j f]
  ring

/-- The Demazure operator `∂ᵢⱼ` kills every polynomial fixed by the exchange `sᵢⱼ`. -/
theorem demazure_of_rename_eq (hf : rename (Equiv.swap i j) f = f) : demazure i j f = 0 := by
  obtain rfl | h := eq_or_ne i j
  · simp
  rw [demazure_eq_iff h, hf, sub_self, mul_zero]

/-- For `i ≠ j`, the Demazure operator `∂ᵢⱼ` kills exactly the polynomials fixed by the exchange
`sᵢⱼ`. -/
theorem demazure_eq_zero_iff (h : i ≠ j) : demazure i j f = 0 ↔ rename (Equiv.swap i j) f = f := by
  rw [demazure_eq_iff h, mul_zero, eq_comm, sub_eq_zero, eq_comm]

/-- The Demazure operator kills the constants. -/
@[simp]
theorem demazure_C (i j : σ) (a : k) : demazure i j (C a : MvPolynomial σ k) = 0 :=
  demazure_of_rename_eq (rename_C _ a)

/-- The Demazure operator kills `1`. -/
@[simp]
theorem demazure_one (i j : σ) : demazure i j (1 : MvPolynomial σ k) = 0 :=
  demazure_of_rename_eq (map_one _)

/-- The Demazure operator of the exchanged polynomial: `∂ᵢⱼ (sᵢⱼ f) = -∂ᵢⱼ f`. -/
@[simp]
theorem demazure_rename_swap (i j : σ) (f : MvPolynomial σ k) :
    demazure i j (rename (Equiv.swap i j) f) = -demazure i j f := by
  obtain rfl | h := eq_or_ne i j
  · simp
  rw [demazure_eq_iff h, rename_rename,
    (show Involutive (Equiv.swap i j) from Equiv.swap_apply_self i j).comp_self, rename_id_apply,
    mul_neg, X_sub_X_mul_demazure, neg_sub]

/-- **Equivariance** of Demazure operators under an injective renaming `e` of the variables:
`e (∂ᵢⱼ f) = ∂_{e i, e j} (e f)`. -/
theorem rename_demazure {τ : Type*} [DecidableEq τ] {e : σ → τ} (he : Injective e) (i j : σ)
    (f : MvPolynomial σ k) :
    rename e (demazure i j f) = demazure (e i) (e j) (rename e f) := by
  obtain rfl | h := eq_or_ne i j
  · simp
  refine ((demazure_eq_iff (he.ne h)).2 ?_).symm
  rw [rename_rename, he.swap_comp, ← rename_rename, ← map_sub, ← X_sub_X_mul_demazure, map_mul,
    map_sub, rename_X, rename_X]

/-- The image of the Demazure operator `∂ᵢⱼ` consists of polynomials fixed by the exchange
`sᵢⱼ`. -/
@[simp]
theorem rename_swap_demazure (i j : σ) (f : MvPolynomial σ k) :
    rename (Equiv.swap i j) (demazure i j f) = demazure i j f := by
  rw [rename_demazure (Equiv.injective _), Equiv.swap_apply_left, Equiv.swap_apply_right,
    demazure_anticomm, LinearMap.neg_apply, demazure_rename_swap, neg_neg]

/-- The exchange of two variables `X a`, `X b` other than `X i`, `X j` commutes with the Demazure
operator `∂ᵢⱼ`. -/
theorem rename_swap_demazure_of_ne {a b : σ} (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a)
    (hjb : j ≠ b) (f : MvPolynomial σ k) :
    rename (Equiv.swap a b) (demazure i j f) = demazure i j (rename (Equiv.swap a b) f) := by
  rw [rename_demazure (Equiv.injective _), Equiv.swap_apply_of_ne_of_ne hia hib,
    Equiv.swap_apply_of_ne_of_ne hja hjb]

/-- **The twisted Leibniz rule** `∂ᵢⱼ (f g) = ∂ᵢⱼ f · g + sᵢⱼ f · ∂ᵢⱼ g`. -/
theorem demazure_mul (i j : σ) (f g : MvPolynomial σ k) :
    demazure i j (f * g) = demazure i j f * g + rename (Equiv.swap i j) f * demazure i j g := by
  obtain rfl | h := eq_or_ne i j
  · simp
  rw [demazure_eq_iff h, mul_add, ← mul_assoc, X_sub_X_mul_demazure, mul_left_comm,
    X_sub_X_mul_demazure, map_mul]
  ring

/-- The Demazure operator `∂ᵢⱼ` is linear over the polynomials fixed by the exchange `sᵢⱼ`. -/
theorem demazure_mul_of_rename_eq {a : MvPolynomial σ k} (ha : rename (Equiv.swap i j) a = a)
    (f : MvPolynomial σ k) : demazure i j (a * f) = a * demazure i j f := by
  rw [demazure_mul, demazure_of_rename_eq ha, zero_mul, zero_add, ha]

/-- The Demazure operator squares to zero, pointwise. -/
@[simp]
theorem demazure_demazure (i j : σ) (f : MvPolynomial σ k) :
    demazure i j (demazure i j f) = 0 :=
  demazure_of_rename_eq (rename_swap_demazure i j f)

/-- **The Demazure operator squares to zero**: `∂ᵢⱼ² = 0`. -/
@[simp]
theorem demazure_sq (i j : σ) : demazure i j ^ 2 = (0 : Module.End k (MvPolynomial σ k)) :=
  LinearMap.ext fun f ↦ by rw [sq, mul_apply_eq_comp, demazure_demazure, LinearMap.zero_apply]

/-- The Demazure operator `∂ᵢⱼ` sends `X i` to `1`. -/
@[simp]
theorem demazure_X_left (h : i ≠ j) : demazure i j (X i : MvPolynomial σ k) = 1 := by
  rw [demazure_eq_iff h, mul_one, rename_X, Equiv.swap_apply_left]

/-- The Demazure operator `∂ᵢⱼ` sends `X j` to `-1`. -/
@[simp]
theorem demazure_X_right (h : i ≠ j) : demazure i j (X j : MvPolynomial σ k) = -1 := by
  rw [demazure_eq_iff h, mul_neg_one, rename_X, Equiv.swap_apply_right, neg_sub]

/-- The Demazure operator `∂ᵢⱼ` kills the variables other than `X i`, `X j`. -/
@[simp]
theorem demazure_X_of_ne {t : σ} (hti : t ≠ i) (htj : t ≠ j) :
    demazure i j (X t : MvPolynomial σ k) = 0 :=
  demazure_of_rename_eq (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne hti htj])

/-- The Demazure operator of a power of a variable:
`∂ᵢⱼ (X i ^ m) = ∑_{a < m} X i ^ a * X j ^ (m - 1 - a)`. -/
theorem demazure_X_pow (h : i ≠ j) (m : ℕ) :
    demazure i j (X i ^ m : MvPolynomial σ k) = ∑ a ∈ range m, X i ^ a * X j ^ (m - 1 - a) := by
  rw [demazure_eq_iff h, (Commute.all _ _).mul_geom_sum₂, map_pow, rename_X,
    Equiv.swap_apply_left]

/-- The Demazure operator `∂ᵢⱼ` commutes with the multiplication by a variable other than `X i`,
`X j`. -/
theorem demazure_X_mul_of_ne {t : σ} (hti : t ≠ i) (htj : t ≠ j) (f : MvPolynomial σ k) :
    demazure i j (X t * f) = X t * demazure i j f :=
  demazure_mul_of_rename_eq (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne hti htj]) f

/-- The nilHecke relation `X i ∂ᵢⱼ - ∂ᵢⱼ X j = 1`. -/
theorem X_mul_demazure_sub_demazure_X_mul (h : i ≠ j) (f : MvPolynomial σ k) :
    X i * demazure i j f - demazure i j (X j * f) = f := by
  rw [demazure_mul, demazure_X_right h, rename_X, Equiv.swap_apply_right]
  ring

/-- The nilHecke relation `∂ᵢⱼ X i - X j ∂ᵢⱼ = 1`. -/
theorem demazure_X_mul_sub_X_mul_demazure (h : i ≠ j) (f : MvPolynomial σ k) :
    demazure i j (X i * f) - X j * demazure i j f = f := by
  rw [demazure_mul, demazure_X_left h, rename_X, Equiv.swap_apply_left]
  ring

/-- **Demazure operators on disjoint pairs of variables commute.** -/
theorem commute_demazure {a b : σ} (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    Commute (demazure i j) (demazure a b : Module.End k (MvPolynomial σ k)) := by
  obtain rfl | hij := eq_or_ne i j
  · simp
  obtain rfl | hab := eq_or_ne a b
  · simp
  refine LinearMap.ext fun f ↦ ?_
  simp only [mul_apply_eq_comp]
  refine ((TauCeti.isRegular_X_sub_X hij).mul (TauCeti.isRegular_X_sub_X hab)).left ?_
  -- Both sides, multiplied by `(X i - X j) * (X a - X b)`, equal
  -- `f - sᵢⱼ f - s_ab f + sᵢⱼ s_ab f`, since the two exchanges commute.
  have h₁ := X_sub_X_mul_demazure i j (demazure a b f)
  have h₂ := X_sub_X_mul_demazure a b (demazure i j f)
  have h₃ := X_sub_X_mul_demazure i j f
  have h₄ := X_sub_X_mul_demazure a b f
  have h₅ := X_sub_X_mul_demazure i j (rename (Equiv.swap a b) f)
  have h₆ := X_sub_X_mul_demazure a b (rename (Equiv.swap i j) f)
  have hcomm : rename (Equiv.swap i j) (rename (Equiv.swap a b) f) =
      rename (Equiv.swap a b) (rename (Equiv.swap i j) f) := by
    -- The exchange `sᵢⱼ` conjugates `s_ab` to itself.
    have hσ : Equiv.swap i j * Equiv.swap a b = Equiv.swap a b * Equiv.swap i j := by
      rw [← mul_inv_eq_iff_eq_mul, ← Equiv.swap_apply_apply,
        Equiv.swap_apply_of_ne_of_ne hia.symm hja.symm,
        Equiv.swap_apply_of_ne_of_ne hib.symm hjb.symm]
    simp only [rename_rename, ← Equiv.Perm.coe_mul, hσ]
  rw [rename_swap_demazure_of_ne hia.symm hja.symm hib.symm hjb.symm] at h₁
  rw [rename_swap_demazure_of_ne hia hib hja hjb] at h₂
  -- Cancelling a regular element leaves the goal as a beta-redex.
  beta_reduce
  linear_combination (X a - X b) * h₁ - (X i - X j) * h₂ + h₄ - h₆ - h₃ + h₅ - hcomm

/-- For pairwise distinct `a`, `b`, `c`, the operator `∂_ab ∂_bc ∂_ab` multiplied by the
Vandermonde product of `X a`, `X b`, `X c` is the alternating sum over the six permutations of
`a`, `b`, `c`. -/
private theorem vandermonde_mul_demazure_demazure_demazure {a b c : σ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (f : MvPolynomial σ k) :
    (X a - X b) * (X a - X c) * (X b - X c) *
        demazure a b (demazure b c (demazure a b f)) =
      f - rename (Equiv.swap a b) f - rename (Equiv.swap b c) f +
        rename (Equiv.swap b c) (rename (Equiv.swap a b) f) +
        rename (Equiv.swap a b) (rename (Equiv.swap b c) f) -
        rename (Equiv.swap a b) (rename (Equiv.swap b c) (rename (Equiv.swap a b) f)) := by
  set g := demazure a b f with hg
  have e₁ := X_sub_X_mul_demazure a b (demazure b c g)
  have e₂ := X_sub_X_mul_demazure b c g
  have e₃ := congrArg (rename (Equiv.swap a b)) e₂
  have e₄ := X_sub_X_mul_demazure a b f
  have e₅ := congrArg (rename (Equiv.swap b c)) e₄
  have e₆ := congrArg (rename (Equiv.swap a b)) e₅
  simp only [map_mul, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne hab hac, hg,
    rename_swap_demazure] at e₃ e₅ e₆
  rw [← hg] at e₃ e₅ e₆
  linear_combination (X a - X c) * (X b - X c) * e₁ + (X a - X c) * e₂ - (X b - X c) * e₃ + e₄
    - e₅ + e₆

/-- **The braid relation** `∂ᵢⱼ ∂ⱼₗ ∂ᵢⱼ = ∂ⱼₗ ∂ᵢⱼ ∂ⱼₗ` for Demazure operators. When two of the
indices coincide, both sides vanish. -/
theorem demazure_braid (i j l : σ) :
    demazure i j * demazure j l * demazure i j =
      (demazure j l * demazure i j * demazure j l : Module.End k (MvPolynomial σ k)) := by
  obtain rfl | hij := eq_or_ne i j
  · simp
  obtain rfl | hjl := eq_or_ne j l
  · simp
  obtain rfl | hil := eq_or_ne i l
  · refine LinearMap.ext fun f ↦ ?_
    simp [demazure_anticomm j i, mul_apply_eq_comp]
  refine LinearMap.ext fun f ↦ ?_
  simp only [mul_apply_eq_comp]
  refine (((TauCeti.isRegular_X_sub_X hij).mul (TauCeti.isRegular_X_sub_X hil)).mul
    (TauCeti.isRegular_X_sub_X hjl)).left ?_
  -- The right side is `-∂ₗⱼ ∂ⱼᵢ ∂ₗⱼ`, and both alternating sums agree.
  have hL := vandermonde_mul_demazure_demazure_demazure hij hil hjl f
  have hR := vandermonde_mul_demazure_demazure_demazure hjl.symm hil.symm hij.symm f
  rw [demazure_anticomm j l, demazure_anticomm i j] at hR
  simp only [LinearMap.neg_apply, map_neg, Equiv.swap_comm l j, Equiv.swap_comm j i] at hR
  have hbraid : rename (Equiv.swap i j) (rename (Equiv.swap j l) (rename (Equiv.swap i j) f)) =
      rename (Equiv.swap j l) (rename (Equiv.swap i j) (rename (Equiv.swap j l) f)) := by
    -- Both products of three exchanges are the exchange `sᵢₗ`.
    have hσ : Equiv.swap i j * Equiv.swap j l * Equiv.swap i j =
        Equiv.swap j l * Equiv.swap i j * Equiv.swap j l := by
      rw [Equiv.swap_mul_swap_mul_swap hij hil, Equiv.swap_comm i j, Equiv.swap_comm j l,
        Equiv.swap_mul_swap_mul_swap hjl.symm hil.symm, Equiv.swap_comm]
    simp only [rename_rename, ← Equiv.Perm.coe_mul, ← mul_assoc, hσ]
  -- Cancelling a regular element leaves the goal as a beta-redex.
  beta_reduce
  linear_combination hL - hR - hbraid

end MvPolynomial
