/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Littlewood
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Specialization
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Littlewood's identities as plethysms

Littlewood's identities express sums of Schur functions by the plethysms `hₙ[e₂]` and `hₙ[h₂]`:

* `hₙ[e₂] = Σ_μ s_μ`, the sum over the partitions `μ` of `2n` whose diagram has all its columns of
  even length;
* `hₙ[h₂] = Σ_μ s_μ`, the sum over the partitions `μ` of `2n` all of whose parts are even;
* `Σ_(λ ⊢ n) s_λ = Σ_(2k ≤ n) h_(n-2k) · h_k[e₂] = Σ_(2k ≤ n) e_(n-2k) · h_k[h₂]`, the sum over
  all partitions of `n`.

With `Ω = Σₙ hₙ` and `Ω[g] = Σₙ hₙ[g]`, these are the homogeneous parts of
`Σ_(μ, columns even) s_μ = Ω[e₂]`, `Σ_(μ, rows even) s_μ = Ω[h₂]` and
`Σ_λ s_λ = Ω · Ω[e₂] = (Σₙ eₙ) · Ω[h₂]`, where `Ω · Ω[e₂] = Ω[h₁ + e₂]`.

The plethysm is taken for the λ-operations `TauCeti.PreLambdaStructure.symmetricFunction` on the
symmetric functions over any commutative ring `A` with a pre-λ structure in which `1` is a line
element, for instance over `ℤ` with its binomial structure. In `d` variables `e₂` and `h₂` are then
the sums of the line elements `xᵢ xⱼ` over the pairs `i < j` and `i ≤ j`, so that `Σₙ hₙ[e₂] t²ⁿ`
and `Σₙ hₙ[h₂] t²ⁿ` are the inverses of `∏_(i<j) (1 - xᵢ xⱼ t²)` and `∏_(i≤j) (1 - xᵢ xⱼ t²)`, the
products in Littlewood's identities for finite alphabets.

## Main results

* `TauCeti.SymmetricFunction.sum_forall_even_colLen_of_stableSchur_eq_ite`,
  `TauCeti.SymmetricFunction.sum_forall_even_rowLen_of_stableSchur_eq_ite`: in every degree `m`, the
  sum of the Schur functions of the diagrams with even columns, or with even rows, is `h_(m/2)[e₂]`,
  or `h_(m/2)[h₂]`, for even `m` and zero for odd `m`.
* `TauCeti.SymmetricFunction.plethysm_stableEsymm_two_of_stableHsymm`: `hₙ[e₂]` is the sum of the
  Schur functions of the diagrams of size `2n` with even columns.
* `TauCeti.SymmetricFunction.plethysm_stableHsymm_two_of_stableHsymm`: `hₙ[h₂]` is the sum of the
  Schur functions of the diagrams of size `2n` with even rows.
* `TauCeti.SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableHsymm_mul_plethysm`,
  `TauCeti.SymmetricFunction.sum_of_stableSchur_eq_sum_of_stableEsymm_mul_plethysm`: the sum of all
  Schur functions of degree `n` is `Σ_(2k ≤ n) h_(n-2k) · h_k[e₂]` and
  `Σ_(2k ≤ n) e_(n-2k) · h_k[h₂]`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Examples 4 and 5, and Section 8.
-/

public section

open Finset MvPolynomial YoungDiagram

namespace TauCeti

namespace SymmetricFunction

open PreLambdaStructure

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-- **From Littlewood's identities in finite alphabets to plethysm.** Suppose that `1` is a line
element of the coefficients. Let `g` be a symmetric function that in `d` variables is the sum of the
products `xᵢ xⱼ` over the pairs with `rel d i j`, and suppose that in `d` variables the series
`Σ_μ s_μ t^|μ|`, over the diagrams `μ` with `P μ`, is the inverse of the product of the
`1 - xᵢ xⱼ t²` over the same pairs. Then the sum of the `s_μ` with `P μ` in degree `m` is
`h_(m/2)[g]` for even `m` and zero for odd `m`. -/
private theorem sum_of_stableSchur_eq_ite_plethysm (h1 : Λ.IsLine 1) (P : YoungDiagram → Prop)
    [DecidablePred P] {g : SymmetricFunction A} (rel : ∀ d, Fin d → Fin d → Prop)
    [∀ d, DecidableRel (rel d)]
    (hg : ∀ d, specialization A d g = ∑ p : Fin d × Fin d with rel d p.1 p.2, X p.1 * X p.2)
    (hP : ∀ d, PowerSeries.mk (fun n => ∑ μ : n.Partition with P (ofPartition μ),
        aeval (X : Fin d → MvPolynomial (Fin d) A) (schurPoly (Fin d) A μ)) *
      ∏ p : Fin d × Fin d with rel d p.1 p.2,
        (1 - PowerSeries.C (X p.1 * X p.2) * PowerSeries.X ^ 2) = 1) (m : ℕ) :
    ∑ μ : m.Partition with P (ofPartition μ), DirectSum.of _ m (stableSchur A μ) =
      if 2 ∣ m then plethysm A (symmetricFunction Λ) g
        (DirectSum.of _ (m / 2) (stableHsymm A (m / 2))) else 0 := by
  refine ext_specialization fun d => ?_
  let f (p : {p : Fin d × Fin d // rel d p.1 p.2}) : MvPolynomial (Fin d) A := X p.val.1 * X p.val.2
  have hf (p) : (mvPolynomial Λ (Fin d)).IsLine (f p) := by
    simpa [f, X, monomial_mul_monomial] using isLine_mvPolynomial_monomial_one h1
      (Finsupp.single p.val.1 1 + Finsupp.single p.val.2 1)
  have hgf : specialization A d g = ∑ p, f p := by
    rw [hg, ← sum_subtype_eq_sum_filter, subtype_univ]
  -- The series of the `hₙ` at the products `xᵢ xⱼ`, in `t²`, has the same inverse.
  have hh := congrArg (PowerSeries.expand 2 two_ne_zero)
    (mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := A) f)
  simp only [map_mul, map_prod, map_sub, map_one, PowerSeries.expand_C, PowerSeries.expand_X]
    at hh
  have hprod : ∏ p, (1 - PowerSeries.C (f p) * PowerSeries.X ^ 2) =
      ∏ p : Fin d × Fin d with rel d p.1 p.2,
        (1 - PowerSeries.C (X p.1 * X p.2) * PowerSeries.X ^ 2) := by
    rw [← prod_subtype_eq_prod_filter, subtype_univ]
  rw [hprod, mul_comm] at hh
  have key := congrArg (PowerSeries.coeff m) (left_inv_eq_right_inv (hP d) hh)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_expand] at key
  simp only [apply_ite (specialization A d), map_sum, map_zero, specialization_plethysm, hgf,
    plethysm_sum_of_stableHsymm_of_isLine f hf, specialization_of,
    coe_stableSymmetricProj_stableSchur]
  simpa only [aeval_X_left_apply, PowerSeries.coeff_mk] using key

open scoped Classical in
/-- **The Schur functions of the diagrams with even columns, in every degree**: if `1` is a line
element of the coefficients, the sum of the `s_μ` over the partitions `μ` of `m` whose diagram has
all its columns of even length is `h_(m/2)[e₂]` for even `m` and zero for odd `m`. This is the part
of degree `m` of `Σ_μ s_μ = Ω[e₂]`. -/
theorem sum_forall_even_colLen_of_stableSchur_eq_ite (h1 : Λ.IsLine 1) (m : ℕ) :
    ∑ μ : m.Partition with ∀ j, Even ((ofPartition μ).colLen j),
        DirectSum.of _ m (stableSchur A μ) =
      if 2 ∣ m then plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableEsymm A 2))
        (DirectSum.of _ (m / 2) (stableHsymm A (m / 2))) else 0 := by
  refine sum_of_stableSchur_eq_ite_plethysm h1 (fun μ => ∀ j, Even (μ.colLen j))
    (fun _ i j => i < j) (fun d => ?_)
    (fun d => mk_sum_aeval_schurPoly_forall_even_colLen_mul_prod_one_sub (R := A) X) m
  rw [specialization_of, coe_stableSymmetricProj_stableEsymm, esymm_eq_sum_strictMono]
  exact sum_equiv (finTwoArrowEquiv _) (by simp [Fin.strictMono_iff_lt_succ])
    (by simp [Fin.prod_univ_two])

open scoped Classical in
/-- **The Schur functions of the diagrams with even rows, in every degree**: if `1` is a line
element of the coefficients, the sum of the `s_μ` over the partitions `μ` of `m` whose diagram has
all its rows of even length, that is, whose parts are all even, is `h_(m/2)[h₂]` for even `m` and
zero for odd `m`. This is the part of degree `m` of `Σ_μ s_μ = Ω[h₂]`. -/
theorem sum_forall_even_rowLen_of_stableSchur_eq_ite (h1 : Λ.IsLine 1) (m : ℕ) :
    ∑ μ : m.Partition with ∀ i, Even ((ofPartition μ).rowLen i),
        DirectSum.of _ m (stableSchur A μ) =
      if 2 ∣ m then plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableHsymm A 2))
        (DirectSum.of _ (m / 2) (stableHsymm A (m / 2))) else 0 := by
  refine sum_of_stableSchur_eq_ite_plethysm h1 (fun μ => ∀ i, Even (μ.rowLen i))
    (fun _ i j => i ≤ j) (fun d => ?_)
    (fun d => mk_sum_aeval_schurPoly_forall_even_rowLen_mul_prod_one_sub (R := A) X) m
  rw [specialization_of, coe_stableSymmetricProj_stableHsymm, hsymm_eq_sum_monotone]
  exact sum_equiv (finTwoArrowEquiv _) (by simp [Fin.monotone_iff_le_succ])
    (by simp [Fin.prod_univ_two])

open scoped Classical in
/-- **Littlewood's identity for the diagrams with even columns, as a plethysm**: if `1` is a line
element of the coefficients, `hₙ[e₂] = Σ_μ s_μ`, the sum over the partitions `μ` of `2n` whose
diagram has all its columns of even length. -/
theorem plethysm_stableEsymm_two_of_stableHsymm (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableEsymm A 2))
        (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : (2 * n).Partition with ∀ j, Even ((ofPartition μ).colLen j),
        DirectSum.of _ (2 * n) (stableSchur A μ) := by
  rw [sum_forall_even_colLen_of_stableSchur_eq_ite h1, ite_eq_left (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left n two_pos]

open scoped Classical in
/-- **Littlewood's identity for the diagrams with even rows, as a plethysm**: if `1` is a line
element of the coefficients, `hₙ[h₂] = Σ_μ s_μ`, the sum over the partitions `μ` of `2n` whose
diagram has all its rows of even length, that is, whose parts are all even. -/
theorem plethysm_stableHsymm_two_of_stableHsymm (h1 : Λ.IsLine 1) (n : ℕ) :
    plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableHsymm A 2))
        (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : (2 * n).Partition with ∀ i, Even ((ofPartition μ).rowLen i),
        DirectSum.of _ (2 * n) (stableSchur A μ) := by
  rw [sum_forall_even_rowLen_of_stableSchur_eq_ite h1, ite_eq_left (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left n two_pos]

/-- **Littlewood's identity for the sum of all Schur functions, as a plethysm**: if `1` is a line
element of the coefficients, `Σ_(λ ⊢ n) s_λ = Σ_(2k ≤ n) h_(n-2k) · h_k[e₂]`. This is the part of
degree `n` of `Σ_λ s_λ = Ω · Ω[e₂]`. -/
theorem sum_of_stableSchur_eq_sum_of_stableHsymm_mul_plethysm (h1 : Λ.IsLine 1) (n : ℕ) :
    ∑ μ : n.Partition, DirectSum.of _ n (stableSchur A μ) =
      ∑ k ∈ range (n / 2 + 1), DirectSum.of _ (n - 2 * k) (stableHsymm A (n - 2 * k)) *
        plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableEsymm A 2))
          (DirectSum.of _ k (stableHsymm A k)) := by
  classical
  rw [sum_of_stableSchur_eq_sum_of_stableHsymm_mul_sum_forall_even_colLen,
    Nat.sum_antidiagonal_eq_sum_range_two_mul n fun p _ hp => by
      rw [sum_forall_even_colLen_of_stableSchur_eq_ite h1, ite_eq_right hp, mul_zero]]
  exact sum_congr rfl fun k _ => by rw [plethysm_stableEsymm_two_of_stableHsymm h1]

/-- **Littlewood's identity for the sum of all Schur functions, through the diagrams with even
rows**: if `1` is a line element of the coefficients,
`Σ_(λ ⊢ n) s_λ = Σ_(2k ≤ n) e_(n-2k) · h_k[h₂]`. This is the part of degree `n` of
`Σ_λ s_λ = (Σₙ eₙ) · Ω[h₂]`. -/
theorem sum_of_stableSchur_eq_sum_of_stableEsymm_mul_plethysm (h1 : Λ.IsLine 1) (n : ℕ) :
    ∑ μ : n.Partition, DirectSum.of _ n (stableSchur A μ) =
      ∑ k ∈ range (n / 2 + 1), DirectSum.of _ (n - 2 * k) (stableEsymm A (n - 2 * k)) *
        plethysm A (symmetricFunction Λ) (DirectSum.of _ 2 (stableHsymm A 2))
          (DirectSum.of _ k (stableHsymm A k)) := by
  classical
  rw [sum_of_stableSchur_eq_sum_of_stableEsymm_mul_sum_forall_even_rowLen,
    Nat.sum_antidiagonal_eq_sum_range_two_mul n fun p _ hp => by
      rw [sum_forall_even_rowLen_of_stableSchur_eq_ite h1, ite_eq_right hp, mul_zero]]
  exact sum_congr rfl fun k _ => by rw [plethysm_stableHsymm_two_of_stableHsymm h1]

end SymmetricFunction

end TauCeti
