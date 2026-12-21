/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import Mathlib.Data.Fintype.Fin
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.BaseChange
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Macdonald polynomials at `t = q` and at `t = 1`

The Macdonald polynomial `P_μ(x₁, …, x_N; q, t)` of a partition `μ` with at most `N` parts is the
eigenvector of Macdonald's difference operator `D_N^1` of the form `m_μ + ∑_{ν ◁ μ} c_ν m_ν`, for
generic `q` and `t`. Its coefficients `c_ν` are rational functions of `q` and `t`. We prove that
they have no pole at `t = q` nor at `t = 1` when `q` stays generic, and that

`P_μ(x; q, q) = s_μ(x)` and `P_μ(x; q, 1) = m_μ(x)`,

the Schur polynomial and the monomial symmetric polynomial. For instance
`P_(2) = m_(2) + (1 - t)(1 + q) / (1 - q t) m_(1,1)` becomes `m_(2) + m_(1,1) = s_(2)` at `t = q`
and `m_(2)` at `t = 1`.

To say this without evaluating a fraction, let `q` and `t` be elements of a domain `A` with two
ring homomorphisms `φ : A →+* B`, to the ring in which the generic polynomial lives, and
`ψ : A →+* k`, the specialization. Regularity together with the value of the specialization is the
existence of one polynomial over `A` that `φ` maps to `P_μ` and `ψ` maps to `s_μ` or `m_μ`. The
homomorphism `ψ` is assumed to be local, which means that every element of `A` with nonzero
specialization is a unit. In the case `t = q` over `ℚ(q, t)`, the ring `A` is the localization of
`ℚ[q, t]` at the prime ideal `(t - q)`, the ring of rational functions without a pole along `t = q`,
`φ` is its inclusion in `ℚ(q, t)`, and `ψ` is the evaluation at `t = q` with values in `k = ℚ(q)`.
The case `t = 1` uses the prime ideal `(t - 1)` instead.

## Main results

* `TauCeti.Macdonald.difference_self_schurPoly`: at `t = q` every `D_N^r` multiplies `s_μ` by
  `e_r(q^{μ_i + N - 1 - i} : i < N)`.
* `TauCeti.Macdonald.difference_one_msymm`: at `t = 1` every `D_N^r` multiplies `m_μ` by
  `e_r(q^{μ_i} : i < N)`.
* `TauCeti.Macdonald.exists_map_eq_and_map_eq_of_difference_eq`: regularity. Monic
  dominance-triangular eigenvectors of `D_N^r` for the parameters `φ q, φ t` and `ψ q, ψ t` are the
  images of one polynomial over `A`, if the differences `e_μ - e_ν` of the eigenvalues, for `ν ◁ μ`,
  are units of `A`.
* `TauCeti.Macdonald.exists_map_eq_and_map_eq_schurPoly`: `P_μ` is regular at `t = q`, with value
  `s_μ`.
* `TauCeti.Macdonald.exists_map_eq_and_map_eq_msymm`: `P_μ` is regular at `t = 1`, with value `m_μ`.

## Proof

At `t = q` the alternant form of `D_N^r` reads `a_δ · D_N^r f = ∑_{|I| = r} τ_I (a_δ f)`, where
`τ_I` rescales the variables in `I` by `q`. For `f = s_μ` the product `a_δ s_μ` is the alternant
`a_{μ+δ}`, up to a sign from the order of the exponents, which `∑_I τ_I` multiplies by
`e_r(q^{μ_i + N - 1 - i})`. At `t = 1` the coefficients of `D_N^r` are all `1`, so that
`D_N^r = ∑_{|I| = r} τ_I`, which multiplies each monomial `x^d` by `e_r(q^{d_j})`.

For the regularity, let `M` be the matrix of `D_N^r` in the `m_ν`, whose entries lie in `A` and
vanish unless the row index dominates the column index. Comparing the coefficients of `m_ν` in the
eigenvalue equation gives `(e_μ - e_ν) c_ν = ∑_{κ ▷ ν} c_κ M_{κν}`, which determines the `c_ν`
recursively from `c_μ = 1`, by the same formula over `B` and over `k`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §4, (4.14), p. 324, for the specializations, and §3, pp. 315–317, for the
  operators `D_N^r` and their triangularity.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Macdonald

variable {n N : ℕ}

/-! ### Eigenpolynomials at `t = q` and at `t = 1` -/

section Eigenpolynomials

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- The sum of the `q`-rescalings of the sets of `r` variables multiplies the alternant `a_α` by
`e_r(q^{α_j})`. -/
private theorem sum_rescale_alternant (q : R) (r : ℕ) (α : Fin N → ℕ) :
    ∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
        rescale (fun k ↦ if k ∈ I then q else 1) (alternant (Fin N) R α) =
      ((univ : Finset (Fin N)).val.map fun j ↦ q ^ α j).esymm r • alternant (Fin N) R α := by
  simpa using sum_rescale_alternant_mul_rescale 1 q r α {()} (fun _ ↦ 0) (fun _ ↦ (1 : R)) (by simp)

/-- **Schur polynomials are joint eigenpolynomials at `t = q`**: Macdonald's difference operator
`D_N^r` with both parameters equal to `q` multiplies the Schur polynomial `s_μ` in `N` variables by
`e_r(q^{μ_i + N - 1 - i} : i < N)`, where `μ_i` is the `i`-th largest part of `μ` (zero for `i`
beyond the number of parts). -/
theorem difference_self_schurPoly (q : R) (r : ℕ) (μ : n.Partition) :
    difference q q r (schurPoly (Fin N) R μ) =
      algebraMap R _ (((univ : Finset (Fin N)).val.map fun i : Fin N ↦
        q ^ ((ofPartition μ).rowLen i + (N - 1 - (i : ℕ)))).esymm r) *
          algebraMap (MvPolynomial (Fin N) R) _ (schurPoly (Fin N) R μ) := by
  by_cases hcard : μ.parts.card ≤ N
  swap
  · simp [schurPoly_eq_zero_of_card_lt (σ := Fin N) (R := R) μ (by simpa using hcard)]
  have hμ : (ofPartition μ).colLen 0 ≤ N := (colLen_zero_ofPartition μ).trans_le hcard
  -- The bialternant formula for the increasing staircase.
  have hs : alternant (Fin N) R (fun j ↦ (j : ℕ)) * schurPoly (Fin N) R μ =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) •
        alternant (Fin N) R fun j ↦ (ofPartition μ).betaNumber N j := by
    have hrev : (fun i : Fin N ↦ (Fin.rev i : ℕ)) = fun j : Fin N ↦ N - 1 - (j : ℕ) := by
      ext i
      rw [Fin.val_rev]
      omega
    rw [← diagramSchurPoly_mul_alternant N _ hμ, ← hrev, alternant_rev_fin_val_eq_sign_smul,
      ← schurPoly_fin_toPartition N (card_ofPartition μ), toPartition_ofPartition,
      mul_smul_comm, smul_smul, Int.units_mul_self, one_smul, mul_comm]
  refine mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective
    (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R)))).2
    (alternant_ne_zero_of_injective (α := fun j : Fin N ↦ (j : ℕ)) Fin.val_injective)) ?_
  rw [algebraMap_alternant_mul_difference, mul_left_comm, ← map_mul,
    IsScalarTower.algebraMap_apply R (MvPolynomial (Fin N) R) (FractionRing _), ← map_mul]
  simp only [← map_mul, hs, Units.smul_def, map_zsmul, ← smul_sum, sum_rescale_alternant,
    betaNumber_def, algebraMap_eq, ← smul_eq_C_mul]
  rw [← map_zsmul, smul_comm]

/-- **Monomial symmetric polynomials are joint eigenpolynomials at `t = 1`**: Macdonald's
difference operator `D_N^r` with parameters `q` and `1` multiplies the monomial symmetric polynomial
`m_μ` in `N` variables by `e_r(q^{μ_i} : i < N)`, where `μ_i` is the `i`-th largest part of `μ`
(zero for `i` beyond the number of parts). -/
theorem difference_one_msymm (q : R) (r : ℕ) (μ : n.Partition) :
    difference q 1 r (msymm (Fin N) R μ) =
      algebraMap R _ (((univ : Finset (Fin N)).val.map fun i : Fin N ↦
        q ^ (ofPartition μ).rowLen i).esymm r) *
          algebraMap (MvPolynomial (Fin N) R) _ (msymm (Fin N) R μ) := by
  rw [difference_one_eq_sum_shift, IsScalarTower.algebraMap_apply R (MvPolynomial (Fin N) R)
    (FractionRing _), ← map_mul, algebraMap_eq]
  simp only [shift_eq_algebraMap, ← map_sum]
  refine congrArg _ (MvPolynomial.ext _ _ fun d ↦ ?_)
  simp only [coeff_sum, coeff_rescale, coeff_C_mul, ← sum_mul]
  by_cases hd : d ∈ (msymm (Fin N) R μ).support
  swap
  · simp [notMem_support_iff.1 hd]
  congr 1
  -- The exponents `d` rearrange the parts of `μ`.
  have hdeg := degree_eq_of_mem_support_msymm R μ hd
  have hw := weightPartition_eq_of_mem_support_msymm R μ hd
  have hμ : μ.parts.card ≤ N := by
    rw [← hw]
    simpa using card_parts_weightPartition_le d hdeg
  obtain ⟨σ, hσ⟩ := exists_perm_mapDomain_eq_of_weightPartition_eq hdeg
    (degree_rowLenWeight_ofPartition μ hμ) (hw.trans (weightPartition_rowLenWeight μ hμ _).symm)
  have hrow (i : Fin N) : (ofPartition μ).rowLen (σ i) = d i := by
    simp [← rowLenWeight_apply, ← hσ, Finsupp.mapDomain_equiv_apply]
  have hmap : (univ : Finset (Fin N)).val.map (fun i : Fin N ↦ q ^ (ofPartition μ).rowLen i) =
      (univ : Finset (Fin N)).val.map fun i ↦ q ^ d i := by
    conv_lhs => rw [← map_univ_equiv σ, map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ congrArg (q ^ ·) (hrow i)
  rw [hmap, esymm_map_val]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  simp only [ite_pow, one_pow, prod_ite_mem, univ_inter]

end Eigenpolynomials

/-! ### Regularity -/

section Regularity

variable {A B B' : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [CommRing B']
  [IsDomain B']

/-- The eigenvalue equation of `D_N^r` with parameters `φ q, φ t`, compared at the coefficient of
`m_ν`, when `M` is the matrix of `D_N^r` with parameters `q, t` in the `m_ν`. -/
private theorem sum_mul_map_eq_mul {φ : A →+* B} {q t : A} {r : ℕ}
    {M : n.Partition → n.Partition → A}
    (hM : ∀ κ, algebraMap (MvPolynomial (Fin N) A) (FractionRing (MvPolynomial (Fin N) A))
      (∑ ν, M κ ν • msymm (Fin N) A ν) = difference q t r (msymm (Fin N) A κ))
    {c : n.Partition → B} {e : B}
    (h : difference (φ q) (φ t) r (∑ κ, c κ • msymm (Fin N) B κ) = algebraMap B _ e *
      algebraMap (MvPolynomial (Fin N) B) _ (∑ κ, c κ • msymm (Fin N) B κ))
    {ν : n.Partition} (hν : ν.parts.card ≤ N) :
    ∑ κ, c κ * φ (M κ ν) = e * c ν := by
  have hM' (κ : n.Partition) : difference (φ q) (φ t) r (msymm (Fin N) B κ) =
      algebraMap (MvPolynomial (Fin N) B) _ (∑ ν, φ (M κ ν) • msymm (Fin N) B ν) := by
    rw [← map_msymm κ φ, ← algebraMap_map_eq_difference_map φ (hM κ)]
    simp [smul_eq_C_mul]
  have key : ∑ κ, c κ • ∑ ν, φ (M κ ν) • msymm (Fin N) B ν =
      e • ∑ κ, c κ • msymm (Fin N) B κ := by
    refine IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) B)) ?_
    simp only [smul_eq_C_mul, difference_sum, difference_C_mul, hM'] at h
    simp only [smul_eq_C_mul, map_mul, map_sum, ← algebraMap_eq,
      ← IsScalarTower.algebraMap_apply] at h ⊢
    exact h
  have hcard : ν.parts.card ≤ Fintype.card (Fin N) := by simpa using hν
  simpa [coeff_msymm_partWeight B _ ν hcard] using
    congrArg (fun p ↦ p.coeff (partWeight (Fin N) ν)) key

/-- The coefficients `c_ν` of a monic dominance-triangular eigenpolynomial are determined
recursively: `(e_μ - e_ν) c_ν` is a combination of the `c_κ` with `κ` strictly dominating `ν`. -/
private theorem map_sub_mul_eq_map_sum {φ : A →+* B} {q t : A} {r : ℕ}
    {M : n.Partition → n.Partition → A} (hMdom : ∀ κ ν, M κ ν ≠ 0 → κ.Dominates ν)
    (hM : ∀ κ, algebraMap (MvPolynomial (Fin N) A) (FractionRing (MvPolynomial (Fin N) A))
      (∑ ν, M κ ν • msymm (Fin N) A ν) = difference q t r (msymm (Fin N) A κ))
    {μ : n.Partition} (hμ : μ.parts.card ≤ N)
    {c : n.Partition → B} (hcμ : c μ = 1) (hc : ∀ ν, c ν ≠ 0 → μ.Dominates ν) {e : B}
    (h : difference (φ q) (φ t) r (∑ κ, c κ • msymm (Fin N) B κ) = algebraMap B _ e *
      algebraMap (MvPolynomial (Fin N) B) _ (∑ κ, c κ • msymm (Fin N) B κ))
    {ν : n.Partition} (hν : ν.parts.card ≤ N) {a : n.Partition → A}
    (ha : ∀ κ, κ.StrictlyDominates ν → φ (a κ) = c κ) :
    φ (M μ μ - M ν ν) * c ν = φ (∑ κ with κ.StrictlyDominates ν, a κ * M κ ν) := by
  have he : φ (M μ μ) = e := by
    have := sum_mul_map_eq_mul hM h hμ
    rwa [sum_eq_single_of_mem μ (mem_univ μ) fun κ _ hκ ↦ ?_, hcμ, one_mul, mul_one] at this
    by_contra hne
    exact hκ ((hMdom κ μ fun h0 ↦ hne (by simp [h0])).antisymm (hc κ (left_ne_zero_of_mul hne)))
  have hsum := sum_mul_map_eq_mul hM h hν
  rw [← sum_filter_add_sum_filter_not univ fun κ : n.Partition ↦ κ.StrictlyDominates ν,
    sum_eq_single_of_mem (s := univ.filter fun κ : n.Partition ↦ ¬ κ.StrictlyDominates ν) ν
      (by simp) fun κ hκ hne ↦ ?_] at hsum
  · rw [map_sum, sum_congr rfl fun κ hκ ↦ by rw [map_mul, ha κ (mem_filter.1 hκ).2], map_sub, he]
    linear_combination -hsum
  · have h0 : M κ ν = 0 := by
      by_contra h0
      exact (mem_filter.1 hκ).2 (Nat.Partition.strictlyDominates_iff.2 ⟨hMdom κ ν h0, hne⟩)
    simp [h0]

/-- **Regularity of Macdonald polynomials.** Let `q` and `t` be elements of a domain `A`, let
`φ : A →+* B` and `ψ : A →+* B'` be homomorphisms to domains, and let `μ` be a partition with at
most `N` parts. Let `e_ν = e_r(q^{ν_i} t^{N - 1 - i} : i < N)` be the diagonal coefficients of
`D_N^r`, and suppose that `e_μ - e_ν` is a unit of `A` for every `ν` with at most `N` parts strictly
dominated by `μ`. If `P` and `Q` are eigenvectors of `D_N^r` of the form
`m_μ + ∑_{ν ◁ μ} c_ν m_ν`, with parameters `φ q, φ t` and `ψ q, ψ t` respectively, then `P` and `Q`
are the images of one polynomial with coefficients in `A`.

When `φ` is the inclusion of `A` in its fraction field, this says that the coefficients of `P` have
no pole at the specialization `ψ`, and that `P` specializes to `Q`. -/
theorem exists_map_eq_and_map_eq_of_difference_eq (φ : A →+* B) (ψ : A →+* B') {q t : A} {r : ℕ}
    {μ : n.Partition} (hμ : μ.parts.card ≤ N)
    (hunit : ∀ ν : n.Partition, μ.StrictlyDominates ν → ν.parts.card ≤ N → IsUnit
      (((univ : Finset (Fin N)).val.map fun i : Fin N ↦
          q ^ (ofPartition μ).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r -
        ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
          q ^ (ofPartition ν).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r))
    {P : MvPolynomial (Fin N) B}
    (hP : ∃ c : n.Partition → B, c μ = 1 ∧ (∀ ν, c ν ≠ 0 → μ.Dominates ν) ∧
      P = ∑ ν, c ν • msymm (Fin N) B ν)
    (hPe : ∃ e : B, difference (φ q) (φ t) r P =
      algebraMap B _ e * algebraMap (MvPolynomial (Fin N) B) _ P)
    {Q : MvPolynomial (Fin N) B'}
    (hQ : ∃ c : n.Partition → B', c μ = 1 ∧ (∀ ν, c ν ≠ 0 → μ.Dominates ν) ∧
      Q = ∑ ν, c ν • msymm (Fin N) B' ν)
    (hQe : ∃ e : B', difference (ψ q) (ψ t) r Q =
      algebraMap B' _ e * algebraMap (MvPolynomial (Fin N) B') _ Q) :
    ∃ P₀ : MvPolynomial (Fin N) A, map φ P₀ = P ∧ map ψ P₀ = Q := by
  classical
  obtain ⟨c, hcμ, hc, rfl⟩ := hP
  obtain ⟨d, hdμ, hd, rfl⟩ := hQ
  obtain ⟨e, he⟩ := hPe
  obtain ⟨e', he'⟩ := hQe
  choose M hMdom hMdiag hM using
    exists_algebraMap_sum_smul_msymm_eq_difference_msymm (n := n) (N := N) q t r
  have key (ν : n.Partition) (hν : ν.parts.card ≤ N) : ∃ a : A, φ a = c ν ∧ ψ a = d ν := by
    induction ν using
      (Finite.wellFounded_of_trans_of_irrefl
        (Nat.Partition.StrictlyDominates (n := n))).induction with
    | h ν ih =>
    by_cases hμν : μ.Dominates ν
    swap
    · exact ⟨0, by simp [not_imp_comm.1 (hc ν) hμν], by simp [not_imp_comm.1 (hd ν) hμν]⟩
    obtain rfl | hne := eq_or_ne μ ν
    · exact ⟨1, by simp [hcμ], by simp [hdμ]⟩
    choose! a haφ haψ using fun κ (hκ : κ.StrictlyDominates ν) ↦ ih κ hκ
      ((Nat.Partition.strictlyDominates_iff.1 hκ).1.card_parts_le.trans hν)
    obtain ⟨u, hu⟩ := hunit ν (Nat.Partition.strictlyDominates_iff.2 ⟨hμν, hne⟩) hν
    rw [← hMdiag, ← hMdiag] at hu
    refine ⟨↑u⁻¹ * ∑ κ with κ.StrictlyDominates ν, a κ * M κ ν, ?_, ?_⟩
    · rw [map_mul, ← map_sub_mul_eq_map_sum hMdom hM hμ hcμ hc he hν haφ, ← hu, ← mul_assoc,
        ← map_mul, u.inv_mul, map_one, one_mul]
    · rw [map_mul, ← map_sub_mul_eq_map_sum hMdom hM hμ hdμ hd he' hν haψ, ← hu, ← mul_assoc,
        ← map_mul, u.inv_mul, map_one, one_mul]
  choose! a haφ haψ using key
  refine ⟨∑ ν with ν.parts.card ≤ N, a ν • msymm (Fin N) A ν, ?_, ?_⟩
  all_goals
    simp only [map_sum, smul_eq_C_mul, map_mul, map_C, map_msymm]
    rw [sum_filter]
    refine sum_congr rfl fun ν _ ↦ ?_
    split_ifs with hν
    · simp [haφ, haψ, hν]
    · simp [msymm_eq_zero_of_card_lt (σ := Fin N) _ ν (by simpa using hν)]

end Regularity

/-! ### Specialization to `t = q` and to `t = 1` -/

section Specialization

variable {S k : Type*} [CommRing S] [Field k] [Algebra S k]

/-- For `q` transcendental, the sum of the `q^{μ_i + N - 1 - i}` determines the partition `μ`. -/
private theorem eq_of_sum_pow_rowLen_add_eq {q : k} (hq : Transcendental S q)
    {μ ν : n.Partition} (hμ : μ.parts.card ≤ N) (hν : ν.parts.card ≤ N)
    (h : ∑ i : Fin N, q ^ ((ofPartition μ).rowLen i + (N - 1 - (i : ℕ))) =
      ∑ i : Fin N, q ^ ((ofPartition ν).rowLen i + (N - 1 - (i : ℕ)))) : μ = ν := by
  have : Nontrivial S := (algebraMap S k).domain_nontrivial
  have hsum (lam : n.Partition) :
      ∑ i : Fin N, q ^ ((ofPartition lam).rowLen i + (N - 1 - (i : ℕ))) =
        Polynomial.aeval q
          (∑ j ∈ (ofPartition lam).betaSet N, (Polynomial.X : Polynomial S) ^ j) := by
    rw [betaSet_def, sum_image fun i _ j _ hij ↦ (strictAnti_betaNumber _ N).injective hij]
    simp [betaNumber_def]
  rw [hsum, hsum] at h
  refine ofPartition_injective (eq_of_betaSet_eq ((colLen_zero_ofPartition μ).trans_le hμ)
    ((colLen_zero_ofPartition ν).trans_le hν) (Finset.ext fun j ↦ ?_))
  have := congrArg (fun p ↦ p.coeff j) (transcendental_iff_injective.1 hq h)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, sum_ite_eq] at this
  by_cases h₁ : j ∈ (ofPartition μ).betaSet N <;> by_cases h₂ : j ∈ (ofPartition ν).betaSet N <;>
    simp_all

/-- For `q` transcendental in characteristic zero, the sum of the `q^{μ_i}` determines the
partition `μ`. -/
private theorem eq_of_sum_pow_rowLen_eq [CharZero S] {q : k} (hq : Transcendental S q)
    {μ ν : n.Partition} (hμ : μ.parts.card ≤ N) (hν : ν.parts.card ≤ N)
    (h : ∑ i : Fin N, q ^ (ofPartition μ).rowLen i = ∑ i : Fin N, q ^ (ofPartition ν).rowLen i) :
    μ = ν := by
  have hsum (lam : n.Partition) : ∑ i : Fin N, q ^ (ofPartition lam).rowLen i =
      Polynomial.aeval q
        (∑ i : Fin N, (Polynomial.X : Polynomial S) ^ (ofPartition lam).rowLen i) := by
    simp
  rw [hsum, hsum] at h
  -- The coefficient of `X^j` counts the rows of length `j`.
  have hcount (j : ℕ) := congrArg (fun p ↦ p.coeff j) (transcendental_iff_injective.1 hq h)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, sum_boole, Nat.cast_inj] at hcount
  have hperm : (List.ofFn fun i : Fin N ↦ (ofPartition μ).rowLen i).Perm
      (List.ofFn fun i : Fin N ↦ (ofPartition ν).rowLen i) := by
    rw [List.perm_iff_count]
    intro j
    simpa [List.count_ofFn, eq_comm] using hcount j
  have hanti (lam : n.Partition) : Antitone fun i : Fin N ↦ (ofPartition lam).rowLen i :=
    fun i j hij ↦ (ofPartition lam).rowLen_anti i j hij
  have hrow := List.ofFn_injective
    (hperm.eq_of_pairwise' (hanti μ).sortedGE_ofFn.pairwise (hanti ν).sortedGE_ofFn.pairwise)
  refine ofPartition_injective (rowLen_injective (funext fun i ↦ ?_))
  by_cases hi : i < N
  · exact congrFun hrow ⟨i, hi⟩
  · rw [rowLen_eq_zero_iff.2, rowLen_eq_zero_iff.2]
    · exact (colLen_zero_ofPartition ν).trans_le (hν.trans (not_lt.1 hi))
    · exact (colLen_zero_ofPartition μ).trans_le (hμ.trans (not_lt.1 hi))

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]

/-- **The Macdonald polynomials at `t = q` are the Schur polynomials.** Let `P` be the Macdonald
polynomial of `μ` in `N` variables with parameters `φ q, φ t`, that is, an eigenvector of `D_N^1` of
the form `m_μ + ∑_{ν ◁ μ} c_ν m_ν`. If `ψ` is a local homomorphism to a field with `ψ t = ψ q`
transcendental, then `P` is the image of a polynomial over `A` that `ψ` maps to the Schur polynomial
`s_μ`: the coefficients of `P` are regular at `t = q`, and `P_μ(x; q, q) = s_μ(x)`. -/
theorem exists_map_eq_and_map_eq_schurPoly (φ : A →+* B) (ψ : A →+* k) [IsLocalHom ψ] {q t : A}
    (hqt : ψ t = ψ q) (hq : Transcendental S (ψ q)) {μ : n.Partition} (hμ : μ.parts.card ≤ N)
    {P : MvPolynomial (Fin N) B}
    (hP : ∃ c : n.Partition → B, c μ = 1 ∧ (∀ ν, c ν ≠ 0 → μ.Dominates ν) ∧
      P = ∑ ν, c ν • msymm (Fin N) B ν)
    (hPe : ∃ e : B, difference (φ q) (φ t) 1 P =
      algebraMap B _ e * algebraMap (MvPolynomial (Fin N) B) _ P) :
    ∃ P₀ : MvPolynomial (Fin N) A, map φ P₀ = P ∧ map ψ P₀ = schurPoly (Fin N) k μ := by
  refine exists_map_eq_and_map_eq_of_difference_eq φ ψ hμ (fun ν hμν hν ↦ ?_) hP hPe
    ⟨fun ν ↦ (kostkaNumber μ ν : k), by simp, fun ν h ↦ dominates_of_kostkaNumber_ne_zero
      fun h0 ↦ h (by simp [h0]), schurPoly_eq_sum_kostkaNumber_smul_msymm k μ⟩
    ⟨_, by rw [hqt]; exact difference_self_schurPoly (ψ q) 1 μ⟩
  refine isUnit_of_map_unit ψ _ (IsUnit.mk0 _ fun h ↦
    (Nat.Partition.strictlyDominates_iff.1 hμν).2 (eq_of_sum_pow_rowLen_add_eq hq hμ hν ?_))
  simpa only [esymm_map_val, powersetCard_one, sum_map, Function.Embedding.coeFn_mk, prod_singleton,
    map_sub, map_sum, map_mul, map_pow, hqt, ← pow_add, sub_eq_zero] using h

/-- **The Macdonald polynomials at `t = 1` are the monomial symmetric polynomials.** Let `P` be the
Macdonald polynomial of `μ` in `N` variables with parameters `φ q, φ t`, that is, an eigenvector of
`D_N^1` of the form `m_μ + ∑_{ν ◁ μ} c_ν m_ν`. If `ψ` is a local homomorphism to a field of
characteristic zero with `ψ t = 1` and `ψ q` transcendental, then `P` is the image of a polynomial
over `A` that `ψ` maps to `m_μ`: the coefficients of `P` are regular at `t = 1`, and
`P_μ(x; q, 1) = m_μ(x)`. -/
theorem exists_map_eq_and_map_eq_msymm [CharZero S] (φ : A →+* B) (ψ : A →+* k) [IsLocalHom ψ]
    {q t : A} (ht : ψ t = 1) (hq : Transcendental S (ψ q)) {μ : n.Partition}
    (hμ : μ.parts.card ≤ N) {P : MvPolynomial (Fin N) B}
    (hP : ∃ c : n.Partition → B, c μ = 1 ∧ (∀ ν, c ν ≠ 0 → μ.Dominates ν) ∧
      P = ∑ ν, c ν • msymm (Fin N) B ν)
    (hPe : ∃ e : B, difference (φ q) (φ t) 1 P =
      algebraMap B _ e * algebraMap (MvPolynomial (Fin N) B) _ P) :
    ∃ P₀ : MvPolynomial (Fin N) A, map φ P₀ = P ∧ map ψ P₀ = msymm (Fin N) k μ := by
  classical
  refine exists_map_eq_and_map_eq_of_difference_eq φ ψ hμ (fun ν hμν hν ↦ ?_) hP hPe
    ⟨Pi.single μ 1, by simp, fun ν h ↦ ?_, by simp [Pi.single_apply]⟩
    ⟨_, by rw [ht]; exact difference_one_msymm (ψ q) 1 μ⟩
  · refine isUnit_of_map_unit ψ _ (IsUnit.mk0 _ fun h ↦
      (Nat.Partition.strictlyDominates_iff.1 hμν).2 (eq_of_sum_pow_rowLen_eq hq hμ hν ?_))
    simpa only [esymm_map_val, powersetCard_one, sum_map, Function.Embedding.coeFn_mk,
      prod_singleton, map_sub, map_sum, map_mul, map_pow, ht, one_pow, mul_one, sub_eq_zero] using h
  · obtain rfl : ν = μ := by_contra fun hne ↦ h (Pi.single_eq_of_ne hne _)
    exact ν.dominates_refl

end Specialization

end TauCeti.Macdonald
