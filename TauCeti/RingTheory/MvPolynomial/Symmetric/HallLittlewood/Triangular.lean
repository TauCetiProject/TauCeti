/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RingTheory.MvPolynomial.Symmetric.HallLittlewood
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import TauCeti.Algebra.BigOperators.Finset.Pairs.Meeting
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Data.Fin.Basic
import TauCeti.Order.WellFounded.Injective
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.HasLeadingTerm
import TauCeti.RingTheory.MvPolynomial.MonomialOrder
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.AlternantQuotient

/-!
# Hall–Littlewood polynomials are triangular on monomial symmetric polynomials

Let `λ` be a partition with at most `N` parts and `t` an element of a commutative ring `R`. The
Hall–Littlewood polynomial `P_λ(x; t)` in `N` variables (`TauCeti.hallLittlewood`) is monic and
dominance-triangular in the monomial symmetric polynomials:

`P_λ(x; t) = m_λ + ∑_{μ ◁ λ} c_{λμ}(t) m_μ`

(`TauCeti.exists_hallLittlewood_eq_sum_smul_msymm`). This is the property through which `P_λ`
is compared with other monic dominance-triangular families, such as the specializations of
Macdonald's polynomials. In particular the coefficient of `x^λ` in `P_λ(x; t)` is `1`
(`TauCeti.coeff_hallLittlewood_self`), and so are the coefficients at the rearrangements of `λ`
(`TauCeti.coeff_hallLittlewood_comp_perm`).

`P_λ(x; t)` is the symmetrization `a_δ⁻¹ ∑_w sgn(w) w(p)` of

`p = x^λ ∏_{i < j, λᵢ = λⱼ} xᵢ ∏_{i < j, λᵢ ≠ λⱼ} (xᵢ - t xⱼ)`,

with `δ = (N - 1, …, 1, 0)`. Choosing `xᵢ` or `xⱼ` from each factor of the product, the exponent
vectors `β` of the monomials of `p` are `λ` plus the score vectors of tournaments on
`{0, …, N - 1}` in which `i` beats `j` whenever `i < j` and `λᵢ = λⱼ`. Counting the games won by
the players of a set `A` of `k` players bounds `∑_{i ∈ A} βᵢ` by
`λ₀ + ⋯ + λ_{k-1} + (N - 1) + ⋯ + (N - k)`: `β` is majorized by the beta-numbers `ρ = λ + δ` of
`λ`. So each `a_β / a_δ` is dominance-triangular
(`TauCeti.exists_alternant_eq_sum_zsmul_msymm_mul_of_majorizes`), with a diagonal coefficient that
vanishes unless `β` is a rearrangement of `ρ`. Equality in the count shows that the only such
monomial is `x^ρ` itself, which comes from always choosing `xᵢ` and has coefficient `1` (it is the
leading monomial of `p` in the lexicographic order).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter III, §2, (2.2) and (2.6).
-/

public section

open Finset Equiv MvPolynomial YoungDiagram

namespace TauCeti

variable {R : Type*} [CommRing R] {n N : ℕ}

/-! ### The monomials of the numerator -/

section Numerator

variable (t : R) (lam : Fin N → ℕ)

/-- Every monomial `x^d` of `x^λ ∏_{i < j} (xᵢ or xᵢ - t xⱼ)` has `∑_{i ∈ A} dᵢ` at most
`∑_{i ∈ A} λᵢ` plus one for each factor that can contribute a variable indexed by `A`. -/
private theorem sum_le_of_mem_support_numerator (A : Finset (Fin N)) {d : Fin N →₀ ℕ}
    (hd : d ∈ (hallLittlewoodNumerator t lam).support) :
    ∑ i ∈ A, d i ≤ ∑ i ∈ A, lam i + ∑ i, ∑ j ∈ Ioi i,
      if lam i = lam j then (if i ∈ A then 1 else 0) else (if i ∈ A ∨ j ∈ A then 1 else 0) := by
  classical
  set D : (Fin N →₀ ℕ) → ℕ := fun d ↦ ∑ i ∈ A, d i
  have hD0 : D 0 ≤ 0 := by simp [D]
  have hDadd : ∀ a b, D (a + b) ≤ D a + D b := fun a b ↦ by simp [D, sum_add_distrib]
  have hDsingle (i : Fin N) (e : ℕ) : D (Finsupp.single i e) = if i ∈ A then e else 0 := by
    simp [D, Finsupp.single_apply]
  refine (le_sup (f := D) hd).trans ?_
  rw [hallLittlewoodNumerator_def, prod_univ_X_pow_eq_monomial, ← finsupp_support_eq_support]
  refine (AddMonoidAlgebra.sup_support_coeff_mul_le hDadd _ _).trans (add_le_add ?_ ?_)
  · -- The factor `x^λ` contributes `∑_{i ∈ A} λᵢ`.
    refine Finset.sup_le fun m hm ↦ ?_
    rw [finsupp_support_eq_support] at hm
    rw [mem_singleton.mp (support_monomial_subset hm)]
    simp only [D, Finsupp.equivFunOnFinite_symm_apply_apply, le_refl]
  · -- Each factor `xᵢ` or `xᵢ - t xⱼ` contributes the largest value of `D` on its monomials.
    refine (AddMonoidAlgebra.sup_support_coeff_finsetProd_le hD0 hDadd _ _).trans
      (sum_le_sum fun i _ ↦ (AddMonoidAlgebra.sup_support_coeff_finsetProd_le hD0 hDadd _ _).trans
        (sum_le_sum fun j _ ↦ Finset.sup_le fun m hm ↦ ?_))
    rw [finsupp_support_eq_support] at hm
    by_cases hij : lam i = lam j
    · simp only [hij, ↓reduceIte] at hm ⊢
      rw [← pow_one (X i), X_pow_eq_monomial] at hm
      rw [mem_singleton.mp (support_monomial_subset hm), hDsingle]
    · simp only [hij, ↓reduceIte] at hm ⊢
      rcases mem_union.mp (support_sub _ _ _ hm) with hm | hm
      · rw [← pow_one (X i), X_pow_eq_monomial] at hm
        rw [mem_singleton.mp (support_monomial_subset hm), hDsingle]
        split_ifs <;> simp_all
      · rw [C_mul_X_eq_monomial] at hm
        rw [mem_singleton.mp (support_monomial_subset hm), hDsingle]
        split_ifs <;> simp_all

/-- Every monomial `x^d` of `x^λ ∏_{i < j} (xᵢ or xᵢ - t xⱼ)` has total degree
`∑ᵢ (λᵢ + N - 1 - i)`. -/
private theorem sum_eq_of_mem_support_numerator {d : Fin N →₀ ℕ}
    (hd : d ∈ (hallLittlewoodNumerator t lam).support) :
    ∑ i, d i = ∑ i : Fin N, (lam i + (N - 1 - i)) := by
  have hstair : ∑ i : Fin N, (N - 1 - (i : ℕ)) = N.choose 2 := by
    simpa [Fin.val_rev, Nat.sub_sub, add_comm] using Fin.sum_rev_castLE N N le_rfl
  rw [sum_add_distrib, hstair, add_comm,
    (isHomogeneous_hallLittlewoodNumerator t lam).degree_eq_sum_deg_support hd,
    ← Finsupp.degree_apply, Finsupp.degree_eq_sum]

/-- The monomial `x^{λ + δ}`, for `δ = (N - 1, …, 1, 0)`, occurs in
`x^λ ∏_{i < j} (xᵢ or xᵢ - t xⱼ)` with coefficient `1`: it is the leading monomial for the
lexicographic order, coming from the choice of `xᵢ` in every factor. -/
private theorem coeff_numerator :
    (hallLittlewoodNumerator t lam).coeff
      (Finsupp.equivFunOnFinite.symm fun j ↦ lam j + (N - 1 - j)) = 1 := by
  classical
  nontriviality R
  let m : MonomialOrder (Fin N) := MonomialOrder.lex
  -- Each factor has leading term `xᵢ`.
  have hfac (i j : Fin N) (hj : j ∈ Ioi i) : m.HasLeadingTerm
      (if lam i = lam j then X i else X i - C t * X j : MvPolynomial (Fin N) R)
      (Finsupp.single i 1) 1 := by
    split_ifs
    · simpa only [m.degree_X, m.leadingCoeff_X] using
        MonomialOrder.hasLeadingTerm_degree_leadingCoeff (m := m) (X i : MvPolynomial (Fin N) R)
    · have hq : (C t * X j : MvPolynomial (Fin N) R) =
          (Polynomial.C t * Polynomial.X).toMvPolynomial j := by simp
      have h := MonomialOrder.hasLeadingTerm_degree_leadingCoeff (m := m)
        (X i - (Polynomial.C t * Polynomial.X).toMvPolynomial j)
      rwa [MonomialOrder.lex_degree_X_sub_toMvPolynomial (mem_Ioi.mp hj),
        (MonomialOrder.lex_monic_X_sub_toMvPolynomial (mem_Ioi.mp hj) _).leadingCoeff_eq_one,
        ← hq] at h
  have hexp : (Finsupp.equivFunOnFinite.symm fun j : Fin N ↦ lam j + (N - 1 - j)) =
      Finsupp.equivFunOnFinite.symm lam + ∑ i, ∑ _j ∈ Ioi i, Finsupp.single i 1 := by
    ext l
    simp only [sum_const, Fin.card_Ioi, Finsupp.smul_single, smul_eq_mul, mul_one, add_apply,
      Finsupp.equivFunOnFinite_symm_apply_apply, sum_apply, Finsupp.single_apply, sum_ite_eq,
      mem_univ, ↓reduceIte]
  rw [hexp, hallLittlewoodNumerator_def, prod_univ_X_pow_eq_monomial]
  simpa only [prod_const_one, mul_one] using
    ((MonomialOrder.hasLeadingTerm_monomial (m := m) _ 1).mul
      (MonomialOrder.HasLeadingTerm.prod fun i _ ↦
        MonomialOrder.HasLeadingTerm.prod (hfac i))).coeff_eq

end Numerator

/-! ### Majorization by the beta-numbers -/

section Numerator

variable (t : R) {lam : Fin N → ℕ}

/-- For decreasing `λ`, every exponent vector `d` of a monomial of
`x^λ ∏_{i < j} (xᵢ or xᵢ - t xⱼ)` is majorized by `λ + δ`. -/
private theorem majorizes_of_mem_support_numerator (hlam : Antitone lam) {d : Fin N →₀ ℕ}
    (hd : d ∈ (hallLittlewoodNumerator t lam).support) :
    Majorizes ⇑d fun j : Fin N ↦ lam j + (N - 1 - j) := by
  have hδ : Antitone fun j : Fin N ↦ N - 1 - (j : ℕ) :=
    fun i j hij ↦ Nat.sub_le_sub_left (Fin.le_def.mp hij) _
  refine ⟨sum_eq_of_mem_support_numerator t lam hd, fun k ↦ maxSubsetSum_le_iff.mpr fun A hA ↦ ?_⟩
  rw [(hlam.add hδ).maxSubsetSum_eq_prefixSum, ← hA]
  calc ∑ i ∈ A, d i ≤ _ := sum_le_of_mem_support_numerator t lam A hd
    _ ≤ prefixSum #A lam + prefixSum #A fun j : Fin N ↦ N - 1 - (j : ℕ) :=
        add_le_add (hlam.sum_le_prefixSum A)
          ((sum_sum_Ioi_ite_mem_le_sum_sum_Ioi_mem_or_mem A _).trans_eq
            (sum_sum_Ioi_mem_or_mem_eq_prefixSum A))
    _ = _ := (prefixSum_add _ _ _).symm

/-- For decreasing `λ`, the only monomial `x^d` of `x^λ ∏_{i < j} (xᵢ or xᵢ - t xⱼ)` whose
exponents rearrange those of `x^{λ + δ}` is `x^{λ + δ}` itself. -/
private theorem eq_one_of_mem_support_numerator (hlam : Antitone lam) {d : Fin N →₀ ℕ}
    (hd : d ∈ (hallLittlewoodNumerator t lam).support)
    {w : Perm (Fin N)} (hw : ⇑d ∘ w = fun j : Fin N ↦ lam j + (N - 1 - j)) : w = 1 := by
  -- First, `w` maps the first `k` indices to the first `k` indices, for every `k`.
  have hk (k : ℕ) (m : Fin N) (hm : (m : ℕ) < k) : (w m : ℕ) < k := by
    set P := univ.filter fun j : Fin N ↦ (j : ℕ) < k
    set A := P.map w.toEmbedding
    by_contra hwm
    have hkN : k < N := (not_lt.mp hwm).trans_lt (w m).isLt
    have hPk : #P = k := by
      rw [Fin.card_filter_val_lt, min_eq_right hkN.le]
    have hAk : #A = k := by
      rw [card_map, hPk]
    have hiA : w m ∈ A := mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ m, hm⟩)
    -- `A` has the size of `P` but contains `w m ∉ P`, so it misses some `j ∈ P`.
    obtain ⟨j, hjP, hjA⟩ : ∃ j ∈ P, j ∉ A := by
      by_contra! h
      have hPA := eq_of_subset_of_card_le h (by rw [hAk, hPk])
      rw [← hPA] at hiA
      exact hwm (mem_filter.mp hiA).2
    have hji : j < w m := Fin.lt_def.mpr ((mem_filter.mp hjP).2.trans_le (not_lt.mp hwm))
    -- The exponents of `x^d` on `A` add up to the largest possible value.
    have hsumA : ∑ i ∈ A, d i = prefixSum k lam + prefixSum k fun j : Fin N ↦ N - 1 - (j : ℕ) := by
      rw [sum_map, ← prefixSum_add, prefixSum_def]
      exact sum_congr rfl fun i _ ↦ congrFun hw i
    have hle := sum_le_of_mem_support_numerator t lam A hd
    have hT := sum_sum_Ioi_mem_or_mem_eq_prefixSum A
    rw [hAk] at hT
    have hsum := hlam.sum_le_prefixSum A
    rw [hAk] at hsum
    -- So `∑_{i ∈ A} λᵢ` is the largest sum of `k` entries of `λ`, and `λⱼ ≤ λ_{w m}`.
    have hmax : ∑ i ∈ A, lam i = maxSubsetSum ⟨k, by simpa using hkN⟩ lam := by
      rw [hlam.maxSubsetSum_eq_prefixSum]
      have := sum_sum_Ioi_ite_mem_le_sum_sum_Ioi_mem_or_mem A fun i j ↦ lam i = lam j
      dsimp only
      omega
    have hlamj := le_of_sum_eq_maxSubsetSum hAk hmax hjA hiA
    -- Then `λⱼ = λ_{w m}` and the pair `j < w m` makes the bound on `∑_{i ∈ A} dᵢ` strict.
    have := sum_sum_Ioi_ite_mem_lt_sum_sum_Ioi_mem_or_mem A (fun i j ↦ lam i = lam j) hji
      (le_antisymm hlamj (hlam hji.le)) hjA hiA
    omega
  -- Hence `w m ≤ m` for every `m`, and `w` is injective.
  exact Equiv.ext <| congrFun <| w.injective.eq_id_of_le_id fun m ↦
    Fin.le_def.mpr (Nat.lt_succ_iff.mp (hk _ m (Nat.lt_succ_self _)))

end Numerator

/-! ### Triangularity -/

/-- Each monomial `x^d` of `TauCeti.hallLittlewoodNumerator t λ` symmetrizes to a
dominance-triangular combination of the `m_μ` whose coefficient on `m_λ` is `1` for `d = λ + δ`
and `0` otherwise. -/
private theorem exists_symmetrizer_monomial_eq_sum_zsmul_msymm (t : R) {lam : n.Partition}
    (hlam : lam.parts.card ≤ N) {d : Fin N →₀ ℕ}
    (hd : d ∈ (hallLittlewoodNumerator t fun i : Fin N ↦ (ofPartition lam).rowLen i).support) :
    ∃ c : n.Partition → ℤ, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧
      c lam = (if d = Finsupp.equivFunOnFinite.symm fun j : Fin N ↦
        (ofPartition lam).rowLen j + (N - 1 - j) then 1 else 0) ∧
      symmetrizer N R (monomial d 1) = ∑ μ, c μ • msymm (Fin N) R μ := by
  have hanti : Antitone fun i : Fin N ↦ (ofPartition lam).rowLen i :=
    fun i j hij ↦ rowLen_anti _ _ _ hij
  have hρ : (fun j : Fin N ↦ (ofPartition lam).betaNumber N j) =
      ⇑(Finsupp.equivFunOnFinite.symm fun j : Fin N ↦ (ofPartition lam).rowLen j + (N - 1 - j)) :=
    funext fun j ↦ by simp [betaNumber_def]
  have hmaj : Majorizes ⇑d fun j : Fin N ↦ (ofPartition lam).betaNumber N j := by
    rw [hρ, Finsupp.coe_equivFunOnFinite_symm]
    exact majorizes_of_mem_support_numerator t hanti hd
  obtain ⟨c, hc, hcne, hcw, halt⟩ :=
    exists_alternant_eq_sum_zsmul_msymm_mul_of_majorizes (R := R) hlam hmaj
  refine ⟨c, hc, ?_, ?_⟩
  · split_ifs with hdρ
    · exact (hcw 1 (by rw [hρ, hdρ, Equiv.Perm.coe_one, Function.comp_id])).trans (by simp)
    · -- A rearrangement of `d` onto `λ + δ` is trivial, so `c_λ ≠ 0` would force `d = λ + δ`.
      by_contra hne
      obtain ⟨w, hw⟩ := hcne hne
      rw [hρ] at hw
      obtain rfl := eq_one_of_mem_support_numerator t hanti hd
        (hw.trans (Finsupp.coe_equivFunOnFinite_symm _))
      rw [Equiv.Perm.coe_one, Function.comp_id] at hw
      exact hdρ (DFunLike.coe_injective hw)
  · rw [symmetrizer_eq_iff, antisymmetrization_monomial, C_1, one_mul, halt, mul_comm]
    congr 2
    funext i
    simp only [Fin.val_rev]
    omega

/-- **Hall–Littlewood polynomials are dominance-triangular.** For a partition `λ` with at most `N`
parts and `t` in a commutative ring `R`, the Hall–Littlewood polynomial `P_λ(x; t)` in `N`
variables is `∑_μ c_μ m_μ` with `c_λ = 1` and `c_μ = 0` unless `λ` dominates `μ`. -/
theorem exists_hallLittlewood_eq_sum_smul_msymm (t : R) {lam : n.Partition}
    (hlam : lam.parts.card ≤ N) :
    ∃ c : n.Partition → R, (∀ μ, c μ ≠ 0 → lam.Dominates μ) ∧ c lam = 1 ∧
      hallLittlewood t (fun i : Fin N ↦ (ofPartition lam).rowLen i) =
        ∑ μ, c μ • msymm (Fin N) R μ := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, fun μ h ↦ absurd (Subsingleton.elim _ _) h, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  set p : MvPolynomial (Fin N) R :=
    hallLittlewoodNumerator t fun i : Fin N ↦ (ofPartition lam).rowLen i with hp
  set ρ : Fin N →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun j : Fin N ↦ (ofPartition lam).rowLen j + (N - 1 - j) with hρ
  have hρp : ρ ∈ p.support := mem_support_iff.mpr <| by
    rw [hp, hρ, coeff_numerator]
    exact one_ne_zero
  -- Symmetrize `p` monomial by monomial.
  choose! c hc using fun d (hd : d ∈ p.support) ↦
    exists_symmetrizer_monomial_eq_sum_zsmul_msymm t hlam hd
  refine ⟨fun μ ↦ ∑ d ∈ p.support, p.coeff d * c d μ, fun μ hμ ↦ ?_, ?_, ?_⟩
  · obtain ⟨d, hd, hne⟩ := exists_ne_zero_of_sum_ne_zero hμ
    exact (hc d hd).1 μ fun h ↦ hne (by simp [h])
  · -- Only the monomial `x^{λ + δ}`, with coefficient `1`, contributes to `m_λ`.
    dsimp only
    rw [sum_eq_single_of_mem ρ hρp fun d hd hdρ ↦ by
        rw [(hc d hd).2.1, ← hρ]; simp [hdρ],
      (hc ρ hρp).2.1, hp, hρ, coeff_numerator]
    simp
  · rw [hallLittlewood_eq_symmetrizer, ← hp,
      p.linearMap_apply_eq_sum_coeff_smul (symmetrizer N R)]
    simp_rw [sum_smul, mul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [(hc d hd).2.2, smul_sum]
    simp only [Int.cast_smul_eq_zsmul]

/-- **Hall–Littlewood polynomials are monic**: for a decreasing weight `λ`, the coefficient of `x^λ`
in `P_λ(x; t)` is `1`, over every commutative ring. -/
@[simp]
theorem coeff_hallLittlewood_self (t : R) {lam : Fin N → ℕ} (hlam : Antitone lam) :
    (hallLittlewood t lam).coeff (Finsupp.equivFunOnFinite.symm lam) = 1 := by
  set ν := (YoungDiagram.ofRowLensFin lam hlam).toPartition rfl
  have hνY : ofPartition ν = YoungDiagram.ofRowLensFin lam hlam := ofPartition_toPartition rfl
  have hν : ν.parts.card ≤ N := by
    rw [← YoungDiagram.colLen_zero_ofPartition, hνY]
    exact YoungDiagram.colLen_zero_ofRowLensFin_le lam hlam
  have hrow (i : Fin N) : (ofPartition ν).rowLen i = lam i := by
    rw [hνY, YoungDiagram.rowLen_ofRowLensFin]
  have hweight : Finsupp.equivFunOnFinite.symm lam = rowLenWeight N (ofPartition ν) := by
    ext i
    simp [hrow]
  obtain ⟨c, -, hc, h⟩ := exists_hallLittlewood_eq_sum_smul_msymm t hν
  simp only [hrow] at h
  rw [h, hweight, coeff_sum_smul_msymm R c (degree_rowLenWeight_ofPartition ν hν),
    weightPartition_rowLenWeight ν hν, hc]

/-- For a decreasing weight `λ`, the coefficient of `x^(λ ∘ σ)` in `P_λ(x; t)` is `1` for every
permutation `σ`, since `P_λ` is symmetric. -/
@[simp]
theorem coeff_hallLittlewood_comp_perm (t : R) {lam : Fin N → ℕ} (hlam : Antitone lam)
    (σ : Equiv.Perm (Fin N)) :
    (hallLittlewood t lam).coeff (Finsupp.equivFunOnFinite.symm (lam ∘ σ)) = 1 := by
  have h : Finsupp.equivFunOnFinite.symm (lam ∘ σ) =
      (Finsupp.equivFunOnFinite.symm lam).mapDomain σ.symm := by
    ext i
    simp [Finsupp.mapDomain_equiv_apply]
  rw [h, ← hallLittlewood_isSymmetric t lam σ.symm,
    MvPolynomial.coeff_rename_mapDomain _ σ.symm.injective, coeff_hallLittlewood_self t hlam]

end TauCeti
