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
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.AlternantQuotient

/-!
# Hall–Littlewood polynomials are triangular on monomial symmetric polynomials

Let `λ` be a partition with at most `N` parts and `t` an element of a commutative ring `R`. The
Hall–Littlewood polynomial `P_λ(x; t)` in `N` variables (`TauCeti.hallLittlewood`) is monic and
dominance-triangular in the monomial symmetric polynomials:

`P_λ(x; t) = m_λ + ∑_{μ ◁ λ} c_{λμ}(t) m_μ`

(`TauCeti.exists_hallLittlewood_eq_sum_smul_msymm`). This is the property through which `P_λ`
is compared with other monic dominance-triangular families, such as the specializations of
Macdonald's polynomials.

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

/-- The polynomial `x^λ ∏_{i < j, λᵢ = λⱼ} xᵢ ∏_{i < j, λᵢ ≠ λⱼ} (xᵢ - t xⱼ)` whose symmetrization
is `P_λ(x; t)`. -/
private noncomputable def numerator : MvPolynomial (Fin N) R :=
  (∏ i, X i ^ lam i) * ∏ i, ∏ j ∈ Ioi i, if lam i = lam j then X i else X i - C t * X j

/-- Every monomial `x^d` of `x^λ ∏_{i < j} (xᵢ or xᵢ - t xⱼ)` has `∑_{i ∈ A} dᵢ` at most
`∑_{i ∈ A} λᵢ` plus one for each factor that can contribute a variable indexed by `A`. -/
private theorem sum_le_of_mem_support_numerator (A : Finset (Fin N)) {d : Fin N →₀ ℕ}
    (hd : d ∈ (numerator t lam).support) :
    ∑ i ∈ A, d i ≤ ∑ i ∈ A, lam i + ∑ i, ∑ j ∈ Ioi i,
      if lam i = lam j then (if i ∈ A then 1 else 0) else (if i ∈ A ∨ j ∈ A then 1 else 0) := by
  classical
  set D : (Fin N →₀ ℕ) → ℕ := fun d ↦ ∑ i ∈ A, d i
  have hD0 : D 0 ≤ 0 := by simp [D]
  have hDadd : ∀ a b, D (a + b) ≤ D a + D b := fun a b ↦ by simp [D, sum_add_distrib]
  have hDsingle (i : Fin N) (e : ℕ) : D (Finsupp.single i e) = if i ∈ A then e else 0 := by
    simp [D, Finsupp.single_apply]
  refine (le_sup (f := D) hd).trans ?_
  rw [numerator, ← finsupp_support_eq_support]
  refine (AddMonoidAlgebra.sup_support_coeff_mul_le hDadd _ _).trans (add_le_add ?_ ?_)
  · -- The factor `x^λ` contributes `∑_{i ∈ A} λᵢ`.
    refine (AddMonoidAlgebra.sup_support_coeff_finsetProd_le hD0 hDadd _ _).trans
      ((sum_le_sum (g := fun i ↦ if i ∈ A then lam i else 0) fun i _ ↦
        Finset.sup_le fun m hm ↦ ?_).trans_eq (by rw [sum_ite_mem, univ_inter]))
    rw [finsupp_support_eq_support, X_pow_eq_monomial] at hm
    rw [mem_singleton.mp (support_monomial_subset hm), hDsingle]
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
    (hd : d ∈ (numerator t lam).support) :
    ∑ i, d i = ∑ i : Fin N, (lam i + (N - 1 - i)) := by
  have hp : (numerator t lam).IsHomogeneous (∑ i, lam i + ∑ i : Fin N, ∑ _j ∈ Ioi i, 1) := by
    refine (IsHomogeneous.prod _ _ _ fun i _ ↦ isHomogeneous_X_pow i _).mul
      (IsHomogeneous.prod _ _ _ fun i _ ↦ IsHomogeneous.prod _ _ _ fun j _ ↦ ?_)
    split_ifs
    · exact isHomogeneous_X R i
    · exact (isHomogeneous_X R i).sub ((isHomogeneous_X R j).C_mul t)
  have hdeg : d.degree = ∑ i, lam i + ∑ i : Fin N, ∑ _j ∈ Ioi i, 1 :=
    by_contra fun h ↦ mem_support_iff.mp hd (hp.coeff_eq_zero h)
  rw [← Finsupp.degree_eq_sum, hdeg, sum_add_distrib]
  simp [Fin.card_Ioi]

/-- The monomial `x^{λ + δ}`, for `δ = (N - 1, …, 1, 0)`, occurs in
`x^λ ∏_{i < j} (xᵢ or xᵢ - t xⱼ)` with coefficient `1`: it is the leading monomial for the
lexicographic order, coming from the choice of `xᵢ` in every factor. -/
private theorem coeff_numerator :
    (numerator t lam).coeff (Finsupp.equivFunOnFinite.symm fun j ↦ lam j + (N - 1 - j)) = 1 := by
  classical
  nontriviality R
  let m : MonomialOrder (Fin N) := MonomialOrder.lex
  -- Each factor is monic with leading monomial `xᵢ`.
  have hfac (i j : Fin N) (hj : j ∈ Ioi i) :
      m.Monic (if lam i = lam j then X i else X i - C t * X j : MvPolynomial (Fin N) R) ∧
        m.degree (if lam i = lam j then X i else X i - C t * X j : MvPolynomial (Fin N) R) =
          Finsupp.single i 1 := by
    have hlt : m.toSyn (m.degree (C t * X j : MvPolynomial (Fin N) R)) <
        m.toSyn (m.degree (X i : MvPolynomial (Fin N) R)) := by
      rw [m.degree_X, C_mul_X_eq_monomial]
      exact lt_of_le_of_lt (m.degree_monomial_le t)
        (MonomialOrder.lex_lt_iff.mpr (Finsupp.Lex.single_lt_iff.mpr (mem_Ioi.mp hj)))
    split_ifs
    · exact ⟨m.monic_X, m.degree_X⟩
    · refine ⟨?_, (m.degree_sub_of_lt hlt).trans m.degree_X⟩
      rw [MonomialOrder.Monic, m.leadingCoeff_sub_of_lt hlt]
      exact m.monic_X
  have hinner (i : Fin N) : m.Monic (∏ j ∈ Ioi i,
      if lam i = lam j then X i else X i - C t * X j : MvPolynomial (Fin N) R) :=
    MonomialOrder.Monic.prod fun j hj ↦ (hfac i j hj).1
  have hQ : m.Monic (∏ i, ∏ j ∈ Ioi i,
      if lam i = lam j then X i else X i - C t * X j : MvPolynomial (Fin N) R) :=
    MonomialOrder.Monic.prod fun i _ ↦ hinner i
  -- The factor `x^λ` is the monomial of exponent `λ`.
  have hX : (∏ i, X i ^ lam i : MvPolynomial (Fin N) R) =
      monomial (Finsupp.equivFunOnFinite.symm lam) 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    simp
  have hdeg : m.degree (numerator t lam) =
      Finsupp.equivFunOnFinite.symm fun j ↦ lam j + (N - 1 - j) := by
    rw [numerator, hX, m.degree_mul_of_isRegular_left (by simpa using isRegular_one) hQ.ne_zero,
      m.degree_monomial, m.degree_prod_of_regular fun i _ ↦ by
        simpa [(hinner i).leadingCoeff_eq_one] using isRegular_one]
    rw [Finset.sum_congr rfl fun i _ ↦ m.degree_prod_of_regular fun j hj ↦ by
      simpa [(hfac i j hj).1.leadingCoeff_eq_one] using isRegular_one]
    rw [sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ (hfac i j hj).2]
    ext l
    simp only [one_ne_zero, ↓reduceIte, sum_const, Fin.card_Ioi, Finsupp.smul_single, smul_eq_mul,
      mul_one, add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, sum_apply,
      Finsupp.single_apply, sum_ite_eq, mem_univ]
  rw [← hdeg, numerator, hX]
  exact (m.monic_monomial_one.mul hQ).coeff_degree

end Numerator

/-! ### Counting pairs -/

/-- The number of pairs `i < j` of indices in `Fin N` meeting a set `A` of `k` indices is
`(N - 1) + (N - 2) + ⋯ + (N - k)`. -/
private theorem sum_sum_ite_or_eq_prefixSum (A : Finset (Fin N)) :
    (∑ i, ∑ j ∈ Ioi i, if i ∈ A ∨ j ∈ A then 1 else 0) =
      prefixSum #A fun j : Fin N ↦ N - 1 - (j : ℕ) := by
  classical
  -- The pairs meeting `B` and the pairs inside its complement are all the pairs.
  have hpairs (B : Finset (Fin N)) :
      (∑ i, ∑ j ∈ Ioi i, if i ∈ B ∨ j ∈ B then 1 else 0) + (#Bᶜ).choose 2 = N.choose 2 := by
    have hN : #{p : Fin N × Fin N | p.1 < p.2} = N.choose 2 := by
      simpa using Fintype.card_product_filter_lt (α := Fin N)
    rw [← sum_finset_product' {p : Fin N × Fin N | p.1 < p.2} univ Ioi (by simp)
      (f := fun i j ↦ if i ∈ B ∨ j ∈ B then 1 else 0), sum_boole, Nat.cast_id,
      ← card_product_filter_lt, ← hN, ← card_filter_add_card_filter_not
        (s := ({p : Fin N × Fin N | p.1 < p.2} : Finset _)) (fun p ↦ p.1 ∈ B ∨ p.2 ∈ B)]
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_compl, not_or]
    tauto
  set P := univ.filter fun j : Fin N ↦ (j : ℕ) < #A
  have hP : #P = #A := by
    rw [Fin.card_filter_val_lt, min_eq_right (by simpa using card_le_univ A)]
  have hA := hpairs A
  rw [← hpairs P, card_compl, card_compl, hP, add_left_inj] at hA
  rw [hA, prefixSum_def, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [sum_congr rfl fun j _ ↦ (by simp [P, hi] : (if i ∈ P ∨ j ∈ P then 1 else 0) = 1)]
    simp [Fin.card_Ioi]
  · refine sum_eq_zero fun j hj ↦ ?_
    have hij : (i : ℕ) < j := Fin.lt_def.mp (mem_Ioi.mp hj)
    simp only [P, mem_filter, mem_univ, true_and]
    split_ifs with h
    · omega
    · rfl

/-- The pairs `i < j` that can contribute a variable indexed by `A` to a monomial of
`TauCeti.numerator` meet `A`. -/
private theorem sum_sum_ite_le (lam : Fin N → ℕ) (A : Finset (Fin N)) :
    (∑ i, ∑ j ∈ Ioi i,
      if lam i = lam j then (if i ∈ A then 1 else 0) else (if i ∈ A ∨ j ∈ A then 1 else 0)) ≤
      ∑ i, ∑ j ∈ Ioi i, if i ∈ A ∨ j ∈ A then 1 else 0 :=
  sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by split_ifs <;> simp_all

/-- A pair `i < j` with `λᵢ = λⱼ`, `i ∉ A` and `j ∈ A` makes the bound of
`TauCeti.sum_sum_ite_le` strict. -/
private theorem sum_sum_ite_lt (lam : Fin N → ℕ) (A : Finset (Fin N)) {i j : Fin N} (hij : i < j)
    (hlam : lam i = lam j) (hi : i ∉ A) (hj : j ∈ A) :
    (∑ i, ∑ j ∈ Ioi i,
      if lam i = lam j then (if i ∈ A then 1 else 0) else (if i ∈ A ∨ j ∈ A then 1 else 0)) <
      ∑ i, ∑ j ∈ Ioi i, if i ∈ A ∨ j ∈ A then 1 else 0 :=
  sum_lt_sum (fun i _ ↦ sum_le_sum fun j _ ↦ by split_ifs <;> simp_all)
    ⟨i, mem_univ i, sum_lt_sum (fun j _ ↦ by split_ifs <;> simp_all)
      ⟨j, mem_Ioi.mpr hij, by simp [hlam, hi, hj]⟩⟩

/-! ### Majorization by the beta-numbers -/

section Numerator

variable (t : R) {lam : Fin N → ℕ}

/-- For decreasing `λ`, every exponent vector `d` of a monomial of
`x^λ ∏_{i < j} (xᵢ or xᵢ - t xⱼ)` is majorized by `λ + δ`. -/
private theorem majorizes_of_mem_support_numerator (hlam : Antitone lam) {d : Fin N →₀ ℕ}
    (hd : d ∈ (numerator t lam).support) :
    Majorizes ⇑d fun j : Fin N ↦ lam j + (N - 1 - j) := by
  have hδ : Antitone fun j : Fin N ↦ N - 1 - (j : ℕ) :=
    fun i j hij ↦ Nat.sub_le_sub_left (Fin.le_def.mp hij) _
  refine ⟨sum_eq_of_mem_support_numerator t lam hd, fun k ↦ maxSubsetSum_le_iff.mpr fun A hA ↦ ?_⟩
  rw [(hlam.add hδ).maxSubsetSum_eq_prefixSum, ← hA]
  calc ∑ i ∈ A, d i ≤ _ := sum_le_of_mem_support_numerator t lam A hd
    _ ≤ prefixSum #A lam + prefixSum #A fun j : Fin N ↦ N - 1 - (j : ℕ) :=
        add_le_add (hlam.sum_le_prefixSum A)
          ((sum_sum_ite_le lam A).trans_eq (sum_sum_ite_or_eq_prefixSum A))
    _ = _ := (prefixSum_add _ _ _).symm

/-- For decreasing `λ`, the only monomial `x^d` of `x^λ ∏_{i < j} (xᵢ or xᵢ - t xⱼ)` whose
exponents rearrange those of `x^{λ + δ}` is `x^{λ + δ}` itself. -/
private theorem eq_one_of_mem_support_numerator (hlam : Antitone lam) {d : Fin N →₀ ℕ}
    (hd : d ∈ (numerator t lam).support)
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
    have hT := sum_sum_ite_or_eq_prefixSum (N := N) A
    rw [hAk] at hT
    have hsum := hlam.sum_le_prefixSum A
    rw [hAk] at hsum
    -- So `∑_{i ∈ A} λᵢ` is the largest sum of `k` entries of `λ`, and `λⱼ ≤ λ_{w m}`.
    have hmax : ∑ i ∈ A, lam i = maxSubsetSum ⟨k, by simpa using hkN⟩ lam := by
      rw [hlam.maxSubsetSum_eq_prefixSum]
      have := sum_sum_ite_le lam A
      dsimp only
      omega
    have hlamj := le_of_sum_eq_maxSubsetSum hAk hmax hjA hiA
    -- Then `λⱼ = λ_{w m}` and the pair `j < w m` makes the bound on `∑_{i ∈ A} dᵢ` strict.
    have := sum_sum_ite_lt lam A hji (le_antisymm hlamj (hlam hji.le)) hjA hiA
    omega
  -- Hence `w m ≤ m` for every `m`, and comparing the sums gives `w = 1`.
  have hwle (m : Fin N) : (w m : ℕ) ≤ m := Nat.lt_succ_iff.mp (hk _ m (Nat.lt_succ_self _))
  have hsum := Equiv.sum_comp w fun m : Fin N ↦ (m : ℕ)
  exact Equiv.ext fun m ↦ Fin.ext
    ((sum_eq_sum_iff_of_le fun m _ ↦ hwle m).mp hsum m (mem_univ m))

end Numerator

/-! ### Triangularity -/

/-- Each monomial `x^d` of `TauCeti.numerator t λ` symmetrizes to a dominance-triangular
combination of the `m_μ` whose coefficient on `m_λ` is `1` for `d = λ + δ` and `0` otherwise. -/
private theorem exists_symmetrizer_monomial_eq_sum_zsmul_msymm (t : R) {lam : n.Partition}
    (hlam : lam.parts.card ≤ N) {d : Fin N →₀ ℕ}
    (hd : d ∈ (numerator t fun i : Fin N ↦ (ofPartition lam).rowLen i).support) :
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
    rw [hρ]
    exact majorizes_of_mem_support_numerator t hanti hd
  obtain ⟨c, hc, hcne, hcw, halt⟩ :=
    exists_alternant_eq_sum_zsmul_msymm_mul_of_majorizes (R := R) hlam hmaj
  refine ⟨c, hc, ?_, ?_⟩
  · split_ifs with hdρ
    · exact (hcw 1 (by rw [hρ, hdρ]; rfl)).trans (by simp)
    · -- A rearrangement of `d` onto `λ + δ` is trivial, so `c_λ ≠ 0` would force `d = λ + δ`.
      by_contra hne
      obtain ⟨w, hw⟩ := hcne hne
      rw [hρ] at hw
      obtain rfl := eq_one_of_mem_support_numerator t hanti hd hw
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
  set p : MvPolynomial (Fin N) R := numerator t fun i : Fin N ↦ (ofPartition lam).rowLen i
    with hp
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
  · rw [hallLittlewood_def, ← numerator, ← hp]
    conv_lhs => rw [p.as_sum, map_sum]
    simp_rw [sum_smul, mul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun d hd ↦ ?_
    have hmon : monomial d (p.coeff d) = p.coeff d • monomial d (1 : R) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul, (hc d hd).2.2, smul_sum]
    simp only [Int.cast_smul_eq_zsmul]

end TauCeti
