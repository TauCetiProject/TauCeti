/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Valuation.PValuation.Basic
import TauCeti.RingTheory.Henselian.Teichmuller.Basic
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.Orthogonality
import TauCeti.RingTheory.Valuation.PValuation.Invariants
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal

/-!
# Prime elements algebraic over a subfield with the same residue field

Let `W` be a henselian p-valuation on a field `L`, with ramification index `e`, the number of
values of `W` in `[|p|, 1)`, and let `K → L` be a field extension such that every element of `W`
is congruent modulo the maximal ideal to an element of `K`: the residue field of `K` is that of
`L`. Then some prime element `π` of `W` is a root of an *Eisenstein polynomial for `L` with
coefficients in `K`*: a monic `E ∈ K[X]` of degree `e` whose lower coefficients have value at most
`|p|` and whose constant coefficient has value exactly `|p| = |π| ^ e`. In particular, if `K` is
algebraically closed in `L`, then `K` contains a prime element of `L`: the Teichmüller
representatives (`TauCeti.bijOn_residue_setOf_pow_card_residueField_eq_self`) are algebraic over
every subfield, so such a `K` has the residue field of `L`. A subfield containing a prime element
of `L` and having its residue field has the ramification index and the p-rank of `L`; this is the
input for Prestel–Roquette's theorem that an algebraically closed subfield of a p-adically closed
field is p-adically closed.

The polynomial is found by approximation. Fix a prime element `ϖ`, so that `|p| = |ϖ| ^ e`.
Because the residue fields agree, every element of `W` is congruent modulo `p ^ M` to a sum
`∑_{i < e} bᵢ ϖ ^ i` with `bᵢ ∈ K`, each `bᵢ` zero or of value a power of `|p|`. Applied to the unit
`ϖ ^ e / p`, this gives `E = X ^ e - ∑_{i < e} p bᵢ X ^ i` with `|E(ϖ)| ≤ |p| ^ (M + 1)`. The terms
of `E'(ϖ) = e ϖ ^ (e - 1) - ∑ i p bᵢ ϖ ^ (i - 1)` have values `|ϖ| ^ n` with `n ≡ i - 1` modulo
`e`, pairwise distinct, so `|E'(ϖ)| ≥ |e| |ϖ| ^ (e - 1)`, a bound independent of `M`. For `M`
large, Newton's lemma (`ValuationSubring.exists_isRoot_of_valuation_eval_lt_sq`) moves `ϖ` to a
root `π` of `E` with `|π - ϖ| < |ϖ|`, so `π` is again a prime element.

## Main results

* `TauCeti.exists_valuation_sub_algebraMap_lt_one_of_algebraicClosure_eq_bot`: if `W` is
  henselian with finite residue field and `K` is algebraically closed in `L`, every element of `W`
  is congruent modulo the maximal ideal to an element of `K`.
* `TauCeti.IsPValuation.valuation_natCast_eq_pow_ncard`: `|p| = |π| ^ e` for a generator `π` of
  the maximal ideal of a p-valuation with ramification index `e`.
* `TauCeti.IsPValuation.exists_span_eq_maximalIdeal_aeval_eq_zero`: if `W` is a henselian
  p-valuation and every element of `W` is congruent modulo the maximal ideal to an element of
  `K`, some prime element of `W` is a root of an Eisenstein polynomial of degree `e` over `K`.
* `TauCeti.IsPValuation.exists_span_eq_maximalIdeal_mem_range_algebraMap`: if `W` is a henselian
  p-valuation and `K` is algebraically closed in `L`, then `K` contains a prime element of `W`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §3, Lemma 3.5.
-/

public section

namespace TauCeti

open IsLocalRing Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p d : ℕ} {W : ValuationSubring L}

/-- **An algebraically closed subfield meets every residue class.** Let `W` be a henselian
valuation subring of `L` with finite residue field, and `K` algebraically closed in `L`. Then every
element of `W` is congruent modulo the maximal ideal to an element of `K`: its Teichmüller
representative, a root of `X ^ q - X`, is algebraic over `K`. -/
theorem exists_valuation_sub_algebraMap_lt_one_of_algebraicClosure_eq_bot [HenselianLocalRing W]
    [Finite (ResidueField W)] (halg : algebraicClosure K L = ⊥) {y : L} (hy : W.valuation y ≤ 1) :
    ∃ x : K, W.valuation (y - algebraMap K L x) < 1 := by
  obtain ⟨t, ht, hty⟩ := (bijOn_residue_setOf_pow_card_residueField_eq_self W).surjOn
    (Set.mem_univ (residue W ⟨y, (W.valuation_le_one_iff _).mp hy⟩))
  have htK : (t : L) ∈ algebraicClosure K L := mem_algebraicClosure_iff.mpr
    ⟨X ^ Nat.card (ResidueField W) - X, X_pow_sub_X_ne_zero Finite.one_lt_card,
      by simpa [sub_eq_zero] using congrArg Subtype.val ht⟩
  rw [halg, IntermediateField.mem_bot] at htK
  obtain ⟨x, hx⟩ := htK
  refine ⟨x, ?_⟩
  have hyt : (⟨y, (W.valuation_le_one_iff _).mp hy⟩ - t : W) ∈ maximalIdeal W := by
    rw [← residue_eq_zero_iff, map_sub, hty, sub_self]
  rw [hx]
  exact (W.valuation_lt_one_iff _).mp hyt

namespace IsPValuation

/-- A prime element `ϖ` of a p-valuation `W`, read in `L`: `|ϖ|` is the largest value below `1`,
and `|p| = |ϖ| ^ e` for the ramification index `e`. -/
private theorem exists_valuation_natCast_eq_pow_ncard (hW : IsPValuation p d W) :
    ∃ ϖ : L, ϖ ≠ 0 ∧ W.valuation ϖ < 1 ∧
      (∀ y : L, W.valuation y < 1 → W.valuation y ≤ W.valuation ϖ) ∧
      W.valuation (p : L) = W.valuation ϖ ^ (Set.Ico (W.valuation p) 1).ncard := by
  have hW' : IsPValuation p d W.valuation.valuationSubring := by
    rwa [ValuationSubring.valuationSubring_valuation]
  obtain ⟨ϖ, hϖp, hϖ⟩ := hW'.exists_prime_span_eq_maximalIdeal
  have hϖ0 : (ϖ : L) ≠ 0 := by exact_mod_cast hϖp.ne_zero
  have hS : (Set.range W.valuation ∩ Set.Ico (W.valuation (p : L)) 1).Finite := by
    rw [W.valuation_surjective.range_eq, Set.univ_inter]
    exact hW.finite_Ico
  have hpe := W.valuation.map_eq_pow_ncard_range_inter_Ico hϖ.symm hϖ0
    hW.valuation_natCast_lt_one.le hS
  rw [W.valuation_surjective.range_eq, Set.univ_inter] at hpe
  exact ⟨ϖ, hϖ0, W.valuation.map_lt_one_of_maximalIdeal_eq_span hϖ.symm,
    fun y hy ↦ W.valuation.map_le_of_maximalIdeal_eq_span hϖ.symm hy, hpe⟩

/-- **The value of `p` at a prime element.** If `π` generates the maximal ideal of a p-valuation
`W`, then `|p| = |π| ^ e`, where the ramification index `e` is the number of values of `W` in
`[|p|, 1)`. -/
theorem valuation_natCast_eq_pow_ncard (hW : IsPValuation p d W) {π : W}
    (hπ : Ideal.span {π} = maximalIdeal W) :
    W.valuation (p : L) = W.valuation (π : L) ^ (Set.Ico (W.valuation p) 1).ncard := by
  obtain ⟨ϖ, -, hϖ1, hgap, hpe⟩ := exists_valuation_natCast_eq_pow_ncard hW
  rwa [le_antisymm (W.valuation_le_of_span_eq_maximalIdeal hπ hϖ1)
    (hgap _ (W.valuation_lt_one_of_span_eq_maximalIdeal hπ))] at hpe

/-- An element of `K` that is zero or of value a power of `|p|` lies in `W`. -/
private theorem valuation_algebraMap_le_one (hp : W.valuation (p : L) < 1) {b : K}
    (hb : algebraMap K L b = 0 ∨
      ∃ k : ℕ, W.valuation (algebraMap K L b) = W.valuation (p : L) ^ k) :
    W.valuation (algebraMap K L b) ≤ 1 := by
  rcases hb with h | ⟨k, hk⟩
  · simp [h]
  · exact hk ▸ pow_le_one₀ zero_le hp.le

/-- **The derivative bound.** Let `|p| = |ϖ| ^ e` and let `bᵢ ∈ K` be zero or of value a power of
`|p|`. Then `e ϖ ^ (e - 1) - ∑_{i < e} p bᵢ i ϖ ^ (i - 1)` has value at least `|e ϖ ^ (e - 1)|`:
every nonzero term has value `|ϖ| ^ n` with `n ≡ i - 1` modulo `e`, so the values are pairwise
distinct. -/
private theorem valuation_le_valuation_sub_sum (hW : IsPValuation p d W) {ϖ : L} (hϖ0 : ϖ ≠ 0)
    (hϖ1 : W.valuation ϖ < 1) {e : ℕ} (he : 0 < e)
    (hpe : W.valuation (p : L) = W.valuation ϖ ^ e) {b : Fin e → K}
    (hb : ∀ i, algebraMap K L (b i) = 0 ∨
      ∃ k : ℕ, W.valuation (algebraMap K L (b i)) = W.valuation (p : L) ^ k) :
    W.valuation ((e : L) * ϖ ^ (e - 1)) ≤ W.valuation ((e : L) * ϖ ^ (e - 1) -
      ∑ i : Fin e, algebraMap K L (p * b i) * (i : L) * ϖ ^ ((i : ℕ) - 1)) := by
  set v := W.valuation with hv
  set T : Fin e → L := fun i ↦ algebraMap K L (p * b i) * (i : L) * ϖ ^ ((i : ℕ) - 1)
  have hv0 : v ϖ ≠ 0 := v.ne_zero_iff.mpr hϖ0
  have hinj : Function.Injective (fun n : ℕ ↦ v ϖ ^ n) :=
    (pow_right_strictAnti₀ (pos_iff_ne_zero.mpr hv0) hϖ1).injective
  have hmod (m r : ℕ) (hr : r < e) : (e * m + r) % e = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  -- A nonzero term `Tᵢ` has `i ≠ 0` and value `|ϖ| ^ (e m + (i - 1))`.
  have hTval (i : Fin e) (hi : v (T i) ≠ 0) :
      (i : ℕ) ≠ 0 ∧ ∃ m, v (T i) = v ϖ ^ (e * m + ((i : ℕ) - 1)) := by
    have hi' : T i ≠ 0 := v.ne_zero_iff.mp hi
    have hi0 : (i : ℕ) ≠ 0 := by rintro h; simp [T, h] at hi'
    have hb0 : algebraMap K L (b i) ≠ 0 := by rintro h; simp [T, h] at hi'
    obtain ⟨k, hk⟩ := (hb i).resolve_left hb0
    have hk' := W.valuation.map_natCast_eq_pow_factorization hW.prime
      hW.valuation_natCast_lt_one hi0
    rw [← hv] at hk'
    refine ⟨hi0, 1 + k + (i : ℕ).factorization p, ?_⟩
    simp only [T, map_mul, map_natCast, map_pow, hk, hk', hpe, ← pow_mul, ← pow_add]
    ring_nf
  -- The leading term has value `|ϖ| ^ (e k + (e - 1))`.
  have hk := W.valuation.map_natCast_eq_pow_factorization hW.prime
    hW.valuation_natCast_lt_one he.ne'
  rw [← hv] at hk
  have hTe : v ((e : L) * ϖ ^ (e - 1)) = v ϖ ^ (e * e.factorization p + (e - 1)) := by
    rw [map_mul, hk, hpe, map_pow, ← pow_mul, ← pow_add]
  -- Nonzero terms with the same value have the same index.
  have hdist (i j : Fin e) (hi : v (T i) ≠ 0) (hij : v (T i) = v (T j)) : i = j := by
    obtain ⟨hi0, m, hm⟩ := hTval i hi
    obtain ⟨hj0, m', hm'⟩ := hTval j (hij ▸ hi)
    have h := congrArg (· % e) (hinj (hm.symm.trans (hij.trans hm')))
    have hilt := i.isLt
    have hjlt := j.isLt
    simp only [hmod _ _ (by omega : (i : ℕ) - 1 < e), hmod _ _ (by omega : (j : ℕ) - 1 < e)] at h
    exact Fin.ext (by omega)
  -- So the sum has the value of its largest term.
  obtain ⟨j, -, hS⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, he⟩, Finset.mem_univ _⟩
    fun i ↦ v (T i)
  rw [← v.map_sum_eq_sup_of_ne fun i _ j _ hij hi hvij ↦ hij (hdist i j hi hvij)] at hS
  have hjlt := j.isLt
  -- Its residue modulo `e` differs from that of the leading term.
  have hne : v (∑ i, T i) ≠ v ((e : L) * ϖ ^ (e - 1)) := fun h ↦ by
    rw [hS] at h
    obtain ⟨hj0, m, hm⟩ := hTval j (h ▸ hTe ▸ pow_ne_zero _ hv0)
    have := congrArg (· % e) (hinj (hm.symm.trans (h.trans hTe)))
    simp only [hmod _ _ (by omega : (j : ℕ) - 1 < e), hmod _ _ (by omega : e - 1 < e)] at this
    omega
  rw [sub_eq_add_neg, v.map_add_of_distinct_val (by rwa [v.map_neg, ne_comm]), v.map_neg]
  exact le_max_left _ _

/-- **The Newton step.** Let `W` be a henselian p-valuation, `|p| = |ϖ| ^ e` with `e > 0`,
`|e| = |p| ^ k`, and let `bᵢ ∈ K` be zero or of value a power of `|p|` with
`ϖ ^ e / p = ∑_{i < e} bᵢ ϖ ^ i + p ^ (2 k + 1) z` for some `z ∈ W`. Then there is `π ∈ W` with
`|π| = |ϖ|` and `π ^ e = ∑_{i < e} p bᵢ π ^ i`. -/
private theorem exists_valuation_eq_pow_eq_sum [HenselianLocalRing W] (hW : IsPValuation p d W)
    {ϖ : L} (hϖ0 : ϖ ≠ 0) (hϖ1 : W.valuation ϖ < 1) {e k : ℕ} (he : 0 < e)
    (hpe : W.valuation (p : L) = W.valuation ϖ ^ e)
    (hk : W.valuation (e : L) = W.valuation (p : L) ^ k) {b : Fin e → K}
    (hb : ∀ i, algebraMap K L (b i) = 0 ∨
      ∃ k : ℕ, W.valuation (algebraMap K L (b i)) = W.valuation (p : L) ^ k)
    {z : L} (hz : W.valuation z ≤ 1)
    (hbz : ϖ ^ e / p =
      ∑ i : Fin e, algebraMap K L (b i) * ϖ ^ (i : ℕ) + (p : L) ^ (2 * k + 1) * z) :
    ∃ π : W, W.valuation (π : L) = W.valuation ϖ ∧
      (π : L) ^ e = ∑ i : Fin e, algebraMap K L (p * b i) * (π : L) ^ (i : ℕ) := by
  have := hW.charZero
  set v := W.valuation
  have hp1 := hW.valuation_natCast_lt_one
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hW.prime.ne_zero
  have hϖpos : 0 < v ϖ := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hϖ0)
  -- The polynomial `f = X ^ e - ∑ p bᵢ X ^ i` over `W`.
  have hcW (i : Fin e) : algebraMap K L (p * b i) ∈ W := by
    rw [← W.valuation_le_one_iff, map_mul, map_natCast, Valuation.map_mul]
    exact mul_le_one hp1.le (valuation_algebraMap_le_one hp1 (hb i))
  set f : W[X] := X ^ e - ∑ i : Fin e, C ⟨_, hcW i⟩ * X ^ (i : ℕ)
  have hfeval (x : W) : ((f.eval x : W) : L) =
      (x : L) ^ e - ∑ i : Fin e, algebraMap K L (p * b i) * (x : L) ^ (i : ℕ) := by
    simp [f, eval_finsetSum]
  have hfder (x : W) : ((f.derivative.eval x : W) : L) = (e : L) * (x : L) ^ (e - 1) -
      ∑ i : Fin e, algebraMap K L (p * b i) * (i : L) * (x : L) ^ ((i : ℕ) - 1) := by
    simp [f, eval_finsetSum, derivative_X_pow, mul_assoc]
  set ϖW : W := ⟨ϖ, (W.valuation_le_one_iff _).mp hϖ1.le⟩
  set F0 : L := ((f.eval ϖW : W) : L)
  set D : L := ((f.derivative.eval ϖW : W) : L)
  -- `|f(ϖ)| ≤ |p| ^ (2 k + 2)` and `|f'(ϖ)| ≥ |e ϖ ^ (e - 1)| = |ϖ| ^ (e k + (e - 1))`.
  have hF0 : v F0 ≤ v ϖ ^ (e * (2 * k + 2)) := by
    have : F0 = (p : L) ^ (2 * k + 2) * z := by
      have hϖe : ϖ ^ e = p * (ϖ ^ e / p) := by field_simp
      simp only [F0, hfeval, ϖW]
      rw [hϖe, hbz, mul_add, Finset.mul_sum]
      simp only [map_mul, map_natCast, mul_assoc]
      ring
    rw [this, map_mul, map_pow, hpe, ← pow_mul]
    exact mul_le_of_le_one_right' hz
  have hD : v ϖ ^ (e * k + (e - 1)) ≤ v D := by
    have := valuation_le_valuation_sub_sum hW hϖ0 hϖ1 he hpe hb
    rw [map_mul, hk, hpe, map_pow, ← pow_mul, ← pow_add] at this
    simpa only [D, hfder, ϖW] using this
  have hexp : e * (2 * k + 2) = 2 * (e * k) + 2 * e := by ring
  have hF0D2 : v F0 < v D ^ 2 := by
    refine hF0.trans_lt ((pow_lt_pow_right_of_lt_one₀ hϖpos hϖ1 (m := 2 * (e * k + (e - 1)))
      (by omega)).trans_le ?_)
    rw [pow_mul']
    exact pow_le_pow_left₀ zero_le hD 2
  have hF0D : v F0 < v ϖ * v D := by
    refine hF0.trans_lt ((pow_lt_pow_right_of_lt_one₀ hϖpos hϖ1 (m := 1 + (e * k + (e - 1)))
      (by omega)).trans_le ?_)
    rw [pow_add, pow_one]
    exact mul_le_mul' le_rfl hD
  -- Newton's lemma moves `ϖ` to a root `π` with `|π - ϖ| |f'(ϖ)| ≤ |f(ϖ)| < |ϖ| |f'(ϖ)|`.
  obtain ⟨π, hroot, hπ⟩ := W.exists_isRoot_of_valuation_eval_lt_sq hF0D2
  refine ⟨π, ?_, ?_⟩
  · rw [← add_sub_cancel (ϖ : L) π, v.map_add_eq_of_lt_left]
    exact lt_of_mul_lt_mul_right' (hπ.trans_lt hF0D)
  · rw [← sub_eq_zero, ← hfeval, hroot.eq_zero, ZeroMemClass.coe_zero]

section Expansion

variable (hres : ∀ y : L, W.valuation y ≤ 1 → ∃ x : K, W.valuation (y - algebraMap K L x) < 1)
include hres

variable {ϖ : L} (hϖ0 : ϖ ≠ 0)
  (hgap : ∀ y : L, W.valuation y < 1 → W.valuation y ≤ W.valuation ϖ)
include hϖ0 hgap

/-- Every `y ∈ W` is congruent modulo `p ^ M` to `∑_{i < e} bᵢ ϖ ^ i` with `bᵢ ∈ K`, each `bᵢ` zero
or of value a power of `|p|`, where `|p| = |ϖ| ^ e`. -/
private theorem exists_eq_sum_fin_add_pow_mul {e : ℕ}
    (hpe : W.valuation (p : L) = W.valuation ϖ ^ e) (hp : W.valuation (p : L) < 1) (M : ℕ)
    {y : L} (hy : W.valuation y ≤ 1) :
    ∃ b : Fin e → K, (∀ i, algebraMap K L (b i) = 0 ∨
        ∃ k : ℕ, W.valuation (algebraMap K L (b i)) = W.valuation (p : L) ^ k) ∧
      ∃ z, W.valuation z ≤ 1 ∧
        y = ∑ i : Fin e, algebraMap K L (b i) * ϖ ^ (i : ℕ) + (p : L) ^ M * z := by
  have hp0 : (p : L) ≠ 0 := by
    rw [← W.valuation.ne_zero_iff, hpe]
    exact pow_ne_zero _ (W.valuation.ne_zero_iff.mpr hϖ0)
  induction M generalizing y with
  | zero => exact ⟨0, fun _ ↦ by simp, y, hy, by simp⟩
  | succ M ih =>
    obtain ⟨a, ha, z, hz, hyz⟩ := W.exists_eq_sum_add_pow_mul hres hϖ0 hgap e hy
    -- The tail `ϖ ^ e z` is `p` times an element of `W`.
    have hz' : W.valuation (ϖ ^ e * z / p) ≤ 1 := by
      rw [map_div₀, map_mul, map_pow, ← hpe,
        mul_div_cancel_left₀ _ (W.valuation.ne_zero_iff.mpr hp0)]
      exact hz
    obtain ⟨b, hb, z', hz'1, hz'eq⟩ := ih hz'
    refine ⟨fun i ↦ a i + p * b i, fun i ↦ ?_, z', hz'1, ?_⟩
    · simp only [map_add, map_mul, map_natCast]
      rcases ha i with ha0 | ha1
      · rcases hb i with hb0 | ⟨k, hk⟩
        · exact Or.inl (by simp [ha0, hb0])
        · exact Or.inr ⟨k + 1, by rw [ha0, zero_add, map_mul, hk, pow_succ']⟩
      · refine Or.inr ⟨0, ?_⟩
        rw [pow_zero, W.valuation.map_add_eq_of_lt_left, ha1]
        rw [map_mul, ha1]
        exact mul_lt_one_of_lt_of_le hp (valuation_algebraMap_le_one hp (hb i))
    · have htail : ϖ ^ e * z = p * (∑ i : Fin e, algebraMap K L (b i) * ϖ ^ (i : ℕ) +
          (p : L) ^ M * z') := by
        rw [← hz'eq]
        field_simp
      have hsum : ∑ i : Fin e, algebraMap K L (a i + p * b i) * ϖ ^ (i : ℕ) =
          ∑ i : Fin e, algebraMap K L (a i) * ϖ ^ (i : ℕ) +
            p * ∑ i : Fin e, algebraMap K L (b i) * ϖ ^ (i : ℕ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [map_add, map_mul, map_natCast]; ring
      rw [hsum, hyz, Finset.sum_range, htail]
      ring

end Expansion

/-- **Prime elements as roots of Eisenstein polynomials** (Prestel–Roquette, Lemma 3.5). Let `W`
be a henselian p-valuation on `L`, with ramification index `e`, the number of values of `W` in
`[|p|, 1)`, and let `L / K` be an extension such that every element of `W` is congruent modulo the
maximal ideal to an element of `K`. Then some prime element `π` of `W` is a root of a monic
polynomial `E ∈ K[X]` of degree `e` whose coefficients below the leading one have value at most
`|p|`, the constant coefficient having value exactly `|p|`. -/
theorem exists_span_eq_maximalIdeal_aeval_eq_zero [HenselianLocalRing W] (hW : IsPValuation p d W)
    (hres : ∀ y : L, W.valuation y ≤ 1 → ∃ x : K, W.valuation (y - algebraMap K L x) < 1) :
    ∃ π : W, Ideal.span {π} = maximalIdeal W ∧ ∃ E : K[X], E.Monic ∧
      E.natDegree = (Set.Ico (W.valuation p) 1).ncard ∧ aeval (π : L) E = 0 ∧
      (∀ i < E.natDegree, W.valuation (algebraMap K L (E.coeff i)) ≤ W.valuation (p : L)) ∧
      W.valuation (algebraMap K L (E.coeff 0)) = W.valuation (p : L) := by
  have := hW.charZero
  obtain ⟨ϖ, hϖ0, hϖ1, hgap, hpe⟩ := exists_valuation_natCast_eq_pow_ncard hW
  set e := (Set.Ico (W.valuation p) 1).ncard
  have hp1 := hW.valuation_natCast_lt_one
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hW.prime.ne_zero
  have he : 0 < e := Nat.pos_of_ne_zero fun h ↦ hp1.ne (by rw [hpe, h, pow_zero])
  -- Approximate the unit `ϖ ^ e / p` and apply Newton's lemma.
  have hk := W.valuation.map_natCast_eq_pow_factorization hW.prime
    hW.valuation_natCast_lt_one he.ne'
  set k := e.factorization p
  have hw : W.valuation (ϖ ^ e / p) ≤ 1 := by
    rw [map_div₀, map_pow, ← hpe, div_self (W.valuation.ne_zero_iff.mpr hp0)]
  obtain ⟨b, hb, z, hz, hbz⟩ :=
    exists_eq_sum_fin_add_pow_mul hres hϖ0 hgap hpe hp1 (2 * k + 1) hw
  obtain ⟨π, hπ, hπE⟩ := exists_valuation_eq_pow_eq_sum hW hϖ0 hϖ1 he hpe hk hb hz hbz
  refine ⟨π, ValuationSubring.span_eq_maximalIdeal_of_valuation_le (hπ.trans_lt hϖ1)
      fun y hy ↦ hπ ▸ hgap y hy,
    X ^ e - ∑ i : Fin e, C ((p : K) * b i) * X ^ (i : ℕ), ?_⟩
  have hnat : (X ^ e - ∑ i : Fin e, C ((p : K) * b i) * X ^ (i : ℕ)).natDegree = e :=
    natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt
      ((degree_sum_fin_lt _).trans_eq (degree_X_pow e).symm)).trans (degree_X_pow e))
  have hcoeff (i : ℕ) (hi : i < e) :
      (X ^ e - ∑ i : Fin e, C ((p : K) * b i) * X ^ (i : ℕ)).coeff i = -(p * b ⟨i, hi⟩) := by
    rw [coeff_sub, coeff_X_pow, finsetSum_coeff, Fintype.sum_eq_single ⟨i, hi⟩ fun j hj ↦ by
        rw [coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ (hj (Fin.ext h.symm)).elim, coeff_C_mul_X_pow]
    simp [hi.ne]
  have hb1 (i : Fin e) : W.valuation (algebraMap K L (p * b i)) ≤ W.valuation (p : L) := by
    rw [map_mul, map_natCast, Valuation.map_mul]
    exact mul_le_of_le_one_right' (valuation_algebraMap_le_one hp1 (hb i))
  refine ⟨monic_X_pow_sub (degree_sum_fin_lt _), hnat, by simp [hπE], fun i hi ↦ ?_, ?_⟩
  · rw [hnat] at hi
    rw [hcoeff i hi, map_neg, Valuation.map_neg]
    exact hb1 _
  · -- `p b₀ = π ^ e - ∑_{0 < i < e} p bᵢ π ^ i`, where `|π ^ e| = |p|` and the sum is smaller.
    rw [hcoeff 0 he, map_neg, Valuation.map_neg]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, he⟩)] at hπE
    simp only [pow_zero, mul_one] at hπE
    rw [eq_sub_of_add_eq hπE.symm, W.valuation.map_sub_eq_of_lt_left] <;>
      rw [map_pow, hπ, ← hpe]
    refine W.valuation.map_sum_lt (W.valuation.ne_zero_iff.mpr hp0) fun i hi ↦ ?_
    have hi0 : (i : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    rw [Valuation.map_mul, map_pow]
    calc _ ≤ W.valuation (p : L) * W.valuation (π : L) ^ (i : ℕ) := mul_le_mul' (hb1 i) le_rfl
      _ < W.valuation (p : L) :=
        mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (W.valuation.ne_zero_iff.mpr hp0))
          (pow_lt_one₀ zero_le (hπ ▸ hϖ1) hi0)

/-- **Algebraically closed subfields contain a prime element** (Prestel–Roquette, Lemma 3.5). If
`W` is a henselian p-valuation on `L` and `K` is algebraically closed in `L`, then some prime
element of `W` lies in `K`. -/
theorem exists_span_eq_maximalIdeal_mem_range_algebraMap [HenselianLocalRing W]
    (hW : IsPValuation p d W) (halg : algebraicClosure K L = ⊥) :
    ∃ π : W, Ideal.span {π} = maximalIdeal W ∧ (π : L) ∈ Set.range (algebraMap K L) := by
  have := hW.finite_residueField
  obtain ⟨π, hπ, E, hE, -, hπE, -⟩ := exists_span_eq_maximalIdeal_aeval_eq_zero hW
    fun _ ↦ exists_valuation_sub_algebraMap_lt_one_of_algebraicClosure_eq_bot halg
  refine ⟨π, hπ, ?_⟩
  rw [← IntermediateField.mem_bot, ← halg]
  exact mem_algebraicClosure_iff.mpr ⟨E, hE.ne_zero, hπE⟩

end IsPValuation

end TauCeti
