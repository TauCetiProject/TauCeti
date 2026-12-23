/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Data.Nat.Factorization.Defs
public import TauCeti.Analysis.Normed.Ring.Ultra
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Distance from `1` of primitive roots of unity in ultrametric fields

Let `K` be a normed field with an ultrametric norm and `ζ ∈ K` a primitive `k`-th root of unity,
`k ≠ 0`. Every power of `ζ` is at most as far from `1` as `ζ`, and each primitive `k`-th root of
unity is a power of every other, so all primitive `k`-th roots of unity are at the same distance
from `1`. The cyclotomic polynomial `Φ_k = ∏ (X - η)`, the product over these roots `η`, then
gives `‖ζ - 1‖ ^ φ(k) = ‖Φ_k(1)‖`. For `k = p ^ (n + 1)` a prime power `Φ_k(1) = p`, so

`‖ζ - 1‖ ^ φ(p ^ (n + 1)) = ‖p‖`.

Over a normed field over `ℚ_p`, where `‖p‖ = p⁻¹`, this is the value `1 / (pⁿ (p - 1))` of the
normalised valuation of `ζ - 1`, which computes the coordinates of finite-order characters of
`ℤ_pˣ` from their conductors.

Following Mathlib's `IsPrimitiveRoot.norm'_eq_one`, the primed names distinguish the norm `‖·‖`
from `Algebra.norm`, which the unprimed names `IsPrimitiveRoot.norm_sub_one_*` refer to.

## Main results

* `IsPrimitiveRoot.norm'_sub_one_eq`: two primitive `k`-th roots of unity are at the same
  distance from `1`.
* `IsPrimitiveRoot.norm'_sub_one_pow_totient`: `‖ζ - 1‖ ^ φ(k) = ‖Φ_k(1)‖`.
* `IsPrimitiveRoot.norm'_sub_one_pow_totient_prime_pow`: `‖ζ - 1‖ ^ φ(p ^ (n + 1)) = ‖p‖`.
* `IsPrimitiveRoot.norm'_pow_sub_one_eq_pow`: `‖ζ ^ j - 1‖ = ‖ζ - 1‖ ^ (p ^ j.factorization p)`
  for a primitive `p ^ (h + 1)`-th root `ζ` (`p` prime), `j ≠ 0`, and `j.factorization p ≤ h`.
* `TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one`: `c ≤ ‖ζ ^ j - 1‖` whenever `p` is
  prime, `ζ ^ p ^ h = 1`, `1 ≤ j ≤ m`, and `‖(p : K)‖ < c ≤ ‖ζ - 1‖ ^ m`.
* `TauCeti.norm_natCast_le_norm_sub_of_pow_eq_one`: two distinct `N`-th roots of unity are at
  distance at least `‖N‖`.
* `TauCeti.norm_sub_eq_one_of_pow_eq_one`: if moreover `‖N‖ = 1`, they are at distance `1`.
* `TauCeti.norm_pow_sub_pow_eq_one`: if `‖ℓ‖ < 1` for a prime `ℓ` and `x` has finite order, then
  `‖x ^ a - x ^ b‖ = 1` as soon as `(x ^ a) ^ ℓ ^ u ≠ (x ^ b) ^ ℓ ^ u` for every `u`.

## Provenance

`IsPrimitiveRoot.norm'_pow_sub_one_eq_pow` and
`TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one` are adapted from
`New.Selmer.ellVal_pow_sub_one_of_isPrimitiveRoot` and `New.Selmer.ellVal_pow_sub_one_le` in
`grh/src/Lib/General/NumberTheory/GaussValuation.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `intQpBar ℓ` to arbitrary ultrametric normed fields and stated with norms.
`TauCeti.norm_natCast_le_norm_sub_of_pow_eq_one` and `TauCeti.norm_pow_sub_pow_eq_one` are
adapted from `New.Selmer.norm_natCast_le_norm_sub_of_pow_eq_one`
(`src/New/Congruences/GaloisRepresentations/LocalData.lean`) and
`New.Selmer.norm_pow_sub_pow_eq_one`
(`src/New/Congruences/GaloisRepresentations/RowsAndColumnsFromLabels.lean`) of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `PadicAlgCl ℓ` to ultrametric normed fields.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Chapters 1–2.
-/

public section

open Polynomial

namespace IsPrimitiveRoot

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {k : ℕ} {ζ η : K}

/-- In an ultrametric normed field, two primitive `k`-th roots of unity, `k ≠ 0`, are at the same
distance from `1`. -/
theorem norm'_sub_one_eq (hζ : IsPrimitiveRoot ζ k) (hη : IsPrimitiveRoot η k) (hk : k ≠ 0) :
    ‖η - 1‖ = ‖ζ - 1‖ := by
  have : NeZero k := ⟨hk⟩
  -- each of the two roots is a power of the other
  have key {ζ η : K} (hζ : IsPrimitiveRoot ζ k) (hη : IsPrimitiveRoot η k) :
      ‖η - 1‖ ≤ ‖ζ - 1‖ := by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη.pow_eq_one
    exact TauCeti.norm_pow_sub_one_le_norm_sub_one (hζ.isOfFinOrder hk).norm_eq_one.le i
  exact (key hζ hη).antisymm (key hη hζ)

/-- In an ultrametric normed field, a primitive `k`-th root of unity `ζ`, `k ≠ 0`, satisfies
`‖ζ - 1‖ ^ φ(k) = ‖Φ_k(1)‖`, where `Φ_k` is the `k`-th cyclotomic polynomial. -/
theorem norm'_sub_one_pow_totient (hζ : IsPrimitiveRoot ζ k) (hk : k ≠ 0) :
    ‖ζ - 1‖ ^ k.totient = ‖(cyclotomic k K).eval 1‖ := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod, ← hζ.card_primitiveRoots,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun η hη ↦ ?_
  rw [eval_sub, eval_X, eval_C, norm_sub_rev 1 η,
    (isPrimitiveRoot_of_mem_primitiveRoots hη).norm'_sub_one_eq hζ hk]

/-- In an ultrametric normed field, a primitive `p ^ (n + 1)`-th root of unity `ζ`, `p` prime,
satisfies `‖ζ - 1‖ ^ φ(p ^ (n + 1)) = ‖p‖`. -/
theorem norm'_sub_one_pow_totient_prime_pow {p n : ℕ} [Fact p.Prime]
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ - 1‖ ^ (p ^ (n + 1)).totient = ‖(p : K)‖ := by
  rw [hζ.norm'_sub_one_pow_totient (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
    eval_one_cyclotomic_prime_pow]

/-- In an ultrametric normed field, if `ζ` is a primitive `p ^ (h + 1)`-th root of unity (`p` prime)
and `j ≠ 0` has `j.factorization p ≤ h`, then `‖ζ ^ j - 1‖ = ‖ζ - 1‖ ^ (p ^ j.factorization p)`. -/
theorem norm'_pow_sub_one_eq_pow {p h j : ℕ} (hp : p.Prime)
    (hζ : IsPrimitiveRoot ζ (p ^ (h + 1))) (hj : j ≠ 0) (hjh : j.factorization p ≤ h) :
    ‖ζ ^ j - 1‖ = ‖ζ - 1‖ ^ (p ^ j.factorization p) := by
  have : Fact p.Prime := ⟨hp⟩
  set t := j.factorization p
  set j' := j / p ^ t
  have hj_eq : p ^ t * j' = j := Nat.ordProj_mul_ordCompl_eq_self j p
  have hj' : ¬ p ∣ j' := Nat.not_dvd_ordCompl hp hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjh
  have hord : IsPrimitiveRoot ((ζ ^ p ^ t) ^ j') (p ^ (k + 1)) :=
    (hζ.pow (pow_pos hp.pos _) (by ring)).pow_of_coprime j'
      ((hp.coprime_iff_not_dvd.2 hj').pow_left _).symm
  have hφ : (p ^ (t + k + 1)).totient = p ^ t * (p ^ (k + 1)).totient := by
    simp only [Nat.totient_prime_pow_succ hp, pow_add p t k, mul_assoc]
  have hpow : ‖ζ ^ j - 1‖ ^ (p ^ (t + k + 1)).totient =
      (‖ζ - 1‖ ^ (p ^ t)) ^ (p ^ (t + k + 1)).totient :=
    -- both sides equal `‖p‖ ^ p ^ t`
    calc ‖ζ ^ j - 1‖ ^ (p ^ (t + k + 1)).totient
        _ = (‖(ζ ^ p ^ t) ^ j' - 1‖ ^ (p ^ (k + 1)).totient) ^ p ^ t := by
          rw [← hj_eq, pow_mul, hφ, pow_mul']
        _ = ‖(p : K)‖ ^ p ^ t := by rw [hord.norm'_sub_one_pow_totient_prime_pow]
        _ = (‖ζ - 1‖ ^ (p ^ (t + k + 1)).totient) ^ p ^ t := by
          rw [hζ.norm'_sub_one_pow_totient_prime_pow]
        _ = (‖ζ - 1‖ ^ p ^ t) ^ (p ^ (t + k + 1)).totient := pow_right_comm _ _ _
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity)
    (Nat.totient_pos.2 (pow_pos hp.pos _)).ne').1 hpow

end IsPrimitiveRoot

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- In an ultrametric normed field, if `ζ ^ p ^ h = 1` (`p` prime) and
`‖(p : K)‖ < c ≤ ‖ζ - 1‖ ^ m`, then `c ≤ ‖ζ ^ j - 1‖` for every `1 ≤ j ≤ m`. -/
theorem TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one {p h m j : ℕ} (hp : p.Prime) {ζ : K}
    (hζ : ζ ^ p ^ h = 1) (hj : 1 ≤ j) (hjm : j ≤ m) {c : ℝ}
    (hc : ‖(p : K)‖ < c) (hζc : c ≤ ‖ζ - 1‖ ^ m) :
    c ≤ ‖ζ ^ j - 1‖ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, -, hk⟩ : ∃ k ≤ h, orderOf ζ = p ^ k :=
    (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hζ)
  rcases k with _ | k
  · have h1 : ζ = 1 := orderOf_eq_one_iff.1 (hk.trans (pow_zero p))
    have hm0 : m ≠ 0 := by omega
    rw [h1, sub_self, norm_zero, zero_pow hm0] at hζc
    exact absurd ((norm_nonneg (p : K)).trans_lt (hc.trans_le hζc)) (lt_irrefl 0)
  have hord : IsPrimitiveRoot ζ (p ^ (k + 1)) := hk ▸ IsPrimitiveRoot.orderOf ζ
  have hle1 : ‖ζ - 1‖ ≤ 1 := by
    have hζ1 : ‖ζ‖ = 1 := (hord.isOfFinOrder (pow_ne_zero _ hp.ne_zero)).norm_eq_one
    simpa only [sub_eq_add_neg, hζ1, norm_neg, norm_one, max_self] using
      IsUltrametricDist.norm_add_le_max ζ (-1)
  have hm_lt : m < (p ^ (k + 1)).totient := by
    by_contra hge
    have hle : ‖ζ - 1‖ ^ m ≤ ‖(p : K)‖ := by
      rw [← hord.norm'_sub_one_pow_totient_prime_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) hle1 (Nat.le_of_not_lt hge)
    exact (hc.trans_le (hζc.trans hle)).false
  have hpow_le : p ^ j.factorization p ≤ m :=
    (Nat.le_of_dvd hj (Nat.ordProj_dvd j p)).trans hjm
  have hval_le : j.factorization p ≤ k :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.one_lt).1
      (hpow_le.trans_lt (hm_lt.trans_le (Nat.totient_le _))))
  rw [hord.norm'_pow_sub_one_eq_pow hp (by omega) hval_le]
  exact hζc.trans (pow_le_pow_of_le_one (norm_nonneg _) hle1 hpow_le)

/-- In an ultrametric normed field, two distinct `N`-th roots of unity are at distance at least
`‖N‖`: with `z = x / y`, the sum `∑_{i < N} (1 - z ^ i)` is `N`, and each term is a multiple of
`1 - z` by an element of norm at most `1`. -/
theorem TauCeti.norm_natCast_le_norm_sub_of_pow_eq_one {N : ℕ} {x y : K} (hx : x ^ N = 1)
    (hy : y ^ N = 1) (hxy : x ≠ y) : ‖(N : K)‖ ≤ ‖x - y‖ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hy1 : ‖y‖ = 1 := (isOfFinOrder_iff_pow_eq_one.2 ⟨N, Nat.pos_of_ne_zero hN, hy⟩).norm_eq_one
  have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy1]; exact one_ne_zero)
  set z := x / y with hz_def
  have hz : z ^ N = 1 := by rw [div_pow, hx, hy, div_one]
  have hz1 : ‖z‖ = 1 := (isOfFinOrder_iff_pow_eq_one.2 ⟨N, Nat.pos_of_ne_zero hN, hz⟩).norm_eq_one
  have hgeom : ∑ i ∈ Finset.range N, z ^ i = 0 := by
    have hz_ne : 1 - z ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, hz_def, div_eq_one_iff_eq hy0]
      exact hxy
    have h := mul_neg_geom_sum z N
    rw [hz, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left hz_ne
  have hN_eq : (N : K) = ∑ i ∈ Finset.range N, (1 - z ^ i) := by
    rw [Finset.sum_sub_distrib, hgeom, sub_zero, Finset.sum_const, Finset.card_range, nsmul_one]
  have h_term (i : ℕ) : ‖1 - z ^ i‖ ≤ ‖1 - z‖ := by
    rw [norm_sub_rev, norm_sub_rev 1]
    exact TauCeti.norm_pow_sub_one_le_norm_sub_one hz1.le i
  calc ‖(N : K)‖ ≤ ‖1 - z‖ := by
        rw [hN_eq]
        exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
          fun i _ ↦ h_term i
    _ = ‖x - y‖ := by
        rw [hz_def, one_sub_div hy0, norm_div, hy1, div_one, norm_sub_rev]

/-- In an ultrametric normed field, two distinct `N`-th roots of unity with `‖(N : K)‖ = 1` are at
distance `1`. -/
theorem TauCeti.norm_sub_eq_one_of_pow_eq_one {N : ℕ} {x y : K} (hN : ‖(N : K)‖ = 1)
    (hx : x ^ N = 1) (hy : y ^ N = 1) (hxy : x ≠ y) : ‖x - y‖ = 1 := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  refine le_antisymm ?_ (hN ▸ TauCeti.norm_natCast_le_norm_sub_of_pow_eq_one hx hy hxy)
  have hx1 := (isOfFinOrder_iff_pow_eq_one.2 ⟨N, Nat.pos_of_ne_zero hN0, hx⟩).norm_eq_one
  have hy1 := (isOfFinOrder_iff_pow_eq_one.2 ⟨N, Nat.pos_of_ne_zero hN0, hy⟩).norm_eq_one
  simpa only [sub_eq_add_neg, norm_neg, hx1, hy1, max_self] using
    IsUltrametricDist.norm_add_le_max x (-y)

/-- Let `K` be an ultrametric normed field in which the prime `ℓ` has norm `< 1`, and `x ∈ K` of
finite order. If the powers `x ^ a` and `x ^ b` stay distinct after raising to every power
`ℓ ^ u`, then `‖x ^ a - x ^ b‖ = 1`: write the order of `x` as `ℓ ^ u * k` with `ℓ ∤ k`; the
`ℓ ^ u`-th powers of `x ^ a` and `x ^ b` are distinct `k`-th roots of unity, and `‖k‖ = 1`. -/
theorem TauCeti.norm_pow_sub_pow_eq_one {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : ‖(ℓ : K)‖ < 1) {x : K}
    (hx : IsOfFinOrder x) (a b : ℕ) (h_ne : ∀ u : ℕ, (x ^ a) ^ ℓ ^ u ≠ (x ^ b) ^ ℓ ^ u) :
    ‖x ^ a - x ^ b‖ = 1 := by
  obtain ⟨u, k, hk, h_ord⟩ := WfDvdMonoid.max_power_factor hx.orderOf_pos.ne' hℓ
  have h_root (c : ℕ) : ((x ^ c) ^ ℓ ^ u) ^ k = 1 := by
    rw [← pow_mul, ← pow_mul, ← h_ord, pow_mul', pow_orderOf_eq_one, one_pow]
  have hk1 : ‖(k : K)‖ = 1 :=
    IsUltrametricDist.norm_natCast_eq_one_of_coprime hℓK ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hk)
  have hx1 : ‖x‖ = 1 := hx.norm_eq_one
  have hpow (c : ℕ) : ‖x ^ c‖ ≤ 1 := by rw [norm_pow, hx1, one_pow]
  refine le_antisymm ?_ ?_
  · simpa only [sub_eq_add_neg, norm_neg, norm_pow, hx1, one_pow, max_self] using
      IsUltrametricDist.norm_add_le_max (x ^ a) (-x ^ b)
  · rw [← TauCeti.norm_sub_eq_one_of_pow_eq_one hk1 (h_root a) (h_root b) (h_ne u)]
    exact TauCeti.norm_pow_sub_pow_le_norm_sub (hpow a) (hpow b) _
