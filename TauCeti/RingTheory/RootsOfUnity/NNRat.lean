/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Tactic.FieldSimp

/-!
# Multiplicative characters of `ℚ≥0` and primitive roots of unity

For multiplicative characters `ζ, r, u : Multiplicative ℚ≥0 →* E` into an integral domain `E` such
that `ζ a` is a primitive `a.den`-th root of unity for every `a`, `r (ofAdd 1) ≠ 0`, and
`u (ofAdd 1) = r (ofAdd 1)`, the ratio `u / r` is uniquely determined at every `1 / n !` by a power
of `ζ` modulo `n !`. Choosing these exponents `a n ∈ {0, …, n ! - 1}` produces an eventually
`n !`-compatible index sequence `a : ℕ → ℕ` such that `(ζ ^ a m * r) t = u t` for all sufficiently
large `m` (`TauCeti.exists_eventually_mod_of_isPrimitiveRoot`).

## Main results

* `TauCeti.exists_eventually_mod_of_isPrimitiveRoot`: given multiplicative characters
  `ζ, r, u : Multiplicative ℚ≥0 →* E` into an integral domain `E` with `ζ a` a primitive
  `a.den`-th root of unity, `r (ofAdd 1) ≠ 0`, and `u (ofAdd 1) = r (ofAdd 1)`, constructs an
  eventually `n !`-compatible index sequence `a : ℕ → ℕ` solving `(ζ ^ a m * r) t = u t` eventually
  and uniquely determined modulo `n !` by the character equation at `1 / n !`.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013),
  Lemmas 4.5 and 5.5.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Lemma 7.3.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/ToricTower.lean` (`New.Variety.periodicSeq.existsUnique_hom`).
-/

public section

open Filter Nat NNRat Multiplicative

namespace TauCeti

/-- Given multiplicative characters `ζ, r, u : Multiplicative ℚ≥0 →* E` into an integral domain `E`
such that `ζ a` is a primitive `a.den`-th root of unity for every `a`, `r (ofAdd 1) ≠ 0`, and
`u (ofAdd 1) = r (ofAdd 1)`, there exists a sequence `a : ℕ → ℕ` such that:
1. for every `t : Multiplicative ℚ≥0`, `(ζ ^ a m * r) t = u t` for all sufficiently large `m`;
2. for every `n : ℕ`, `a m ≡ a n [MOD n !]` for all sufficiently large `m`;
3. for every `n k : ℕ`, if `(ζ ^ k * r) (ofAdd (n ! : ℚ≥0)⁻¹) = u (ofAdd (n ! : ℚ≥0)⁻¹)`, then
   `a n = k % n !`. -/
theorem exists_eventually_mod_of_isPrimitiveRoot {E : Type*} [CommRing E] [IsDomain E]
    {ζ r u : Multiplicative ℚ≥0 →* E}
    (hr_ne : r (ofAdd 1) ≠ 0)
    (hζ : ∀ a : Multiplicative ℚ≥0, IsPrimitiveRoot (ζ a) a.toAdd.den)
    (hu : u (ofAdd 1) = r (ofAdd 1)) :
    ∃ a : ℕ → ℕ,
      (∀ t : Multiplicative ℚ≥0, ∀ᶠ m in atTop, (ζ ^ a m * r) t = u t) ∧
      (∀ n : ℕ, ∀ᶠ m in atTop, a m % n ! = a n % n !) ∧
      (∀ n k : ℕ, (ζ ^ k * r) (ofAdd (n ! : ℚ≥0)⁻¹) = u (ofAdd (n ! : ℚ≥0)⁻¹) →
        a n = k % n !) := by
  let q (n : ℕ) : Multiplicative ℚ≥0 := ofAdd (n ! : ℚ≥0)⁻¹
  have h_one (n : ℕ) : ofAdd (1 : ℚ≥0) = q n ^ n ! := by
    simp [q, ← ofAdd_nsmul,
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ≥0).mpr (Nat.factorial_ne_zero n))]
  have h_prim (n : ℕ) : IsPrimitiveRoot (ζ (q n)) n ! := by
    simpa [q, NNRat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      using hζ (q n)
  have h_root (n : ℕ) : ∃ k ∈ Finset.range n !, ζ (q n) ^ k * r (q n) = u (q n) := by
    have h_pow : u (q n) ^ n ! = r (q n) ^ n ! := by simpa [h_one n] using hu
    rw [← Polynomial.mem_nthRoots (Nat.factorial_pos n), (h_prim n).nthRoots_eq rfl,
      Multiset.mem_map] at h_pow
    simpa only [Multiset.mem_range, Finset.mem_range] using h_pow
  choose a ha_lt ha using h_root
  have h_mod (n k : ℕ) (hk : (ζ ^ k * r) (q n) = u (q n)) : a n = k % n ! := by
    have hr : r (q n) ≠ 0 := ne_zero_pow (Nat.factorial_ne_zero n) (by rwa [← map_pow, ← h_one n])
    refine (h_prim n).pow_inj (Finset.mem_range.mp (ha_lt n)) (Nat.mod_lt k (Nat.factorial_pos n))
      (mul_right_cancel₀ hr ?_)
    rw [← pow_eq_pow_mod k (h_prim n).pow_eq_one, ha]
    simpa [MonoidHom.mul_apply, MonoidHom.pow_apply] using hk.symm
  have h_large (t : Multiplicative ℚ≥0) : ∀ᶠ m in atTop, (ζ ^ a m * r) t = u t := by
    filter_upwards [mem_atTop t.toAdd.den] with m hm
    have h_pow : q m ^ (t.toAdd.num * (m ! / t.toAdd.den)) = t := toAdd.injective <| by
      have hm_ne : (m ! : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hden_ne : (t.toAdd.den : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr t.toAdd.den_pos.ne'
      calc toAdd (q m ^ (t.toAdd.num * (m ! / t.toAdd.den)))
          = (t.toAdd.num : ℚ≥0) * ((m ! : ℚ≥0) / t.toAdd.den) * (m ! : ℚ≥0)⁻¹ := by
            simp [q, Nat.cast_div (Nat.dvd_factorial t.toAdd.den_pos hm) hden_ne]
        _ = (t.toAdd.num : ℚ≥0) / t.toAdd.den := by field_simp [hm_ne, hden_ne]
        _ = toAdd t := NNRat.num_div_den t.toAdd
    rw [← h_pow, map_pow, map_pow, ← ha m, MonoidHom.mul_apply, MonoidHom.pow_apply]
  refine ⟨a, h_large, fun n ↦ (h_large (q n)).mono fun m hm ↦ ?_, h_mod⟩
  rw [← h_mod n (a m) hm, Nat.mod_eq_of_lt (Finset.mem_range.mp (ha_lt n))]

end TauCeti
