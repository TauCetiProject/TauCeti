/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Valuation.Away
public import TauCeti.RingTheory.Valuation.PValuation.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.PValuation.Comap
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Subfields of the same p-rank

Let `(L, W) / (K, V)` be an extension of valued fields, `W.comap (algebraMap K L) = V`, in which
`V` and `W` are p-valuations of the same p-rank `d`. Then `V / pV` embeds into `W / pW`, and both
have `p ^ d` elements, so every element of `W` is congruent modulo `p` to an element of `V`, and
by induction modulo every power `p ^ m`. Conversely, if `V` is a p-valuation of p-rank `d` and
every element of `W` is congruent modulo `p` to an element of `V`, the embedding is onto, so `W`
is a p-valuation of p-rank `d` as well.

When `W` is moreover henselian, Hensel's lemma makes every element of `1 + n² 𝔪_W` an `n`-th
power (`TauCeti.HenselianRing.exists_pow_eq_one_add_sq_mul_of_mem`). Write `n = p ^ k n'` with
`n'` prime to `p`, so that `n'` is a unit of `W`; approximating a unit `w` of `W` modulo
`p ^ (2k + 1)` by some `x ∈ V` then makes `w / x` an `n`-th power. Hence every nonzero `b ∈ L`
whose value `|b|` is the value of an element of `K` factors as `b = c · uⁿ` with `c ∈ K` and `u` a
unit of `W`, for each `n ≥ 1`, and every value `α` of `L` with `αⁿ` a value of `K` is the value
of some `t ∈ L` with `tⁿ ∈ K`. These radicals are what Prestel–Roquette's study of algebraically
closed subfields of p-adically closed fields, and of the radical structure of their algebraic
extensions, is built from.

Same p-rank also constrains the value groups. The largest value below `1` is the same in `K` and
in `L`, so an element of `K` with that value is not a proper power in `L`. A value of `L` between
two integer powers of `|p|`, that is, the value of a unit of `W[1/p]`, is unchanged by
approximation modulo a high power of `p`, so it is a value of `K`.

Over a henselian `V`, an algebraic extension `(L, W)` of the same p-rank with the same value group
is `K` itself (Lemma 3.7). For a finite extension of degree `n`, an element `x` of trace zero is
`0`. Otherwise `x = c z` with `c ∈ K` and `z` a unit of `W`. Since `K` and `L` have the same
p-rank, `z = a + p ^ m w` with `a ∈ V`, `w ∈ W` and `m` one more than the exponent of `p` in `n`.
As `V` is henselian, `W` is the integral closure of `V` in `L`, so the trace of `w` lies in `V`,
and taking traces gives `0 = n a + p ^ m Tr(w)`. Here `a` is a unit, so
`|p| ^ (m - 1) = |n| ≤ |p| ^ m`, which is absurd. Every `x ∈ L` is then the element `Tr(x) / n`
of `K` plus an element of trace zero. An algebraic extension reduces to the finite extensions
`K(x)`.

## Main results

* `TauCeti.IsPValuation.exists_eq_algebraMap_add_pow_mul_of_comap_eq`: if `V` and `W` have the
  same p-rank, every element of `W` is congruent to an element of `V` modulo `p ^ m`, for every
  `m`.
* `TauCeti.IsPValuation.of_comap_eq_of_forall_exists_eq_algebraMap_add_mul`: conversely, if every
  element of `W` is congruent modulo `p` to an element of `V`, then `W` is a p-valuation of the
  p-rank of `V`.
* `TauCeti.IsPValuation.exists_eq_algebraMap_mul_pow_of_comap_eq`: if moreover `W` is henselian,
  every `b ∈ L` with `|b| = |c|` for some `c ∈ K` is `c' · uⁿ` with `c' ∈ K` and `|u| = 1`, for
  every `n ≠ 0`.
* `TauCeti.IsPValuation.exists_valuation_eq_and_pow_eq_algebraMap_of_comap_eq`: under the same
  hypotheses, if `|sⁿ| = |c|` with `c ∈ K` and `n ≠ 0`, then `|s| = |t|` for some `t ∈ L` with
  `tⁿ ∈ K`.
* `TauCeti.IsPValuation.valuation_le_valuation_algebraMap_of_comap_eq`: an element of `K` with
  the largest value below `1` in `K` has the largest value below `1` in `L`.
* `TauCeti.IsPValuation.pow_ne_algebraMap_of_forall_valuation_le`: such an element of `K` is not
  an `n`-th power in `L` for any `n > 1`.
* `TauCeti.IsPValuation.exists_valuation_eq_algebraMap_of_valuation_away_eq_one`: the value of a
  unit of `W[1/p]` is the value of an element of `K`.
* `TauCeti.IsPValuation.algebraMap_surjective_of_forall_exists_valuation_eq`: an algebraic
  extension of the same p-rank of a henselian p-valued field, with the same value group, is
  trivial (Lemma 3.7).

## References

The proofs follow A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in
Mathematics 1050, Springer, 1984, §3: Lemma 3.6, the last step of Lemma 3.5, and Lemma 3.7
(p.48).
-/

public section

namespace TauCeti.IsPValuation

open IsLocalRing Module

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p d : ℕ} {V : ValuationSubring K}
  {W : ValuationSubring L}

/-- **Approximation by a subfield of the same p-rank.** Let `W` prolong `V` along `K → L`, both
p-valuations of p-rank `d`. Then every `y ∈ W` is `x + p ^ m z` with `x ∈ V` and `z ∈ W`, for
every natural number `m`. -/
theorem exists_eq_algebraMap_add_pow_mul_of_comap_eq (hV : IsPValuation p d V)
    (hW : IsPValuation p d W) (hVW : W.comap (algebraMap K L) = V) (m : ℕ) {y : L} (hy : y ∈ W) :
    ∃ x ∈ V, ∃ z ∈ W, y = algebraMap K L x + (p : L) ^ m * z := by
  subst hVW
  -- `V ⧸ (p)` embeds into `W ⧸ (p)`, and both have `p ^ d` elements, so the embedding is onto.
  have hspan := W.comap_span_singleton_restrict (algebraMap K L) (p : W.comap (algebraMap K L))
  rw [map_natCast] at hspan
  have := hW.finite_quotient
  have hsurj := ((Ideal.quotientMap_injective' (f := (algebraMap K L).restrict _ W
    fun _ ↦ ValuationSubring.mem_comap.mp) (H := hspan.ge) hspan.le).bijective_of_nat_card_le
    (by rw [hV.card_quotient, hW.card_quotient])).surjective
  have step (y : L) (hy : y ∈ W) :
      ∃ x ∈ W.comap (algebraMap K L), ∃ z ∈ W, y = algebraMap K L x + p * z := by
    obtain ⟨q, hq⟩ := hsurj (Ideal.Quotient.mk _ ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hq
    obtain ⟨z, hz⟩ := hq
    refine ⟨x, x.property, -z, W.neg_mem _ z.property, ?_⟩
    have := congrArg ((↑) : W → L) hz
    push_cast [RingHom.coe_restrict_apply] at this
    linear_combination this
  induction m generalizing y with
  | zero => exact ⟨0, zero_mem _, y, hy, by simp⟩
  | succ m ih =>
    obtain ⟨x, hx, z, hz, rfl⟩ := ih hy
    obtain ⟨x', hx', z', hz', rfl⟩ := step z hz
    refine ⟨x + p ^ m * x', add_mem hx (mul_mem (pow_mem (natCast_mem _ _) _) hx'), z', hz', ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast]
    ring

/-- **The same p-rank from approximation by a subfield.** Let `W` prolong `V` along `K → L`, with
`V` a p-valuation of p-rank `d`. If every `y ∈ W` is `x + p z` with `x ∈ V` and `z ∈ W`, then `W`
is a p-valuation of p-rank `d`: the embedding of `V / pV` into `W / pW` is onto. This is the
converse of the case `m = 1` of
`TauCeti.IsPValuation.exists_eq_algebraMap_add_pow_mul_of_comap_eq`. -/
theorem of_comap_eq_of_forall_exists_eq_algebraMap_add_mul (hV : IsPValuation p d V)
    (hVW : W.comap (algebraMap K L) = V)
    (h : ∀ y ∈ W, ∃ x ∈ V, ∃ z ∈ W, y = algebraMap K L x + p * z) : IsPValuation p d W := by
  subst hVW
  have := hV.charZero
  have hspan := W.comap_span_singleton_restrict (algebraMap K L) (p : W.comap (algebraMap K L))
  rw [map_natCast] at hspan
  refine ⟨hV.prime, (RingHom.charZero_iff (algebraMap K L).injective).mp this, hV.rank_pos, ?_⟩
  rw [← hV.card_quotient]
  refine (Nat.card_congr (Equiv.ofBijective _
    ⟨Ideal.quotientMap_injective' (H := hspan.ge) hspan.le, fun q ↦ ?_⟩)).symm
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨x, hx, z, hz, hyxz⟩ := h y y.property
  refine ⟨Ideal.Quotient.mk _ ⟨x, hx⟩, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton']
  exact ⟨-⟨z, hz⟩, Subtype.ext (by
    push_cast [RingHom.coe_restrict_apply]
    linear_combination hyxz)⟩

/-- **Radical factorization over a subfield of the same p-rank** (Prestel–Roquette, Lemma 3.6).
Let `W` be henselian and prolong `V` along `K → L`, both p-valuations of p-rank `d`, and let
`n ≠ 0`. If `b ∈ L` has the value of some `c ∈ K`, then `b = c' · uⁿ` for some `c' ∈ K` and some
`u ∈ L` of value `1`. -/
theorem exists_eq_algebraMap_mul_pow_of_comap_eq (hV : IsPValuation p d V)
    (hW : IsPValuation p d W) [HenselianRing W (maximalIdeal W)]
    (hVW : W.comap (algebraMap K L) = V) {n : ℕ} (hn : n ≠ 0) {b : L} {c : K}
    (hbc : W.valuation b = W.valuation (algebraMap K L c)) :
    ∃ c' : K, ∃ u : L, W.valuation u = 1 ∧ b = algebraMap K L c' * u ^ n := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, Valuation.map_zero, Valuation.zero_iff] at hbc
    exact ⟨0, 1, map_one _, by simp [hbc]⟩
  -- The quotient `w = b / c` is a unit of `W`.
  have hc' : algebraMap K L c ≠ 0 := (map_ne_zero _).mpr hc
  have hw1 : W.valuation (b / algebraMap K L c) = 1 := by
    rw [map_div₀, hbc, div_self ((Valuation.ne_zero_iff _).mpr hc')]
  set w : W := ⟨b / algebraMap K L c, (W.valuation_le_one_iff _).mp hw1.le⟩ with hw_def
  have hw : IsUnit w := (W.valuation_eq_one_iff w).mpr hw1
  -- Write `n = p ^ k * n'` with `n'` prime to `p`, hence a unit of `W`.
  set k := n.factorization p
  have hn' : IsUnit ((n / p ^ k : ℕ) : W) := by
    have := hW.charP_residueField
    rw [isUnit_natCast_iff_not_dvd, ringChar.eq (ResidueField W) p]
    exact Nat.not_dvd_ordCompl hW.prime hn
  have hn_eq : (n : W) = p ^ k * (n / p ^ k : ℕ) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
  -- Approximate `w` by `x ∈ V` modulo `p ^ (2 k + 1)`; then `x` is a unit of `W`.
  obtain ⟨x, hx, z, hz, hwxz⟩ := hV.exists_eq_algebraMap_add_pow_mul_of_comap_eq hW hVW
    (2 * k + 1) w.property
  set X : W := ⟨algebraMap K L x, ValuationSubring.mem_comap.mp (hVW ▸ hx)⟩
  have hp : (p : W) ∈ maximalIdeal W := hW.natCast_mem_maximalIdeal
  have hwX : w = X + p ^ (2 * k + 1) * ⟨z, hz⟩ := Subtype.ext (by simpa [hw_def] using hwxz)
  have hX : IsUnit X := (isUnit_or_isUnit_of_isUnit_add (hwX ▸ hw)).resolve_right
    ((mem_maximalIdeal _).mp (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hp _ (by omega))))
  -- `w / x = 1 + n² · (p z / (x n'²))` is an `n`-th power by Hensel's lemma.
  obtain ⟨t, -, hpow⟩ := TauCeti.HenselianRing.exists_pow_eq_one_add_sq_mul_of_mem n
    (c := (p : W) * ⟨z, hz⟩ * ↑hX.unit⁻¹ * ↑hn'.unit⁻¹ ^ 2)
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hp)))
  have hkey : w = X * (1 + n * t) ^ n := by
    rw [hpow, hwX, hn_eq]
    linear_combination -(p : W) ^ (2 * k + 1) * ⟨z, hz⟩ *
      ((((n / p ^ k : ℕ) : W) * ↑hn'.unit⁻¹) ^ 2 * hX.mul_val_inv +
        (((n / p ^ k : ℕ) : W) * ↑hn'.unit⁻¹ + 1) * hn'.mul_val_inv)
  have hu : IsUnit (1 + n * t) :=
    (isUnit_pow_iff hn).mp (isUnit_of_mul_isUnit_right (hkey ▸ hw))
  refine ⟨c * x, ((1 + n * t : W) : L), (W.valuation_eq_one_iff _).mp hu, ?_⟩
  have := congrArg ((↑) : W → L) hkey
  simp only [hw_def, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
  rw [map_mul, mul_assoc, ← this, mul_div_cancel₀ _ hc']

/-- **Values of radicals over a subfield of the same p-rank** (Prestel–Roquette, last step of
Lemma 3.5). Let `W` be henselian and prolong `V` along `K → L`, both p-valuations of p-rank `d`,
and let `n ≠ 0`. If `sⁿ` has the value of some element of `K`, then `s` has the value of some
`t ∈ L` with `tⁿ ∈ K`. -/
theorem exists_valuation_eq_and_pow_eq_algebraMap_of_comap_eq (hV : IsPValuation p d V)
    (hW : IsPValuation p d W) [HenselianRing W (maximalIdeal W)]
    (hVW : W.comap (algebraMap K L) = V) {n : ℕ} (hn : n ≠ 0) {s : L} {c : K}
    (hsc : W.valuation (s ^ n) = W.valuation (algebraMap K L c)) :
    ∃ t : L, W.valuation t = W.valuation s ∧ ∃ c' : K, t ^ n = algebraMap K L c' := by
  obtain ⟨c', u, hu, hsu⟩ := hV.exists_eq_algebraMap_mul_pow_of_comap_eq hW hVW hn hsc
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  refine ⟨s / u, by rw [map_div₀, hu, div_one], c', ?_⟩
  rw [div_pow, hsu, mul_div_cancel_right₀ _ (pow_ne_zero n hu0)]

/-- **The largest value below `1` does not change in an extension of the same p-rank.** Let
`(L, W) / (K, V)` be an extension of p-valued fields of the same p-rank, and let `π ∈ K` have the
largest value below `1` among the values of `K`. Then every value of `L` below `1` is at most
`|π|`. -/
theorem valuation_le_valuation_algebraMap_of_comap_eq (hV : IsPValuation p d V)
    (hW : IsPValuation p d W) (hVW : W.comap (algebraMap K L) = V) {π : K}
    (hπ : ∀ a : K, V.valuation a < 1 → V.valuation a ≤ V.valuation π) {z : L}
    (hz : W.valuation z < 1) : W.valuation z ≤ W.valuation (algebraMap K L π) := by
  have hle := ValuationSubring.valuation_algebraMap_le_iff hVW
  -- Write `z = a + p w` with `a ∈ K` and `w ∈ W`.
  obtain ⟨a, -, w, hw, rfl⟩ := hV.exists_eq_algebraMap_add_pow_mul_of_comap_eq hW hVW 1
    ((W.valuation_le_one_iff z).mp hz.le)
  -- The term `p w` has value at most `|p| ≤ |π|`.
  have hpπ : W.valuation ((p : L) ^ 1 * w) ≤ W.valuation (algebraMap K L π) := by
    rw [pow_one, map_mul, ← map_natCast (algebraMap K L)]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff w).mpr hw)).trans
      ((hle _ _).mpr (hπ p hV.valuation_natCast_lt_one))
  have hlt_iff (a b : K) :
      W.valuation (algebraMap K L a) < W.valuation (algebraMap K L b) ↔
        V.valuation a < V.valuation b := by
    simpa only [not_le] using (hle b a).not
  by_contra! hlt
  -- So `a` has the value of `z`, strictly between `|π|` and `1`, against the choice of `π`.
  have hpa : W.valuation ((p : L) ^ 1 * w) < W.valuation (algebraMap K L a) := by
    by_contra! h
    exact (hlt.trans_le ((W.valuation.map_add _ _).trans (max_le h le_rfl))).not_ge hpπ
  rw [Valuation.map_add_eq_of_lt_left _ hpa] at hz hlt
  rw [← W.valuation.map_one, ← map_one (algebraMap K L), hlt_iff, Valuation.map_one] at hz
  exact ((hlt_iff _ _).mp hlt).not_ge (hπ a hz)

/-- **The largest value below `1` is not a proper power in an extension of the same p-rank.** Let
`W` prolong `V` along `K → L`, both p-valuations of p-rank `d`, and let `π ∈ K` have the largest
value below `1`. Then `π` is not an `n`-th power in `L`, for any `n > 1`. -/
theorem pow_ne_algebraMap_of_forall_valuation_le (hV : IsPValuation p d V)
    (hW : IsPValuation p d W) (hVW : W.comap (algebraMap K L) = V) {π : K}
    (hπ1 : V.valuation π < 1) (hπ : ∀ a : K, V.valuation a < 1 → V.valuation a ≤ V.valuation π)
    {n : ℕ} (hn : 1 < n) (z : L) : z ^ n ≠ algebraMap K L π := by
  intro hz
  have hn0 : n ≠ 0 := by omega
  -- `π` is nonzero, as its value is at least `|p|`.
  have hπ0 : π ≠ 0 := by
    rintro rfl
    have := hV.charZero
    have hp := hπ p hV.valuation_natCast_lt_one
    rw [Valuation.map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at hp
    exact hV.prime.ne_zero (Nat.cast_eq_zero.mp hp)
  have hπW : W.valuation z ^ n < 1 := by
    rw [← map_pow, hz]
    simpa only [not_le, map_one, Valuation.map_one] using
      (ValuationSubring.valuation_algebraMap_le_iff hVW 1 π).not.mpr hπ1.not_ge
  have hz0 : 0 < W.valuation z := W.valuation.pos_iff.mpr fun h ↦ hπ0 <|
    (map_eq_zero (algebraMap K L)).mp <| by simpa [h, hn0] using hz.symm
  have hz1 : W.valuation z < 1 := (pow_lt_one_iff_of_nonneg zero_le hn0).mp hπW
  -- The value of `z` would lie strictly between `|π|` and `1`.
  have hmax := hV.valuation_le_valuation_algebraMap_of_comap_eq hW hVW hπ hz1
  rw [← hz, map_pow] at hmax
  exact (pow_lt_self_of_lt_one₀ hz0 hz1 hn).not_ge hmax

/-- **Values commensurable with `|p|` are unchanged in an extension of the same p-rank.** Let `W`
prolong `V` along `K → L`, both p-valuations of p-rank `d`. If `y` is a unit of `W[1/p]`, that is,
if `|y|` lies between two integer powers of `|p|`, then `|y|` is the value of an element of `K`. -/
theorem exists_valuation_eq_algebraMap_of_valuation_away_eq_one (hV : IsPValuation p d V)
    (hW : IsPValuation p d W) (hVW : W.comap (algebraMap K L) = V) {y : L}
    (hy : (W.away p).valuation y = 1) :
    ∃ c : K, W.valuation y = W.valuation (algebraMap K L c) := by
  have := hW.charZero
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hW.prime.ne_zero
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨hy1, hy2⟩ := ((W.away p).valuation_eq_one_iff_mem_and_inv_mem hy0).mp hy
  obtain ⟨m, hm⟩ := ValuationSubring.mem_away_iff.mp hy1
  obtain ⟨n, hn⟩ := ValuationSubring.mem_away_iff.mp hy2
  -- So `|p| ^ (m + n) ≤ |p ^ m y| ≤ 1`; approximate `p ^ m y` modulo `p ^ (m + n + 1)`.
  obtain ⟨c, -, z, hz, hyz⟩ :=
    hV.exists_eq_algebraMap_add_pow_mul_of_comap_eq hW hVW (m + n + 1) hm
  push_cast at hn hyz
  have hle : W.valuation (p : L) ^ (m + n) ≤ W.valuation ((p : L) ^ m * y) := by
    rw [← W.valuation_le_one_iff, map_mul, map_inv₀, ← div_eq_mul_inv,
      div_le_one₀ (W.valuation.pos_iff.mpr hy0), map_pow] at hn
    rw [pow_add, map_mul, map_pow]
    exact mul_le_mul_right hn _
  have hlt : W.valuation ((p : L) ^ m * y - algebraMap K L c) <
      W.valuation ((p : L) ^ m * y) := by
    refine lt_of_lt_of_le ?_ hle
    rw [hyz, add_sub_cancel_left, map_mul, map_pow]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff z).mpr hz)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ (W.valuation.pos_iff.mpr hp0) hW.valuation_natCast_lt_one
        (Nat.lt_succ_self _))
  refine ⟨c / p ^ m, ?_⟩
  rw [Valuation.map_sub_swap] at hlt
  rw [map_div₀, map_pow, map_natCast, map_div₀, W.valuation.map_eq_of_sub_lt hlt, map_mul,
    mul_div_cancel_left₀ _ (W.valuation.ne_zero_iff.mpr (pow_ne_zero m hp0))]

/-- The key step of `TauCeti.IsPValuation.algebraMap_surjective_of_forall_exists_valuation_eq`:
in a finite extension satisfying its hypotheses, an element of trace zero is zero. -/
private theorem eq_zero_of_trace_eq_zero [FiniteDimensional K L] (hV : IsPValuation p d V)
    (hW : IsPValuation p d W) [HenselianRing V (maximalIdeal V)]
    (hVW : W.comap (algebraMap K L) = V)
    (hval : ∀ y : L, ∃ c : K, W.valuation y = W.valuation (algebraMap K L c)) {x : L}
    (hx : Algebra.trace K L x = 0) : x = 0 := by
  have := hW.charZero
  by_contra hx0
  -- Write `x = c z` with `c ∈ K` and `z` a unit of `W`, still of trace zero.
  obtain ⟨c, hc⟩ := hval x
  have hc0 : W.valuation (algebraMap K L c) ≠ 0 := by
    rw [← hc]
    exact (Valuation.ne_zero_iff _).mpr hx0
  set z := c⁻¹ • x with hzdef
  have hz : W.valuation z = 1 := by
    rw [hzdef, Algebra.smul_def, map_mul, map_inv₀, map_inv₀, hc, inv_mul_cancel₀ hc0]
  have hztr : Algebra.trace K L z = 0 := by
    rw [hzdef, map_smul, hx, smul_zero]
  -- Approximate `z` by `a ∈ V` modulo `p ^ (k + 1)`, where `p ^ k` exactly divides `n = [L : K]`.
  set n := finrank K L
  set k := n.factorization p
  obtain ⟨a, -, w, hw, hzaw⟩ := hV.exists_eq_algebraMap_add_pow_mul_of_comap_eq hW hVW (k + 1)
    ((W.valuation_le_one_iff z).mp hz.le)
  have hp1 := hW.valuation_natCast_lt_one
  have hpw : W.valuation ((p : L) ^ (k + 1) * w) < 1 := by
    rw [map_mul, map_pow]
    exact mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le hp1 (Nat.succ_ne_zero k))
      ((W.valuation_le_one_iff w).mpr hw)
  -- The approximation `a` is a unit, since `z` is.
  have ha : W.valuation (algebraMap K L a) = 1 := by
    refine (Valuation.map_eq_of_sub_lt _ ?_).trans hz
    rwa [hz, hzaw, sub_add_cancel_left, Valuation.map_neg]
  -- The trace of `w` lies in `V`, since `w` is integral over the henselian `V`.
  have htW : W.valuation (algebraMap K L (Algebra.trace K L w)) ≤ 1 := by
    rw [W.valuation_le_one_iff, ← ValuationSubring.mem_comap, hVW]
    exact ValuationSubring.trace_mem_of_comap_eq hVW hw
  -- Taking traces, `0 = n a + p ^ (k + 1) Tr(w)`.
  have htr : (n : L) * algebraMap K L a =
      -((p : L) ^ (k + 1) * algebraMap K L (Algebra.trace K L w)) := by
    have h := congrArg (Algebra.trace K L) hzaw
    rw [hztr, map_add, Algebra.trace_algebraMap, ← map_natCast (algebraMap K L) p, ← map_pow,
      ← Algebra.smul_def, map_smul, smul_eq_mul, nsmul_eq_mul] at h
    have h' := congrArg (algebraMap K L) h
    simp only [map_zero, map_add, map_mul, map_pow, map_natCast] at h'
    linear_combination -h'
  -- So `|p| ^ k = |n| ≤ |p| ^ (k + 1)`, which is absurd.
  have hval' := congrArg W.valuation htr
  rw [Valuation.map_neg, map_mul, map_mul, ha, mul_one,
    W.valuation.map_natCast_eq_pow_factorization hV.prime hp1 finrank_pos.ne', map_pow] at hval'
  have hle : W.valuation (p : L) ^ k ≤ W.valuation (p : L) ^ (k + 1) :=
    hval'.trans_le (mul_le_of_le_one_right' htW)
  have hp0 : 0 < W.valuation (p : L) :=
    (Valuation.pos_iff _).mpr (Nat.cast_ne_zero.mpr hV.prime.ne_zero)
  exact hle.not_gt (pow_lt_pow_right_of_lt_one₀ hp0 hp1 (Nat.lt_succ_self k))

/-- Lemma 3.7 for a finite extension. -/
private theorem algebraMap_surjective_of_finiteDimensional [FiniteDimensional K L]
    (hV : IsPValuation p d V) (hW : IsPValuation p d W) [HenselianRing V (maximalIdeal V)]
    (hVW : W.comap (algebraMap K L) = V)
    (hval : ∀ y : L, ∃ c : K, W.valuation y = W.valuation (algebraMap K L c)) :
    Function.Surjective (algebraMap K L) := by
  have := hV.charZero
  intro x
  have hn : (finrank K L : K) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  -- `x` minus the element `Tr(x) / n` of `K` has trace zero.
  refine ⟨Algebra.trace K L x / finrank K L, (sub_eq_zero.mp
    (eq_zero_of_trace_eq_zero hV hW hVW hval ?_)).symm⟩
  rw [map_sub, Algebra.trace_algebraMap, nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self]

/-- **An algebraic extension of the same p-rank with the same value group is trivial**
(Prestel–Roquette, Lemma 3.7). Let `V` be a henselian p-valuation of p-rank `d` on `K`, and
`L / K` an algebraic extension with a p-valuation `W` of p-rank `d` prolonging `V`. If every value
of `W` is the value of an element of `K`, then `L = K`. -/
theorem algebraMap_surjective_of_forall_exists_valuation_eq [Algebra.IsAlgebraic K L]
    (hV : IsPValuation p d V) (hW : IsPValuation p d W) [HenselianRing V (maximalIdeal V)]
    (hVW : W.comap (algebraMap K L) = V)
    (hval : ∀ y : L, ∃ c : K, W.valuation y = W.valuation (algebraMap K L c)) :
    Function.Surjective (algebraMap K L) := by
  intro x
  -- Pass to the finite extension `M = K(x)`, with the restriction `W'` of `W`.
  let M := IntermediateField.adjoin K {x}
  have : FiniteDimensional K M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  set W' := W.comap (algebraMap M L)
  have hVW' : W'.comap (algebraMap K M) = V := W.comap_comap_algebraMap.trans hVW
  have hW' : IsPValuation p d W' := hV.isPValuation_comap_of_comap_eq hW hVW
  have hval' (y : M) : ∃ c : K, W'.valuation y = W'.valuation (algebraMap K M c) := by
    obtain ⟨c, hc⟩ := hval y
    have hle := ValuationSubring.valuation_algebraMap_le_iff (W := W) (V := W') rfl (y : M)
      (algebraMap K M c)
    have hge := ValuationSubring.valuation_algebraMap_le_iff (W := W) (V := W') rfl
      (algebraMap K M c) (y : M)
    rw [← IsScalarTower.algebraMap_apply] at hle hge
    exact ⟨c, le_antisymm (hle.mp hc.le) (hge.mp hc.ge)⟩
  obtain ⟨c, hc⟩ := algebraMap_surjective_of_finiteDimensional hV hW' hVW' hval'
    ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  exact ⟨c, by simpa using congrArg (algebraMap M L) hc⟩

end TauCeti.IsPValuation
