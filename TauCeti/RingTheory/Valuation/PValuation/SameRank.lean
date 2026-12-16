/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Valuation.PValuation.Basic
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.RingTheory.Henselian.Basic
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

## References

The proofs follow A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in
Mathematics 1050, Springer, 1984, §3: Lemma 3.6, and the last step of Lemma 3.5.
-/

public section

namespace TauCeti.IsPValuation

open IsLocalRing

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

end TauCeti.IsPValuation
