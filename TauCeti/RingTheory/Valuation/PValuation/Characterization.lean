/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PValuation.CoarseValueGroup
public import TauCeti.RingTheory.Valuation.PValuation.Core
import Mathlib.RingTheory.Valuation.Algebraic
import TauCeti.RingTheory.Valuation.PValuation.SameRank
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The characterization of p-adically closed fields

A p-valued field `(K, V)` of p-rank `d` is p-adically closed exactly when `V` is henselian and its
value group is a `ℤ`-group, equivalently when `V` is henselian and the value group of the coarse
valuation ring `V[1/p]` is divisible (Prestel–Roquette, Theorem 3.1). The forward implication is
`TauCeti.IsPadicallyClosed.henselianLocalRing` together with
`TauCeti.IsPadicallyClosed.surjective_pow_valueGroup_away`; this file proves the converse.

The converse rests on Prestel–Roquette's Lemma 3.7,
`TauCeti.IsPValuation.algebraMap_surjective_of_forall_exists_valuation_eq`: an algebraic
extension `(L, W)` of the same p-rank of a henselian p-valued field `(K, V)` with the same value
group is `K` itself.

If the value group of `V` is a `ℤ`-group, every algebraic extension `(L, W)` of the same p-rank
has the value group of `K`. Some power `|y| ^ N` of a value of `L` is a value of `K`, and the
`ℤ`-group condition writes it as `|π| ^ (-k) · |t| ^ N` with `0 ≤ k < N`, where `π ∈ K` has
the largest value below `1`. The value `|π|` stays the largest value below `1` in `L`, because
`K` and `L` have the same p-rank: every element of `W` is congruent modulo `p` to an element of
`V`. So `β = |y / t|` satisfies `β ^ N = |π| ^ (-k)`, which forces `β = 1` and `k = 0`.

## Main results

* `TauCeti.IsPValuation.exists_valuation_eq_algebraMap_of_isPresburgerGroup`: over a `ℤ`-group,
  an algebraic extension of the same p-rank adds no values.
* `TauCeti.IsPadicallyClosed.of_isPresburgerGroup`: a henselian p-valuation whose value group is a
  `ℤ`-group is p-adically closed.
* `TauCeti.isPadicallyClosed_iff`, `TauCeti.isPadicallyClosed_iff_forall_surjective_pow`:
  **the characterization of p-adically closed fields** (Theorem 3.1).

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, Theorem 3.1 (p.34) and Lemma 3.7 (p.48).
-/

public section

open IsLocalRing

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p d : ℕ} {V : ValuationSubring K}
  {W : ValuationSubring L}

namespace IsPValuation

/-- The `ℤ`-group condition on the value group of `V`, in terms of elements of `K`: there is
`s ∈ K` with `1 < |s|` such that `|s⁻¹|` is the largest value below `1`, and for each `N > 0`
every nonzero `r ∈ K` has `|r| = |s ^ k · t ^ N|` for some `k < N` and some nonzero `t ∈ K`. -/
private theorem exists_valuation_eq_pow_mul_pow (hΓ : IsPresburgerGroup V.ValueGroupˣ) :
    ∃ s : K, 1 < V.valuation s ∧
      (∀ a : K, V.valuation a < 1 → V.valuation a ≤ V.valuation s⁻¹) ∧
      ∀ N : ℕ, 0 < N → ∀ r : K, r ≠ 0 →
        ∃ k < N, ∃ t : K, t ≠ 0 ∧ V.valuation r = V.valuation (s ^ k * t ^ N) := by
  obtain ⟨ϖ, hϖ⟩ := hΓ.exists_isLeast
  have hdec := (isPresburgerGroup_iff_of_isLeast hϖ).mp hΓ
  obtain ⟨s, hs0, rfl⟩ := ValuationSubring.exists_mk0_valuation_eq ϖ
  have hϖ1 : 1 < V.valuation s := by
    simpa [← Units.val_lt_val] using hϖ.1
  refine ⟨s, hϖ1, fun a ha ↦ ?_, fun N hN r hr0 ↦ ?_⟩
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have ha0' : 0 < V.valuation a := (Valuation.pos_iff _).mpr ha0
    have hlt : (1 : V.ValueGroupˣ) < Units.mk0 (V.valuation a⁻¹) (by simpa using ha0) := by
      rw [← Units.val_lt_val, Units.val_one, Units.val_mk0, map_inv₀]
      exact one_lt_inv₀ ha0' |>.mpr ha
    have h := hϖ.2 hlt
    rw [← Units.val_le_val, Units.val_mk0, Units.val_mk0, map_inv₀] at h
    rw [map_inv₀]
    exact (le_inv_comm₀ ha0' (zero_lt_one.trans hϖ1)).mpr h
  · obtain ⟨k, hk, δ, hδ⟩ := hdec N hN (Units.mk0 (V.valuation r) (by simpa using hr0))
    obtain ⟨t, ht0, rfl⟩ := ValuationSubring.exists_mk0_valuation_eq δ
    exact ⟨k, hk, t, ht0, by simpa [map_mul, map_pow] using congrArg Units.val hδ⟩

/-- **Over a `ℤ`-group, an extension of the same p-rank adds no values.** Let `(L, W) / (K, V)` be
an extension of p-valued fields of the same p-rank whose value group `Γ_K` is a `ℤ`-group. Then
the value of every element of `L` algebraic over `K` is the value of an element of `K`. -/
theorem exists_valuation_eq_algebraMap_of_isPresburgerGroup (hV : IsPValuation p d V)
    (hW : IsPValuation p d W) (hVW : W.comap (algebraMap K L) = V)
    (hΓ : IsPresburgerGroup V.ValueGroupˣ) {y : L} (hy : IsAlgebraic K y) :
    ∃ c : K, W.valuation y = W.valuation (algebraMap K L c) := by
  have hle := ValuationSubring.valuation_algebraMap_le_iff hVW
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, by simp⟩
  -- `s ∈ K` has `|s| > 1`, and its inverse has the largest value below `1`.
  obtain ⟨s, hs1, hsmax, hdec⟩ := exists_valuation_eq_pow_mul_pow hΓ
  -- Some power `|y| ^ N` is the value of `r ∈ K`, and `|r| = |s| ^ k · |t| ^ N` with `k < N`.
  obtain ⟨N, r, hN, -, hr⟩ := W.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hy
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.map_zero] at hr
    exact (Valuation.ne_zero_iff _).mpr hy0 (pow_eq_zero_iff hN.ne' |>.mp hr)
  obtain ⟨k, hk, t, ht0, hrV⟩ := hdec N hN r hr0
  have hrW : W.valuation (algebraMap K L r) = W.valuation (algebraMap K L (s ^ k * t ^ N)) :=
    le_antisymm ((hle _ _).mpr hrV.le) ((hle _ _).mpr hrV.ge)
  -- So `β = |y / t|` satisfies `β ^ N = P ^ k`, where `P = |s| > 1`.
  have ht0' : W.valuation (algebraMap K L t) ≠ 0 := by simpa using ht0
  set P := W.valuation (algebraMap K L s)
  have hP : 1 < P := by
    simpa only [not_le, map_one, Valuation.map_one] using (hle s 1).not.mpr hs1.not_ge
  have hβ : (W.valuation y * (W.valuation (algebraMap K L t))⁻¹) ^ N = P ^ k := by
    rw [mul_pow, inv_pow, hr, hrW]
    simp only [map_mul, map_pow]
    exact mul_inv_cancel_right₀ (pow_ne_zero _ ht0') _
  refine ⟨t, (mul_inv_eq_one₀ ht0').mp ?_⟩
  set β := W.valuation y * (W.valuation (algebraMap K L t))⁻¹
  rcases lt_trichotomy β 1 with hβ1 | hβ1 | hβ1
  · exact ((pow_lt_one₀ zero_le hβ1 hN.ne').trans_le (hβ ▸ one_le_pow₀ hP.le)).false.elim
  · exact hβ1
  · -- A value above `1` is at least `P`, as `|s⁻¹|` is the largest value below `1` in `L` too.
    have hPβ : P ≤ β := by
      have h := hV.valuation_le_valuation_algebraMap_of_comap_eq hW hVW hsmax
        (z := (y * (algebraMap K L t)⁻¹)⁻¹)
        (by rwa [map_inv₀, map_mul, map_inv₀, inv_lt_one₀ (zero_lt_one.trans hβ1)])
      rw [map_inv₀, map_mul, map_inv₀, map_inv₀] at h
      exact (inv_le_inv₀ (zero_lt_one.trans hβ1) (zero_lt_one.trans hP)).mp h
    exact ((pow_lt_pow_right₀ hP hk).trans_le
      (hβ ▸ pow_le_pow_left₀ zero_le hPβ N)).false.elim

end IsPValuation

/-- **Henselian p-valued fields with a `ℤ`-group as value group are p-adically closed**
(Prestel–Roquette, Theorem 3.1, the converse implication). -/
theorem IsPadicallyClosed.of_isPresburgerGroup (hV : IsPValuation p d V)
    [HenselianRing V (maximalIdeal V)] (hΓ : IsPresburgerGroup V.ValueGroupˣ) :
    IsPadicallyClosed p d V :=
  ⟨hV, fun _ _ _ _ _ hVW hW ↦ hV.algebraMap_surjective_of_forall_exists_valuation_eq hW hVW
    fun y ↦ hV.exists_valuation_eq_algebraMap_of_isPresburgerGroup hW hVW hΓ
      (Algebra.IsAlgebraic.isAlgebraic y)⟩

/-- **The characterization of p-adically closed fields** (Prestel–Roquette, Theorem 3.1). A
valuation subring `V` is p-adically closed of p-rank `d` if and only if it is a henselian
p-valuation of p-rank `d` whose value group is a `ℤ`-group. -/
theorem isPadicallyClosed_iff : IsPadicallyClosed p d V ↔
    IsPValuation p d V ∧ HenselianLocalRing V ∧ IsPresburgerGroup V.ValueGroupˣ :=
  ⟨fun h ↦ ⟨h.isPValuation, h.henselianLocalRing,
      h.isPValuation.isPresburgerGroup_iff_forall_surjective_pow.mpr
        fun _ hn ↦ h.surjective_pow_valueGroup_away hn⟩,
    fun ⟨hV, _, hΓ⟩ ↦ .of_isPresburgerGroup hV hΓ⟩

/-- **The characterization of p-adically closed fields by the coarse value group**
(Prestel–Roquette, Theorem 3.1). A valuation subring `V` is p-adically closed of p-rank `d` if and
only if it is a henselian p-valuation of p-rank `d` and the value group of the coarse valuation
subring `V[1/p]` is divisible. -/
theorem isPadicallyClosed_iff_forall_surjective_pow : IsPadicallyClosed p d V ↔
    IsPValuation p d V ∧ HenselianLocalRing V ∧
      ∀ n : ℕ, n ≠ 0 →
        Function.Surjective fun γ : (V.away (p : V)).ValueGroupˣ ↦ γ ^ n :=
  isPadicallyClosed_iff.trans <| and_congr_right fun hV ↦
    and_congr_right fun _ ↦ hV.isPresburgerGroup_iff_forall_surjective_pow

end TauCeti
