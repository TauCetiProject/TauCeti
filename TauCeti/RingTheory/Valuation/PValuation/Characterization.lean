/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PValuation.CoarseValueGroup
public import TauCeti.RingTheory.Valuation.PValuation.Core
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Valuation.Algebraic
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.PValuation.Comap
import TauCeti.RingTheory.Valuation.PValuation.SameRank
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The characterization of p-adically closed fields

A p-valued field `(K, V)` of p-rank `d` is p-adically closed exactly when `V` is henselian and its
value group is a `ℤ`-group, equivalently when `V` is henselian and the value group of the coarse
valuation ring `V[1/p]` is divisible (Prestel–Roquette, Theorem 3.1). The forward implication is
`TauCeti.IsPadicallyClosed.henselianLocalRing` together with
`TauCeti.IsPadicallyClosed.surjective_pow_valueGroup_away`; this file proves the converse.

The converse rests on Prestel–Roquette's Lemma 3.7: an algebraic extension `(L, W)` of the same
p-rank of a henselian p-valued field `(K, V)` with the same value group is `K` itself. For a finite
extension of degree `n`, an element `x` of trace zero is `0`. Otherwise `x = c z` with `c ∈ K`
and `z` a unit of `W`. Since `K` and `L` have the same p-rank, `z = a + p ^ m w` with `a ∈ V`,
`w ∈ W` and `m` one more than the exponent of `p` in `n`. As `V` is henselian, `W` is the
integral closure of `V` in `L`, so the trace of `w` lies in `V`, and taking traces gives
`0 = n a + p ^ m Tr(w)`. Here `a` is a unit, so `|p| ^ (m - 1) = |n| ≤ |p| ^ m`, which is absurd.
Every `x ∈ L` is then the element `Tr(x) / n` of `K` plus an element of trace zero. An algebraic
extension reduces to the finite extensions `K(x)`.

If the value group of `V` is a `ℤ`-group, every algebraic extension `(L, W)` of the same p-rank
has the value group of `K`. Some power `|y| ^ N` of a value of `L` is a value of `K`, and the
`ℤ`-group condition writes it as `|π| ^ (-k) · |t| ^ N` with `0 ≤ k < N`, where `π ∈ K` has
the largest value below `1`. The value `|π|` stays the largest value below `1` in `L`, because
`K` and `L` have the same p-rank: every element of `W` is congruent modulo `p` to an element of
`V`. So `β = |y / t|` satisfies `β ^ N = |π| ^ (-k)`, which forces `β = 1` and `k = 0`.

## Main results

* `TauCeti.IsPValuation.valuation_le_valuation_algebraMap_of_comap_eq`: in an extension of the
  same p-rank, an element of `K` with the largest value below `1` in `K` has the largest value
  below `1` in `L`.
* `TauCeti.IsPValuation.algebraMap_surjective_of_forall_exists_valuation_eq`: an algebraic
  extension of the same p-rank of a henselian p-valued field, with the same value group, is
  trivial (Lemma 3.7).
* `TauCeti.IsPadicallyClosed.of_isPresburgerGroup`: a henselian p-valuation whose value group is a
  `ℤ`-group is p-adically closed.
* `TauCeti.isPadicallyClosed_iff`, `TauCeti.isPadicallyClosed_iff_forall_surjective_pow`:
  **the characterization of p-adically closed fields** (Theorem 3.1).

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, Theorem 3.1 (p.34) and Lemma 3.7 (p.48).
-/

public section

open IsLocalRing Module

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p d : ℕ} {V : ValuationSubring K}
  {W : ValuationSubring L}

namespace IsPValuation

/-- Values of elements of `K` compare in a prolongation `W` of `V` as they do in `V`. -/
private theorem valuation_algebraMap_le_iff (hVW : W.comap (algebraMap K L) = V) (a b : K) :
    W.valuation (algebraMap K L a) ≤ W.valuation (algebraMap K L b) ↔
      V.valuation a ≤ V.valuation b := by
  have : (W.valuation.comap (algebraMap K L)).IsEquiv V.valuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, Valuation.valuationSubring_comap,
      W.valuationSubring_valuation, V.valuationSubring_valuation, hVW]
  exact this a b

/-- **The largest value below `1` does not change in an extension of the same p-rank.** Let
`(L, W) / (K, V)` be an extension of p-valued fields of the same p-rank, and let `π ∈ K` have the
largest value below `1` among the values of `K`. Then every value of `L` below `1` is at most
`|π|`. -/
theorem valuation_le_valuation_algebraMap_of_comap_eq (hV : IsPValuation p d V)
    (hW : IsPValuation p d W) (hVW : W.comap (algebraMap K L) = V) {π : K}
    (hπ : ∀ a : K, V.valuation a < 1 → V.valuation a ≤ V.valuation π) {z : L}
    (hz : W.valuation z < 1) : W.valuation z ≤ W.valuation (algebraMap K L π) := by
  have hle := valuation_algebraMap_le_iff hVW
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
  -- The p-rank of `W'` divides that of `W` and is at least that of `V`.
  obtain ⟨d', hd', hW'⟩ := hW.exists_dvd_and_isPValuation_comap (algebraMap M L)
  obtain rfl : d' = d :=
    le_antisymm (Nat.le_of_dvd hV.rank_pos hd') (hV.rank_le_of_comap_eq hW' hVW')
  have hval' (y : M) : ∃ c : K, W'.valuation y = W'.valuation (algebraMap K M c) := by
    obtain ⟨c, hc⟩ := hval y
    have hle := valuation_algebraMap_le_iff (W := W) (V := W') rfl (y : M) (algebraMap K M c)
    have hge := valuation_algebraMap_le_iff (W := W) (V := W') rfl (algebraMap K M c) (y : M)
    rw [← IsScalarTower.algebraMap_apply] at hle hge
    exact ⟨c, le_antisymm (hle.mp hc.le) (hge.mp hc.ge)⟩
  obtain ⟨c, hc⟩ := algebraMap_surjective_of_finiteDimensional hV hW' hVW' hval'
    ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  exact ⟨c, by simpa using congrArg (algebraMap M L) hc⟩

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
  have hle := valuation_algebraMap_le_iff hVW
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
