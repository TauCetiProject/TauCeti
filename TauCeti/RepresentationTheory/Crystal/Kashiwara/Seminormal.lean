/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Basic

/-!
# Seminormal Kashiwara crystals

A crystal `c : TauCeti.KashiwaraCrystal D B` is **seminormal** (Kashiwara, Banff §7.2) when
`εᵢ b` and `φᵢ b` are nonnegative integers measuring the exact lengths of the `eᵢ`- and
`fᵢ`-strings through `b`. Equivalently, `0 ≤ εᵢ b`, `0 ≤ φᵢ b`, `εᵢ b = 0 ↔ eᵢ b = 0`, and
`φᵢ b = 0 ↔ fᵢ b = 0`.

## Main definitions

* `TauCeti.KashiwaraCrystal.IsSeminormal`: seminormality of a Kashiwara crystal.

## Main results

* `TauCeti.KashiwaraCrystal.IsSeminormal.dual`, `TauCeti.KashiwaraCrystal.isSeminormal_dual_iff`:
  duality preserves seminormality.
* `TauCeti.KashiwaraCrystal.IsSeminormal.isSome_eIter_iff`,
  `TauCeti.KashiwaraCrystal.IsSeminormal.isSome_fIter_iff`: in a seminormal crystal, `εᵢ` and `φᵢ`
  equal the lengths of the raising and lowering strings.
* `TauCeti.KashiwaraCrystal.isSeminormal_iff_string_length`: characterization of seminormality by
  string lengths.
* `TauCeti.KashiwaraCrystal.not_isSeminormal_ofWeight`,
  `TauCeti.KashiwaraCrystal.not_isSeminormal_elementary`,
  `TauCeti.KashiwaraCrystal.isSeminormal_rankOneString`: seminormality (or failure thereof) for
  `T_λ`, `Bᵢ`, and `B(n)`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2, Examples 7.3–7.4.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y} {B : Type*}

/-! ### Seminormal crystals -/

/-- A crystal is **seminormal** (Banff §7.2) when `ε i x` and `φ i x` are nonnegative integers
equal to the exact lengths of the raising and lowering strings through `x`, equivalently when
`0 ≤ ε i x`, `0 ≤ φ i x`, `ε i x = 0 ↔ e i x = none`, and `φ i x = 0 ↔ f i x = none`. -/
structure IsSeminormal (c : KashiwaraCrystal D B) : Prop where
  /-- Raising string lengths are nonnegative integers. -/
  ε_nonneg (i : ι) (x : B) : 0 ≤ c.ε i x
  /-- Lowering string lengths are nonnegative integers. -/
  φ_nonneg (i : ι) (x : B) : 0 ≤ c.φ i x
  /-- Raising vanishes exactly where `ε i = 0`. -/
  ε_eq_zero_iff (i : ι) (x : B) : c.ε i x = 0 ↔ c.e i x = none
  /-- Lowering vanishes exactly where `φ i = 0`. -/
  φ_eq_zero_iff (i : ι) (x : B) : c.φ i x = 0 ↔ c.f i x = none

namespace IsSeminormal

variable {c : KashiwaraCrystal D B} (hc : c.IsSeminormal)

include hc in
/-- The dual of a seminormal crystal is seminormal. -/
theorem dual : c.dual.IsSeminormal where
  ε_nonneg i x := by simpa using hc.φ_nonneg i x
  φ_nonneg i x := by simpa using hc.ε_nonneg i x
  ε_eq_zero_iff i x := by simpa using hc.φ_eq_zero_iff i x
  φ_eq_zero_iff i x := by simpa using hc.ε_eq_zero_iff i x

include hc in
theorem ε_ne_bot (i : ι) (x : B) : c.ε i x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (by simp) (hc.ε_nonneg i x)

include hc in
theorem φ_ne_bot (i : ι) (x : B) : c.φ i x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (by simp) (hc.φ_nonneg i x)

include hc in
/-- In a seminormal crystal, `ε i x` is a natural number. -/
theorem exists_nat_ε (i : ι) (x : B) : ∃ n : ℕ, c.ε i x = (n : ℤ) := by
  have hne := hc.ε_ne_bot i x
  have hle := hc.ε_nonneg i x
  cases hε : c.ε i x with
  | bot => exact (hne hε).elim
  | coe a =>
    rw [hε] at hle
    exact ⟨a.toNat, by rw [Int.ofNat_toNat, max_eq_left (WithBot.coe_le_coe.mp hle)]⟩

include hc in
/-- In a seminormal crystal, `φ i x` is a natural number. -/
theorem exists_nat_φ (i : ι) (x : B) : ∃ n : ℕ, c.φ i x = (n : ℤ) := by
  simpa using hc.dual.exists_nat_ε i x

include hc in
/-- In a seminormal crystal, `e i ^ n x` is defined exactly when `n ≤ ε i x`. -/
theorem isSome_eIter_iff (i : ι) (n : ℕ) (x : B) :
    (c.eIter i n x).isSome ↔ ((n : ℤ) : WithBot ℤ) ≤ c.ε i x := by
  induction n generalizing x with
  | zero => simpa using hc.ε_nonneg i x
  | succ n ih =>
    rw [eIter_succ]
    cases he : c.e i x with
    | none =>
      have h0 : c.ε i x = 0 := (hc.ε_eq_zero_iff i x).mpr he
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, h0, false_iff, not_le]
      norm_cast
      omega
    | some z =>
      rw [Option.bind_some, ih, ← c.ε_of_e_eq_some he]
      have h1 : (((n + 1 : ℕ) : ℤ) : WithBot ℤ) = ((n : ℤ) : WithBot ℤ) + 1 := by norm_cast
      rw [h1, WithBot.add_le_add_iff_right WithBot.one_ne_bot]

include hc in
/-- In a seminormal crystal, `e i ^ n x = none` if and only if `ε i x < n`. -/
theorem eIter_eq_none_iff (i : ι) (n : ℕ) (x : B) :
    c.eIter i n x = none ↔ c.ε i x < ((n : ℤ) : WithBot ℤ) := by
  rw [← Option.not_isSome_iff_eq_none, hc.isSome_eIter_iff, not_le]

include hc in
/-- In a seminormal crystal, `f i ^ n x` is defined exactly when `n ≤ φ i x`. -/
theorem isSome_fIter_iff (i : ι) (n : ℕ) (x : B) :
    (c.fIter i n x).isSome ↔ ((n : ℤ) : WithBot ℤ) ≤ c.φ i x := by
  simpa using hc.dual.isSome_eIter_iff i n x

include hc in
/-- In a seminormal crystal, `f i ^ n x = none` if and only if `φ i x < n`. -/
theorem fIter_eq_none_iff (i : ι) (n : ℕ) (x : B) :
    c.fIter i n x = none ↔ c.φ i x < ((n : ℤ) : WithBot ℤ) := by
  rw [← Option.not_isSome_iff_eq_none, hc.isSome_fIter_iff, not_le]

end IsSeminormal

@[simp]
theorem isSeminormal_dual_iff (c : KashiwaraCrystal D B) :
    c.dual.IsSeminormal ↔ c.IsSeminormal :=
  ⟨fun h0 => c.dual_dual ▸ h0.dual, fun h0 => h0.dual⟩

private lemma ε_nonneg_and_eq_zero_iff_of_string_length (c : KashiwaraCrystal D B)
    {i : ι} {x : B} (h : ∃ n : ℕ, c.ε i x = (n : ℤ) ∧ ∀ k : ℕ, (c.eIter i k x).isSome ↔ k ≤ n) :
    0 ≤ c.ε i x ∧ (c.ε i x = 0 ↔ c.e i x = none) := by
  obtain ⟨n, hn, hk⟩ := h
  refine ⟨by rw [hn]; norm_cast; omega, ?_⟩
  have h1 := hk 1
  rw [eIter_one, Option.isSome_iff_ne_none, ← not_iff_not, not_ne_iff] at h1
  rw [hn, h1]
  norm_cast
  omega

/-- A crystal is seminormal if and only if `ε i x` and `φ i x` are natural numbers equal to the
exact lengths of the `e i`- and `f i`-strings through `x`. -/
theorem isSeminormal_iff_string_length (c : KashiwaraCrystal D B) :
    c.IsSeminormal ↔
      ∀ i x, (∃ n : ℕ, c.ε i x = (n : ℤ) ∧ ∀ k : ℕ, (c.eIter i k x).isSome ↔ k ≤ n) ∧
        (∃ m : ℕ, c.φ i x = (m : ℤ) ∧ ∀ k : ℕ, (c.fIter i k x).isSome ↔ k ≤ m) := by
  constructor
  · intro hc i x
    obtain ⟨n, hn⟩ := hc.exists_nat_ε i x
    obtain ⟨m, hm⟩ := hc.exists_nat_φ i x
    refine ⟨⟨n, hn, fun k => ?_⟩, ⟨m, hm, fun k => ?_⟩⟩
    · rw [hc.isSome_eIter_iff, hn]
      norm_cast
    · rw [hc.isSome_fIter_iff, hm]
      norm_cast
  · intro hstr
    have hε (i : ι) (x : B) := c.ε_nonneg_and_eq_zero_iff_of_string_length (hstr i x).1
    have hφ (i : ι) (x : B) : 0 ≤ c.φ i x ∧ (c.φ i x = 0 ↔ c.f i x = none) := by
      simpa using c.dual.ε_nonneg_and_eq_zero_iff_of_string_length (i := i) (x := x)
        (by simpa using (hstr i x).2)
    exact ⟨fun i x => (hε i x).1, fun i x => (hφ i x).1,
      fun i x => (hε i x).2, fun i x => (hφ i x).2⟩

/-! ### Examples -/

/-- Over a nonempty index set, the weight-shift crystal `T_λ` (`ofWeight`) is not seminormal. -/
theorem not_isSeminormal_ofWeight [Nonempty ι] (D : CartanDatum ι X Y) (μ : X) :
    ¬ (ofWeight D μ).IsSeminormal := by
  intro hs
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hs.ε_ne_bot i () (ofWeight_ε D μ i ())

/-- The elementary crystal `Bᵢ` is not seminormal. -/
theorem not_isSeminormal_elementary [DecidableEq ι] (D : CartanDatum ι X Y) (i : ι) :
    ¬ (elementary D i).IsSeminormal := by
  intro hs
  have h1 := hs.ε_nonneg i 1
  simp only [elementary_ε_self] at h1
  norm_cast at h1

/-- The rank-one string crystal `B(n)` is seminormal. -/
theorem isSeminormal_rankOneString [Unique ι] (D : CartanDatum ι X Y) (n : ℕ) (lam : X)
    (hlam : D.pairing lam (D.coroot default) = n) :
    (rankOneString D n lam hlam).IsSeminormal := by
  refine ⟨fun _ k => by simp only [rankOneString_ε]; norm_cast; omega,
    fun _ k => by simp only [rankOneString_φ]; norm_cast; omega, fun _ k => ?_, fun _ k => ?_⟩
  · simp only [rankOneString_ε, rankOneString_e]
    split_ifs with hk
    · simp only [iff_false]
      intro h0
      norm_cast at h0
      simp [h0] at hk
    · simp only [iff_true]
      have hk0 : (k : ℕ) = 0 := by omega
      simp [hk0]
  · simp only [rankOneString_φ, rankOneString_f]
    split_ifs with hk
    · simp only [iff_false]
      norm_cast
      omega
    · simp only [iff_true]
      have hkn : n - (k : ℕ) = 0 := by omega
      simp [hkn]

end KashiwaraCrystal

end TauCeti
