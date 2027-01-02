/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Height.Ideal
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Formal group laws of exact height

Let `F` be a formal group law over a commutative ring `R` and `p` a prime. Over a field of
characteristic `p` the height of `F` is a number or `⊤`, but over a general ring it may jump
between the points of `Spec R`. The law has **exact height `n`** (`FormalGroup.HasExactHeight`) if
it has height `n` in the strongest sense: the height ideal `I_n(F)` is zero and `I_(n+1)(F)` is the
unit ideal.
For commutative `F` this says that the coefficients `p = v₀, v₁, …, v_(n-1)` of
`X, X^p, …, X^(p^(n-1))` in the `p`-series `[p]_F` vanish and that the coefficient `v_n` of
`X^(pⁿ)` is a unit (`FormalGroup.hasExactHeight_iff_coeff`), so that `[p]_F(X) = v_n X^(pⁿ) + ⋯`.

Exact height is stable under base change and invariant under isomorphism. For `n ≠ 0`, commutative
formal group laws of exact height `n` at `p` over a strictly henselian local ring are isomorphic,
see `FormalGroup.HasExactHeight.nonempty_formalGroupIso_iff` in
`TauCeti.RingTheory.FormalGroup.Height.Classification`.

## Main definitions

* `FormalGroup.HasExactHeight`: the formal group law `F` has exact height `n` at `p`.

## Main results

* `FormalGroup.hasExactHeight_iff_coeff`: the description by the coefficients `v₀, …, v_n`.
* `FormalGroup.HasExactHeight.map`, `TauCeti.FormalGroupIso.hasExactHeight_iff`,
  `FormalGroup.hasExactHeight_smul`: base change and invariance under isomorphism and change of
  coordinate.
* `FormalGroup.hasExactHeight_iff_height_eq`: over a field, exact height `n` means height `n`.
* `FormalGroup.hasExactHeight_iff_heightIdeal_eq_bot_and_height_map_residue_eq`: over a local ring,
  `F` has exact height `n` exactly when `I_n(F) = 0` and the reduction of `F` to the residue field
  has height `n`.
* `FormalGroup.hasExactHeight_map_mk_heightIdeal_iff`: the base change of `F` to `R ⧸ I_n(F)` has
  exact height `n` exactly when `I_(n+1)(F)` is the unit ideal.

## References

* J. Lurie, *Chromatic Homotopy Theory* (Harvard lecture notes, 2010), Lecture 13.
-/

public section

open IsLocalRing

namespace FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S] {F : FormalGroup R} {p n : ℕ}

/-- The formal group law `F` has **exact height `n`** at `p` if its height ideal `I_n(F)` is zero
and `I_(n+1)(F)` is the unit ideal. For commutative `F` and prime `p` this means that the
coefficients of `X^(pⁱ)` in `[p]_F`, for `i < n`, vanish and that of `X^(pⁿ)` is a unit, see
`FormalGroup.hasExactHeight_iff_coeff`. -/
@[mk_iff hasExactHeight_iff_heightIdeal]
structure HasExactHeight (F : FormalGroup R) (p n : ℕ) : Prop where
  /-- The height ideal `I_n(F)` vanishes. -/
  heightIdeal_eq_bot : F.heightIdeal p n = ⊥
  /-- The height ideal `I_(n+1)(F)` is the unit ideal. -/
  heightIdeal_succ_eq_top : F.heightIdeal p (n + 1) = ⊤

namespace HasExactHeight

/-- The `p`-series of a formal group law of exact height `n` vanishes to order `pⁿ`. -/
theorem le_order_nsmulSeries (hF : F.HasExactHeight p n) :
    ((p ^ n : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order :=
  heightIdeal_eq_bot_iff.mp hF.heightIdeal_eq_bot

/-- The coefficients below degree `pⁿ` of the `p`-series of a formal group law of exact height `n`
vanish. -/
theorem coeff_nsmulSeries_eq_zero (hF : F.HasExactHeight p n) {k : ℕ} (hk : k < p ^ n) :
    PowerSeries.coeff k (F.nsmulSeries p) = 0 :=
  PowerSeries.coeff_of_lt_order k (hF.le_order_nsmulSeries.trans_lt' (by exact_mod_cast hk))

/-- For a commutative formal group law of exact height `n`, the coefficient `v_n` of `X^(pⁿ)` in
`[p]_F` is a unit. -/
theorem isUnit_coeff_nsmulSeries [F.IsComm] (hF : F.HasExactHeight p n) (hp : p.Prime) :
    IsUnit (PowerSeries.coeff (p ^ n) (F.nsmulSeries p)) := by
  have h := hF.heightIdeal_succ_eq_top
  rwa [F.heightIdeal_succ hp, hF.heightIdeal_eq_bot, bot_sup_eq,
    Ideal.span_singleton_eq_top] at h

/-- If a formal group law over `R` has exact height `n ≠ 0` at `p`, then `p = 0` in `R`. -/
theorem natCast_eq_zero (hF : F.HasExactHeight p n) (hn : n ≠ 0) : (p : R) = 0 := by
  obtain hp | rfl | hp := lt_trichotomy p 1
  · simp [Nat.lt_one_iff.mp hp]
  · -- `I_n(F)` and `I_(n+1)(F)` agree for `p = 1`, so `R` is the zero ring
    have h : F.heightIdeal 1 n = F.heightIdeal 1 (n + 1) := by simp only [heightIdeal_def, one_pow]
    rw [hF.heightIdeal_eq_bot, hF.heightIdeal_succ_eq_top] at h
    simpa using (h ▸ Submodule.mem_top : (1 : R) ∈ (⊥ : Ideal R))
  · simpa using hF.coeff_nsmulSeries_eq_zero (Nat.one_lt_pow hn hp)

/-- Exact height is stable under base change. -/
theorem map (hF : F.HasExactHeight p n) (φ : R →+* S) : (F.map φ).HasExactHeight p n where
  heightIdeal_eq_bot := by rw [← map_heightIdeal, hF.heightIdeal_eq_bot, Ideal.map_bot]
  heightIdeal_succ_eq_top := by rw [← map_heightIdeal, hF.heightIdeal_succ_eq_top, Ideal.map_top]

/-- Over a nontrivial ring, a formal group law has at most one exact height. -/
theorem unique [Nontrivial R] {m : ℕ} (hm : F.HasExactHeight p m) (hn : F.HasExactHeight p n) :
    m = n := by
  have key {a b : ℕ} (ha : F.HasExactHeight p a) (hb : F.HasExactHeight p b) : b ≤ a := by
    by_contra! hab
    exact bot_ne_top (α := Ideal R) <| (top_le_iff.mp <| ha.heightIdeal_succ_eq_top.ge.trans <|
      (heightIdeal_mono hab).trans hb.heightIdeal_eq_bot.le)
  exact le_antisymm (key hn hm) (key hm hn)

end HasExactHeight

/-- **Exact height by coefficients.** For a prime `p`, a commutative formal group law has exact
height `n` exactly when the coefficients `v_i` of `X^(pⁱ)` in `[p]_F` vanish for `i < n` and `v_n`
is a unit. -/
theorem hasExactHeight_iff_coeff [F.IsComm] (hp : p.Prime) :
    F.HasExactHeight p n ↔ (∀ i < n, PowerSeries.coeff (p ^ i) (F.nsmulSeries p) = 0) ∧
      IsUnit (PowerSeries.coeff (p ^ n) (F.nsmulSeries p)) := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ h.coeff_nsmulSeries_eq_zero (Nat.pow_lt_pow_right hp.one_lt hi),
    h.isUnit_coeff_nsmulSeries hp⟩, fun ⟨h₀, hu⟩ ↦ ?_⟩
  have hbot : F.heightIdeal p n = ⊥ := by
    rw [F.heightIdeal_eq_span hp, Ideal.span_eq_bot]
    rintro _ ⟨i, hi, rfl⟩
    exact h₀ i hi
  exact ⟨hbot, by rw [F.heightIdeal_succ hp, hbot, bot_sup_eq, Ideal.span_singleton_eq_top.mpr hu]⟩

/-- The base change of `F` to `R ⧸ I_n(F)` has exact height `n` exactly when `I_(n+1)(F)` is the
unit ideal. -/
theorem hasExactHeight_map_mk_heightIdeal_iff :
    (F.map (Ideal.Quotient.mk (F.heightIdeal p n))).HasExactHeight p n ↔
      F.heightIdeal p (n + 1) = ⊤ := by
  rw [hasExactHeight_iff_heightIdeal, ← map_heightIdeal, ← map_heightIdeal,
    Ideal.map_quotient_self, and_iff_right rfl, Ideal.map_mk_eq_top_iff,
    sup_eq_left.mpr (heightIdeal_mono n.le_succ)]

/-- Over a field, a formal group law has exact height `n` exactly when it has height `n`: both say
that the order of `[p]_F` lies in the interval from `pⁿ` to `p^(n+1)`, excluding the right end. -/
theorem hasExactHeight_iff_height_eq {K : Type*} [Field K] {F : FormalGroup K} (hp : p ≠ 1) :
    F.HasExactHeight p n ↔ F.height p = n := by
  have htop : F.heightIdeal p (n + 1) = ⊤ ↔ ¬ F.heightIdeal p (n + 1) = ⊥ :=
    ⟨fun h hb ↦ bot_ne_top (hb.symm.trans h), (Ideal.eq_bot_or_top _).resolve_left⟩
  rw [hasExactHeight_iff_heightIdeal, htop, heightIdeal_eq_bot_iff, heightIdeal_eq_bot_iff, not_le,
    height_eq_log_order_nsmulSeries]
  have h₀ := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr (F.constantCoeff_nsmulSeries p)
  cases hm : (F.nsmulSeries p).order with
  | top =>
    rw [ENat.map_top]
    exact iff_of_false (fun h ↦ not_top_lt h.2) (ENat.natCast_ne_top n).symm
  | coe m =>
    have hp₀ : p ≠ 0 := by rintro rfl; simp at hm
    have hm₀ : m ≠ 0 := by rintro rfl; exact h₀ hm
    rw [ENat.map_natCast, Nat.cast_le, Nat.cast_lt, ← Nat.log_eq_iff (.inr ⟨by omega, hm₀⟩)]
    exact Nat.cast_inj.symm

/-- **Exact height over a local ring.** Over a local ring, a formal group law `F` has exact height
`n` exactly when `I_n(F) = 0` and the reduction of `F` to the residue field has height `n`. -/
theorem hasExactHeight_iff_heightIdeal_eq_bot_and_height_map_residue_eq [IsLocalRing R]
    (hp : p ≠ 1) :
    F.HasExactHeight p n ↔ F.heightIdeal p n = ⊥ ∧ (F.map (residue R)).height p = n := by
  rw [← hasExactHeight_iff_height_eq hp]
  refine ⟨fun h ↦ ⟨h.heightIdeal_eq_bot, h.map _⟩, fun ⟨h₀, h⟩ ↦ ⟨h₀, ?_⟩⟩
  by_contra hne
  refine top_ne_bot (α := Ideal (ResidueField R)) ?_
  rw [← h.heightIdeal_succ_eq_top, ← map_heightIdeal, Ideal.map_eq_bot_iff_le_ker, ker_residue]
  exact le_maximalIdeal hne

/-- The multiplicative formal group law has exact height one over every ring of prime
characteristic `p`. -/
@[simp]
theorem hasExactHeight_𝔾ₘ [Fact p.Prime] [CharP R p] : (𝔾ₘ : FormalGroup R).HasExactHeight p 1 where
  heightIdeal_eq_bot := by
    rw [heightIdeal_one _ Fact.out, CharP.cast_eq_zero, Ideal.span_singleton_eq_bot]
  heightIdeal_succ_eq_top := heightIdeal_𝔾ₘ_eq_top (Fact.out : p.Prime).one_lt le_rfl

end FormalGroup

/-- Isomorphic formal group laws have the same exact heights. -/
theorem TauCeti.FormalGroupIso.hasExactHeight_iff {R : Type*} [CommRing R] {F G : FormalGroup R}
    (e : FormalGroupIso F G) {p n : ℕ} : F.HasExactHeight p n ↔ G.HasExactHeight p n := by
  simp only [FormalGroup.hasExactHeight_iff_heightIdeal, e.heightIdeal_eq]

/-- Exact height is unchanged by a change of coordinate `φ • F`. -/
@[simp]
theorem FormalGroup.hasExactHeight_smul {R : Type*} [CommRing R] (φ : TauCeti.FormalCoordinate R)
    (F : FormalGroup R) {p n : ℕ} : (φ • F).HasExactHeight p n ↔ F.HasExactHeight p n :=
  (smulIso φ F).hasExactHeight_iff.symm
