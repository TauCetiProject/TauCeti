/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Int.WithZero
public import TauCeti.RingTheory.Valuation.Discrete.Order

/-!
# Tamely ramified characters of discrete-valued fields

Let `v : Valuation K (WithZero (Multiplicative ℤ))` be a discrete valuation on a field `K`, and
let `ξ : ι → Kˣ →* H` be a family of characters killing `d`-th powers of units (`v y = 1`).
We record three structural consequences used in base-change induction for local-global
compatibility:

* given an element `ϖ : Kˣ` with `v ϖ = WithZero.exp (-1 : ℤ)` and `d > 0`, the norms
  `‖(ξ i x : E)‖` at an element `x : Kˣ` of valuation `WithZero.exp (-k : ℤ)` equal
  `‖(ξ i ϖ : E)‖ ^ k`, preserving antitonicity;
* the `(k * d)`-th powers of `Kˣ` lie in the preimage of `Subgroup.zpowers (Φ x)` under
  `Φ = (v.powChar (Multiplicative.ofAdd (1 : ℤ))).prod (MonoidHom.pi ξ)`;
* given an element `ϖ : Kˣ` with `v ϖ = WithZero.exp (-1 : ℤ)`, if `Φ y ∈ Subgroup.zpowers (Φ x)`
  for every `y : Kˣ` where `v x = WithZero.exp (-k : ℤ)`, then `k = 1` and every `ξ i` is
  unramified.

## Main results

* `Valuation.norm_apply_eq_pow_of_unit_pow_eq_one`, `Valuation.antitone_norm_of_unit_pow_eq_one`:
  norm scaling and preservation of antitonicity at elements of valuation `exp (-k)`.
* `Valuation.powMonoidHom_range_le_comap_zpowers`: containment of `(k * d)`-th powers in the
  preimage of `Subgroup.zpowers (Φ x)`.
* `Valuation.eq_one_and_unramified_of_forall_mem_zpowers`: index-one characterization forcing
  `k = 1` and unramifiedness of every `ξ i`.

## Provenance

Adapted and generalized from `IsIwahoriEigen.antitone_norm`,
`IsIwahoriEigen.finiteIndex_comap_zpowers`, and `IsIwahoriEigen.order_eq_one_and_unramified` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Valuation

variable {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))

/-- If a character `ξ : Kˣ →* Eˣ` into a normed division ring kills `d`-th powers of units
(`d > 0`), then for any `ϖ : Kˣ` with `v ϖ = exp (-1)` and any `x : Kˣ` with `v x = exp (-k)`,
`‖(ξ x : E)‖ = ‖(ξ ϖ : E)‖ ^ k`. -/
theorem norm_apply_eq_pow_of_unit_pow_eq_one {E : Type*} [NormedDivisionRing E]
    {ξ : Kˣ →* Eˣ} {d : ℕ} (hd : 0 < d)
    (htame : ∀ y : Kˣ, v (y : K) = 1 → ξ (y ^ d) = 1)
    {ϖ x : Kˣ} {k : ℕ} (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ))
    (hx : v (x : K) = WithZero.exp (-k : ℤ)) :
    ‖(ξ x : E)‖ = ‖(ξ ϖ : E)‖ ^ k := by
  have hunit : v ((x / ϖ ^ k : Kˣ) : K) = 1 := by
    simp [Units.val_div_eq_div_val, hx, hϖ, ← WithZero.exp_nsmul]
  have hkilled : ξ ((x / ϖ ^ k) ^ d) = 1 := htame _ hunit
  have hpow : (ξ x : E) ^ d = ((ξ ϖ : E) ^ k) ^ d := by
    have h1 : ξ x ^ d / (ξ ϖ ^ k) ^ d = 1 := by
      simpa [div_pow, map_pow, map_div] using hkilled
    exact congrArg Units.val (div_eq_one.mp h1)
  have hnorm : ‖(ξ x : E)‖ ^ d = (‖(ξ ϖ : E)‖ ^ k) ^ d := by
    rw [← norm_pow, hpow, norm_pow, norm_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) hd.ne').mp hnorm

/-- Antitonicity of `i ↦ ‖(ξ i ϖ : E)‖` passes to `i ↦ ‖(ξ i x : E)‖` for every `x : Kˣ` with
`v x = exp (-k)` when `v ϖ = exp (-1)` and each `ξ i` kills `d`-th powers of units (`d > 0`). -/
theorem antitone_norm_of_unit_pow_eq_one {ι E : Type*} [Preorder ι] [NormedDivisionRing E]
    {ξ : ι → Kˣ →* Eˣ} {d : ℕ} (hd : 0 < d)
    (htame : ∀ y : Kˣ, v (y : K) = 1 → ∀ i : ι, ξ i (y ^ d) = 1)
    {ϖ x : Kˣ} {k : ℕ} (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ))
    (hx : v (x : K) = WithZero.exp (-k : ℤ))
    (hanti : Antitone fun i : ι ↦ ‖(ξ i ϖ : E)‖) :
    Antitone fun i : ι ↦ ‖(ξ i x : E)‖ := by
  intro i j hij
  dsimp only
  rw [v.norm_apply_eq_pow_of_unit_pow_eq_one hd (fun y hy ↦ htame y hy i) hϖ hx,
    v.norm_apply_eq_pow_of_unit_pow_eq_one hd (fun y hy ↦ htame y hy j) hϖ hx]
  exact pow_le_pow_left₀ (norm_nonneg _) (hanti hij) k

/-- If every `ξ i` kills `d`-th powers of units and `v x = exp (-k)`, then the `(k * d)`-th power
subgroup of `Kˣ` is contained in the preimage of `Subgroup.zpowers (Φ x)` under
`Φ = (v.powChar (Multiplicative.ofAdd (1 : ℤ))).prod (MonoidHom.pi ξ)`. -/
theorem powMonoidHom_range_le_comap_zpowers {ι H : Type*} [Group H]
    {ξ : ι → Kˣ →* H} {d k : ℕ}
    (htame : ∀ y : Kˣ, v (y : K) = 1 → ∀ i : ι, ξ i (y ^ d) = 1)
    {x : Kˣ} (hx : v (x : K) = WithZero.exp (-k : ℤ)) :
    (powMonoidHom (α := Kˣ) (k * d)).range ≤
      (Subgroup.zpowers
        (((v.powChar (Multiplicative.ofAdd (1 : ℤ))).prod (MonoidHom.pi ξ)) x)).comap
        ((v.powChar (Multiplicative.ofAdd (1 : ℤ))).prod (MonoidHom.pi ξ)) := by
  rintro _ ⟨y, rfl⟩
  set m : ℤ := WithZero.log (v (y : K))
  refine ⟨-m * d, ?_⟩
  have hy0 : v (y : K) ≠ 0 := v.ne_zero_of_unit y
  have hy_exp : v (y : K) = WithZero.exp m := (WithZero.exp_log hy0).symm
  have hunit : v ((x ^ m * y ^ k : Kˣ) : K) = 1 := by
    simp [hx, hy_exp, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, mul_comm]
  dsimp only
  rw [powMonoidHom_apply, ← map_zpow, MonoidHom.prod_apply, MonoidHom.prod_apply]
  apply Prod.ext
  · apply Multiplicative.toAdd.injective
    simp only [map_zpow, map_pow, powChar_apply, hx, WithZero.log_exp, toAdd_zpow, toAdd_pow,
      toAdd_ofAdd, zsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_mul, Int.cast_id, m]
    ring
  · ext i
    have hkill : ξ i x ^ (m * d) * ξ i y ^ (k * d) = 1 := by
      have h := htame _ hunit i
      rw [mul_pow] at h
      simpa [← zpow_natCast, ← _root_.zpow_mul, ← pow_mul] using h
    simpa [map_zpow, map_pow, neg_mul, zpow_neg, inv_eq_iff_mul_eq_one] using hkill

/-- If `v ϖ = exp (-1)`, `v x = exp (-k)`, and `Φ y ∈ Subgroup.zpowers (Φ x)` for every `y : Kˣ`,
where `Φ = (v.powChar (Multiplicative.ofAdd (1 : ℤ))).prod (MonoidHom.pi ξ)`, then `k = 1` and
every `ξ i` is unramified. -/
theorem eq_one_and_unramified_of_forall_mem_zpowers {ι H : Type*} [Group H]
    {ξ : ι → Kˣ →* H} {ϖ x : Kˣ} {k : ℕ}
    (hϖ : v (ϖ : K) = WithZero.exp (-1 : ℤ)) (hx : v (x : K) = WithZero.exp (-k : ℤ))
    (hgen : ∀ y : Kˣ,
      ((v.powChar (Multiplicative.ofAdd (1 : ℤ))).prod (MonoidHom.pi ξ)) y ∈
        Subgroup.zpowers
          (((v.powChar (Multiplicative.ofAdd (1 : ℤ))).prod (MonoidHom.pi ξ)) x)) :
    k = 1 ∧ ∀ y : Kˣ, v (y : K) = 1 → ∀ i : ι, ξ i y = 1 := by
  have hpow (y : Kˣ) :
      ∃ a : ℤ, -(a * (k : ℤ)) = WithZero.log (v (y : K)) ∧ ∀ i : ι, ξ i x ^ a = ξ i y := by
    obtain ⟨a, ha⟩ := hgen y
    refine ⟨a, ?_, fun i ↦ ?_⟩
    · have h1 := congrArg (Multiplicative.toAdd ∘ Prod.fst) ha
      simpa [MonoidHom.prod_apply, powChar_apply, hx, zsmul_eq_mul] using h1
    · exact congrFun (congrArg Prod.snd ha) i
  have hk : k = 1 := by
    obtain ⟨a, ha, -⟩ := hpow ϖ
    rw [hϖ, WithZero.log_exp] at ha
    have hmul : a * (k : ℤ) = 1 := by linarith
    exact_mod_cast Int.eq_one_of_mul_eq_one_left (Int.natCast_nonneg k) hmul
  refine ⟨hk, fun y hy i ↦ ?_⟩
  obtain ⟨a, ha, hξ⟩ := hpow y
  have ha0 : a = 0 := by
    rw [hk, hy, WithZero.log_one] at ha
    simpa using ha
  simpa [ha0] using (hξ i).symm

end Valuation
