/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# The equation `c - u σ(c) = w` over a `p`-adically complete ring

Let `T` be a `p`-adically complete ring, `σ` a ring endomorphism of `T` and `u ∈ p T`. Then
`c ↦ c - u σ(c)` is a bijection of `T`, because it is `1 - p W` for an additive endomorphism `W`.
The same holds after inverting `p`. For `σ` a Frobenius these are the contracting linear Frobenius
equations of `p`-adic Hodge theory.

## Main results

* `IsAdicComplete.existsUnique_sub_mul_map_eq`: the statement over `T`.
* `IsAdicComplete.existsUnique_sub_mul_awayNatCastMap_eq`: the statement over `T[1/p]`.

## Provenance

The statement over `T` generalizes `New.Period.Amax.existsUnique_sub_mul_frobEnd_eq` in
`src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
-/

public section

variable (p : ℕ) {T : Type*} [CommRing T] [IsAdicComplete (Ideal.span {(p : T)}) T] (σ : T →+* T)
  {u : T} (hu : (p : T) ∣ u)

include hu

/-- Let `T` be a `p`-adically complete ring, `σ` a ring endomorphism of `T` and `p ∣ u`. Then the
equation `c - u σ(c) = w` has exactly one solution for every `w`. -/
theorem IsAdicComplete.existsUnique_sub_mul_map_eq (w : T) : ∃! c, c - u * σ c = w := by
  obtain ⟨d, rfl⟩ := hu
  have hT : IsAdicComplete (Ideal.span {(p : ℤ)}) T :=
    (IsAdicComplete.span_natCast_iff (S := T) p).mpr inferInstance
  let W : Module.End ℤ T := ((AddMonoidHom.mulLeft d).comp σ.toAddMonoidHom).toIntLinearMap
  have h := (TauCeti.IsDerivedComplete.of_isAdicComplete.bijective_one_sub_smul
    (Ideal.mem_span_singleton_self (p : ℤ)) W).existsUnique w
  simpa [W, mul_assoc] using h

local notation "Tₚ" => Localization.Away (p : T)
local notation "ι" => algebraMap T Tₚ
local notation "σₚ" => Localization.awayNatCastMap p σ

/-- Let `T` be a `p`-adically complete ring, `σ` a ring endomorphism of `T` and `p ∣ u`. Then the
equation `c - u σ(c) = w` has exactly one solution in `T[1/p]` for every `w ∈ T[1/p]`. -/
theorem IsAdicComplete.existsUnique_sub_mul_awayNatCastMap_eq (w : Localization.Away (p : T)) :
    ∃! c, c - algebraMap T (Localization.Away (p : T)) u * Localization.awayNatCastMap p σ c =
      w := by
  have hp (n : ℕ) : IsUnit ((p : Tₚ) ^ n) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := Tₚ) (p : T)).pow n
  -- a solution over `T` for a multiple `w₀ = p ^ n w` gives one for `w`
  obtain ⟨n, w₀, hw⟩ := IsLocalization.Away.surj (p : T) w
  obtain ⟨c₀, hc₀, -⟩ := IsAdicComplete.existsUnique_sub_mul_map_eq p σ hu w₀
  obtain ⟨c, hc⟩ := (hp n).dvd (a := ι c₀)
  have hc₁ := congrArg ι hc₀
  have hc₂ := congrArg σₚ hc
  simp only [map_mul, map_sub, map_pow, map_natCast, Localization.awayNatCastMap_algebraMap]
    at hc₁ hc₂ hw
  have hcw : c - ι u * σₚ c = w :=
    (hp n).mul_left_cancel (by linear_combination hc₁ - hw - hc + ι u * hc₂)
  refine ⟨c, hcw, fun d hd ↦ ?_⟩
  -- the difference of two solutions satisfies `x = u σ(x)`, and so does a multiple `a ∈ T`
  have hx : d - c = ι u * σₚ (d - c) := by
    rw [map_sub]
    linear_combination hd - hcw
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (p : T) (d - c)
  have ha₁ := congrArg σₚ ha
  simp only [map_mul, map_pow, map_natCast, Localization.awayNatCastMap_algebraMap] at ha ha₁
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (p : T)) Tₚ
    (x := a) (y := u * σ a)).mp (by
      rw [map_mul]
      linear_combination -ha + (p : Tₚ) ^ m * hx + ι u * ha₁)
  have h0 : (p : T) ^ k * a = 0 :=
    (IsAdicComplete.existsUnique_sub_mul_map_eq p σ hu 0).unique
      (by simp only [map_mul, map_pow, map_natCast]; linear_combination hk) (by simp)
  have h1 := congrArg ι h0
  simp only [map_mul, map_pow, map_natCast, map_zero] at h1
  refine sub_eq_zero.mp ((hp (k + m)).mul_left_cancel ?_)
  linear_combination h1 + (p : Tₚ) ^ k * ha
