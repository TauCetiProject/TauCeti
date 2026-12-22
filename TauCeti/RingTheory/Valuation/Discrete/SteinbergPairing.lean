/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.SteinbergPairing
public import TauCeti.RingTheory.Valuation.Discrete.Order

/-!
# Steinberg pairings and discrete valuations

Let `K` be a field with a family of `ℤᵐ⁰`-valued valuations `v i`, for instance those of the primes
of height one of a Noetherian domain that is regular in codimension one. Reciprocity laws for
symbols say that some Steinberg pairing on `K` (`TauCeti.IsSteinbergPairing`), a sum over all `i` of
local terms, vanishes. They are easier to check on pairs `x`, `y` without common zeros and poles,
where the local symbols are powers of residues.

This file proves that this case suffices: a Steinberg pairing that vanishes on all pairs without
common zeros and poles vanishes, provided that every element has finitely many zeros and poles, and
that there are elements without poles having a simple zero at one prescribed `v i` and no zero at
finitely many others.

The point is to treat two elements `π` and `s` without poles that share only a simple zero at `v i`.
Then `π / s` has no zero or pole at `v i`, and `1 - π / s = (s - π) / s`, so that the Steinberg
relation gives `c (π / s) s = c (π / s) (s - π)`. The elements `π / s` and `s - π` have no common
zeros and poles, so this vanishes, and `c π s = c s s = c s (-1)` vanishes as well.

## Main results

* `TauCeti.IsSteinbergPairing.eq_zero_of_forall_ord_eq_zero_or_ord_eq_zero`: a Steinberg pairing
  that vanishes on the pairs without common zeros and poles is zero.
-/

public section

open scoped WithZero

namespace TauCeti.IsSteinbergPairing

variable {K A ι : Type*} [Field K] [AddCommGroup A] {v : ι → Valuation K ℤᵐ⁰} {c : Kˣ → Kˣ → A}

/-- The pairing vanishes on two elements without poles whose only common zero is a simple zero of
both. -/
private theorem eq_zero_of_ord_eq_one (hc : IsSteinbergPairing c)
    (hd : ∀ x y : Kˣ, (∀ i, (v i).ord (x : K) = 0 ∨ (v i).ord (y : K) = 0) → c x y = 0)
    {i : ι} {π s : Kˣ} (hπ₀ : ∀ j, 0 ≤ (v j).ord (π : K)) (hs₀ : ∀ j, 0 ≤ (v j).ord (s : K))
    (hπ : (v i).ord (π : K) = 1) (hs : (v i).ord (s : K) = 1)
    (hπs : ∀ j, j ≠ i → (v j).ord (π : K) = 0 ∨ (v j).ord (s : K) = 0) : c π s = 0 := by
  have hself : c s s = 0 := (hc.map_self s).trans (hd s (-1) fun j ↦ .inr (by simp))
  rcases eq_or_ne π s with rfl | hne
  · exact hself
  have hd0 : (s : K) - π ≠ 0 := sub_ne_zero.2 fun h ↦ hne (Units.ext h.symm)
  -- `1 - π / s = (s - π) / s`, and `π / s` and `s - π` have no zeros or poles in common
  have h₁ : c (π / s) (Units.mk0 _ hd0 / s) = 0 := hc.map_add_eq_one _ _ <| by
    simp only [Units.val_div_eq_div_val, Units.val_mk0]
    field_simp
    ring
  have h₂ : c (π / s) (Units.mk0 _ hd0) = 0 := hd _ _ fun j ↦ by
    have hdiv : (v j).ord ((π / s : Kˣ) : K) = (v j).ord (π : K) - (v j).ord (s : K) := by
      simp [Valuation.ord_div]
    rw [hdiv, Units.val_mk0]
    refine or_iff_not_imp_left.2 fun hj ↦ ?_
    have hji : j ≠ i := by rintro rfl; exact hj (by rw [hπ, hs, sub_self])
    rw [sub_eq_add_neg, Valuation.ord_add_eq_min_of_ord_ne _ (by simp) (by simp)
      (by rw [Valuation.ord_neg]; omega), Valuation.ord_neg]
    have := hπs j hji
    have := hπ₀ j
    have := hs₀ j
    omega
  have h₃ : c (π / s) s = 0 := by
    have := hc.map_mul_right (π / s) (Units.mk0 _ hd0 / s) s
    rwa [div_mul_cancel, h₁, h₂, zero_add, eq_comm] at this
  have h₄ := hc.map_mul_left (π / s) s s
  rwa [div_mul_cancel, h₃, hself, zero_add] at h₄

/-- The pairing vanishes on `π` and `y` if `π` has no poles and their only common zero or pole is
a simple zero of `π`. -/
private theorem eq_zero_of_ord_left_eq_one (hc : IsSteinbergPairing c)
    (hv : ∀ x : Kˣ, {i | (v i).ord (x : K) ≠ 0}.Finite)
    (happrox : ∀ (s : Set ι) (i : ι), s.Finite → ∃ t : Kˣ, (∀ j, 0 ≤ (v j).ord (t : K)) ∧
      (v i).ord (t : K) = 1 ∧ ∀ j ∈ s, j ≠ i → (v j).ord (t : K) = 0)
    (hd : ∀ x y : Kˣ, (∀ i, (v i).ord (x : K) = 0 ∨ (v i).ord (y : K) = 0) → c x y = 0)
    {i : ι} {π y : Kˣ} (hπ₀ : ∀ j, 0 ≤ (v j).ord (π : K)) (hπ : (v i).ord (π : K) = 1)
    (hy : ∀ j, j ≠ i → (v j).ord (π : K) = 0 ∨ (v j).ord (y : K) = 0) : c π y = 0 := by
  obtain ⟨s, hs₀, hs, hsπ⟩ := happrox _ i (hv π)
  have hπs := hc.eq_zero_of_ord_eq_one hd hπ₀ hs₀ hπ hs fun j hj ↦
    or_iff_not_imp_left.2 (hsπ j · hj)
  have h : c π (y / s ^ (v i).ord (y : K)) = 0 := hd _ _ fun j ↦ by
    have hdiv : (v j).ord ((y / s ^ (v i).ord (y : K) : Kˣ) : K) =
        (v j).ord (y : K) - (v i).ord (y : K) * (v j).ord (s : K) := by
      simp [Valuation.ord_div_zpow]
    rw [hdiv]
    by_cases hj : j = i
    · subst hj
      simp [hs]
    · refine (eq_or_ne ((v j).ord (π : K)) 0).imp_right fun h ↦ ?_
      simp [(hy j hj).resolve_left h, hsπ j h hj]
  have h' := hc.map_mul_right π (y / s ^ (v i).ord (y : K)) (s ^ (v i).ord (y : K))
  rwa [div_mul_cancel, h, hc.map_zpow_right, hπs, smul_zero, add_zero] at h'

/-- **Reciprocity laws follow from the case of disjoint divisors.** Let `v i` be valuations of a
field `K` such that each nonzero element has finitely many zeros and poles, and such that there is
an element with a simple zero at any given `v i`, no zero at finitely many given others, and no
poles. Then a Steinberg pairing `c` with `c x y = 0` whenever `x` and `y` have no zero or pole in
common is zero. -/
theorem eq_zero_of_forall_ord_eq_zero_or_ord_eq_zero (hc : IsSteinbergPairing c)
    (hv : ∀ x : Kˣ, {i | (v i).ord (x : K) ≠ 0}.Finite)
    (happrox : ∀ (s : Set ι) (i : ι), s.Finite → ∃ t : Kˣ, (∀ j, 0 ≤ (v j).ord (t : K)) ∧
      (v i).ord (t : K) = 1 ∧ ∀ j ∈ s, j ≠ i → (v j).ord (t : K) = 0)
    (hd : ∀ x y : Kˣ, (∀ i, (v i).ord (x : K) = 0 ∨ (v i).ord (y : K) = 0) → c x y = 0)
    (x y : Kˣ) : c x y = 0 := by
  classical
  -- replace `x` by an element without zeros or poles in common with `y`
  have hP := (hv x).union (hv y)
  choose π hπ₀ hπ hπP using fun i ↦ happrox _ i hP
  have h₁ : c (x / ∏ i ∈ hP.toFinset, π i ^ (v i).ord (x : K)) y = 0 := hd _ _ fun j ↦ by
    refine or_iff_not_imp_right.2 fun hj ↦ ?_
    have hjP : j ∈ hP.toFinset := by simp [hj]
    have hdiv : (v j).ord ((x / ∏ i ∈ hP.toFinset, π i ^ (v i).ord (x : K) : Kˣ) : K) =
        (v j).ord (x : K) - ∑ i ∈ hP.toFinset, (v i).ord (x : K) * (v j).ord (π i : K) := by
      simp [Valuation.ord_div, Valuation.ord_prod, Finset.prod_ne_zero_iff]
    -- of the `π i`, only `π j` has a zero at `v j`, and it is simple
    have hsum : ∑ i ∈ hP.toFinset, (v i).ord (x : K) * (v j).ord (π i : K) = (v j).ord (x : K) := by
      rw [Finset.sum_eq_single_of_mem j hjP fun i _ hij ↦ by
        rw [hπP i j (hP.mem_toFinset.1 hjP) hij.symm, mul_zero], hπ, mul_one]
    rw [hdiv, hsum, sub_self]
  have h₂ : c (∏ i ∈ hP.toFinset, π i ^ (v i).ord (x : K)) y = 0 := by
    refine Finset.prod_induction _ (c · y = 0) (fun a b ha hb ↦ ?_) (hc.map_one_left y)
      fun i _ ↦ ?_
    · rw [hc.map_mul_left, ha, hb, add_zero]
    · rw [hc.map_zpow_left, hc.eq_zero_of_ord_left_eq_one hv happrox hd (hπ₀ i) (hπ i)
        fun j hj ↦ (eq_or_ne ((v j).ord (y : K)) 0).symm.imp_left fun h ↦ hπP i j (.inr h) hj,
        smul_zero]
  have h₃ := hc.map_mul_left (x / ∏ i ∈ hP.toFinset, π i ^ (v i).ord (x : K))
    (∏ i ∈ hP.toFinset, π i ^ (v i).ord (x : K)) y
  rwa [div_mul_cancel, h₁, h₂, add_zero] at h₃

end TauCeti.IsSteinbergPairing
