/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.DeltaRing.Distinguished
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Primitive.Basic
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
public import TauCeti.RingTheory.WittVector.Units

/-!
# The `δ`-structure on `W(k)` for a perfect ring `k`

A Frobenius lift on a ring in which `p` is a nonzerodivisor determines the `δ`-structure
(`TauCeti.DeltaRing.ofFrobeniusLift`). On `W(k)`, for a perfect ring `k` of characteristic `p`,
the Witt vector Frobenius is a Frobenius lift (`WittVector.isFrobeniusLift_frobenius`) and `p` is
a nonzerodivisor (`WittVector.isRegular_natCast`); the resulting `δ`-ring is perfect, since
the Witt vector Frobenius is bijective. Comparing first Witt coordinates in `φ x = x ^ p + p δ x`,
where `p y = V (F y)` and the first coordinate of `x ^ p` vanishes, gives `(δ x)₀ = x₁`. So an
element of `W(k)` is distinguished as an element of a `δ`-ring (`δ x` a unit) exactly when its
first Witt coordinate is a unit, the notion `WittVector.IsDistinguished` used for Fontaine's map.
As the first Witt coordinate is the `p`-th power of the first Teichmüller coordinate, `x` is
distinguished exactly when the coefficient `a₁` of its Teichmüller expansion `x = ∑ᵢ [aᵢ] pⁱ` is
a unit (Bhatt and Scholze, Lemma 2.33).

## Main declarations

* `TauCeti.instDeltaRingWittVector`: the `δ`-structure on `W(k)` with Frobenius lift the Witt
  vector Frobenius.
* `TauCeti.frobenius_wittVector`, `TauCeti.isPerfect_wittVector`: its Frobenius lift is the Witt
  vector Frobenius, so it is perfect.
* `TauCeti.coeff_zero_delta_wittVector`: the zeroth Witt coordinate of `δ x` is the first Witt
  coordinate `x₁` of `x`.
* `TauCeti.DeltaRing.isDistinguished_iff_isDistinguished_wittVector`: the two notions of
  distinguished Witt vectors agree.
* `TauCeti.DeltaRing.isDistinguished_iff_isUnit_teichmullerCoeff_one`: `x` is distinguished
  exactly when its first Teichmüller coordinate `a₁` is a unit.
* `TauCeti.DeltaRing.isDistinguished_natCast_wittVector`,
  `TauCeti.DeltaRing.not_isDistinguished_natCast_sq_wittVector`: `p` is distinguished, `p ^ 2` is
  not.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 3.3, Lemma 2.33.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Remark 3.11.
-/

public section

noncomputable section

namespace TauCeti

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- The `δ`-structure on `W(k)` whose Frobenius lift is the Witt vector Frobenius. -/
noncomputable instance instDeltaRingWittVector : DeltaRing p (WittVector p k) :=
  ofFrobeniusLift WittVector.isRegular_natCast _
    (WittVector.isFrobeniusLift_frobenius p k)

/-- The Frobenius lift of `W(k)` is the Witt vector Frobenius. -/
theorem frobenius_wittVector : frobenius p (WittVector p k) = WittVector.frobenius :=
  frobenius_ofFrobeniusLift _ _ (WittVector.isFrobeniusLift_frobenius p k)

/-- `W(k)` is a perfect `δ`-ring. -/
theorem isPerfect_wittVector : IsPerfect p (WittVector p k) := by
  rw [isPerfect_iff, frobenius_wittVector]
  exact WittVector.frobenius_bijective p k

/-- **The zeroth Witt coordinate of `δ x` is `x₁`** in `W(k)`, for a perfect ring `k` of
characteristic `p`: comparing first Witt coordinates in `φ x = x ^ p + p δ x` gives
`x₁ ^ p = (δ x)₀ ^ p`. -/
@[simp]
theorem coeff_zero_delta_wittVector (x : WittVector p k) :
    (delta p x).coeff 0 = x.coeff 1 := by
  -- `p δ x = V (F (δ x))`, so the first coordinate of `x ^ p + p δ x` is `0 + (δ x)₀ ^ p`
  have h := congrArg (WittVector.coeff · 1) (frobenius_apply (p := p) x)
  rw [frobenius_wittVector, mul_comm, ← WittVector.verschiebung_frobenius,
    WittVector.add_verschiebung_coeff_one, WittVector.pow_p_coeff_one_charP, zero_add,
    WittVector.coeff_frobenius_charP, WittVector.coeff_frobenius_charP] at h
  exact ((frobeniusEquiv k p).injective h).symm

/-- **The two notions of distinguished Witt vectors agree.** For a perfect ring `k` of
characteristic `p`, `x ∈ W(k)` has `δ x` a unit exactly when its first Witt coordinate is a unit,
since `(δ x)₀ = x₁` and a Witt vector is a unit exactly when its zeroth coordinate is. -/
theorem DeltaRing.isDistinguished_iff_isDistinguished_wittVector (x : WittVector p k) :
    IsDistinguished p x ↔ x.IsDistinguished := by
  rw [isDistinguished_iff, WittVector.isUnit_iff_isUnit_coeff_zero, coeff_zero_delta_wittVector,
    WittVector.isDistinguished_iff]

/-- **Distinguished elements of `W(k)` via the Teichmüller expansion** (Bhatt and Scholze,
Lemma 2.33): for a perfect ring `k` of characteristic `p`, `x = ∑ᵢ [aᵢ] pⁱ` in `W(k)` is
distinguished exactly when `a₁` is a unit, since `x₁ = a₁ ^ p`. -/
theorem DeltaRing.isDistinguished_iff_isUnit_teichmullerCoeff_one (x : WittVector p k) :
    IsDistinguished p x ↔ IsUnit (x.teichmullerCoeff 1) := by
  rw [isDistinguished_iff_isDistinguished_wittVector, WittVector.isDistinguished_iff,
    ← WittVector.teichmullerCoeff_pow, pow_one, isUnit_pow_iff (Fact.out : p.Prime).ne_zero]

/-- `p` is distinguished in `W(k)` for a perfect ring `k` of characteristic `p`: its first
Teichmüller coordinate is `1`. -/
theorem DeltaRing.isDistinguished_natCast_wittVector :
    IsDistinguished p (p : WittVector p k) := by
  rw [isDistinguished_iff_isUnit_teichmullerCoeff_one, ← pow_one (p : WittVector p k),
    WittVector.teichmullerCoeff_natCast_pow]
  simp

/-- `p ^ 2` is not distinguished in `W(k)` for a nonzero perfect ring `k` of characteristic `p`:
its first Teichmüller coordinate is `0`. -/
theorem DeltaRing.not_isDistinguished_natCast_sq_wittVector [Nontrivial k] :
    ¬ IsDistinguished p ((p : WittVector p k) ^ 2) := by
  rw [isDistinguished_iff_isUnit_teichmullerCoeff_one, WittVector.teichmullerCoeff_natCast_pow]
  simp

end TauCeti
