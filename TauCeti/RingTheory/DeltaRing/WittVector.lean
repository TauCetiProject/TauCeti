/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
public import TauCeti.RingTheory.WittVector.Units

/-!
# The `δ`-structure on `W(k)` for a perfect ring `k`

A Frobenius lift on a ring in which `p` is a nonzerodivisor determines the `δ`-structure
(`TauCeti.DeltaRing.ofFrobeniusLift`). On `W(k)`, for a perfect ring `k` of characteristic `p`,
the Witt vector Frobenius is a Frobenius lift (`WittVector.isFrobeniusLift_frobenius`) and `p` is
a nonzerodivisor (`WittVector.p_mem_nonZeroDivisors`); the resulting `δ`-ring is perfect, since
the Witt vector Frobenius is bijective. Comparing first Witt coordinates in `φ x = x ^ p + p δ x`,
where `p y = V (F y)` and the first coordinate of `x ^ p` vanishes, gives `(δ x)₀ = x₁`.

## Main declarations

* `TauCeti.instDeltaRingWittVector`: the `δ`-structure on `W(k)` with Frobenius lift the Witt
  vector Frobenius.
* `TauCeti.frobenius_wittVector`, `TauCeti.isPerfect_wittVector`: its Frobenius lift is the Witt
  vector Frobenius, so it is perfect.
* `TauCeti.coeff_zero_delta_wittVector`: the zeroth Witt coordinate of `δ x` is the first Witt
  coordinate `x₁` of `x`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 3.3.
-/

public section

noncomputable section

namespace TauCeti

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- The `δ`-structure on `W(k)` whose Frobenius lift is the Witt vector Frobenius. -/
noncomputable instance instDeltaRingWittVector : DeltaRing p (WittVector p k) :=
  ofFrobeniusLift (isRegular_iff_mem_nonZeroDivisors.mpr WittVector.p_mem_nonZeroDivisors) _
    (WittVector.isFrobeniusLift_frobenius p k)

/-- The Frobenius lift of `W(k)` is the Witt vector Frobenius. -/
theorem frobenius_wittVector : frobenius p (WittVector p k) = WittVector.frobenius :=
  frobenius_ofFrobeniusLift _ _ (WittVector.isFrobeniusLift_frobenius p k)

/-- `W(k)` is a perfect `δ`-ring. -/
theorem isPerfect_wittVector : IsPerfect p (WittVector p k) := by
  rw [isPerfect_iff, frobenius_wittVector]
  exact WittVector.frobenius_bijective p k

omit [PerfectRing k p] in
/-- In characteristic `p`, the first Witt coordinate of `x ^ (n + 1)` is
`(n + 1) x₀ ^ (p n) x₁`. -/
private theorem coeff_one_pow (x : WittVector p k) (n : ℕ) :
    (x ^ (n + 1)).coeff 1 = (n + 1 : ℕ) * x.coeff 0 ^ (p * n) * x.coeff 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, WittVector.mul_coeff_one_charP, ih, ← WittVector.constantCoeff_apply, map_pow,
      WittVector.constantCoeff_apply]
    push_cast
    ring

omit [PerfectRing k p] in
/-- In characteristic `p`, the first Witt coordinate of `x ^ p` vanishes. -/
private theorem coeff_one_pow_self (x : WittVector p k) : (x ^ p).coeff 1 = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (Fact.out : p.Prime).pos
  have h := coeff_one_pow x n
  rw [← hn, CharP.cast_eq_zero, zero_mul, zero_mul] at h
  exact h

/-- **The zeroth Witt coordinate of `δ x` is `x₁`** in `W(k)`, for a perfect ring `k` of
characteristic `p`: comparing first Witt coordinates in `φ x = x ^ p + p δ x` gives
`x₁ ^ p = (δ x)₀ ^ p`. -/
theorem coeff_zero_delta_wittVector (x : WittVector p k) :
    (delta p x).coeff 0 = x.coeff 1 := by
  have h := congrArg (fun y : WittVector p k ↦ y.coeff 1) (frobenius_apply (p := p) x)
  simp only [frobenius_wittVector, WittVector.coeff_frobenius_charP] at h
  rw [WittVector.eq_teichmuller_add_verschiebung_shift (x ^ p), mul_comm,
    ← WittVector.verschiebung_frobenius, add_assoc, ← map_add,
    WittVector.teichmuller_add_verschiebung_coeff_succ, WittVector.add_coeff_zero,
    WittVector.shift_coeff, add_zero, coeff_one_pow_self, zero_add,
    WittVector.coeff_frobenius_charP] at h
  exact (frobeniusEquiv k p).injective
    (by simpa [frobeniusEquiv_apply, _root_.frobenius_def] using h.symm)

end TauCeti
