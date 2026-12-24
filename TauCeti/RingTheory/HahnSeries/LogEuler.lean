/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HahnSeries.Derivation

/-!
# The Euler operator on formal logarithmic Hahn series

A formal logarithmic Hahn series is a polynomial `∑_m Lᵐ f_m` in a formal logarithm `L = log t`
with Hahn-series coefficients `f_m`; we record it by its coefficient family `m ↦ f_m`. The Euler
operator `θ = t d/dt` acts on the coefficients by a weight derivation and on `L` by `θ L = 1`, so

`θ (∑_m Lᵐ f_m) = ∑_m Lᵐ (θ f_m + (m + 1) f_{m+1})`.

These are the formal counterparts of logarithmic `q`-expansions, where `L = log q = 2πiτ`, and of
the Jordan blocks of a translation matrix: for an exponent `s`, `θ - s` lowers the degree in `L`
by one on the terms `Lᵐ tᵍ` with weight `w g = s` and is invertible on the others.

This file proves that, over a domain of characteristic zero and for finite degree in `L`, the
generalized eigenvectors of `θ` for `s` are exactly the polynomials in `L` whose coefficients are
supported on the exponents of weight `s`, and that the nilpotency order of `θ - s` on such a
vector is its degree in `L` plus one.

## Main definitions

* `HahnSeries.logEulerSub w s`: the operator `θ - s` on coefficient families.

## Main results

* `HahnSeries.iterate_logEulerSub_eq_zero_iff`: `(θ - s)ⁿ` kills a family of finite degree exactly
  when its coefficients are supported on exponents of weight `s` and vanish in degrees `≥ n`.
* `HahnSeries.iterate_logEulerSub_ne_zero_and_eq_zero`: on a generalized eigenvector of degree
  exactly `d`, `(θ - s)ᵈ` is nonzero and `(θ - s)ᵈ⁺¹` vanishes.

## References

* M. Knopp, G. Mason, *Logarithmic vector-valued modular forms*, arXiv:0910.3976, §2.2,
  equation (logform), for logarithmic `q`-expansions.
* T. Gannon, *The theory of vector-valued modular forms for the modular group*, arXiv:1310.4458,
  §2, for exponents of translation matrices and the logarithmic case.
-/

public section

namespace HahnSeries

variable {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommRing R]

/-- The operator `θ - s` on formal logarithmic Hahn series `∑_m Lᵐ f_m`, recorded by their
coefficient families: `θ` is the weight derivation on coefficients and `θ L = 1`. -/
noncomputable def logEulerSub (w : Γ →+ R) (s : R) :
    (ℕ → HahnSeries Γ R) →ₗ[R] (ℕ → HahnSeries Γ R) where
  toFun f m := weightDerivation w (f m) - s • f m + ((m + 1 : ℕ) : R) • f (m + 1)
  map_add' f g := by
    funext m
    simp only [Pi.add_apply, map_add, smul_add]
    abel
  map_smul' r f := by
    funext m
    simp only [Pi.smul_apply, Derivation.map_smul, RingHom.id_apply, smul_sub, smul_add]
    rw [smul_comm s r, smul_comm ((m + 1 : ℕ) : R) r]

theorem logEulerSub_apply (w : Γ →+ R) (s : R) (f : ℕ → HahnSeries Γ R) (m : ℕ) :
    logEulerSub w s f m = weightDerivation w (f m) - s • f m + ((m + 1 : ℕ) : R) • f (m + 1) :=
  (rfl)

/-- The action of `θ - s` on a fixed exponent `g`: `b ↦ (w g - s) b_m + (m + 1) b_{m+1}`. -/
private def seqOp (c : R) (b : ℕ → R) : ℕ → R := fun m ↦ c * b m + ((m + 1 : ℕ) : R) * b (m + 1)

/-- The coefficients of `(θ - s)ⁿ f` at the exponent `g` evolve by `seqOp (w g - s)`. -/
private theorem coeff_iterate_logEulerSub (w : Γ →+ R) (s : R) (n : ℕ)
    (f : ℕ → HahnSeries Γ R) (m : ℕ) (g : Γ) :
    ((logEulerSub w s)^[n] f m).coeff g = (seqOp (w g - s))^[n] (fun j ↦ (f j).coeff g) m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', logEulerSub_apply]
    simp only [coeff_add, coeff_sub, coeff_smul, coeff_weightDerivation, smul_eq_mul, ih, seqOp]
    ring

/-- With `c = 0`, `n` steps multiply the entry `n` places up by `(m + n)! / m!`. -/
private theorem iterate_seqOp_zero (b : ℕ → R) (n m : ℕ) :
    (seqOp (0 : R))^[n] b m = ((m + n).descFactorial n : R) * b (m + n) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [seqOp, zero_mul, zero_add, ih]
    rw [show m + 1 + n = m + (n + 1) by omega, Nat.descFactorial_succ,
      show m + (n + 1) - n = m + 1 by omega]
    push_cast
    ring

/-- Entries above `d` stay zero, and the entry at `d` is multiplied by `c` at each step. -/
private theorem iterate_seqOp_top {c : R} {b : ℕ → R} {d : ℕ} (hb : ∀ j, d < j → b j = 0)
    (n : ℕ) : (∀ j, d < j → (seqOp c)^[n] b j = 0) ∧ (seqOp c)^[n] b d = c ^ n * b d := by
  induction n with
  | zero => exact ⟨hb, by simp⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply', seqOp]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [ih.1 j hj, ih.1 (j + 1) (by omega), mul_zero, mul_zero, add_zero]
    · rw [ih.2, ih.1 (d + 1) (by omega), mul_zero, add_zero, pow_succ]
      ring

/-- For `c ≠ 0` in a domain, a finitely supported sequence killed by an iterate of `seqOp c` is
zero. -/
private theorem eq_zero_of_iterate_seqOp_eq_zero [IsDomain R] {c : R} (hc : c ≠ 0) {b : ℕ → R}
    {n k : ℕ} (hn : (seqOp c)^[n] b = 0) (hb : ∀ j, k ≤ j → b j = 0) : b = 0 := by
  induction k with
  | zero => exact funext fun j ↦ hb j (Nat.zero_le j)
  | succ k ih =>
    refine ih fun j hj ↦ ?_
    rcases hj.lt_or_eq with hj | rfl
    · exact hb j hj
    have htop := (iterate_seqOp_top (c := c) (fun j hj ↦ hb j hj) n).2
    rw [hn] at htop
    exact (mul_eq_zero.mp htop.symm).resolve_left (pow_ne_zero n hc)

/-- **Generalized eigenvectors of the logarithmic Euler operator.** Over a domain of
characteristic zero, let `f` have finite degree in `L`. Then `(θ - s)ⁿ f = 0` exactly when every
coefficient `f m` is supported on exponents `g` of weight `w g = s` and `f m = 0` for `m ≥ n`. -/
theorem iterate_logEulerSub_eq_zero_iff [IsDomain R] [CharZero R] {w : Γ →+ R} {s : R}
    {f : ℕ → HahnSeries Γ R} {k : ℕ} (hf : ∀ m, k ≤ m → f m = 0) (n : ℕ) :
    (logEulerSub w s)^[n] f = 0 ↔
      (∀ m g, (f m).coeff g ≠ 0 → w g = s) ∧ ∀ m, n ≤ m → f m = 0 := by
  have hcoeff : ∀ g, (logEulerSub w s)^[n] f = 0 →
      (seqOp (w g - s))^[n] (fun j ↦ (f j).coeff g) = 0 := fun g h ↦
    funext fun m ↦ by rw [← coeff_iterate_logEulerSub, h, Pi.zero_apply, coeff_zero, Pi.zero_apply]
  constructor
  · intro h
    -- Off the weight `s` the coefficients vanish; on it, the iterate is a shift.
    have hoff : ∀ g, w g ≠ s → ∀ m, (f m).coeff g = 0 := fun g hg m ↦
      congrFun (eq_zero_of_iterate_seqOp_eq_zero (sub_ne_zero.mpr hg) (hcoeff g h)
        (fun j hj ↦ by rw [hf j hj, coeff_zero])) m
    refine ⟨fun m g hmg ↦ by_contra fun hg ↦ hmg (hoff g hg m), fun m hm ↦ ?_⟩
    ext g
    by_cases hg : w g = s
    · have h0 := congrFun (hcoeff g h) (m - n)
      rw [hg, sub_self, iterate_seqOp_zero, show m - n + n = m by omega, Pi.zero_apply] at h0
      refine (mul_eq_zero.mp h0).resolve_left ?_
      exact Nat.cast_ne_zero.mpr ((Nat.descFactorial_eq_zero_iff_lt).not.mpr (by omega))
    · rw [hoff g hg m, coeff_zero]
  · rintro ⟨hsupp, hdeg⟩
    funext m
    ext g
    rw [coeff_iterate_logEulerSub, Pi.zero_apply, coeff_zero]
    by_cases hg : w g = s
    · rw [hg, sub_self, iterate_seqOp_zero, hdeg (m + n) (by omega), coeff_zero, mul_zero]
    · have hb : (fun j ↦ (f j).coeff g) = 0 :=
        funext fun j ↦ by_contra fun hj ↦ hg (hsupp j g hj)
      rw [hb, Function.iterate_fixed (by funext j; simp [seqOp]) n, Pi.zero_apply]

/-- **Nilpotency order and logarithmic degree.** Over a domain of characteristic zero, let `f` be
supported on exponents of weight `s` and have degree exactly `d` in `L`. Then `(θ - s)ᵈ f ≠ 0`
and `(θ - s)ᵈ⁺¹ f = 0`: the nilpotency order of `θ - s` on `f` is `d + 1`. -/
theorem iterate_logEulerSub_ne_zero_and_eq_zero [IsDomain R] [CharZero R] {w : Γ →+ R} {s : R}
    {f : ℕ → HahnSeries Γ R} {d : ℕ} (hsupp : ∀ m g, (f m).coeff g ≠ 0 → w g = s)
    (hfd : f d ≠ 0) (hf : ∀ m, d < m → f m = 0) :
    (logEulerSub w s)^[d] f ≠ 0 ∧ (logEulerSub w s)^[d + 1] f = 0 := by
  have hk : ∀ m, d + 1 ≤ m → f m = 0 := fun m hm ↦ hf m hm
  refine ⟨fun h ↦ hfd ?_, (iterate_logEulerSub_eq_zero_iff hk _).mpr ⟨hsupp, hk⟩⟩
  exact ((iterate_logEulerSub_eq_zero_iff hk d).mp h).2 d le_rfl

end HahnSeries
