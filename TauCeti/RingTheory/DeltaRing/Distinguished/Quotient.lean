/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RingTheory.DeltaRing.Distinguished
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.DeltaRing.Torsion

/-!
# Quotients of `δ`-rings by distinguished elements

Let `A` be a `δ`-ring for a prime `p` with `A ⧸ (p)` reduced, and let `d ∈ A` be distinguished.
If `p ^ 2` divides `d y`, then `p` divides `y`
(`TauCeti.DeltaRing.IsDistinguished.natCast_dvd_of_natCast_sq_dvd_mul`): applying `δ` to
`d y = p ^ 2 x` shows that `p` divides `δ(d y)` and `(d y) ^ p`, hence
`y ^ (2 p) δ(d) = y ^ p δ(d y) - (d y) ^ p δ(y) - p y ^ p δ(d) δ(y)`; as `δ(d)` is a unit, `p`
divides `y ^ (2 p)`, so `p` divides `y` since `A ⧸ (p)` is reduced.

Consequently:

* if `A` is `p`-adically separated, `d` is a nonzerodivisor: `A` is then `p`-torsion-free
  (`TauCeti.DeltaRing.isRegular_natCast_of_isReduced_quotient`), so if `d x = 0`, then `p ^ n`
  divides `x` for every `n`;
* if `A` is `p`-torsion-free, `R = A ⧸ (d)` has `R[p ^ ∞] = R[p]`: if `d` divides
  `p ^ (n + 2) x`, then it divides `p ^ (n + 1) x`, so if `d` divides `p ^ n x`, then it divides
  `p x`.

This is Bhatt and Scholze, Lemma 2.34. Perfect `δ`-rings satisfy the hypotheses on `p`
(`TauCeti.DeltaRing.IsPerfect.isRegular_natCast`, `TauCeti.DeltaRing.IsPerfect.isReduced_quotient`).

## Main results

* `TauCeti.DeltaRing.IsDistinguished.natCast_dvd_of_natCast_sq_dvd_mul`: `p ^ 2 ∣ d y → p ∣ y`.
* `TauCeti.DeltaRing.IsDistinguished.mem_nonZeroDivisors`: `d` is a nonzerodivisor.
* `TauCeti.DeltaRing.IsDistinguished.dvd_natCast_mul_of_dvd_natCast_pow_mul`:
  `d ∣ p ^ n x → d ∣ p x`.
* `TauCeti.DeltaRing.IsDistinguished.natCast_mul_eq_zero_of_natCast_pow_mul_eq_zero`: the same
  statement in `R = A ⧸ (d)`.
* `TauCeti.DeltaRing.IsDistinguished.torsion'_powers_eq_torsionBy`: `R[p ^ ∞] = R[p]`, as an
  equality of submodules of `R`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 2.34.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

/-- If `d` is distinguished and `A ⧸ (p)` is reduced, then `p ^ 2 ∣ d y` implies `p ∣ y`
(Bhatt and Scholze, proof of Lemma 2.34). -/
theorem IsDistinguished.natCast_dvd_of_natCast_sq_dvd_mul
    [IsReduced (A ⧸ Ideal.span {(p : A)})] {d y : A} (hd : IsDistinguished p d)
    (h : (p : A) ^ 2 ∣ d * y) : (p : A) ∣ y := by
  have hp0 := hp.out.ne_zero
  obtain ⟨x, hx⟩ := h
  have h₁ : (p : A) ∣ delta p (d * y) := by
    rw [hx, sq, mul_assoc, delta_mul]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ hp0) _
    · exact dvd_mul_of_dvd_left (dvd_pow (dvd_mul_right _ _) hp0) _
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h₂ : (p : A) ∣ y ^ (2 * p) * delta p d := by
    have e : y ^ (2 * p) * delta p d = y ^ p * delta p (d * y) - (d * y) ^ p * delta p y -
        p * (y ^ p * delta p d * delta p y) := by
      rw [delta_mul]
      ring
    rw [e]
    refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right h₁ _) ?_) (dvd_mul_right _ _)
    rw [hx]
    exact dvd_mul_of_dvd_left
      (dvd_pow (dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _) hp0) _
  obtain ⟨u, hu⟩ := isDistinguished_iff.1 hd
  rw [← hu, Units.dvd_mul_right] at h₂
  rw [← Ideal.Quotient.eq_zero_iff_dvd] at h₂ ⊢
  exact IsReduced.eq_zero _ ⟨_, by simpa using h₂⟩

/-- **Distinguished elements are nonzerodivisors** (Bhatt and Scholze, Lemma 2.34): in a
`p`-adically separated `δ`-ring `A` with `A ⧸ (p)` reduced, every distinguished element is a
nonzerodivisor. That `A` is `p`-torsion-free, which the source assumes, follows from these
hypotheses (`TauCeti.DeltaRing.isRegular_natCast_of_isReduced_quotient`). -/
theorem IsDistinguished.mem_nonZeroDivisors [IsReduced (A ⧸ Ideal.span {(p : A)})]
    [IsHausdorff (Ideal.span {(p : A)}) A] {d : A} (hd : IsDistinguished p d) :
    d ∈ nonZeroDivisors A := by
  refine mem_nonZeroDivisors_iff_left.2 fun x hx ↦ ?_
  have hdvd : ∀ n, (p : A) ^ n ∣ x := by
    intro n
    induction n with
    | zero => exact pow_zero (p : A) ▸ one_dvd x
    | succ n ih =>
      obtain ⟨y, rfl⟩ := ih
      have hy : d * y = 0 :=
        (isRegular_natCast_of_isReduced_quotient.pow n).left.mul_left_eq_zero_iff.1
          (by rw [← hx]; ring)
      obtain ⟨z, rfl⟩ := hd.natCast_dvd_of_natCast_sq_dvd_mul (by rw [hy]; exact dvd_zero _)
      exact ⟨z, by ring⟩
  exact IsHausdorff.eq_zero_of_forall_pow_dvd (p : A) hdvd

/-- One step of `R[p ^ ∞] = R[p]` for `R = A ⧸ (d)`: if `d` divides `p ^ (n + 2) x`, it divides
`p ^ (n + 1) x`. -/
private theorem IsDistinguished.dvd_natCast_pow_succ_mul [IsReduced (A ⧸ Ideal.span {(p : A)})]
    (hreg : IsRegular (p : A)) {d : A} (hd : IsDistinguished p d) {x : A} {n : ℕ}
    (h : d ∣ (p : A) ^ (n + 2) * x) : d ∣ (p : A) ^ (n + 1) * x := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, rfl⟩ := hd.natCast_dvd_of_natCast_sq_dvd_mul
    ⟨(p : A) ^ n * x, by rw [← hz]; ring⟩
  refine hreg.left.dvd_cancel_left.1 ⟨w, ?_⟩
  rw [← mul_assoc, ← pow_succ', hz]
  ring

/-- **`p`-power torsion modulo a distinguished element** (Bhatt and Scholze, Lemma 2.34): in a
`p`-torsion-free `δ`-ring `A` with `A ⧸ (p)` reduced, if a distinguished `d` divides
`p ^ n x`, then it divides `p x`. -/
theorem IsDistinguished.dvd_natCast_mul_of_dvd_natCast_pow_mul
    [IsReduced (A ⧸ Ideal.span {(p : A)})] (hreg : IsRegular (p : A)) {d : A}
    (hd : IsDistinguished p d) {x : A} {n : ℕ} (h : d ∣ (p : A) ^ n * x) :
    d ∣ (p : A) * x := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul] at h
    exact h.mul_left _
  | succ n ih =>
    rcases n with _ | n
    · simpa using h
    · exact ih (hd.dvd_natCast_pow_succ_mul hreg h)

/-- **The `p`-power torsion of `A ⧸ (d)` is killed by `p`** (Bhatt and Scholze, Lemma 2.34): in a
`p`-torsion-free `δ`-ring `A` with `A ⧸ (p)` reduced and `d` distinguished, an element of
`A ⧸ (d)` killed by a power of `p` is killed by `p`. -/
theorem IsDistinguished.natCast_mul_eq_zero_of_natCast_pow_mul_eq_zero
    [IsReduced (A ⧸ Ideal.span {(p : A)})] (hreg : IsRegular (p : A)) {d : A}
    (hd : IsDistinguished p d) {z : A ⧸ Ideal.span {d}} {n : ℕ}
    (h : (p : A ⧸ Ideal.span {d}) ^ n * z = 0) : (p : A ⧸ Ideal.span {d}) * z = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_dvd] at h
  rw [← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq_zero_iff_dvd]
  exact hd.dvd_natCast_mul_of_dvd_natCast_pow_mul hreg h

/-- **`R[p ^ ∞] = R[p]` for `R = A ⧸ (d)`** (Bhatt and Scholze, Lemma 2.34): in a
`p`-torsion-free `δ`-ring `A` with `A ⧸ (p)` reduced and `d` distinguished, the submodule of
elements of `A ⧸ (d)` killed by a power of `p` is the submodule of elements killed by `p`. -/
theorem IsDistinguished.torsion'_powers_eq_torsionBy
    [IsReduced (A ⧸ Ideal.span {(p : A)})] (hreg : IsRegular (p : A)) {d : A}
    (hd : IsDistinguished p d) :
    Submodule.torsion' (A ⧸ Ideal.span {d}) (A ⧸ Ideal.span {d})
        (Submonoid.powers (p : A ⧸ Ideal.span {d})) =
      Submodule.torsionBy (A ⧸ Ideal.span {d}) (A ⧸ Ideal.span {d}) (p : A ⧸ Ideal.span {d}) := by
  ext x
  simp only [Submodule.mem_torsion'_iff, Submodule.mem_torsionBy_iff, smul_eq_mul]
  exact ⟨fun ⟨⟨_, _, rfl⟩, hx⟩ ↦ hd.natCast_mul_eq_zero_of_natCast_pow_mul_eq_zero hreg hx,
    fun hx ↦ ⟨⟨p, 1, pow_one _⟩, hx⟩⟩

end TauCeti.DeltaRing
