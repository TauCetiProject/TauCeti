/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup.Coordinates
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Maximal contact under coordinate blowup charts

Let `f` be a polynomial of order at least `d = k + 1` at a point `a` whose `d`-th partial
derivative along a variable `Xₘ` does not vanish at `a`. Bierstone and Milman take
`z = ∂ᵏf/∂Xₘᵏ` as a hypersurface of maximal contact for the marked polynomial `(f, d)`: it has
order one at `a` (`MvPolynomial.orderAt_iterate_pderiv_eq_one`), and it vanishes wherever `f`
has order at least `d` (`MvPolynomial.eval_iterate_pderiv_eq_zero_of_lt_orderAt`), so adjoining
the marked pair `(z, 1)` leaves the cosupport of `(f, d)` unchanged. This file shows that these
hypotheses persist under the charts of a blowup with a coordinate centre, which is how the
contact hypersurface follows the resolution process.

The chart of the pivot variable `Xₚ` of the centre `{Xᵢ = 0 : i ∈ s}` is the substitution
`TauCeti.coordinateBlowupSubst s p`, which sends `Xᵢ` to `Xᵢ Xₚ` for `i ∈ s` other than `p`
and fixes the remaining variables. The derivative blowup formula
(`TauCeti.iterate_pderiv_coordinateBlowupSubst_of_mem`) says that for `m ∈ s` other than `p`,
differentiating along `Xₘ` after the substitution is `Xₚ` times the substitution of the
derivative. Hence, if the substitution of `f` is `Xₚ ^ d` times its controlled transform `f'`,
then `Xₚ ^ (d - j) ∂ʲf'/∂Xₘʲ` is the substitution of `∂ʲf/∂Xₘʲ` for `j ≤ d`
(`TauCeti.pow_sub_mul_iterate_pderiv_of_coordinateBlowupSubst_eq`). For `j = d` the `d`-th
derivative of `f'` at a point of the chart is the `d`-th derivative of `f` at the image point,
so the maximal-contact hypotheses hold for `(f', d)` at every point over `a` where `f'` reaches
order `d`, and the new contact hypersurface `∂ᵏf'/∂Xₘᵏ` is the controlled transform of `(z, 1)`:
`Xₚ ∂ᵏf'/∂Xₘᵏ` is the substitution of `z`
(`TauCeti.orderAt_iterate_pderiv_eq_one_of_coordinateBlowupSubst_eq`).
If `m` is outside the centre, as for the blowup of an intersection of two boundary hypersurfaces
transverse to `Xₘ`, differentiation along `Xₘ` commutes with the substitution, and the pure
pullback of `f`, without division, keeps the hypotheses
(`TauCeti.orderAt_iterate_pderiv_coordinateBlowupSubst_eq_one`).

The chart of `Xₘ` itself is different: there differentiation along `Xₘ` commutes with the
substitution only modulo the other centre coordinates
(`TauCeti.iterate_pderiv_coordinateBlowupSubst_self_sub_mem`). The points of this chart over a
point `a` of the centre not seen by the other charts are those vanishing on the whole centre,
and the only one over `a` is `a` itself. There `d! f'(a) = ∂ᵈf/∂Xₘᵈ (a)`
(`TauCeti.factorial_smul_eval_of_coordinateBlowupSubst_self_eq`), so `f'` does not vanish and
this point leaves the cosupport (`TauCeti.orderAt_eq_zero_of_coordinateBlowupSubst_self_eq`).

No hypothesis on the characteristic is needed for these statements. Characteristic zero enters
only in finding a variable with nonvanishing `d`-th derivative: in characteristic two the second
partial derivative of `X₀ ^ 2` vanishes.

## Main results

* `TauCeti.iterate_pderiv_coordinateBlowupSubst_of_mem`,
  `TauCeti.iterate_pderiv_coordinateBlowupSubst_of_notMem`: iterated partial derivatives of a
  substitution along a centre variable other than the pivot, and along a variable outside the
  centre.
* `TauCeti.pow_sub_mul_iterate_pderiv_of_coordinateBlowupSubst_eq`: the derivatives of a
  controlled transform.
* `TauCeti.orderAt_iterate_pderiv_eq_one_of_coordinateBlowupSubst_eq`: persistence of the contact
  hypersurface under controlled transforms, in the charts of the other centre variables.
* `TauCeti.orderAt_iterate_pderiv_coordinateBlowupSubst_eq_one`: persistence under pure
  pullback by the charts of a centre not involving `Xₘ`.
* `TauCeti.factorial_smul_eval_of_coordinateBlowupSubst_self_eq`,
  `TauCeti.orderAt_eq_zero_of_coordinateBlowupSubst_self_eq`: in the chart of `Xₘ`, the point
  over `a` vanishing on the centre leaves the cosupport.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing
  up the maximum strata of a local invariant*, Invent. Math. 128 (1997), Proposition 4.12 and
  Remarks 4.13, p. 244, and the proof of Proposition 4.12, pp. 251–252.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*}

section CommSemiring

variable [CommSemiring R] {s : Set σ} {p m : σ}

/-- After the substitution, a variable other than `Xₘ` and `Xₚ` has zero derivative along
`Xₘ`. -/
private theorem pderiv_coordinateBlowupSubst_X_of_ne {i : σ} (hi : i ≠ m) (hmp : m ≠ p) :
    pderiv m (coordinateBlowupSubst (R := R) s p (X i)) = 0 := by
  obtain rfl | hip := eq_or_ne i p
  · rw [coordinateBlowupSubst_X_pivot, pderiv_X_of_ne hi]
  by_cases his : i ∈ s
  · rw [coordinateBlowupSubst_X_of_mem s p his hip, Derivation.leibniz, pderiv_X_of_ne hi,
      pderiv_X_of_ne hmp.symm, smul_zero, smul_zero, add_zero]
  · rw [coordinateBlowupSubst_X_of_notMem s p his, pderiv_X_of_ne hi]

/-- If differentiating along `Xₘ` after the substitution is multiplication by `c` after
differentiating, on the variables, then so on all polynomials and all iterates, provided `c` has
zero derivative along `Xₘ`. -/
private theorem iterate_pderiv_coordinateBlowupSubst_of_forall {c : MvPolynomial σ R}
    (hc : pderiv m c = 0)
    (h : ∀ i, pderiv m (coordinateBlowupSubst s p (X i)) =
      c * coordinateBlowupSubst s p (pderiv m (X i))) (k : ℕ) (g : MvPolynomial σ R) :
    (pderiv m)^[k] (coordinateBlowupSubst s p g) =
      c ^ k * coordinateBlowupSubst s p ((pderiv m)^[k] g) := by
  have step (g : MvPolynomial σ R) :
      pderiv m (coordinateBlowupSubst s p g) = c * coordinateBlowupSubst s p (pderiv m g) := by
    induction g using MvPolynomial.induction_on with
    | C r => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, mul_add]
    | mul_X g i hg =>
      rw [map_mul, Derivation.leibniz, hg, h i, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul]
      ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, step, Derivation.leibniz_pow, hc,
      Function.iterate_succ_apply']
    simp only [smul_eq_mul]
    ring

/-- **The derivative blowup formula.** For a centre variable `Xₘ` other than the pivot `Xₚ`,
`∂ᵏ/∂Xₘᵏ` of the substitution of `g` is `Xₚ ^ k` times the substitution of `∂ᵏg/∂Xₘᵏ`. -/
theorem iterate_pderiv_coordinateBlowupSubst_of_mem (hm : m ∈ s) (hmp : m ≠ p) (k : ℕ)
    (g : MvPolynomial σ R) :
    (pderiv m)^[k] (coordinateBlowupSubst s p g) =
      X p ^ k * coordinateBlowupSubst s p ((pderiv m)^[k] g) := by
  refine iterate_pderiv_coordinateBlowupSubst_of_forall (pderiv_X_of_ne hmp.symm) (fun i ↦ ?_) k g
  obtain rfl | hi := eq_or_ne i m
  · rw [coordinateBlowupSubst_X_of_mem s p hm hmp, Derivation.leibniz, pderiv_X_self,
      pderiv_X_of_ne hmp.symm, map_one]
    simp
  · rw [pderiv_coordinateBlowupSubst_X_of_ne hi hmp, pderiv_X_of_ne hi, map_zero, mul_zero]

/-- For a variable `Xₘ` outside the centre and other than the pivot, differentiation along `Xₘ`
commutes with the substitution. -/
theorem iterate_pderiv_coordinateBlowupSubst_of_notMem (hm : m ∉ s) (hmp : m ≠ p) (k : ℕ)
    (g : MvPolynomial σ R) :
    (pderiv m)^[k] (coordinateBlowupSubst s p g) =
      coordinateBlowupSubst s p ((pderiv m)^[k] g) := by
  simpa using iterate_pderiv_coordinateBlowupSubst_of_forall (c := 1) (pderiv_one) (fun i ↦ by
    obtain rfl | hi := eq_or_ne i m
    · rw [coordinateBlowupSubst_X_of_notMem s p hm, pderiv_X_self, map_one, mul_one]
    · rw [pderiv_coordinateBlowupSubst_X_of_ne hi hmp, pderiv_X_of_ne hi, map_zero, mul_zero])
    k g

/-- Iterated partial derivatives along `Xₘ` commute with multiplication by a power of another
variable. -/
private theorem iterate_pderiv_X_pow_mul_of_ne (hmp : m ≠ p) (d k : ℕ) (g : MvPolynomial σ R) :
    (pderiv m)^[k] (X p ^ d * g) = X p ^ d * (pderiv m)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, Derivation.leibniz_pow,
      pderiv_X_of_ne hmp.symm, Function.iterate_succ_apply']
    simp

/-- **Derivatives of a controlled transform.** If the substitution of `f` is `Xₚ ^ d` times `f'`,
then for a centre variable `Xₘ` other than `Xₚ` and `j ≤ d`, `Xₚ ^ (d - j) ∂ʲf'/∂Xₘʲ` is the
substitution of `∂ʲf/∂Xₘʲ`. -/
theorem pow_sub_mul_iterate_pderiv_of_coordinateBlowupSubst_eq (hm : m ∈ s) (hmp : m ≠ p)
    {f f' : MvPolynomial σ R} {d : ℕ} (hf : coordinateBlowupSubst s p f = X p ^ d * f') {j : ℕ}
    (hj : j ≤ d) :
    X p ^ (d - j) * (pderiv m)^[j] f' = coordinateBlowupSubst s p ((pderiv m)^[j] f) := by
  refine (isRegular_X_pow (n := p) j).left ?_
  dsimp only
  rw [← iterate_pderiv_coordinateBlowupSubst_of_mem hm hmp, hf, iterate_pderiv_X_pow_mul_of_ne hmp,
    ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]

/-- **Persistence of maximal contact under controlled transforms.** Let `f` have nonvanishing
`(k + 1)`-st partial derivative along a centre variable `Xₘ` at `a`, and let the substitution for
the chart of another centre variable `Xₚ` be `Xₚ ^ (k + 1)` times `f'`. Then at every point `b`
of the chart over `a` at which `f'` has order at least `k + 1`, the `k`-th partial derivative of
`f'` along `Xₘ` has order one; by `TauCeti.pow_sub_mul_iterate_pderiv_of_coordinateBlowupSubst_eq`
it is the controlled transform of the contact hypersurface `∂ᵏf/∂Xₘᵏ`. -/
theorem orderAt_iterate_pderiv_eq_one_of_coordinateBlowupSubst_eq (hm : m ∈ s) (hmp : m ≠ p)
    {f f' : MvPolynomial σ R} {k : ℕ}
    (hf : coordinateBlowupSubst s p f = X p ^ (k + 1) * f') {a b : σ → R}
    (hb : ∀ i, eval b (coordinateBlowupSubst s p (X i)) = a i)
    (ha : eval a ((pderiv m)^[k + 1] f) ≠ 0) (h : ((k + 1 : ℕ) : ℕ∞) ≤ f'.orderAt b) :
    ((pderiv m)^[k] f').orderAt b = 1 := by
  refine orderAt_iterate_pderiv_eq_one h ?_
  have h' := pow_sub_mul_iterate_pderiv_of_coordinateBlowupSubst_eq hm hmp hf le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h'
  have hab : (fun i ↦ eval b (coordinateBlowupSubst s p (X i))) = a := funext hb
  rwa [h', eval_coordinateBlowupSubst, hab]

/-- **Persistence of maximal contact under pure pullback.** Let `f` have nonvanishing
`(k + 1)`-st partial derivative along `Xₘ` at `a`, and let `Xₘ` lie outside the centre and differ
from the pivot. Then at every point `b` of the chart over `a` at which the substitution of `f`
has order at least `k + 1`, the `k`-th partial derivative along `Xₘ` of the substitution, which
is the substitution of `∂ᵏf/∂Xₘᵏ`, has order one. -/
theorem orderAt_iterate_pderiv_coordinateBlowupSubst_eq_one (hm : m ∉ s) (hmp : m ≠ p)
    {f : MvPolynomial σ R} {k : ℕ} {a b : σ → R}
    (hb : ∀ i, eval b (coordinateBlowupSubst s p (X i)) = a i)
    (ha : eval a ((pderiv m)^[k + 1] f) ≠ 0)
    (h : ((k + 1 : ℕ) : ℕ∞) ≤ (coordinateBlowupSubst s p f).orderAt b) :
    ((pderiv m)^[k] (coordinateBlowupSubst s p f)).orderAt b = 1 := by
  refine orderAt_iterate_pderiv_eq_one h ?_
  have hab : (fun i ↦ eval b (coordinateBlowupSubst s p (X i))) = a := funext hb
  rwa [iterate_pderiv_coordinateBlowupSubst_of_notMem hm hmp, eval_coordinateBlowupSubst, hab]

end CommSemiring

section CommRing

variable [CommRing R] {s : Set σ} {m : σ}

/-- In the chart of a centre variable `Xₘ`, differentiation along `Xₘ` commutes with the
substitution modulo the ideal of the other centre variables. -/
theorem iterate_pderiv_coordinateBlowupSubst_self_sub_mem (hm : m ∈ s) (k : ℕ)
    (g : MvPolynomial σ R) :
    (pderiv m)^[k] (coordinateBlowupSubst s m g) - coordinateBlowupSubst s m ((pderiv m)^[k] g) ∈
      Ideal.span (X '' (s \ {m})) := by
  set J : Ideal (MvPolynomial σ R) := Ideal.span (X '' (s \ {m}))
  -- The ideal `J` is stable under differentiation along `Xₘ`.
  have hJ {x : MvPolynomial σ R} (hx : x ∈ J) : pderiv m x ∈ J := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [pderiv_X_of_ne (Set.mem_sdiff_singleton.mp hi).2]
      exact J.zero_mem
    | zero => simp
    | add x y _ _ hx hy => simpa using J.add_mem hx hy
    | smul a x hx' hx =>
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact J.add_mem (J.mul_mem_left a hx) (J.mul_mem_right _ hx')
  -- One differentiation commutes with the substitution modulo `J`.
  have step (g : MvPolynomial σ R) :
      pderiv m (coordinateBlowupSubst s m g) - coordinateBlowupSubst s m (pderiv m g) ∈ J := by
    induction g using MvPolynomial.induction_on with
    | C r => simp
    | add f g hf hg => simpa [add_sub_add_comm] using J.add_mem hf hg
    | mul_X g i hg =>
      have hX : pderiv m (coordinateBlowupSubst s m (X i)) -
          coordinateBlowupSubst s m (pderiv m (X i)) ∈ J := by
        obtain rfl | hi := eq_or_ne i m
        · simp
        by_cases his : i ∈ s
        · rw [coordinateBlowupSubst_X_of_mem s m his hi, Derivation.leibniz, pderiv_X_self,
            pderiv_X_of_ne hi, map_zero]
          simpa using Ideal.subset_span
            (Set.mem_image_of_mem X (Set.mem_sdiff_singleton.mpr ⟨his, hi⟩))
        · simp [coordinateBlowupSubst_X_of_notMem s m his, pderiv_X_of_ne hi]
      convert J.add_mem (J.mul_mem_left (coordinateBlowupSubst s m (X i)) hg)
        (J.mul_mem_left (coordinateBlowupSubst s m g) hX) using 1
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
      ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    convert J.add_mem (hJ ih) (step ((pderiv m)^[k] g)) using 1
    rw [map_sub]
    ring

/-- **The chart of the contact variable.** If the substitution of `f` for the chart of a centre
variable `Xₘ` is `Xₘ ^ d` times `f'`, then at a point `b` vanishing on the centre,
`d! f'(b) = ∂ᵈf/∂Xₘᵈ (b)`. Such a point lies over itself. -/
theorem factorial_smul_eval_of_coordinateBlowupSubst_self_eq (hm : m ∈ s)
    {f f' : MvPolynomial σ R} {d : ℕ} (hf : coordinateBlowupSubst s m f = X m ^ d * f')
    {b : σ → R} (hb : ∀ i ∈ s, b i = 0) :
    d.factorial • eval b f' = eval b ((pderiv m)^[d] f) := by
  -- The point `b` is its own image, and it kills the ideal of the other centre variables.
  have hbX (i : σ) : eval b (coordinateBlowupSubst s m (X i)) = b i := by
    obtain rfl | hi := eq_or_ne i m
    · simp
    by_cases his : i ∈ s
    · simp [coordinateBlowupSubst_X_of_mem s m his hi, hb i his]
    · simp [coordinateBlowupSubst_X_of_notMem s m his]
  have hJ : Ideal.span (X '' (s \ {m})) ≤ RingHom.ker (eval b) :=
    Ideal.span_le.mpr fun x ⟨i, hi, hx⟩ ↦ by
      simp [← hx, hb i (Set.mem_sdiff_singleton.mp hi).1]
  have h := RingHom.mem_ker.mp
    (hJ (iterate_pderiv_coordinateBlowupSubst_self_sub_mem hm d f))
  rw [map_sub, sub_eq_zero, hf, eval_iterate_pderiv_X_pow_mul (hb m hm),
    eval_coordinateBlowupSubst] at h
  simpa only [hbX] using h

/-- In the chart of a centre variable `Xₘ`, at a point `b` vanishing on the centre where the
`d`-th partial derivative of `f` along `Xₘ` does not vanish, the controlled transform `f'` has
order zero: the point lies outside the cosupport of `(f', d)` for `d > 0`. -/
theorem orderAt_eq_zero_of_coordinateBlowupSubst_self_eq (hm : m ∈ s)
    {f f' : MvPolynomial σ R} {d : ℕ} (hf : coordinateBlowupSubst s m f = X m ^ d * f')
    {b : σ → R} (hb : ∀ i ∈ s, b i = 0) (hd : eval b ((pderiv m)^[d] f) ≠ 0) :
    f'.orderAt b = 0 := by
  refine orderAt_eq_zero_iff.mpr fun h ↦ hd ?_
  rw [← factorial_smul_eval_of_coordinateBlowupSubst_self_eq hm hf hb, h, smul_zero]

end CommRing

end TauCeti
