/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
public import TauCeti.RingTheory.Perfectoid.FiniteFontaineTheta

/-!
# The cyclotomic period as a lift of `V(1)` along the finite Fontaine maps

Let `A` be a `p`-adically complete ring in which `p` is a nonzerodivisor but not a unit, such as
the valuation ring `O_C` of a complete algebraically closed extension `C` of `ℚ_p`. Let
`ε ∈ A♭ = PreTilt A p` be such that Fontaine's map `θ` kills the cyclotomic period
`ξ = Σ_{j<p} [ε ^ (1 / p)] ^ j`, for instance a compatible system of primitive `p`-power roots of
unity. This file shows that for every `r` the finite Fontaine map `θ_(r+1) : W(A♭) → W_(r+1)(A)`
sends `ξ` to `V(1)`, the Verschiebung of `1 ∈ W_r(A)`. Both have ghost components
`(0, p, …, p)`: `θ(ξ) = 0` and `θ(φ^(j+1)(ξ)) = p` since `ε♯ = 1`, and ghost components detect
Witt vectors over a ring without `p`-torsion.

Hence `V(θ_r x) = θ_(r+1)(ξ · φ⁻¹(x))` and `V(θ'_r x) = θ'_(r+1)(φ^(r+1)(ξ) · x)` for the
Frobenius-shifted maps `θ'_r = θ_r ∘ φ⁻ʳ`. Over such `A` the element `p` is not a lift of `V(1)`:
the zeroth Witt coordinate of `p ∈ W_(r+1)(A)` is `p ≠ 0`, while that of `V(1)` is zero. As a
consequence, when `θ` is surjective (as it is for `O_C`), every `θ_r` and every `θ'_r` is
surjective. These are the coefficient maps `A_inf → W_r(O_C)` along which `A_inf`-cohomology
specializes to the de Rham–Witt complexes.

## Main results

* `PreTilt.finiteFontaineTheta_xi`: `θ_(r+1)(ξ) = V(1)`.
* `PreTilt.verschiebung_finiteFontaineTheta_eq_xi_mul`: `V(θ_r x) = θ_(r+1)(ξ · φ⁻¹(x))`.
* `PreTilt.verschiebung_finiteFontaineThetaShifted_eq_frobeniusEquiv_pow_xi_mul`:
  `V(θ'_r x) = θ'_(r+1)(φ^(r+1)(ξ) · x)`.
* `PreTilt.surjective_finiteFontaineTheta`, `PreTilt.surjective_finiteFontaineThetaShifted`:
  if `θ` is surjective, so are `θ_r` and `θ'_r`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Lemma 3.2, Lemma 3.4 and Lemma 3.12.
-/

public section

namespace PreTilt

open TauCeti.Perfectoid TauCeti.WittVector _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- **The cyclotomic period lifts `V(1)`**: if `p` is a nonzerodivisor of `A` and Fontaine's map
kills `ξ`, then the finite Fontaine map `θ_(r+1)` sends `ξ` to the Verschiebung `V(1)` of
`1 ∈ W_r(A)`. -/
theorem finiteFontaineTheta_xi (ε : PreTilt A p) (hp : (p : A) ∈ nonZeroDivisors A)
    (hξ : fontaineTheta A p (xi p ε) = 0) (r : ℕ) :
    finiteFontaineTheta A p (r + 1) (xi p ε) = TruncatedWittVector.verschiebung r 1 := by
  -- Compare ghost components: both are `0` in degree zero and `p` in every positive degree.
  refine TruncatedWittVector.ghostComponents_injective hp (funext fun i ↦ ?_)
  dsimp only
  induction i using Fin.cases with
  | zero =>
    rw [ghostComponent_finiteFontaineTheta, TruncatedWittVector.ghostComponent_zero,
      TruncatedWittVector.verschiebung_coeff_zero, Fin.val_zero, Function.iterate_zero_apply, hξ]
  | succ j =>
    rw [ghostComponent_finiteFontaineTheta, TruncatedWittVector.ghostComponent_succ_verschiebung,
      map_one, mul_one, Fin.val_succ, ← _root_.WittVector.frobeniusEquiv_apply,
      fontaineTheta_iterate_frobeniusEquiv_succ_xi ε
        (untilt_eq_one_of_fontaineTheta_xi_eq_zero hξ)]

/-- **`θ_r` intertwines the Verschiebung with multiplication by `ξ`**: if `p` is a nonzerodivisor
of `A` and Fontaine's map kills `ξ`, then `V(θ_r x) = θ_(r+1)(ξ · φ⁻¹(x))`. -/
theorem verschiebung_finiteFontaineTheta_eq_xi_mul (ε : PreTilt A p)
    (hp : (p : A) ∈ nonZeroDivisors A) (hξ : fontaineTheta A p (xi p ε) = 0) (r : ℕ)
    (x : WittVector p (PreTilt A p)) :
    TruncatedWittVector.verschiebung r (finiteFontaineTheta A p r x) =
      finiteFontaineTheta A p (r + 1) (xi p ε * (frobeniusEquiv p (PreTilt A p)).symm x) :=
  verschiebung_finiteFontaineTheta (finiteFontaineTheta_xi ε hp hξ r) x

/-- **`θ'_r` intertwines the Verschiebung with multiplication by `φ^(r+1)(ξ)`**: if `p` is a
nonzerodivisor of `A` and Fontaine's map kills `ξ`, then `V(θ'_r x) = θ'_(r+1)(φ^(r+1)(ξ) · x)`. -/
theorem verschiebung_finiteFontaineThetaShifted_eq_frobeniusEquiv_pow_xi_mul (ε : PreTilt A p)
    (hp : (p : A) ∈ nonZeroDivisors A) (hξ : fontaineTheta A p (xi p ε) = 0) (r : ℕ)
    (x : WittVector p (PreTilt A p)) :
    TruncatedWittVector.verschiebung r (finiteFontaineThetaShifted A p r x) =
      finiteFontaineThetaShifted A p (r + 1)
        ((frobeniusEquiv p (PreTilt A p) ^ (r + 1)) (xi p ε) * x) :=
  verschiebung_finiteFontaineThetaShifted (finiteFontaineTheta_xi ε hp hξ r) x

/-- **Surjectivity of the finite Fontaine maps**: if `p` is a nonzerodivisor of `A`, Fontaine's
map `θ` is surjective and some `ξ = xi p ε` lies in its kernel, then every `θ_r` is surjective. -/
theorem surjective_finiteFontaineTheta (ε : PreTilt A p) (hp : (p : A) ∈ nonZeroDivisors A)
    (hθ : Function.Surjective (fontaineTheta A p)) (hξ : fontaineTheta A p (xi p ε) = 0)
    (r : ℕ) : Function.Surjective (finiteFontaineTheta A p r) :=
  TauCeti.WittVector.surjective_finiteFontaineTheta hθ
    fun s _ ↦ ⟨xi p ε, finiteFontaineTheta_xi ε hp hξ s⟩

/-- **Surjectivity of the Frobenius-shifted finite Fontaine maps**: if `p` is a nonzerodivisor of
`A`, Fontaine's map `θ` is surjective and some `ξ = xi p ε` lies in its kernel, then every
`θ'_r = θ_r ∘ φ⁻ʳ` is surjective. -/
theorem surjective_finiteFontaineThetaShifted (ε : PreTilt A p)
    (hp : (p : A) ∈ nonZeroDivisors A) (hθ : Function.Surjective (fontaineTheta A p))
    (hξ : fontaineTheta A p (xi p ε) = 0) (r : ℕ) :
    Function.Surjective (finiteFontaineThetaShifted A p r) :=
  (surjective_finiteFontaineThetaShifted_iff r).mpr (surjective_finiteFontaineTheta ε hp hθ hξ r)

end PreTilt
