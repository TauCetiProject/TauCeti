/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.TriangularGroup
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.MellinTransform.Deriv

/-!
# The signed Mellin realization of the triangular group

The representations `T_χ`, `χ = (σ, ω)`, of the triangular group act on functions on the line by
`(T_χ(g) f)(x) = e^{ωτ + σ(dx + b)} f(e^τ x + a)` (`TauCeti.triangularAction`).
The **signed Mellin transforms** `F_±(λ) = ∫_0^∞ x^{λ-1} f(±x) dx` (`TauCeti.signedMellin`,
the sign `ε = ±1` a unit of `ℤ`) diagonalize the dilations and the centre:
`T_χ(dilation τ)` multiplies `F_ε(λ)` by `e^{(ω - λ)τ}` and `T_χ(centralElement b)` by `e^{σb}`
(`TauCeti.signedMellin_dilation_centre`). The infinitesimal operators (see
`TauCeti.hasDerivAt_triangularAction`) become shifts of the Mellin variable: for `C¹` functions
with compact support away from `0`, `(f')_ε(λ) = -ε(λ - 1) F_ε(λ - 1)`, and always
`(x f)_ε(λ) = ε F_ε(λ + 1)` (`TauCeti.signedMellin_infinitesimal`).

## Main definitions

* `TauCeti.signedMellin f ε λ`: the Mellin transform of `x ↦ f(εx)` at `λ`.

## Main results

* `TauCeti.signedMellin_dilation_centre`: dilations and central elements in the signed Mellin
  realization.
* `TauCeti.signedMellin_infinitesimal`: the infinitesimal operators in the signed Mellin
  realization.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §5.1.3 (6)–(8), pp. 210–211.

Adapted from B. Braams, `lean-SFVK`, `SFVK/AffineHeisenberg/Triangular.lean`
(<https://github.com/bjbraams/lean-SFVK>).
-/

public section

noncomputable section

open Complex

namespace TauCeti

open TriangularGroup

/-! ### The signed Mellin transforms -/

/-- The **signed Mellin transform** `F_ε(λ) = ∫_0^∞ x^{λ-1} f(εx) dx` for a sign `ε ∈ ℤˣ`. -/
def signedMellin (f : ℝ → ℂ) (ε : ℤˣ) (lam : ℂ) : ℂ :=
  mellin (fun x => f (((ε : ℤ) : ℝ) * x)) lam

/-- The signed Mellin transform is the Mellin transform of `x ↦ f(εx)`. -/
theorem signedMellin_def (f : ℝ → ℂ) (ε : ℤˣ) (lam : ℂ) :
    signedMellin f ε lam = mellin (fun x => f (((ε : ℤ) : ℝ) * x)) lam :=
  (rfl)

/-- **Diagonal and central elements.** In the signed Mellin realization, `T_χ(dilation τ)` acts
by `e^{(ω - λ)τ}` and `T_χ(centralElement b)` by `e^{σb}`. -/
theorem signedMellin_dilation_centre (σ ω : ℂ) (f : ℝ → ℂ) (ε : ℤˣ) (lam : ℂ) (τ b : ℝ) :
    signedMellin (triangularAction σ ω (dilation τ) f) ε lam =
      exp ((ω - lam) * τ) * signedMellin f ε lam ∧
    signedMellin (triangularAction σ ω (centralElement b) f) ε lam =
      exp (σ * b) * signedMellin f ε lam := by
  have hpow : ((Real.exp τ : ℝ) : ℂ) ^ (-lam) = exp (-lam * τ) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero τ)),
      ← ofReal_log (Real.exp_pos τ).le, Real.log_exp, mul_comm]
  constructor
  · have hF : (fun x : ℝ => triangularAction σ ω (dilation τ) f (((ε : ℤ) : ℝ) * x)) =
        fun x => exp (ω * τ) • (fun y => f (((ε : ℤ) : ℝ) * y)) (Real.exp τ * x) := by
      funext x
      simp only [triangularAction_apply, triangularCocycle_def, dilation, ofReal_zero, zero_mul,
        add_zero, mul_zero, smul_eq_mul]
      congr 2
      ring
    rw [signedMellin_def, hF, mellin_const_smul,
      mellin_comp_mul_left (fun y => f (((ε : ℤ) : ℝ) * y)) _ (Real.exp_pos τ), hpow,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← exp_add, signedMellin_def]
    congr 2
    ring
  · have hF : (fun x : ℝ => triangularAction σ ω (centralElement b) f (((ε : ℤ) : ℝ) * x)) =
        fun x => exp (σ * b) • f (((ε : ℤ) : ℝ) * x) := by
      funext x
      simp only [triangularAction_apply, triangularCocycle_def, centralElement, ofReal_zero,
        zero_mul, zero_add, mul_zero, Real.exp_zero, one_mul, add_zero, smul_eq_mul]
    rw [signedMellin_def, hF, mellin_const_smul, smul_eq_mul, signedMellin_def]

/-- **Infinitesimal operators** in the signed Mellin realization. For a `C¹` function `f` with
compact support not containing `0`, `(f')_ε(λ) = -ε(λ - 1) F_ε(λ - 1)`; for every `f`,
`(x f)_ε(λ) = ε F_ε(λ + 1)`. -/
theorem signedMellin_infinitesimal (f : ℝ → ℂ) (ε : ℤˣ) (lam : ℂ) :
    (ContDiff ℝ 1 f → HasCompactSupport f → (0 : ℝ) ∉ tsupport f →
      signedMellin (deriv f) ε lam = -(((ε : ℤ) : ℂ) * (lam - 1)) * signedMellin f ε (lam - 1)) ∧
    signedMellin (fun x => (x : ℂ) * f x) ε lam = ((ε : ℤ) : ℂ) * signedMellin f ε (lam + 1) := by
  set r : ℝ := ((ε : ℤ) : ℝ) with hr
  have hr2 : (r : ℂ) * r = 1 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [hr, h]
  have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hr2
  have hcoord : (r : ℂ) = ((ε : ℤ) : ℂ) := ofReal_intCast _
  set F : ℝ → ℂ := fun x => f (r * x) with hFdef
  constructor
  · intro hf hfc hf0
    let e := Homeomorph.mulLeft₀ r hr0
    have hFe : F = f ∘ e := by
      funext x
      simp [F, e]
    have hFc : ContDiff ℝ 1 F := hf.comp (contDiff_const.mul contDiff_id)
    have hFcs : HasCompactSupport F := hFe ▸ hfc.comp_homeomorph e
    have hF0 : (0 : ℝ) ∉ tsupport F := by
      rw [hFe, tsupport_comp_eq_preimage]
      simpa only [Set.mem_preimage, e, Homeomorph.coe_mulLeft₀, mul_zero] using hf0
    -- the chain rule: `F' x = r f'(r x)`, and `r² = 1`
    have hder (x : ℝ) : deriv f (r * x) = (r : ℂ) • deriv F x := by
      have hd : HasDerivAt (fun y => f (r * y)) ((r * 1) • deriv f (r * x)) x :=
        (hf.differentiable one_ne_zero (r * x)).hasDerivAt.scomp x
          ((hasDerivAt_id' x).const_mul r)
      rw [hFdef, hd.deriv, mul_one, Complex.real_smul, smul_eq_mul, ← mul_assoc, hr2, one_mul]
    rw [signedMellin_def, ← hr, funext hder, mellin_const_smul, mellin_deriv hFc hFcs hF0,
      signedMellin_def, ← hr, smul_eq_mul, smul_eq_mul, ← hcoord]
    ring
  · have hfun : (fun x : ℝ => ((r * x : ℝ) : ℂ) * f (r * x)) =
        fun x : ℝ => (r : ℂ) • ((x : ℂ) ^ (1 : ℂ) • F x) := by
      funext x
      simp only [hFdef, ofReal_mul, cpow_one, smul_eq_mul, mul_assoc]
    rw [signedMellin_def, ← hr, hfun, mellin_const_smul, smul_eq_mul, mellin_cpow_smul,
      signedMellin_def, hcoord]

end TauCeti
