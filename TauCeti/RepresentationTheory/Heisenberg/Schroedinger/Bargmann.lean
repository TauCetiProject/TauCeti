/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.EntireHilbertSpace
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.GeneratingFunction
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.HilbertBasis
public import TauCeti.RepresentationTheory.Multiplier.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Reindex
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# The Bargmann transform of the line in the Hermite basis

The Bargmann transform is the unitary map `B` from `L²(ℝ)` onto the Bargmann space of entire
functions of one variable, square-integrable for the measure `π⁻¹ e^{-|ζ|²} dζ`
(`TauCeti.Fock.bargmannSpace (Fin 1)`), that sends the Hermite function `ψₙ` to the monomial
`ζⁿ / √n!`. This file constructs it from the two Hilbert bases and proves that it is the integral
transform

`(B f)(ζ) = ∫ G_ζ(u) f(u) du`, `G_ζ(u) = π^{-1/4} exp (-u²/2 + √2 ζ u - ζ²/2)`,

for every `f ∈ L²(ℝ)` and every `ζ`. The Bargmann kernel `G_ζ(u)` is the generating function of the
Hermite functions, `TauCeti.coherentState ζ u`.

The Heisenberg group, with law `(x, y, z)(x', y', z') = (x + x', y + y', z + z' + x y')`, acts on
functions on the line by the Schrödinger operators `(U(x, y, z) f)(u) = e^{i(z + yu)} f(u + x)`. The
Bargmann transform carries `U(x, y, z)` to the operator

`F ↦ e^{i(z - xy/2)} e^{-|w|²/4 - conj w ζ/√2} F(ζ + w/√2)`, `w = x + iy`,

on functions of `ζ` (`TauCeti.fockHeisenbergAction`).

## Main definitions

* `TauCeti.hermiteBargmannTransform`: the unitary map `B`.
* `TauCeti.fockHeisenbergAction`: the action of the Heisenberg group on functions on `ℂ`.

## Main results

* `TauCeti.hermiteBargmannTransform_hermiteFunctionLp` and
  `TauCeti.hermiteBargmannTransform_symm_monomialBasis`: the correspondence between the Hermite
  and monomial bases.
* `TauCeti.representative_hermiteBargmannTransform_hermiteFunctionLp`: `(B ψₙ)(ζ) = ζⁿ / √n!`.
* `TauCeti.representative_hermiteBargmannTransform`: `(B f)(ζ) = ∫ G_ζ(u) f(u) du`.
* `TauCeti.fockHeisenbergAction_one`, `TauCeti.fockHeisenbergAction_mul`: the operators
  `fockHeisenbergAction p` are an action of the Heisenberg group.
* `TauCeti.integral_coherentState_mul_cexp_mul_comp_add`: the intertwining identity for the
  integral transform of an arbitrary function.
* `TauCeti.representative_hermiteBargmannTransform_eq_fockHeisenbergAction`: the intertwining
  identity on `L²(ℝ)`.

## Implementation notes

`TauCeti.Fock.bargmannTransform` is the Segal–Bargmann transform of `L²` of a Euclidean space of any
dimension. It is obtained from the Stone–von Neumann theorem and is characterized by its
intertwining property and its value on the vacuum vector, which on the line is
`(2/π)^{1/4} exp (-u²)`. The transform of this file is normalized for the Hermite functions, whose
vacuum vector is `ψ₀(u) = π^{-1/4} exp (-u²/2)`, and is given by an explicit kernel.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §12.1.7, pp. 418–420.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel / PWN, 1984, §12.1,
  (12.1.6)–(12.1.8) and Lemma 12.1.1, pp. 425–427.
* W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968, §4-13,
  (4.111)–(4.114), pp. 117–118.
-/

public section

noncomputable section

open Complex MeasureTheory TauCeti.Fock TauCeti.Fock.BargmannSpace
open scoped ComplexConjugate InnerProductSpace Nat

namespace TauCeti

/-! ### The transform and its kernel -/

/-- The **Bargmann transform** of the line: the unitary map from `L²(ℝ)` onto the Bargmann space of
entire functions of one variable that sends the Hermite function `ψₙ` to `ζⁿ / √n!`
(`TauCeti.representative_hermiteBargmannTransform_hermiteFunctionLp`). It is the integral transform
with kernel `TauCeti.coherentState` (`TauCeti.representative_hermiteBargmannTransform`). -/
def hermiteBargmannTransform : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] bargmannSpace (Fin 1) :=
  (hermiteHilbertBasis ℂ).equiv (monomialBasis (Fin 1)) (Finsupp.uniqueEquiv 0).symm

/-- The Bargmann transform sends `ψₙ` to the `n`-th vector of the monomial basis. -/
theorem hermiteBargmannTransform_hermiteFunctionLp (n : ℕ) :
    hermiteBargmannTransform (hermiteFunctionLp ℂ n) =
      monomialBasis (Fin 1) (Finsupp.single 0 n) := by
  rw [hermiteBargmannTransform, ← coe_hermiteHilbertBasis, HilbertBasis.equiv_apply_basis,
    Finsupp.uniqueEquiv_symm_apply]

/-- The inverse Bargmann transform sends the `n`-th monomial basis vector to `ψₙ`. -/
theorem hermiteBargmannTransform_symm_monomialBasis (n : ℕ) :
    hermiteBargmannTransform.symm (monomialBasis (Fin 1) (Finsupp.single 0 n)) =
      hermiteFunctionLp ℂ n :=
  hermiteBargmannTransform.symm_apply_eq.mpr (hermiteBargmannTransform_hermiteFunctionLp n).symm

/-- The Bargmann transform of the Hermite function `ψₙ` is `ζ ↦ ζⁿ / √n!`. -/
@[simp]
theorem representative_hermiteBargmannTransform_hermiteFunctionLp (n : ℕ) (z : Fin 1 → ℂ) :
    representative (hermiteBargmannTransform (hermiteFunctionLp ℂ n)) z =
      z 0 ^ n / Real.sqrt (n ! : ℝ) := by
  rw [hermiteBargmannTransform_hermiteFunctionLp, representative_monomialBasis]
  simp [div_eq_inv_mul, MvPolynomial.eval_monomial]

/-- **The Bargmann transform is an integral transform**: for `f ∈ L²(ℝ)` and every `ζ`,
`(B f)(ζ) = ∫ π^{-1/4} exp (-u²/2 + √2 ζ u - ζ²/2) f(u) du`. -/
theorem representative_hermiteBargmannTransform (f : Lp ℂ 2 (volume : Measure ℝ))
    (z : Fin 1 → ℂ) :
    representative (hermiteBargmannTransform f) z = ∫ u, coherentState (z 0) u * f u := by
  -- apply the evaluation at `z` after `B` to the Hermite expansion of `f`
  have h := (hasSum_hermiteFunctionLp_expansion f).mapL
    ((evalCLM z).comp (hermiteBargmannTransform : _ →L[ℂ] bargmannSpace (Fin 1)))
  simp only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
    LinearIsometryEquiv.coe_coe'', evalCLM_apply,
    representative_hermiteBargmannTransform_hermiteFunctionLp] at h
  simp only [mul_comm (coherentState _ _)]
  refine h.unique ((hasSum_integral_mul_hermiteFunction_mul_pow (Lp.memLp f) (z 0)).congr_fun
    fun n ↦ ?_)
  have hn := inner_hermiteFunctionLp_toLp (𝕜 := ℂ) (Lp.memLp f) n
  rw [Lp.toLp_coeFn] at hn
  simp only [hn, Complex.real_smul, mul_comm (hermiteFunction n _ : ℂ)]

/-! ### The action of the Heisenberg group -/

/-- The action of the Heisenberg group on functions on `ℂ` that corresponds to the Schrödinger
operators `(U(x, y, z) f)(u) = e^{i(z + yu)} f(u + x)` under the Bargmann transform: with
`w = x + iy`, the element `(x, y, z)` sends `F` to
`ζ ↦ e^{i(z - xy/2)} e^{-|w|²/4 - conj w ζ/√2} F(ζ + w/√2)`. -/
def fockHeisenbergAction (p : HeisenbergGroup ℝ) (F : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  cexp ((p.z - p.x * p.y / 2 : ℝ) * I) *
    cexp (-(‖(⟨p.x, p.y⟩ : ℂ)‖ ^ 2 / 4 : ℝ) - conj (⟨p.x, p.y⟩ : ℂ) * ζ / Real.sqrt 2) *
      F (ζ + ⟨p.x, p.y⟩ / Real.sqrt 2)

/-- The Fock action in the complex coordinate `w = x + iy`. -/
theorem fockHeisenbergAction_def (p : HeisenbergGroup ℝ) (F : ℂ → ℂ) (ζ : ℂ) :
    fockHeisenbergAction p F ζ =
      cexp ((p.z - p.x * p.y / 2 : ℝ) * I) *
        cexp (-(‖(⟨p.x, p.y⟩ : ℂ)‖ ^ 2 / 4 : ℝ) - conj (⟨p.x, p.y⟩ : ℂ) * ζ / Real.sqrt 2) *
          F (ζ + ⟨p.x, p.y⟩ / Real.sqrt 2) :=
  (rfl)

/-- The Fock action in real coordinates, with one exponential. -/
theorem fockHeisenbergAction_apply (p : HeisenbergGroup ℝ) (F : ℂ → ℂ) (ζ : ℂ) :
    fockHeisenbergAction p F ζ =
      cexp ((p.z - p.x * p.y / 2) * I - (p.x ^ 2 + p.y ^ 2) / 4 -
        (p.x - p.y * I) * ζ / Real.sqrt 2) * F (ζ + (p.x + p.y * I) / Real.sqrt 2) := by
  rw [fockHeisenbergAction_def, ← Complex.exp_add, mk_eq_add_mul_I, Complex.sq_norm,
    normSq_add_mul_I]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  push_cast
  ring_nf

namespace FockHeisenberg

/-- Translation of the Fock coordinate by `-(x + iy)/√2`. -/
scoped instance : MulAction (HeisenbergGroup ℝ) ℂ where
  smul p ζ := ζ - (p.x + p.y * I) / Real.sqrt 2
  one_smul ζ := by
    change ζ - ((1 : HeisenbergGroup ℝ).x + (1 : HeisenbergGroup ℝ).y * I) / Real.sqrt 2 = ζ
    simp
  mul_smul p q ζ := by
    change ζ - ((p * q).x + (p * q).y * I) / Real.sqrt 2 =
      ζ - (q.x + q.y * I) / Real.sqrt 2 - (p.x + p.y * I) / Real.sqrt 2
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, Complex.ofReal_add]
    ring

/-- The translation underlying the Fock action. -/
theorem smul_eq (p : HeisenbergGroup ℝ) (ζ : ℂ) :
    p • ζ = ζ - (p.x + p.y * I) / Real.sqrt 2 :=
  (rfl)

/-- The inverse translation used in the multiplier action. -/
theorem inv_smul_eq (p : HeisenbergGroup ℝ) (ζ : ℂ) :
    p⁻¹ • ζ = ζ + (p.x + p.y * I) / Real.sqrt 2 := by
  rw [smul_eq, HeisenbergGroup.inv_x, HeisenbergGroup.inv_y]
  push_cast
  ring

end FockHeisenberg

open scoped FockHeisenberg

/-- The exponential multiplier in the Fock action. -/
def fockHeisenbergCocycle (p : HeisenbergGroup ℝ) (ζ : ℂ) : ℂ :=
  cexp ((p.z - p.x * p.y / 2) * I - (p.x ^ 2 + p.y ^ 2) / 4 -
    (p.x - p.y * I) * ζ / Real.sqrt 2)

/-- The Fock multiplier in real coordinates. -/
theorem fockHeisenbergCocycle_apply (p : HeisenbergGroup ℝ) (ζ : ℂ) :
    fockHeisenbergCocycle p ζ =
      cexp ((p.z - p.x * p.y / 2) * I - (p.x ^ 2 + p.y ^ 2) / 4 -
        (p.x - p.y * I) * ζ / Real.sqrt 2) :=
  (rfl)

/-- The Fock multiplier satisfies the normalized cocycle identity. -/
theorem isMultiplierCocycle_fockHeisenbergCocycle :
    IsMultiplierCocycle fockHeisenbergCocycle := by
  refine .mk' (by simp [fockHeisenbergCocycle_apply]) ?_
  intro p q ζ
  rw [FockHeisenberg.inv_smul_eq]
  simp only [fockHeisenbergCocycle_apply, HeisenbergGroup.mul_x, HeisenbergGroup.mul_y,
    HeisenbergGroup.mul_z, ← Complex.exp_add]
  push_cast
  congr 1
  field_simp [Complex.ofReal_sqrt_ne_zero two_pos]
  linear_combination
    4 * (I * (p.x * q.y - q.x * p.y) - p.x * q.x - p.y * q.y) * Complex.sq_ofReal_sqrt_two -
      8 * (p.y : ℂ) * q.y * I_sq

/-- The multiplier action of the Fock cocycle is the Fock action. -/
theorem multiplierAction_fockHeisenbergCocycle :
    multiplierAction fockHeisenbergCocycle = fockHeisenbergAction := by
  funext p F ζ
  rw [multiplierAction_apply, FockHeisenberg.inv_smul_eq, fockHeisenbergAction_apply,
    fockHeisenbergCocycle_apply]

/-- The unit of the Heisenberg group acts trivially. -/
@[simp]
theorem fockHeisenbergAction_one (F : ℂ → ℂ) : fockHeisenbergAction 1 F = F := by
  rw [← multiplierAction_fockHeisenbergCocycle]
  exact isMultiplierCocycle_fockHeisenbergCocycle.multiplierAction_one F

/-- `fockHeisenbergAction` is multiplicative in the group element. -/
theorem fockHeisenbergAction_mul (p q : HeisenbergGroup ℝ) (F : ℂ → ℂ) :
    fockHeisenbergAction (p * q) F = fockHeisenbergAction p (fockHeisenbergAction q F) := by
  rw [← multiplierAction_fockHeisenbergCocycle]
  exact isMultiplierCocycle_fockHeisenbergCocycle.multiplierAction_mul p q F

/-- **The intertwining identity for the Bargmann kernel**: for every function `f` on the line, the
integral transform of `u ↦ e^{i(z + yu)} f(u + x)` is `fockHeisenbergAction (x, y, z)` applied to
the integral transform of `f`. -/
theorem integral_coherentState_mul_cexp_mul_comp_add (p : HeisenbergGroup ℝ) (f : ℝ → ℂ) (ζ : ℂ) :
    ∫ u, coherentState ζ u * (cexp ((p.z + p.y * u : ℝ) * I) * f (u + p.x)) =
      fockHeisenbergAction p (fun η ↦ ∫ u, coherentState η u * f u) ζ := by
  rw [fockHeisenbergAction_apply, ← integral_const_mul,
    ← integral_add_right_eq_self (fun u : ℝ ↦ _ * (coherentState _ u * f u)) p.x]
  congr 1 with u
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [coherentState_def, coherentState_def, div_mul_eq_mul_div, mul_div_assoc', ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [Complex.ofReal_sqrt_ne_zero two_pos]
  linear_combination
    (2 * (p.y : ℂ) ^ 2 - 2 * p.x ^ 2 - 4 * I * p.x * p.y - 8 * p.x * Real.sqrt 2 * ζ) *
      Complex.sq_ofReal_sqrt_two + 4 * (p.y : ℂ) ^ 2 * I_sq

/-- **The Bargmann transform intertwines the Schrödinger operators with
`fockHeisenbergAction`**: if `g ∈ L²(ℝ)` is `U(x, y, z) f`, that is `g(u) = e^{i(z + yu)} f(u + x)`
for almost every `u`, then `B g = fockHeisenbergAction (x, y, z) (B f)`. -/
theorem representative_hermiteBargmannTransform_eq_fockHeisenbergAction (p : HeisenbergGroup ℝ)
    {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (h : g =ᵐ[volume] fun u ↦ cexp ((p.z + p.y * u : ℝ) * I) * f (u + p.x)) (z : Fin 1 → ℂ) :
    representative (hermiteBargmannTransform g) z =
      fockHeisenbergAction p
        (fun ζ ↦ representative (hermiteBargmannTransform f) fun _ ↦ ζ) (z 0) := by
  simp only [representative_hermiteBargmannTransform]
  rw [← integral_coherentState_mul_cexp_mul_comp_add]
  refine integral_congr_ae ?_
  filter_upwards [h] with u hu
  rw [hu]

end TauCeti
