/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.HermiteMatrixElement
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic
import TauCeti.MeasureTheory.Function.Lp.Modulation

/-!
# Addition theorem and orthogonality of the Hermite matrix elements

The matrix elements `E_{mn}(x, y, z) = ⟪ψₘ, U(x, y, z) ψₙ⟫` of the Schrödinger operators
`(U(x, y, z) f)(u) = e^{i(z + yu)} f(u + x)` in the basis of Hermite functions
(`TauCeti.hermiteMatrixElement`) satisfy two families of identities.

* **Addition theorem.** Since `U` is a representation of the Heisenberg group and the Hermite
  functions are a Hilbert basis of `L²(ℝ)`, `∑ₖ E_{mk}(g) E_{kn}(h) = E_{mn}(g h)`. Here it is
  proved from the integral formula: `E_{mk}(g) = ∫ ψₖ A` and `E_{kn}(h) = ∫ ψₖ B` for the
  functions `A(v) = e^{i(z_g - y_g x_g + y_g v)} ψₘ(v - x_g)` and `B = U(h) ψₙ` of `L²(ℝ)`, so the
  sum is `∫ A B` by Parseval's identity, and a translation turns `∫ A B` into the integral
  formula for `E_{mn}(g h)`.
* **Orthogonality.** On the plane `z = 0`, which parametrises the group modulo its centre,
  `∫∫ E_{mn}(x, y, 0) conj E_{m'n'}(x, y, 0) dx dy = 2π δ_{mm'} δ_{nn'}`. For fixed `x` the
  function `y ↦ E_{mn}(x, y, 0)` is a Fourier transform of the Schwartz function
  `u ↦ ψₘ(u) ψₙ(u + x)`; Plancherel's theorem evaluates the integral over `y`, and Fubini's theorem
  and the orthonormality of the Hermite functions evaluate the integral over `x`.

## Main results

* `TauCeti.hermiteMatrixElement_eq_integral_sub`: the integral formula with the operator moved to
  the first slot, `E_{mn}(x, y, z) = ∫ ψₙ(v) e^{i(z - yx + yv)} ψₘ(v - x) dv`.
* `TauCeti.hasSum_hermiteMatrixElement_mul`: the addition theorem.
* `TauCeti.continuous_hermiteMatrixElement`: `E_{mn}` is continuous in `(x, y, z)`.
* `TauCeti.memLp_two_hermiteMatrixElement`: `(x, y) ↦ E_{mn}(x, y, 0)` is square integrable.
* `TauCeti.integral_hermiteMatrixElement`: the orthogonality relations.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §12.1.6, (11)–(13), pp. 417–418.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel / PWN, 1984, §12.2,
  (12.2.2)–(12.2.4), p. 430.
* W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968, §4-15, Theorem 4.3
  and (4.127), pp. 124–125.

The proof of the orthogonality relations is adapted from `SFVK/AffineHeisenberg/Schrodinger.lean`
(`memLp_hermiteMatrixElement`, `integral_hermiteMatrixElement`) of B. Braams, `lean-SFVK`,
<https://github.com/bjbraams/lean-SFVK>.
-/

public section

open Complex MeasureTheory
open scoped Real ComplexConjugate FourierTransform SchwartzMap

namespace TauCeti

/-! ### The addition theorem -/

/-- The Hermite matrix element with the Schrödinger operator moved to the first slot:
`E_{mn}(x, y, z) = ∫ ψₙ(v) e^{i(z - yx + yv)} ψₘ(v - x) dv`. -/
theorem hermiteMatrixElement_eq_integral_sub (m n : ℕ) (x y z : ℝ) :
    hermiteMatrixElement m n x y z =
      ∫ v : ℝ, (hermiteFunction n v : ℂ) *
        (cexp (↑(z - y * x + y * v) * I) * hermiteFunction m (v - x)) := by
  rw [hermiteMatrixElement_eq_integral, ← integral_sub_right_eq_self _ x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [sub_add_cancel]
  rw [show z + y * (v - x) = z - y * x + y * v by ring]
  ring

/-- **Addition theorem for the Hermite matrix elements.** For elements `g`, `h` of the real
Heisenberg group, `∑ₖ E_{mk}(g) E_{kn}(h) = E_{mn}(g h)`. -/
theorem hasSum_hermiteMatrixElement_mul (m n : ℕ) (g h : HeisenbergGroup ℝ) :
    HasSum (fun k ↦ hermiteMatrixElement m k g.x g.y g.z * hermiteMatrixElement k n h.x h.y h.z)
      (hermiteMatrixElement m n (g * h).x (g * h).y (g * h).z) := by
  have hA := (memLp_two_hermiteFunction m).ofReal
    |>.cexp_ofReal_mul_I_mul_comp_add_right (-g.x) g.y (g.z - g.y * g.x)
  simp only [← sub_eq_add_neg] at hA
  have hB := (memLp_two_hermiteFunction n).ofReal
    |>.cexp_ofReal_mul_I_mul_comp_add_right h.x h.y h.z
  have hsum := hasSum_integral_hermiteFunction_smul_mul_integral hA hB
  have hk (k : ℕ) :
      hermiteMatrixElement m k g.x g.y g.z * hermiteMatrixElement k n h.x h.y h.z =
        (∫ v : ℝ, hermiteFunction k v • (cexp (↑(g.z - g.y * g.x + g.y * v) * I) *
          (hermiteFunction m (v - g.x) : ℂ))) *
        ∫ u : ℝ, hermiteFunction k u • (cexp (↑(h.z + h.y * u) * I) *
          (hermiteFunction n (u + h.x) : ℂ)) := by
    rw [hermiteMatrixElement_eq_integral_sub m k, hermiteMatrixElement_eq_integral k n]
    simp only [real_smul]
  -- The translation `v = u + g.x` turns `∫ A B` into the integral formula for `E_{mn}(g h)`.
  have hmul : hermiteMatrixElement m n (g * h).x (g * h).y (g * h).z =
      ∫ v : ℝ, cexp (↑(g.z - g.y * g.x + g.y * v) * I) * (hermiteFunction m (v - g.x) : ℂ) *
        (cexp (↑(h.z + h.y * v) * I) * (hermiteFunction n (v + h.x) : ℂ)) := by
    rw [hermiteMatrixElement_eq_integral, ← integral_sub_right_eq_self _ g.x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.mul_z]
    rw [show v - g.x + (g.x + h.x) = v + h.x by ring,
      show g.z + h.z + g.x * h.y + (g.y + h.y) * (v - g.x) =
        (g.z - g.y * g.x + g.y * v) + (h.z + h.y * v) by ring, ofReal_add, add_mul,
      Complex.exp_add]
    ring
  rw [hmul]
  simp only [hk]
  exact hsum

/-! ### Orthogonality -/

/-- The Hermite matrix elements are continuous functions of `(x, y, z)`. -/
theorem continuous_hermiteMatrixElement (m n : ℕ) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ hermiteMatrixElement m n p.1 p.2.1 p.2.2 := by
  simp only [hermiteMatrixElement_eq_sum]
  fun_prop

/-- The pointwise product `u ↦ ψₘ(u) ψₙ(u + x)` of a Hermite function and a translated Hermite
function, as a complex Schwartz function. -/
private noncomputable def hermiteProductSchwartz (m n : ℕ) (x : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM
    (SchwartzMap.smulLeftCLM ℝ (hermiteFunction m)
      (SchwartzMap.compCLMOfAntilipschitz ℝ
        (Function.HasTemperateGrowth.id'.add (Function.HasTemperateGrowth.const x))
        (isometry_add_right x).antilipschitzWith
        (hermiteSchwartzMap n)))

/-- The values of `hermiteProductSchwartz m n x` are `ψₘ(t) ψₙ(t + x)`. -/
private theorem hermiteProductSchwartz_apply (m n : ℕ) (x t : ℝ) :
    hermiteProductSchwartz m n x t =
      ((hermiteFunction m t * hermiteFunction n (t + x) : ℝ) : ℂ) := by
  have hm : (hermiteFunction m).HasTemperateGrowth := by
    simpa only [coe_hermiteSchwartzMap] using (hermiteSchwartzMap m).hasTemperateGrowth
  simp only [hermiteProductSchwartz, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    SchwartzMap.smulLeftCLM_apply hm, SchwartzMap.compCLMOfAntilipschitz_apply,
    Function.comp_apply, smul_eq_mul, hermiteSchwartzMap_apply, Pi.add_apply]

/-- At central coordinate `0`, the Hermite matrix element is the Fourier transform of
`u ↦ ψₘ(u) ψₙ(u + x)` at the frequency `-y / (2π)`. -/
private theorem hermiteMatrixElement_eq_fourier (m n : ℕ) (x y : ℝ) :
    hermiteMatrixElement m n x y 0 = 𝓕 (hermiteProductSchwartz m n x) (-(2 * π)⁻¹ * y) := by
  rw [hermiteMatrixElement_eq_integral, SchwartzMap.fourier_coe, Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  have hExp : ((2 : ℝ) : ℂ) * π * ↑(-(t * (-(2 * π)⁻¹ * y))) = ↑(y * t) := by
    rw [← ofReal_mul, ← ofReal_mul]
    congr 1
    field_simp
  simp only [zero_add, Circle.smul_def, Real.fourierChar_apply, Real.inner_apply,
    hermiteProductSchwartz_apply, ofReal_mul, smul_eq_mul]
  rw [hExp]
  push_cast
  ring

/-- The function `(x, t) ↦ ψᵢ(t) ψᵢ'(t) ψⱼ(t + x) ψⱼ'(t + x)` is integrable on the plane. -/
private theorem integrable_hermiteFunction_mul_comp_add (i i' j j' : ℕ) :
    Integrable (Function.uncurry fun x t : ℝ ↦ (hermiteFunction i t : ℂ) * hermiteFunction i' t *
      ((hermiteFunction j (t + x) : ℂ) * hermiteFunction j' (t + x)))
      ((volume : Measure ℝ).prod volume) :=
  (measurePreserving_prod_add_swap (volume : Measure ℝ) (volume : Measure ℝ))
    |>.integrable_comp_of_integrable <|
      ((memLp_two_hermiteFunction i).ofReal.integrable_mul
        (memLp_two_hermiteFunction i').ofReal).mul_prod
      ((memLp_two_hermiteFunction j).ofReal.integrable_mul (memLp_two_hermiteFunction j').ofReal)

/-- For fixed `x`, Plancherel's theorem in `y`: the integral of
`E_{mn}(x, y, 0) conj E_{m'n'}(x, y, 0)` over `y` is `2π ∫ ψₘ(t) ψₙ(t + x) ψₘ'(t) ψₙ'(t + x) dt`. -/
private theorem integral_hermiteMatrixElement_mul_conj (m n m' n' : ℕ) (x : ℝ) :
    ∫ y : ℝ, hermiteMatrixElement m n x y 0 * conj (hermiteMatrixElement m' n' x y 0) =
      (2 * π : ℂ) * ∫ t : ℝ, (hermiteFunction m t : ℂ) * hermiteFunction m' t *
        ((hermiteFunction n (t + x) : ℂ) * hermiteFunction n' (t + x)) := by
  have hAbs : |(-(2 * π)⁻¹)⁻¹| = 2 * π := by
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
  simp only [hermiteMatrixElement_eq_fourier]
  rw [Measure.integral_comp_mul_left (fun y ↦ 𝓕 (hermiteProductSchwartz m n x) y *
    conj (𝓕 (hermiteProductSchwartz m' n' x) y)) (-(2 * π)⁻¹), hAbs, real_smul]
  push_cast
  congr 1
  have h := SchwartzMap.integral_inner_fourier_fourier
    (hermiteProductSchwartz m' n' x) (hermiteProductSchwartz m n x)
  simp only [RCLike.inner_apply] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [hermiteProductSchwartz_apply, ofReal_mul, map_mul, conj_ofReal]
  ring

/-- **Square integrability modulo the centre.** The Hermite matrix element at central coordinate
`0` is a square integrable function on the plane. -/
theorem memLp_two_hermiteMatrixElement (m n : ℕ) :
    MemLp (fun p : ℝ × ℝ ↦ hermiteMatrixElement m n p.1 p.2 0) 2 volume := by
  have hcont : Continuous fun p : ℝ × ℝ ↦ hermiteMatrixElement m n p.1 p.2 0 :=
    (continuous_hermiteMatrixElement m n).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
  refine (integrable_prod_iff (hcont.norm.pow 2).aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
  · -- For fixed `x`, the function of `y` is a rescaled Schwartz function.
    have h := (𝓕 (hermiteProductSchwartz m n x) : 𝓢(ℝ, ℂ)).memLp 2 (volume : Measure ℝ)
    simp only [hermiteMatrixElement_eq_fourier]
    exact (integrable_comp_mul_left_iff _ (neg_ne_zero.2 (inv_ne_zero (by positivity)))).2
      ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h)
  · -- The integral over `y` is `2π ∫ ψₘ(t)² ψₙ(t + x)² dt`, an integrable function of `x`.
    have hshift := integrable_hermiteFunction_mul_comp_add m m n n
    refine (hshift.integral_prod_left.norm.const_mul (2 * π)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have h := congrArg norm (integral_hermiteMatrixElement_mul_conj m n m n x)
    simp only [mul_conj, normSq_eq_norm_sq, integral_complex_ofReal, norm_real, norm_mul,
      Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
    rw [abs_of_nonneg (integral_nonneg fun y ↦ sq_nonneg _)] at h
    simpa only [Function.uncurry_apply_pair, Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm]
      using h.symm

/-- **Orthogonality of the Hermite matrix elements.** On the plane of central coordinate `0`,
`∫∫ E_{mn}(x, y, 0) conj E_{m'n'}(x, y, 0) dx dy = 2π δ_{mm'} δ_{nn'}`. -/
theorem integral_hermiteMatrixElement (m n m' n' : ℕ) :
    ∫ p : ℝ × ℝ, hermiteMatrixElement m n p.1 p.2 0 *
        conj (hermiteMatrixElement m' n' p.1 p.2 0) =
      if m = m' ∧ n = n' then (2 * π : ℂ) else 0 := by
  have hint : Integrable (fun p : ℝ × ℝ ↦ hermiteMatrixElement m n p.1 p.2 0 *
      conj (hermiteMatrixElement m' n' p.1 p.2 0)) ((volume : Measure ℝ).prod volume) :=
    (memLp_two_hermiteMatrixElement m n).integrable_mul
      (memLp_two_hermiteMatrixElement m' n').star
  have horth (i j : ℕ) : ∫ t : ℝ, (hermiteFunction i t : ℂ) * hermiteFunction j t =
      if i = j then 1 else 0 := by
    simp only [← ofReal_mul, integral_complex_ofReal, integral_hermiteFunction_mul_hermiteFunction]
    split_ifs <;> simp
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  simp only [integral_hermiteMatrixElement_mul_conj]
  rw [integral_const_mul,
    integral_integral_swap (integrable_hermiteFunction_mul_comp_add m m' n n')]
  have hinner (t : ℝ) : ∫ x : ℝ, (hermiteFunction m t : ℂ) * hermiteFunction m' t *
      ((hermiteFunction n (t + x) : ℂ) * hermiteFunction n' (t + x)) =
      (hermiteFunction m t : ℂ) * hermiteFunction m' t * if n = n' then 1 else 0 := by
    rw [integral_const_mul, integral_add_left_eq_self
      (fun u ↦ (hermiteFunction n u : ℂ) * hermiteFunction n' u) t, horth]
  simp only [hinner]
  rw [integral_mul_const, horth]
  by_cases hm : m = m' <;> by_cases hn : n = n' <;> simp [hm, hn]

end TauCeti
