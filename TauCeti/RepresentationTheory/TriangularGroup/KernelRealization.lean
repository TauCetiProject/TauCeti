/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.TriangularGroup.Kernel
public import TauCeti.RepresentationTheory.TriangularGroup.SignedMellin
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Decay
import TauCeti.Topology.Instances.Real.TSupport

/-!
# The kernel realization of the triangular group

The representation `T_χ(g) f (x) = e^{ωτ + σ(dx + b)} f(e^τ x + a)` of the triangular group
(`TauCeti.triangularAction`) acts on the pair of signed Mellin transforms
`F_ε(λ) = ∫_0^∞ x^{λ - 1} f(εx) dx` (`TauCeti.signedMellin`) through the kernels
`K_{εη}(λ, μ; g)` (`TauCeti.triangularKernel`) along a vertical line: for `a ≠ 0`, `f` of class
`C²` with compact support not containing `0` and `0 < Re λ < c < 1`,

`F_ε(T_χ(g) f)(λ) = Σ_η i ∫ K_{εη}(λ, c + is; g) F_η(c + is) ds`

(Vilenkin–Klimyk, Vol. 1, §5.1.3 (4)–(5), p. 210). The hypothesis on `σ` is
`Re σ · d · ε ≤ 0`, which keeps the multiplier `e^{σ dεx}` bounded on `x > 0`; it holds in
particular for `Re σ = 0`, the case of the unitary representations. The hypothesis `a ≠ 0` is
needed: the kernels of the identity vanish (`TauCeti.triangularKernel_one`), while `T_χ(1)` is the
identity.

The proof writes `f(y) = f(η|y|)` for `y` of sign `η`, inverts the Mellin transform `F_η` at `|y|`
on the line `Re μ = c` (`TauCeti.mellinInv_signedMellin`; Mathlib's `mellinInv_mellin_eq`) and
exchanges the two integrals. The exchange is justified by the decay `|F_η(c + is)| = O(s⁻²)` of
the Mellin transform of a `C²` function (`ContDiffOn.verticalIntegrable_mellin`) and the
integrability of the kernel integrand on each sign region
(`TauCeti.integrableOn_triangularKernel_integrand`), which follows from the power values of the
kernels of the translations (`TauCeti.triangularKernel_one_one_translationElement` and its
siblings): a function whose integral is a nonzero quotient of Gamma values is integrable.

## Main results

* `TauCeti.mellinInv_signedMellin`: Mellin inversion of the signed Mellin transforms.
* `TauCeti.integrableOn_rpow_mul_abs_units_mul_add_rpow`: integrability of
  `x^{α - 1} |r εx + a|^{-c}` on the sign regions, for `r ≠ 0`, `a ≠ 0` and `0 < α < c < 1`.
* `TauCeti.integrableOn_triangularKernel_integrand`: integrability of the integrand of
  `K_{εη}(w, z; g)` for `a ≠ 0` and `0 < Re w < Re z < 1`.
* `TauCeti.signedMellin_triangularAction`: the kernel realization of `T_χ(g)`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §5.1.3 (4)–(5), p. 210.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Chapter 4, §1.4 (11)–(13), pp. 205–206.

Adapted from B. Braams, `lean-SFVK`, `SFVK/AffineHeisenberg/Triangular.lean`
(<https://github.com/bjbraams/lean-SFVK>), `signedMellin_triangularAction` and its helpers; here
the multiplier is kept inside `TauCeti.triangularCocycle`, the hypothesis on `σ` is weakened from
`Re σ = 0`, and the vertical decay comes from Tau Ceti's Mellin decay estimates.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

open TriangularGroup

/-! ### Mellin inversion of the signed Mellin transforms -/

section Inversion

variable {f : ℝ → ℂ}

/-- The restriction `x ↦ f(ηx)` of a `C²` function with compact support not containing `0` is
`C²` and has compact positive closed support. -/
private theorem contDiff_and_isCompact_comp_units_mul (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (hf0 : (0 : ℝ) ∉ tsupport f) (η : ℤˣ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ f (η * x)) ∧
      IsCompact (tsupport (fun x : ℝ ↦ f (η * x)) ∩ Ioi 0) := by
  have hη : (η : ℝ) ≠ 0 := by rcases Int.units_eq_one_or η with rfl | rfl <;> norm_num
  refine ⟨hf.comp (contDiff_const.mul contDiff_id), ?_⟩
  refine (by simpa only [smul_eq_mul] using hfc.comp_smul hη :
    HasCompactSupport (fun x : ℝ ↦ f (η * x))).isCompact_tsupport_inter_Ioi fun h ↦ hf0 ?_
  simpa only [mem_preimage, mul_zero] using
    tsupport_comp_subset_preimage (f := fun x : ℝ ↦ (η : ℝ) * x) f (by fun_prop) h

/-- **Mellin inversion of the signed Mellin transforms.** For `f` of class `C²` with compact
support not containing `0`, a point `y` of sign `η` is recovered on every vertical line
`Re s = c` from the signed Mellin transform of that sign: `f(y) = mellinInv c F_η |y|`. -/
theorem mellinInv_signedMellin (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hf0 : (0 : ℝ) ∉ tsupport f) (c : ℝ) {η : ℤˣ} {y : ℝ} (hy : 0 < η * y) :
    mellinInv c (signedMellin f η) |y| = f y := by
  obtain ⟨hF, hFc⟩ := contDiff_and_isCompact_comp_units_mul hf hfc hf0 η
  have hy' : 0 < |y| ∧ (η : ℝ) * |y| = y := by
    rcases Int.units_eq_one_or η with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at hy ⊢
      exact ⟨abs_pos.mpr hy.ne', abs_of_pos hy⟩
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hy ⊢
      exact ⟨abs_pos.mpr (neg_pos.mp hy).ne, by rw [abs_of_neg (neg_pos.mp hy), neg_neg]⟩
  have h := mellinInv_mellin_eq c _ hy'.1
    ((hF.continuous.continuousOn.locallyIntegrableOn
      (measurableSet_Ioi (a := 0))).mellinConvergent_of_isCompact_tsupport_inter_Ioi hFc c)
    (hF.contDiffOn.verticalIntegrable_mellin hFc c) hF.continuous.continuousAt
  rw [hy'.2] at h
  rw [← h, funext (signedMellin_def f η)]

end Inversion

/-! ### Integrability of the kernels -/

/-- The sign regions `x > 0`, `η(r εx + a) > 0` are measurable. -/
private theorem measurableSet_signRegion (r a : ℝ) (ε η : ℤˣ) :
    MeasurableSet {x : ℝ | 0 < x ∧ 0 < η * (r * (ε * x) + a)} :=
  (measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt measurable_const
    (by fun_prop : Measurable fun x : ℝ ↦ (η : ℝ) * (r * (ε * x) + a)))

/-- The case `r = 1` of `TauCeti.integrableOn_rpow_mul_abs_units_mul_add_rpow`: for `t ≠ 0`,
`x^{α - 1} |εx + t|^{-c}` is the integrand of the kernel of the translation `g_+(t)`. -/
private theorem integrableOn_rpow_mul_abs_units_mul_add_rpow_one (ε η : ℤˣ) {t α c : ℝ}
    (ht : t ≠ 0) (hα : 0 < α) (hαc : α < c) (hc : c < 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * |ε * x + t| ^ (-c))
      {x : ℝ | 0 < x ∧ 0 < η * (ε * x + t)} := by
  have hpos (ε η : ℤˣ) {t : ℝ} (ht : 0 < t) : IntegrableOn
      (fun x : ℝ ↦ x ^ (α - 1) * |ε * x + t| ^ (-c)) {x : ℝ | 0 < x ∧ 0 < η * (ε * x + t)} := by
    set S := {x : ℝ | 0 < x ∧ 0 < η * (ε * x + t)}
    have hS : MeasurableSet S := by simpa only [one_mul] using measurableSet_signRegion 1 t ε η
    -- the empty sign region `x > 0`, `x + t < 0`
    by_cases h1 : ε = 1 ∧ η = -1
    · obtain ⟨rfl, rfl⟩ := h1
      convert integrableOn_empty
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      simp only [S, mem_ofPred_eq, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hx
      linarith [hx.1, hx.2]
    -- otherwise the kernel of `g_+(t)` at real parameters is a nonzero quotient of Gamma values,
    -- so its integrand is integrable
    have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hG (s : ℂ) (hs : 0 < s.re) : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
    have ht' : (t : ℂ) ^ ((α : ℂ) - c) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast ht.ne'))
    have hK : triangularKernel 0 0 ε η α c (translationElement t) ≠ 0 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or η with rfl | rfl
      · rw [triangularKernel_one_one_translationElement 0 0 ht (by simpa) (by simpa)]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero (hG _ (by simpa)) (hG _ (by simpa))) ht')
          (mul_ne_zero hπ (hG _ (by simpa using hα.trans hαc)))
      · exact (h1 ⟨rfl, rfl⟩).elim
      · rw [triangularKernel_neg_one_one_translationElement 0 0 ht (by simpa) (by simpa)]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero (hG _ (by simpa)) (hG _ (by simpa))) ht')
          (mul_ne_zero hπ (hG _ (by simp; linarith)))
      · rw [triangularKernel_neg_one_neg_one_translationElement 0 0 ht (by simpa) (by simpa)]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero (hG _ (by simpa)) (hG _ (by simpa))) ht')
          (mul_ne_zero hπ (hG _ (by simp; linarith)))
    rw [triangularKernel_translationElement_eq_integral] at hK
    refine IntegrableOn.congr_fun (Integrable.of_integral_ne_zero (left_ne_zero_of_mul
      (by simpa only [div_eq_mul_inv] using hK))).norm (fun x hx ↦ ?_) hS
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1,
      norm_cpow_eq_rpow_re_of_nonneg (abs_nonneg _) (by simpa using (hα.trans hαc).ne')]
    simp
  rcases ht.lt_or_gt with ht | ht
  · -- reflect `(t, ε, η)` to `(-t, -ε, -η)`
    have hneg (x : ℝ) : -(ε : ℝ) * x + -t = -(ε * x + t) := by ring
    have h := hpos (-ε) (-η) (neg_pos.mpr ht)
    simp only [Units.val_neg, Int.cast_neg] at h
    simpa only [hneg, abs_neg, neg_mul_neg] using h
  · exact hpos ε η ht

/-- For `r ≠ 0`, `a ≠ 0` and `0 < α < c < 1`, the function `x ↦ x^{α - 1} |r εx + a|^{-c}` is
integrable on the `x > 0` with `η(r εx + a) > 0`, for both signs `ε` and `η`. -/
theorem integrableOn_rpow_mul_abs_units_mul_add_rpow (ε η : ℤˣ) {r a α c : ℝ} (hr : r ≠ 0)
    (ha : a ≠ 0) (hα : 0 < α) (hαc : α < c) (hc : c < 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * |r * (ε * x) + a| ^ (-c))
      {x : ℝ | 0 < x ∧ 0 < η * (r * (ε * x) + a)} := by
  -- for `r > 0`, rescale `r εx + a = r (εx + a / r)` to a translation
  have hpos (ε : ℤˣ) {r : ℝ} (hr : 0 < r) :
      IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * |r * (ε * x) + a| ^ (-c))
        {x : ℝ | 0 < x ∧ 0 < η * (r * (ε * x) + a)} := by
    have hX (x : ℝ) : r * (ε * x) + a = r * (ε * x + a / r) := by field_simp
    have hset : {x : ℝ | 0 < x ∧ 0 < η * (r * (ε * x) + a)} =
        {x : ℝ | 0 < x ∧ 0 < η * (ε * x + a / r)} :=
      Set.ext fun x ↦ and_congr_right fun _ ↦ by rw [hX, mul_left_comm, mul_pos_iff_of_pos_left hr]
    rw [hset]
    refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_abs_units_mul_add_rpow_one ε η
      (div_ne_zero ha hr.ne') hα hαc hc).const_mul (r ^ (-c))) (fun x _ ↦ ?_)
      (by simpa only [one_mul] using measurableSet_signRegion 1 (a / r) ε η)
    rw [hX, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
    ring
  rcases hr.lt_or_gt with hr | hr
  · -- replace `(r, ε)` by `(-r, -ε)`
    have hneg (x : ℝ) : -r * (-(ε : ℝ) * x) = r * (ε * x) := by ring
    have h := hpos (-ε) (neg_pos.mpr hr)
    simp only [Units.val_neg, Int.cast_neg] at h
    simpa only [hneg] using h
  · exact hpos ε hr

/-- The integrand of the kernel `K_{εη}(w, z; g)` is integrable on its domain, the `x > 0` with
`η(e^τ εx + a) > 0`, when `a ≠ 0`, `Re σ · d · ε ≤ 0` (so that the multiplier stays bounded) and
`0 < Re w < Re z < 1`. -/
theorem integrableOn_triangularKernel_integrand {σ : ℂ} (ω : ℂ) {g : TriangularGroup}
    (ε η : ℤˣ) (hσ : σ.re * g.d * ε ≤ 0) (hg : g.a ≠ 0) {w z : ℂ} (hw : 0 < w.re)
    (hwz : w.re < z.re) (hz : z.re < 1) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) * triangularCocycle σ ω g (ε * x) *
        ((|Real.exp g.τ * (ε * x) + g.a| : ℝ) : ℂ) ^ (-z))
      {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)} := by
  refine ((integrableOn_rpow_mul_abs_units_mul_add_rpow ε η (Real.exp_pos g.τ).ne' hg hw hwz
    hz).const_mul (Real.exp (ω.re * g.τ + σ.re * g.b))).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_signRegion _ _ ε η)).mpr
      (Filter.Eventually.of_forall fun x hx ↦ ?_))
  have hz0 : (-z).re ≠ 0 := by simp only [neg_re]; linarith
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1,
    norm_cpow_eq_rpow_re_of_nonneg (abs_nonneg _) hz0, norm_triangularCocycle]
  -- the multiplier is bounded on `x > 0` since `Re σ · d · εx ≤ 0`
  have hle : Real.exp (ω.re * g.τ + σ.re * (g.d * (ε * x) + g.b)) ≤
      Real.exp (ω.re * g.τ + σ.re * g.b) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hσ hx.1.le])
  simp only [sub_re, one_re, neg_re]
  calc x ^ (w.re - 1) * Real.exp (ω.re * g.τ + σ.re * (g.d * (ε * x) + g.b)) *
        |Real.exp g.τ * (ε * x) + g.a| ^ (-z.re)
      ≤ x ^ (w.re - 1) * Real.exp (ω.re * g.τ + σ.re * g.b) *
        |Real.exp g.τ * (ε * x) + g.a| ^ (-z.re) := by
        gcongr
        exact Real.rpow_nonneg hx.1.le _
    _ = _ := by ring

/-! ### The kernel realization -/

/-- The integrand of the double integral in one sign region of the kernel realization,
`(x, s) ↦ x^{λ - 1} T(εx) |e^τ εx + a|^{-(c + is)} F_η(c + is)`, is integrable for the product of
Lebesgue measure on the sign region and on the line. -/
private theorem integrable_kernelIntegrand_mul_signedMellin {σ : ℂ} (ω : ℂ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hf0 : (0 : ℝ) ∉ tsupport f)
    {g : TriangularGroup} (ε η : ℤˣ) (hσ : σ.re * g.d * ε ≤ 0) (hg : g.a ≠ 0) {lam : ℂ} {c : ℝ}
    (hlam : 0 < lam.re) (hlc : lam.re < c) (hc : c < 1) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (lam - 1) * triangularCocycle σ ω g (ε * p.1) *
        ((|Real.exp g.τ * (ε * p.1) + g.a| : ℝ) : ℂ) ^ (-(c + p.2 * I)) *
          signedMellin f η (c + p.2 * I))
      ((volume.restrict {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)}).prod
        volume) := by
  obtain ⟨hF, hFc⟩ := contDiff_and_isCompact_comp_units_mul hf hfc hf0 η
  have hMeq : (fun s : ℝ ↦ signedMellin f η (c + s * I)) =
      fun s : ℝ ↦ mellin (fun x ↦ f (η * x)) (c + s * I) :=
    funext fun s ↦ signedMellin_def f η _
  have hM : Integrable fun s : ℝ ↦ signedMellin f η (c + s * I) :=
    hMeq ▸ hF.contDiffOn.verticalIntegrable_mellin hFc c
  have hMc : Continuous fun s : ℝ ↦ signedMellin f η (c + s * I) :=
    hMeq ▸ hFc.differentiable_mellin_of_tsupport_inter_Ioi.continuous.comp (by fun_prop)
  have hc0 : (-(c : ℂ)).re ≠ 0 := by simpa using (hlam.trans hlc).ne'
  refine ((integrableOn_triangularKernel_integrand ω ε η hσ hg hlam (z := c) (by simpa using hlc)
    (by simpa)).norm.mul_prod hM.norm).mono'
    ((Measurable.mul (by fun_prop) (hMc.measurable.comp measurable_snd)).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ le_of_eq ?_)
  -- the norm of `|y|^{-(c + is)}` does not depend on `s`
  simp only [norm_mul]
  rw [norm_cpow_eq_rpow_re_of_nonneg (abs_nonneg _) (by simpa using hc0),
    norm_cpow_eq_rpow_re_of_nonneg (abs_nonneg _) hc0]
  simp

/-- One sign region of the kernel realization: the part of `signedMellin (T_χ(g) f) ε λ` from the
`x > 0` with `η(e^τ εx + a) > 0`, by Mellin inversion of `F_η` on the line `Re μ = c` and Fubini. -/
private theorem integrableOn_and_setIntegral_triangularAction {σ : ℂ} (ω : ℂ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hf0 : (0 : ℝ) ∉ tsupport f)
    {g : TriangularGroup} (ε η : ℤˣ) (hσ : σ.re * g.d * ε ≤ 0) (hg : g.a ≠ 0) {lam : ℂ} {c : ℝ}
    (hlam : 0 < lam.re) (hlc : lam.re < c) (hc : c < 1) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (lam - 1) • triangularAction σ ω g f (ε * x))
        {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)} ∧
      ∫ x in {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)},
          (x : ℂ) ^ (lam - 1) • triangularAction σ ω g f (ε * x) =
        I * ∫ s : ℝ, triangularKernel σ ω ε η lam (c + s * I) g * signedMellin f η (c + s * I) := by
  set S := {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)}
  set E : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) ^ (lam - 1) * triangularCocycle σ ω g (ε * p.1) *
    ((|Real.exp g.τ * (ε * p.1) + g.a| : ℝ) : ℂ) ^ (-(c + p.2 * I)) *
      signedMellin f η (c + p.2 * I) with hEdef
  have hS : MeasurableSet S := measurableSet_signRegion _ _ ε η
  have hE : Integrable E ((volume.restrict S).prod volume) :=
    integrable_kernelIntegrand_mul_signedMellin ω hf hfc hf0 ε η hσ hg hlam hlc hc
  -- Mellin inversion of `F_η` at `|e^τ εx + a|`
  have hpt : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (lam - 1) • triangularAction σ ω g f (ε * x))
      (fun x ↦ ((1 / (2 * π) : ℝ) : ℂ) * ∫ s : ℝ, E (x, s)) S := fun x hx ↦ by
    simp only [triangularAction_apply, smul_eq_mul]
    rw [← mellinInv_signedMellin hf hfc hf0 c hx.2, mellinInv, real_smul]
    simp only [← integral_const_mul]
    congr 1
    funext s
    simp only [hEdef, smul_eq_mul]
    ring
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hinner (s : ℝ) : ∫ x in S, E (x, s) =
      2 * π * I * (triangularKernel σ ω ε η lam (c + s * I) g * signedMellin f η (c + s * I)) := by
    simp only [hEdef]
    rw [integral_mul_const, triangularKernel_def, ← mul_assoc, mul_div_cancel₀ _ hπ]
  refine ⟨IntegrableOn.congr_fun ((hE.integral_prod_left).const_mul _) hpt.symm hS, ?_⟩
  rw [setIntegral_congr_fun hS hpt, integral_const_mul,
    integral_integral_swap (f := fun x s ↦ E (x, s)) hE]
  simp only [hinner, integral_const_mul]
  rw [← mul_assoc]
  congr 1
  push_cast
  field_simp

/-- **Kernel realization.** For `a ≠ 0`, `Re σ · d · ε ≤ 0` (in particular for `Re σ = 0`), `f` of
class `C²` with compact support not containing `0` and `0 < Re λ < c < 1`, the signed Mellin
transform of `T_χ(g) f` is given by the kernels `K_{εη}` on the line `Re μ = c`:
`F_ε(T_χ(g) f)(λ) = Σ_η i ∫ K_{εη}(λ, c + is; g) F_η(c + is) ds`. -/
theorem signedMellin_triangularAction (σ ω : ℂ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (hf0 : (0 : ℝ) ∉ tsupport f) (g : TriangularGroup)
    (hg : g.a ≠ 0) (ε : ℤˣ) (hσ : σ.re * g.d * ε ≤ 0) (lam : ℂ) (c : ℝ) (hlam : 0 < lam.re)
    (hlc : lam.re < c) (hc : c < 1) :
    signedMellin (triangularAction σ ω g f) ε lam =
      ∑ η : ℤˣ, I * ∫ s : ℝ, triangularKernel σ ω ε η lam (c + s * I) g *
        signedMellin f η (c + s * I) := by
  set S : ℤˣ → Set ℝ := fun η ↦ {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)}
    with hSdef
  have hS (η : ℤˣ) : MeasurableSet (S η) := measurableSet_signRegion _ _ ε η
  obtain ⟨hV₁, hI₁⟩ := integrableOn_and_setIntegral_triangularAction ω hf hfc hf0 ε 1 hσ hg
    hlam hlc hc
  obtain ⟨hV₂, hI₂⟩ := integrableOn_and_setIntegral_triangularAction ω hf hfc hf0 ε (-1) hσ hg
    hlam hlc hc
  have hdisj : Disjoint (S 1) (S (-1)) := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [hSdef, mem_ofPred_eq, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one] at hx₁ hx₂
    linarith [hx₁.2, hx₂.2]
  rw [Fintype.sum_eq_add 1 (-1) (by decide)
      (fun η h ↦ ((Int.units_eq_one_or η).elim h.1 h.2).elim), ← hI₁, ← hI₂,
    ← setIntegral_union hdisj (hS (-1)) hV₁ hV₂, signedMellin_def, mellin]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (f := fun x : ℝ ↦ (x : ℂ) ^ (lam - 1) • triangularAction σ ω g f (ε * x)) measurableSet_Ioi
    (union_subset (fun x (hx : x ∈ S 1) ↦ hx.1) fun x (hx : x ∈ S (-1)) ↦ hx.1)
      fun x hx ↦ ?_
  -- off the two sign regions the argument `e^τ εx + a` of `f` vanishes
  have hX : Real.exp g.τ * (ε * x) + g.a = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · refine hx.2 (Or.inr ⟨hx.1, ?_⟩)
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith
    · refine hx.2 (Or.inl ⟨hx.1, ?_⟩)
      simpa only [Units.val_one, Int.cast_one, one_mul] using h
  simp [hX, image_eq_zero_of_notMem_tsupport hf0]

end TauCeti
