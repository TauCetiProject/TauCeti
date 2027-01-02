/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction
public import TauCeti.RepresentationTheory.SU11.Borel
public import TauCeti.RepresentationTheory.SU11.Euler
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Analysis.SpecialFunctions.Arsinh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv
import TauCeti.RepresentationTheory.SU11.Haar.Basic

/-!
# The radial equation of the spherical functions of `SU(1,1)`

Let `K` be the diagonal subgroup of `SU(1,1)` and `b_t` the boosts (`TauCeti.SU11.boost`). A
`K`-bi-invariant function `f` is determined by the even function `t ↦ f (b_t)`, since every element
is `k b_t k'` with `cosh t = 1 + 2 |b|²` for its upper-right entry `b`. For a spherical function `φ`
of the pair `(SU(1,1), K)`, the function `F(t) = φ(b_t)` is smooth, and
`F''(t) + coth t F'(t) = 2 F''(0) F(t)` for `t ≠ 0`. This is the equation of the radial
eigenfunctions of the Laplacian of the hyperbolic plane. Only the defining properties of a
spherical function are used: continuity, bi-invariance, `φ 1 = 1` and the functional equation.

Smoothness follows from the convolution equation `f ⋆ φ = S(f) φ`, in which `f` can be chosen
smooth with `S(f) ≠ 0`. For the equation, write `F(t) = P(cosh t)`. The functional equation is
`F(s) F(t) = ∫ P(cosh s cosh t + sinh s sinh t cos θ) dθ / 2π`, and its second derivative in `s` at
`s = 0` is `F''(0) F(t) = (sinh² t / 2) P''(cosh t) + cosh t P'(cosh t)`.

## Main results

* `TauCeti.SU11.apply_eq_apply_boost_of_biInvariant`: a bi-invariant function in terms of its
  values at the boosts.
* `TauCeti.SU11.contDiff_boost_of_isSphericalFunction`: `t ↦ φ(b_t)` is smooth.
* `TauCeti.SU11.radial_equation_of_isSphericalFunction`: the radial equation with its constant.
* `TauCeti.sphericalFunction_su11_ode`: smoothness and the radial equation for some constant.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §5.1, Example 3,
  pp. 215–216, and §5.4, Theorem 5.4.2, p. 227.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.10 (1)–(2), pp. 325–326.
-/

public section

open Function MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SU11

variable {φ : SU11 → ℂ} {ν : Measure diagonalSubgroup}

/-- **Bi-invariant functions are radial.** A function on `SU(1,1)` that is bi-invariant under the
diagonal subgroup takes at `g`, with upper-right entry `b`, its value at the boost `b_t` with
`sinh (t / 2) = |b|`. -/
theorem apply_eq_apply_boost_of_biInvariant {X : Type*} {f : SU11 → X}
    (hf : diagonalSubgroup.BiInvariant f) (g : SU11) :
    f g = f (boost (2 * Real.arsinh ‖g.entryB‖)) := by
  obtain ⟨α, t, γ, -, ht, -, rfl⟩ := exists_euler_eq g
  rw [norm_entryB_euler, abs_of_nonneg (Real.sinh_nonneg_iff.2 (by positivity)),
    Real.arsinh_sinh, mul_div_cancel₀ t two_ne_zero, euler_def,
    hf.mul_right _ (rotation_mem_diagonalSubgroup γ),
    hf.mul_left _ (rotation_mem_diagonalSubgroup α)]

/-- A bi-invariant function in the variable `cosh t = 1 + 2 |b|²`. -/
private theorem apply_eq_apply_boost_arcosh {f : SU11 → ℂ}
    (hf : diagonalSubgroup.BiInvariant f) (g : SU11) :
    f g = f (boost (Real.arcosh (1 + 2 * ‖g.entryB‖ ^ 2))) := by
  rw [← Real.cosh_two_mul_arsinh,
    Real.arcosh_cosh (mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.2 (norm_nonneg _)))]
  exact apply_eq_apply_boost_of_biInvariant hf g

/-- The boost parameter `r` of `b_s k b_t`, for a diagonal matrix `k` with upper-left entry `a`:
`cosh r = cosh s cosh t + sinh s sinh t Re a²`. -/
private theorem one_add_two_mul_norm_entryB_sq_boost_mul_mul_boost (s t : ℝ) {k : SU11}
    (hk : k ∈ diagonalSubgroup) :
    1 + 2 * ‖(boost s * k * boost t).entryB‖ ^ 2 =
      Real.cosh s * Real.cosh t + Real.sinh s * Real.sinh t * (k.entryA ^ 2).re := by
  obtain ⟨θ, rfl⟩ := mem_diagonalSubgroup_iff_exists_rotation.1 hk
  obtain ⟨α, r, γ, -, -, -, h⟩ := exists_euler_eq (boost s * rotation θ * boost t)
  have hcosh := cosh_of_boost_mul_euler s t θ α r γ (by simpa [euler_def, mul_assoc] using h.symm)
  have hre : ((rotation θ).entryA ^ 2).re = Real.cos θ := by
    rw [entryA_rotation, Circle.coe_exp, ← Complex.exp_natCast_mul,
      ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  rw [← h, norm_entryB_euler, sq_abs, ← Real.cosh_eq_one_add_two_mul_sinh_half_sq, hcosh, hre]

/-- Left multiplication by a diagonal matrix does not change the norm of the upper-right entry. -/
private theorem norm_entryB_mul_of_mem_left {k : SU11} (hk : k ∈ diagonalSubgroup) (y : SU11) :
    ‖(k * y).entryB‖ = ‖y.entryB‖ := by
  obtain ⟨θ, rfl⟩ := mem_diagonalSubgroup_iff_exists_rotation.1 hk
  rw [entryB_mul, entryB_rotation, zero_mul, add_zero, norm_mul, entryA_rotation, Circle.norm_coe,
    one_mul]

/-- A compactly supported function of `|b|²`, for the upper-right entry `b`, has compact support on
`SU(1,1)`. -/
private theorem hasCompactSupport_comp_norm_entryB_sq {ψ : ℝ → ℝ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport fun y : SU11 ↦ ψ (‖y.entryB‖ ^ 2) := by
  obtain ⟨R, hR⟩ := hψ.isCompact.isBounded.bddAbove
  refine .intro (isCompact_setOf_norm_entryB_le √R) fun y hy ↦ ?_
  exact image_eq_zero_of_notMem_tsupport fun h ↦ hy (Real.le_sqrt_of_sq_le (hR h))

/-! ### Smoothness -/

/-- The smooth test functions `y ↦ ψ(|b|²)`, for a bump `ψ` at `0` and the upper-right entry `b` of
`y`, detect a spherical function: for some of them the spherical transform is not `0`. -/
private theorem exists_bump_sphericalTransform_ne_zero
    (hφ : diagonalSubgroup.IsSphericalFunction ν φ) :
    ∃ ψ : ContDiffBump (0 : ℝ),
      eulerHaar.sphericalTransform φ (fun y ↦ (ψ (‖y.entryB‖ ^ 2) : ℂ)) ≠ 0 := by
  -- Near `K` the real part of `φ (y⁻¹)` is positive.
  have hc : Continuous fun r : ℝ ↦ (φ (boost (2 * Real.arsinh √r))).re :=
    Complex.continuous_re.comp <| hφ.continuous.comp <| continuous_boost.comp <|
      continuous_const.mul (Real.continuous_arsinh.comp Real.continuous_sqrt)
  have h0 : 0 < (φ (boost (2 * Real.arsinh √0))).re := by simp [hφ.map_one]
  obtain ⟨δ, hδ, hpos⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_const_lt h0)
  let ψ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hre (y : SU11) (hy : ψ (‖y.entryB‖ ^ 2) ≠ 0) : 0 < (φ y⁻¹).re := by
    rw [apply_eq_apply_boost_of_biInvariant hφ.biInvariant, entryB_inv, norm_neg,
      ← Real.sqrt_sq (norm_nonneg y.entryB)]
    exact hpos (lt_of_not_ge fun h ↦ hy (ψ.zero_of_le_dist h))
  have hψc : Continuous fun y : SU11 ↦ ψ (‖y.entryB‖ ^ 2) := by
    have := ψ.continuous
    fun_prop
  have hψs : HasCompactSupport fun y : SU11 ↦ ψ (‖y.entryB‖ ^ 2) :=
    hasCompactSupport_comp_norm_entryB_sq ψ.hasCompactSupport
  have hcont : Continuous fun y : SU11 ↦ ψ (‖y.entryB‖ ^ 2) • φ y⁻¹ :=
    hψc.smul (hφ.continuous.comp continuous_inv)
  refine ⟨ψ, fun h ↦ ?_⟩
  rw [Measure.sphericalTransform_def] at h
  have hpos' : 0 < ∫ y, (ψ (‖y.entryB‖ ^ 2) • φ y⁻¹).re ∂eulerHaar := by
    refine (Complex.continuous_re.comp hcont).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := 1) (hψs.smul_right.comp_left Complex.zero_re) (fun y ↦ ?_) ?_
    · rw [Complex.smul_re]
      by_cases hy : ψ (‖y.entryB‖ ^ 2) = 0
      · simp [hy]
      · exact mul_nonneg ψ.nonneg (hre y hy).le
    · have h1 : ψ 0 = 1 := ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)
      simp [h1, hφ.map_one]
  refine hpos'.ne' ?_
  have hint := Complex.reCLM.integral_comp_comm
    (hcont.integrable_of_hasCompactSupport (μ := eulerHaar) hψs.smul_right)
  simp only [Complex.reCLM_apply] at hint
  rw [hint]
  simpa only [Complex.real_smul, Complex.zero_re] using congrArg Complex.re h

/-- For a bump `ψ`, the function `ψ(|b'|²) w` is smooth in `t`, `a`, `b` and `w`, where
`b' = cosh (t/2) b + sinh (t/2) conj a` is the upper-right entry of `b_t y` for `y` with upper row
`(a, b)`. -/
private theorem contDiff_bump_entryB_boost_mul (ψ : ContDiffBump (0 : ℝ)) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ × ℂ ↦ (ψ (‖(Real.cosh (p.1 / 2) : ℂ) * p.2.2.1 +
      (Real.sinh (p.1 / 2) : ℂ) * star p.2.1‖ ^ 2) : ℂ) * p.2.2.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ × ℂ ↦
      (Real.cosh (p.1 / 2) : ℂ) * p.2.2.1 + (Real.sinh (p.1 / 2) : ℂ) * star p.2.1 :=
    ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp (by fun_prop))).mul
      (by fun_prop)).add
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sinh.comp (by fun_prop))).mul
        (Complex.conjCLE.contDiff.comp (by fun_prop)))
  exact (Complex.ofRealCLM.contDiff.comp (ψ.contDiff.comp (h.norm_sq ℝ))).mul (by fun_prop)

/-- **Smoothness of the spherical functions of `SU(1,1)`.** For a spherical function `φ` of the
pair `(SU(1,1), K)`, the function `t ↦ φ(b_t)` is smooth. -/
theorem contDiff_boost_of_isSphericalFunction (hφ : diagonalSubgroup.IsSphericalFunction ν φ) :
    ContDiff ℝ ∞ fun t ↦ φ (boost t) := by
  obtain ⟨ψ, hψ⟩ := exists_bump_sphericalTransform_ne_zero hφ
  set f : SU11 → ℂ := fun y ↦ (ψ (‖y.entryB‖ ^ 2) : ℂ) with hf
  have hfc : Continuous f := by
    have := ψ.continuous
    fun_prop
  have hfs : HasCompactSupport f :=
    (hasCompactSupport_comp_norm_entryB_sq ψ.hasCompactSupport).comp_left Complex.ofReal_zero
  have hfK (k : SU11) (hk : k ∈ diagonalSubgroup) (y : SU11) : f (k * y) = f y := by
    simp only [hf, norm_entryB_mul_of_mem_left hk]
  -- `S(f) φ(b_t) = ∫ f(b_t y) φ(y⁻¹) dy`
  have hconv (t : ℝ) : ∫ y, f (boost t * y) * φ y⁻¹ ∂eulerHaar =
      eulerHaar.sphericalTransform φ f * φ (boost t) := by
    have h := congrFun (hφ.mconvolution_eq_smul (μ := eulerHaar) isCompact_diagonalSubgroup hfc hfs
      hfK) (boost t)
    rw [Pi.smul_apply, smul_eq_mul, mconvolution_def,
      ← integral_mul_left_eq_self _ (boost t)] at h
    simpa [mul_assoc] using h
  suffices h : ContDiff ℝ ∞ fun t ↦ ∫ y, f (boost t * y) * φ y⁻¹ ∂eulerHaar by
    simp only [hconv] at h
    simpa [hψ] using (contDiff_const (c := (eulerHaar.sphericalTransform φ f)⁻¹)).mul h
  refine contDiff_iff_contDiffAt.2 fun t₀ ↦ ?_
  -- For `t` near `t₀` the integrand vanishes off the compact set `C = b_{[t₀-1, t₀+1]}⁻¹ supp f`.
  let C : Set SU11 :=
    (fun p : ℝ × SU11 ↦ (boost p.1)⁻¹ * p.2) '' (Icc (t₀ - 1) (t₀ + 1) ×ˢ tsupport f)
  have hC : IsCompact C := (isCompact_Icc.prod hfs).image
    ((continuous_boost.comp continuous_fst).inv.mul continuous_snd)
  have hCz (t : ℝ) (ht : t ∈ Icc (t₀ - 1) (t₀ + 1)) (y : SU11) (hy : y ∉ C) :
      f (boost t * y) * φ y⁻¹ = 0 := by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(t, boost t * y), ⟨ht, h⟩, by simp⟩, zero_mul]
  -- The integrand is a smooth function of `t`, the entries of `y` and the number `φ(y⁻¹)`.
  let Φ (t : ℝ) (q : ℂ × ℂ × ℂ) : ℂ :=
    (ψ (‖(Real.cosh (t / 2) : ℂ) * q.2.1 + (Real.sinh (t / 2) : ℂ) * star q.1‖ ^ 2) : ℂ) * q.2.2
  have hΦ : ContDiff ℝ ∞ (uncurry Φ) := contDiff_bump_entryB_boost_mul ψ
  have hq : Continuous fun y : SU11 ↦ (y.entryA, y.entryB, φ y⁻¹) :=
    continuous_entryA.prodMk (continuous_entryB.prodMk (hφ.continuous.comp continuous_inv))
  have hsm := hC.contMDiffAt_parametric_setIntegral_comp (I := 𝓘(ℝ)) (J := 𝓘(ℝ, ℂ × ℂ × ℂ))
    (μ := eulerHaar) (n := ⊤) (x₀ := t₀) (Φ := Φ) hC.measure_lt_top.ne hq.continuousOn fun y _ ↦ by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hΦ.contDiffAt.contMDiffAt
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (sub_one_lt t₀) (lt_add_one t₀)] with t ht
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hCz t ht)]
  simp only [Φ, hf, entryB_mul, entryA_boost, entryB_boost, Complex.ofReal_cosh,
    Complex.ofReal_sinh, Complex.ofReal_div, Complex.ofReal_ofNat]

/-! ### The radial equation -/

/-- For `P` of class `C²` at `cosh t`, the second derivative at `s = 0` of
`P (cosh s cosh t + sinh s sinh t x)`. -/
private theorem deriv_deriv_comp_cosh_add_sinh {P : ℝ → ℂ} {t : ℝ}
    (hP : ContDiffAt ℝ 2 P (Real.cosh t)) (x : ℝ) :
    deriv (deriv fun s ↦ P (Real.cosh s * Real.cosh t + Real.sinh s * Real.sinh t * x)) 0 =
      (Real.sinh t * x) ^ 2 • deriv (deriv P) (Real.cosh t) +
        Real.cosh t • deriv P (Real.cosh t) := by
  let u (s : ℝ) := Real.cosh s * Real.cosh t + Real.sinh s * Real.sinh t * x
  have hu0 : u 0 = Real.cosh t := by simp [u]
  have hu : ContDiffAt ℝ 2 u 0 := by fun_prop
  have h1 (s : ℝ) : HasDerivAt u
      (Real.sinh s * Real.cosh t + Real.cosh s * (Real.sinh t * x)) s := by
    refine (((Real.hasDerivAt_cosh s).mul_const _).add
      (((Real.hasDerivAt_sinh s).mul_const _).mul_const x)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s ↦ Real.sinh s * Real.cosh t + Real.cosh s * (Real.sinh t * x))
      (Real.cosh t) 0 := by
    refine (((Real.hasDerivAt_sinh 0).mul_const _).add
      ((Real.hasDerivAt_cosh 0).mul_const _)).congr_deriv ?_
    simp
  have h := iteratedDeriv_scomp_two (g := P) (f := u) (x := 0) (by rwa [hu0]) hu
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hu0, (h1 0).deriv,
    funext fun s ↦ (h1 s).deriv, h2.deriv] at h
  simpa [Function.comp_def, u] using h

/-- For `P` of class `C²` at `cosh t`, the function `P (cosh s cosh t + sinh s sinh t Re z)` of a
real number `s` and a point `z` of the unit circle is `C²` at `s = 0`. -/
private theorem contMDiffAt_comp_cosh_add_sinh {P : ℝ → ℂ} {t : ℝ}
    (hP : ContDiffAt ℝ 2 P (Real.cosh t)) (z : Circle) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) 2 (uncurry fun (s : ℝ) (z : Circle) ↦
      P (Real.cosh s * Real.cosh t + Real.sinh s * Real.sinh t * (z : ℂ).re)) (0, z) := by
  have hU : ContDiff ℝ 2 fun p : ℝ × ℂ ↦
      Real.cosh p.1 * Real.cosh t + Real.sinh p.1 * Real.sinh t * p.2.re :=
    ((Real.contDiff_cosh.comp contDiff_fst).mul contDiff_const).add
      (((Real.contDiff_sinh.comp contDiff_fst).mul contDiff_const).mul
        (Complex.reCLM.contDiff.comp contDiff_snd))
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hz : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℂ) 2 fun p : ℝ × Circle ↦ (p.1, (p.2 : ℂ)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd)
  refine ContMDiffAt.comp (I' := 𝓘(ℝ)) (0, z) (g := P) ?_ (hU.contMDiff.comp hz).contMDiffAt
  simpa using hP.contMDiffAt

/-- The square of the upper-left entry of a diagonal matrix has norm `1`. -/
private theorem norm_entryA_sq {k : SU11} (hk : k ∈ diagonalSubgroup) : ‖k.entryA ^ 2‖ = 1 := by
  simpa [mem_diagonalSubgroup_iff.1 hk] using k.norm_entryA_sq_sub_norm_entryB_sq

/-- The mean of `(Re a²)²` over the diagonal matrices with upper-left entry `a` is `1 / 2`. -/
private theorem integral_re_entryA_sq_sq [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] :
    ∫ k : diagonalSubgroup, (((k : SU11).entryA ^ 2).re) ^ 2 ∂ν = 1 / 2 := by
  have : CompactSpace diagonalSubgroup := isCompact_iff_compactSpace.1 isCompact_diagonalSubgroup
  have hc : Continuous fun k : diagonalSubgroup ↦ (((k : SU11).entryA ^ 2).re) ^ 2 := by fun_prop
  -- Translation by the rotation by `π / 2` replaces `Re a²` by `-Im a²`.
  have h := integral_mul_left_eq_self (μ := ν)
    (fun k : diagonalSubgroup ↦ (((k : SU11).entryA ^ 2).re) ^ 2)
    ⟨rotation (Real.pi / 2), rotation_mem_diagonalSubgroup _⟩
  have hk (k : diagonalSubgroup) :
      ((((rotation (Real.pi / 2) * k : SU11)).entryA ^ 2).re) ^ 2 =
        1 - (((k : SU11).entryA ^ 2).re) ^ 2 := by
    have hrot : (rotation (Real.pi / 2)).entryA ^ 2 = Complex.I := by
      rw [entryA_rotation, Circle.coe_exp, ← Complex.exp_natCast_mul]
      refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
      congr 1
      push_cast
      ring
    have hn : Complex.normSq ((k : SU11).entryA ^ 2) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_entryA_sq k.property, one_pow]
    rw [entryA_mul, entryB_rotation, zero_mul, add_zero, mul_pow, hrot, Complex.I_mul_re]
    rw [Complex.normSq_apply] at hn
    linear_combination hn
  simp only [Subgroup.coe_mul, hk] at h
  rw [integral_sub (integrable_const _) (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), integral_const, probReal_univ, one_smul] at h
  linarith

/-- The second derivative at `s = 0` of the functional equation of a spherical function `φ`, written
with `F(s) = φ(b_s)` and `P(x) = F(arcosh x)`, assuming `P` is of class `C²` at `cosh t`. -/
private theorem deriv_deriv_boost_zero_mul
    (hφ : diagonalSubgroup.IsSphericalFunction ν φ) {t : ℝ}
    (hP : ContDiffAt ℝ 2 (fun x ↦ φ (boost (Real.arcosh x))) (Real.cosh t)) :
    deriv (deriv fun s ↦ φ (boost s)) 0 * φ (boost t) =
      (Real.sinh t ^ 2 / 2) •
          deriv (deriv fun x ↦ φ (boost (Real.arcosh x))) (Real.cosh t) +
        Real.cosh t • deriv (fun x ↦ φ (boost (Real.arcosh x))) (Real.cosh t) := by
  have : CompactSpace diagonalSubgroup := isCompact_iff_compactSpace.1 isCompact_diagonalSubgroup
  -- The functional equation holds for the invariant probability measure on `K` as well.
  let κ : Measure diagonalSubgroup := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self⟩
  replace hφ : diagonalSubgroup.IsSphericalFunction κ φ :=
    hφ.of_isMulLeftInvariant isCompact_diagonalSubgroup κ
  set P : ℝ → ℂ := fun x ↦ φ (boost (Real.arcosh x))
  borelize Circle
  -- Integrate over the circle, a compact manifold, against the image of `κ` under `k ↦ a²`.
  let q (k : diagonalSubgroup) : Circle :=
    ⟨(k : SU11).entryA ^ 2, mem_sphere_zero_iff_norm.2 (norm_entryA_sq k.property)⟩
  have hq : Continuous q := Continuous.subtype_mk (by fun_prop) _
  let G (s : ℝ) (z : Circle) : ℂ :=
    P (Real.cosh s * Real.cosh t + Real.sinh s * Real.sinh t * (z : ℂ).re)
  have hPm : Measurable P := (hφ.continuous.comp continuous_boost).measurable.comp
    (by unfold Real.arcosh; fun_prop)
  have hfe (s : ℝ) : φ (boost s) * φ (boost t) = ∫ z, G s z ∂κ.map q := by
    rw [← hφ.integral_eq_mul, integral_map hq.aemeasurable (f := G s)
      (hPm.comp (by fun_prop)).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    simp only [G, P, q]
    rw [apply_eq_apply_boost_arcosh hφ.biInvariant,
      one_add_two_mul_norm_entryB_sq_boost_mul_mul_boost s t k.property]
  have h := (hasDerivAt_deriv_parametric_integral (μ := κ.map q) (f := G)
    (contMDiffAt_comp_cosh_add_sinh hP)).deriv
  have hd (f : ℝ → ℂ) (c : ℂ) : (deriv fun s ↦ f s * c) = fun s ↦ deriv f s * c :=
    funext fun _ ↦ deriv_mul_const_field c
  simp only [← hfe, hd] at h
  rw [h]
  simp only [G, deriv_deriv_comp_cosh_add_sinh hP]
  rw [integral_map hq.aemeasurable (by fun_prop)]
  have hint : Integrable (fun k : diagonalSubgroup ↦ (((k : SU11).entryA ^ 2).re) ^ 2) κ :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [q, mul_pow]
  rw [integral_add ((hint.const_mul _).smul_const _) (integrable_const _), integral_smul_const,
    integral_const_mul, integral_re_entryA_sq_sq, integral_const, probReal_univ, one_smul,
    mul_one_div]

/-- **The radial equation of the spherical functions of `SU(1,1)`.** For a spherical function `φ` of
the pair `(SU(1,1), K)`, the function `F(t) = φ(b_t)` satisfies
`F''(t) + coth t F'(t) = 2 F''(0) F(t)` for `t ≠ 0`. -/
theorem radial_equation_of_isSphericalFunction (hφ : diagonalSubgroup.IsSphericalFunction ν φ)
    {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv fun s ↦ φ (boost s)) t +
        ((Real.cosh t / Real.sinh t : ℝ) : ℂ) * deriv (fun s ↦ φ (boost s)) t =
      2 * deriv (deriv fun s ↦ φ (boost s)) 0 * φ (boost t) := by
  set F : ℝ → ℂ := fun s ↦ φ (boost s)
  have hF : ContDiff ℝ ∞ F := contDiff_boost_of_isSphericalFunction hφ
  let P (x : ℝ) : ℂ := F (Real.arcosh x)
  have hP {x : ℝ} (hx : 1 < x) : ContDiffAt ℝ 2 P x :=
    (contDiff_infty.1 hF 2).contDiffAt.comp x (Real.contDiffAt_arcosh hx)
  have hFP (s : ℝ) : F s = P (Real.cosh s) := by
    simp only [P, F]
    rw [apply_eq_apply_boost_arcosh hφ.biInvariant (boost s), entryB_boost, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← Real.cosh_eq_one_add_two_mul_sinh_half_sq]
  have hcosh : 1 < Real.cosh t := Real.one_lt_cosh.2 ht
  have hsinh : (Real.sinh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sinh_ne_zero.2 ht)
  -- The derivatives of `F` at `t` in terms of those of `P` at `cosh t`.
  have hF1 : deriv F t = Real.sinh t • deriv P (Real.cosh t) := by
    rw [funext hFP]
    exact (((hP hcosh).differentiableAt two_ne_zero).hasDerivAt.scomp t
      (Real.hasDerivAt_cosh t)).deriv
  have hF2 : deriv (deriv F) t =
      Real.sinh t ^ 2 • deriv (deriv P) (Real.cosh t) + Real.cosh t • deriv P (Real.cosh t) := by
    have h := iteratedDeriv_scomp_two (g := P) (f := Real.cosh) (x := t) (hP hcosh)
      Real.contDiff_cosh.contDiffAt
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Real.deriv_cosh, Real.deriv_sinh] at h
    rw [funext hFP]
    exact h
  -- The second derivative at `s = 0` of the functional equation.
  have hF0 : deriv (deriv F) 0 * F t = (Real.sinh t ^ 2 / 2) • deriv (deriv P) (Real.cosh t) +
      Real.cosh t • deriv P (Real.cosh t) := deriv_deriv_boost_zero_mul hφ (hP hcosh)
  rw [hF1, hF2, mul_assoc, hF0]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp
  ring

end TauCeti.SU11

namespace TauCeti

/-- **The radial equation on `SU(1,1)`.** For a spherical function `φ` of the pair `(SU(1,1), K)`,
the function `F(t) = φ(b_t)` is smooth and satisfies `F'' + coth t F' = c F` for `t > 0` and some
constant `c`. The constant is `2 F''(0)`
(`TauCeti.SU11.radial_equation_of_isSphericalFunction`). -/
theorem sphericalFunction_su11_ode {ν : Measure SU11.diagonalSubgroup} {φ : SU11 → ℂ}
    (hφ : SU11.diagonalSubgroup.IsSphericalFunction ν φ) :
    ∃ c : ℂ, ContDiff ℝ ∞ (fun t ↦ φ (SU11.boost t)) ∧ ∀ t : ℝ, 0 < t →
      deriv (deriv fun s ↦ φ (SU11.boost s)) t +
          ((Real.cosh t / Real.sinh t : ℝ) : ℂ) * deriv (fun s ↦ φ (SU11.boost s)) t =
        c * φ (SU11.boost t) :=
  ⟨_, SU11.contDiff_boost_of_isSphericalFunction hφ, fun _ ht ↦
    SU11.radial_equation_of_isSphericalFunction hφ ht.ne'⟩

end TauCeti
