/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.RepresentationTheory.GL2.RealOrbitalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Compact.Powers
import TauCeti.Topology.Instances.Matrix

/-!
# Functions on `GL₂(ℝ)` with prescribed elliptic orbital integrals

Let `θ` be a function on `ℂ`, smooth away from `0`; for all but the smoothness of the result one
continuous derivative is enough. This file constructs a function `φ` on real
`2 × 2` matrices, smooth on `GL₂(ℝ)` and compactly supported modulo the centre, such that

* the orbital integral of `φ` at an elliptic element with eigenvalues `w` and `conj w` is
  `- C θ(w)`, if `θ` is invariant under complex conjugation, where `C > 0` only depends on the Haar
  measures;
* the orbital integrals of `φ` at hyperbolic elements vanish, and so does its averaged constant
  term, which computes the unipotent orbital integrals;
* `φ(r) = θ(r)` at scalar matrices `r ≠ 0`.

Write `T`, `X` and `n` for the trace, the skew coordinate `g₁₀ - g₀₁` and the determinant of `g`,
so that `T² + X²` is the sum of the squares of the entries plus `2 n`. Let `α` be a smooth function
with support near `1` and `α(1) = 1`, and put `F(T, X, n) = α((T² + X²) / 4n) θ((T + i X) / 2)` for
`n > 0` and `F = 0` for `n ≤ 0`. The function is

`φ(g) = ∂/∂X (X F(T, X, n))`.

Orbital integrals are integrals over `X`: over all of `ℝ` at hyperbolic and unipotent elements,
where the integral of the derivative is zero, and over `X² > 4 n - T²` at elliptic elements, where
it is the difference of the boundary values at the two points with `T² + X² = 4 n`.

## Main definitions

* `TauCeti.GL2.transferProfile θ`: the function `F` of `T`, `X` and `n`.
* `TauCeti.GL2.ellipticTransfer θ`: the function `φ`.

## Main results

* `TauCeti.GL2.contDiffOn_ellipticTransfer`: `φ` is smooth on invertible matrices.
* `TauCeti.GL2.exists_isCompact_support_ellipticTransfer_subset_mul_center`: `φ` is compactly
  supported modulo the centre.
* `TauCeti.GL2.hasCompactSupport_ellipticTransfer`: `φ` has compact support if `θ` is supported in
  an annulus.
* `TauCeti.GL2.ellipticTransfer_rotation_conj'`: `φ` is invariant under conjugation by rotations.
* `TauCeti.GL2.ellipticTransfer_smul`: `φ` has the same homogeneity under real scalars as `θ`.
* `TauCeti.GL2.ellipticTransfer_scalar`: the values at scalar matrices.
* `TauCeti.GL2.exists_integral_orbitalMeasure_ellipticTransfer`: elliptic orbital integrals.
* `TauCeti.GL2.integral_orbitalMeasure_ellipticTransfer_eq_zero_of_isHyperbolic`: hyperbolic
  orbital integrals.
* `TauCeti.GL2.averagedConstantTerm_ellipticTransfer_eq_zero`: the averaged constant term vanishes.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16, for the matching of orbital integrals between `GL₂` and a quaternion
  algebra. The formula for `φ` is not taken from there.
-/

public section

open MeasureTheory Measure Set Matrix Real Filter Topology TauCeti.UpperUnitriangularGroup
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped ENNReal ContDiff Pointwise

namespace TauCeti.GL2

local notation "G" => GL (Fin 2) ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℂ → E}

/-! ### The function of trace, skew coordinate and determinant -/

/-- A smooth function on `ℝ` with value `1` near `1` and closed support `[1/2, 3/2]`. -/
noncomputable def transferCutoff : ContDiffBump (1 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

@[simp]
theorem transferCutoff_one : transferCutoff (1 : ℝ) = 1 :=
  transferCutoff.one_of_mem_closedBall (Metric.mem_closedBall_self transferCutoff.rIn_pos.le)

theorem mem_Ioo_of_transferCutoff_ne_zero {x : ℝ} (h : transferCutoff x ≠ 0) :
    x ∈ Ioo (1 / 2 : ℝ) (3 / 2) := by
  have hx : x ∈ Metric.ball (1 : ℝ) (1 / 2) := transferCutoff.support_eq.subset h
  rw [Real.ball_eq_Ioo] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The function `α((T² + X²) / 4n) θ((T + i X) / 2)` of the trace `T`, the skew coordinate `X` and
the determinant `n > 0`, for the cutoff `α = TauCeti.GL2.transferCutoff`; it is zero if `n ≤ 0`. -/
noncomputable def transferProfile (θ : ℂ → E) (T X n : ℝ) : E :=
  if 0 < n then transferCutoff ((T ^ 2 + X ^ 2) / (4 * n)) • θ ⟨T / 2, X / 2⟩ else 0

theorem transferProfile_def (θ : ℂ → E) (T X n : ℝ) : transferProfile θ T X n =
    if 0 < n then transferCutoff ((T ^ 2 + X ^ 2) / (4 * n)) • θ ⟨T / 2, X / 2⟩ else 0 := (rfl)

theorem pos_of_transferProfile_ne_zero {T X n : ℝ} (h : transferProfile θ T X n ≠ 0) : 0 < n := by
  by_contra hn
  exact h (by rw [transferProfile, ite_eq_right hn])

theorem ne_zero_of_transferProfile_ne_zero {T X n : ℝ} (h : transferProfile θ T X n ≠ 0) :
    θ ⟨T / 2, X / 2⟩ ≠ 0 := by
  rw [transferProfile, ite_eq_left (pos_of_transferProfile_ne_zero h)] at h
  exact right_ne_zero_of_smul h

theorem sq_add_sq_mem_Ioo_of_transferProfile_ne_zero {T X n : ℝ}
    (h : transferProfile θ T X n ≠ 0) : T ^ 2 + X ^ 2 ∈ Ioo (2 * n) (6 * n) := by
  have hn := pos_of_transferProfile_ne_zero h
  rw [transferProfile, ite_eq_left hn] at h
  obtain ⟨h1, h2⟩ := mem_Ioo_of_transferCutoff_ne_zero (left_ne_zero_of_smul h)
  rw [lt_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  constructor <;> linarith

/-- On `T² + X² = 4n`, where the cutoff is `1`, the profile is the value of `θ`. -/
theorem transferProfile_of_sq_add_sq_eq {T X n : ℝ} (hn : 0 < n)
    (h : T ^ 2 + X ^ 2 = 4 * n) :
    transferProfile θ T X n = θ ⟨T / 2, X / 2⟩ := by
  rw [transferProfile, ite_eq_left hn, h, div_self (by positivity), transferCutoff_one, one_smul]

/-- The profile has the same homogeneity under real scalars as `θ` has on `ℂˣ`. -/
private theorem transferProfile_mul_mul_sq_mul {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {r : ℝ} {c : 𝕜} (hr : r ≠ 0)
    (hθ : ∀ w : ℂ, w ≠ 0 → θ (r * w) = c • θ w) (T X n : ℝ) :
    transferProfile θ (r * T) (r * X) (r ^ 2 * n) = c • transferProfile θ T X n := by
  by_cases hw : (⟨T / 2, X / 2⟩ : ℂ) = 0
  · obtain ⟨rfl, rfl⟩ : T = 0 ∧ X = 0 := by simpa [Complex.ext_iff] using hw
    have h0 (m : ℝ) : transferProfile θ 0 0 m = 0 := by
      by_contra h
      have h1 := (sq_add_sq_mem_Ioo_of_transferProfile_ne_zero h).1
      linarith [pos_of_transferProfile_ne_zero h]
    rw [mul_zero, h0, h0, smul_zero]
  have hr2 : 0 < r ^ 2 := by positivity
  have h1 : ((r * T) ^ 2 + (r * X) ^ 2) / (4 * (r ^ 2 * n)) = (T ^ 2 + X ^ 2) / (4 * n) := by
    rw [show (r * T) ^ 2 + (r * X) ^ 2 = r ^ 2 * (T ^ 2 + X ^ 2) by ring,
      show 4 * (r ^ 2 * n) = r ^ 2 * (4 * n) by ring, mul_div_mul_left _ _ hr2.ne']
  have h2 : (⟨r * T / 2, r * X / 2⟩ : ℂ) = r * ⟨T / 2, X / 2⟩ := by
    apply Complex.ext <;> simp <;> ring
  simp only [transferProfile, mul_pos_iff_of_pos_left hr2, h1, h2, hθ _ hw]
  split_ifs
  · rw [smul_comm]
  · rw [smul_zero]

/-- Where `n ≠ 0`, the profile is as often continuously differentiable in `(T, X, n)` as `θ` is away
from `0`. -/
theorem contDiffAt_transferProfile {n : ℕ∞} (hθ : ContDiffOn ℝ n θ {0}ᶜ) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ transferProfile θ p.1 p.2.1 p.2.2) p := by
  rcases lt_or_gt_of_ne hp with hn | hn
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ p.2.2)
      continuous_const).mem_nhds hn] with q hq
    rw [transferProfile, ite_eq_right (not_lt.2 (le_of_lt hq))]
  by_cases h0 : p.1 ^ 2 + p.2.1 ^ 2 < 2 * p.2.2
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2)
      (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ 2 * p.2.2)).mem_nhds h0] with q hq
    by_contra hne
    exact (sq_add_sq_mem_Ioo_of_transferProfile_ne_zero hne).1.not_gt hq
  have hw : (⟨p.1 / 2, p.2.1 / 2⟩ : ℂ) ≠ 0 := by
    intro h
    obtain ⟨h1, h2⟩ : p.1 = 0 ∧ p.2.1 = 0 := by simpa [Complex.ext_iff] using h
    exact h0 (by simpa [h1, h2] using hn)
  have hmk : ContDiff ℝ n fun p : ℝ × ℝ × ℝ ↦ (⟨p.1 / 2, p.2.1 / 2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (by fun_prop : ContDiff ℝ n fun p : ℝ × ℝ × ℝ ↦ (p.1 / 2, p.2.1 / 2))
  have h1 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ θ ⟨p.1 / 2, p.2.1 / 2⟩) p :=
    ContDiffAt.comp p (hθ.contDiffAt (isOpen_compl_singleton.mem_nhds hw)) hmk.contDiffAt
  have h2 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦
      transferCutoff ((p.1 ^ 2 + p.2.1 ^ 2) / (4 * p.2.2))) p :=
    transferCutoff.contDiff.contDiffAt.comp p
      (ContDiffAt.div (by fun_prop) (by fun_prop) (by positivity))
  refine (h2.smul h1).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ)))
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ p.2.2)).mem_nhds hn] with q hq
  rw [transferProfile, ite_eq_left hq, Pi.smul_apply']

private theorem contDiff_smul_transferProfile (hθ : ContDiffOn ℝ 1 θ {0}ᶜ) (T : ℝ) {n : ℝ}
    (hn : n ≠ 0) : ContDiff ℝ 1 fun X : ℝ ↦ X • transferProfile θ T X n :=
  contDiff_iff_contDiffAt.2 fun X ↦ contDiffAt_id.smul
    (ContDiffAt.comp (f := fun X : ℝ ↦ (T, X, n)) X
      (contDiffAt_transferProfile (n := 1) (mod_cast hθ) (p := (T, X, n)) hn) (by fun_prop))

private theorem hasCompactSupport_smul_transferProfile (T n : ℝ) :
    HasCompactSupport fun X : ℝ ↦ X • transferProfile θ T X n := by
  refine .intro (isCompact_Icc (a := -√(6 * n)) (b := √(6 * n))) fun X hX ↦ ?_
  by_contra h
  have h2 := (sq_add_sq_mem_Ioo_of_transferProfile_ne_zero (right_ne_zero_of_smul h)).2
  exact hX (abs_le.1 (Real.abs_le_sqrt (by nlinarith [sq_nonneg T])))

private theorem contDiffAt_deriv_transferProfile {m n : ℕ∞} (hθ : ContDiffOn ℝ n θ {0}ᶜ)
    (hmn : m + 1 ≤ n) {p : ℝ × ℝ × ℝ} (hp : p.2.2 ≠ 0) :
    ContDiffAt ℝ m (fun p : ℝ × ℝ × ℝ ↦
      deriv (fun X : ℝ ↦ X • transferProfile θ p.1 X p.2.2) p.2.1) p := by
  let Q (p : ℝ × ℝ × ℝ) : E := p.2.1 • transferProfile θ p.1 p.2.1 p.2.2
  have hQ {p : ℝ × ℝ × ℝ} (hp : p.2.2 ≠ 0) : ContDiffAt ℝ n Q p :=
    ContDiffAt.smul (by fun_prop) (contDiffAt_transferProfile hθ hp)
  have hn : (n : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := (zero_lt_one.trans_le (le_add_self.trans hmn)).ne'
    exact_mod_cast this
  have h1 : ContDiffAt ℝ m (fun p ↦ fderiv ℝ Q p (0, 1, 0)) p :=
    ((hQ hp).fderiv_right (m := m) (mod_cast hmn)).clm_apply contDiffAt_const
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne_fun (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ p.2.2)
    continuous_const).mem_nhds hp] with q hq
  have h2 : HasDerivAt (fun X : ℝ ↦ (q.1, X, q.2.2)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) q.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  exact (((hQ hq).differentiableAt hn).hasFDerivAt.comp_hasDerivAt q.2.1 h2).deriv

/-- The derivative of `X F` has integral zero. -/
private theorem integral_deriv_transferProfile (lam : Measure ℝ) [lam.IsAddHaarMeasure]
    (hθ : ContDiffOn ℝ 1 θ {0}ᶜ) (T : ℝ) {n : ℝ} (hn : n ≠ 0) :
    ∫ X, deriv (fun X : ℝ ↦ X • transferProfile θ T X n) X ∂lam = 0 := by
  simpa using integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := lam)
    (contDiff_smul_transferProfile hθ T hn) (hasCompactSupport_smul_transferProfile T n) (1 : ℝ)

/-- The integral of the derivative of `X F` over `|X| > y` is a difference of boundary values. -/
private theorem setIntegral_deriv_transferProfile [CompleteSpace E] (hθ : ContDiffOn ℝ 1 θ {0}ᶜ)
    (T : ℝ) {n y : ℝ} (hn : n ≠ 0) (hy : 0 ≤ y) :
    ∫ X in {X | y < |X|}, deriv (fun X : ℝ ↦ X • transferProfile θ T X n) X =
      -(y • (transferProfile θ T y n + transferProfile θ T (-y) n)) := by
  have h := contDiff_smul_transferProfile hθ T hn
  have hc := hasCompactSupport_smul_transferProfile (θ := θ) T n
  have hi := (h.continuous_deriv le_rfl).integrable_of_hasCompactSupport (μ := volume) hc.deriv
  have hs : {X : ℝ | y < |X|} = Ioi y ∪ Iio (-y) := by
    ext X; simp [lt_abs, lt_neg]
  have hd : Disjoint (Ioi y) (Iio (-y)) :=
    Set.disjoint_left.2 fun X (h1 : y < X) (h2 : X < -y) ↦ by linarith
  rw [hs, setIntegral_union hd measurableSet_Iio hi.integrableOn hi.integrableOn,
    ← integral_Iic_eq_integral_Iio,
    hc.integral_Ioi_deriv_eq h y,
    hc.integral_Iic_deriv_eq h (-y)]
  simp [smul_add, add_comm]

/-! ### The transfer -/

/-- The function `g ↦ ∂/∂X (X α((T² + X²) / 4n) θ((T + i X) / 2))` on real `2 × 2` matrices of
positive determinant `n`, where `T` is the trace, `X` the skew coordinate `g₁₀ - g₀₁` and `α` the
cutoff `TauCeti.GL2.transferCutoff`; it is zero if `n ≤ 0`. If `θ` is continuously differentiable
away from `0`, its orbital integrals at hyperbolic elements vanish, and if `θ` is also invariant
under complex conjugation, those at elliptic elements are multiples of the values of `θ`. -/
noncomputable def ellipticTransfer (θ : ℂ → E) (M : Matrix (Fin 2) (Fin 2) ℝ) : E :=
  deriv (fun X ↦ X • transferProfile θ M.trace X M.det) (M.skewCoord)

theorem ellipticTransfer_def (θ : ℂ → E) (M : Matrix (Fin 2) (Fin 2) ℝ) : ellipticTransfer θ M =
    deriv (fun X ↦ X • transferProfile θ M.trace X M.det) (M.skewCoord) := (rfl)

/-- The transfer is invariant under conjugation by rotations. -/
@[simp]
theorem ellipticTransfer_rotation_conj' (θ : ℂ → E) (k : GLSpecialOrthogonal (Fin 2) ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ellipticTransfer θ ((k : G).val⁻¹ * M * (k : G).val) = ellipticTransfer θ M := by
  rw [ellipticTransfer, ellipticTransfer, skewCoord_rotation_conj', ← coe_units_inv,
    trace_units_conj', det_units_conj']

open scoped Matrix.Norms.Operator in
/-- If `θ` is `n` times continuously differentiable away from `0`, its transfer is `n - 1` times
continuously differentiable on invertible matrices. In particular the transfer of a function smooth
away from `0` is smooth there. -/
theorem contDiffOn_ellipticTransfer {m n : ℕ∞} (hθ : ContDiffOn ℝ n θ {0}ᶜ) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (ellipticTransfer θ) {M | M.det ≠ 0} := by
  have he (i j : Fin 2) : ContDiff ℝ m fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff
  have hP : ContDiff ℝ m fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M.trace, M.skewCoord, M.det) := by
    simp only [trace_fin_two, skewCoord_def, det_fin_two]
    exact ((he 0 0).add (he 1 1)).prodMk (((he 1 0).sub (he 0 1)).prodMk
      (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))))
  intro M hM
  exact ((contDiffAt_deriv_transferProfile hθ hmn (p := (M.trace, M.skewCoord, M.det)) hM).comp M
    hP.contDiffAt).contDiffWithinAt

/-- The transfer of a function continuously differentiable away from `0` is continuous on
`GL₂(ℝ)`. -/
theorem continuous_ellipticTransfer_coe (hθ : ContDiffOn ℝ 1 θ {0}ᶜ) :
    Continuous fun g : G ↦ ellipticTransfer θ g := by
  open scoped Matrix.Norms.Operator in
  exact (contDiffOn_ellipticTransfer (m := 0) (n := 1) (mod_cast hθ)
    (by simp)).continuousOn.comp_continuous Units.continuous_val
      fun g ↦ GeneralLinearGroup.det_ne_zero g

/-- The value of the transfer at a scalar matrix `r` is `θ(r)`. -/
theorem ellipticTransfer_scalar (hθ : ContDiffOn ℝ 1 θ {0}ᶜ) {r : ℝ} (hr : r ≠ 0) :
    ellipticTransfer θ (scalar (Fin 2) r) = θ r := by
  have hd : (scalar (Fin 2) r).det ≠ 0 := by simp [hr]
  have hP : DifferentiableAt ℝ (fun X ↦ transferProfile θ (scalar (Fin 2) r).trace X
      (scalar (Fin 2) r).det) 0 :=
    (ContDiffAt.comp (f := fun X : ℝ ↦ ((scalar (Fin 2) r).trace, X, (scalar (Fin 2) r).det)) 0
      (contDiffAt_transferProfile (n := 1) (mod_cast hθ)
        (p := ((scalar (Fin 2) r).trace, 0, (scalar (Fin 2) r).det)) hd)
      (by fun_prop)).differentiableAt (by simp)
  rw [ellipticTransfer, (by simp : skewCoord (scalar (Fin 2) r) = 0),
    ((hasDerivAt_id' (0 : ℝ)).fun_smul hP.hasDerivAt).deriv]
  simp only [zero_smul, one_smul, zero_add]
  rw [transferProfile_of_sq_add_sq_eq]
  · congr 1
    apply Complex.ext <;> simp
  · simpa using pow_pos (abs_pos.2 hr) 2
  · simp only [scalar_apply, trace_diagonal, det_diagonal, Fin.sum_univ_two, Fin.prod_univ_two]
    ring

/-- The transfer has the same homogeneity under real scalars as `θ` has on `ℂˣ`, so a central
character of `θ` is a central character of its transfer. -/
theorem ellipticTransfer_smul {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [ContinuousConstSMul 𝕜 E] {r : ℝ} {c : 𝕜} (hr : r ≠ 0)
    (hθ : ∀ w : ℂ, w ≠ 0 → θ (r * w) = c • θ w)
    (M : Matrix (Fin 2) (Fin 2) ℝ) : ellipticTransfer θ (r • M) = c • ellipticTransfer θ M := by
  rw [ellipticTransfer, ellipticTransfer, skewCoord_smul, trace_smul, smul_eq_mul, det_smul,
    Fintype.card_fin]
  have h3 := deriv_comp_mul_left r
    (fun X : ℝ ↦ X • transferProfile θ (r * M.trace) X (r ^ 2 * M.det)) (M.skewCoord)
  have h4 : (fun X : ℝ ↦ (r * X) • transferProfile θ (r * M.trace) (r * X) (r ^ 2 * M.det)) =
      fun X ↦ r • c • X • transferProfile θ M.trace X M.det := by
    ext X
    rw [transferProfile_mul_mul_sq_mul hr hθ, mul_smul, smul_comm X c]
  rw [h4, deriv_fun_const_smul_field, deriv_fun_const_smul_field] at h3
  exact (smul_right_injective E hr h3).symm

/-! ### The support -/

private theorem frequently_transferProfile_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ellipticTransfer θ M ≠ 0) :
    ∃ᶠ X in 𝓝 (M.skewCoord), transferProfile θ M.trace X M.det ≠ 0 := by
  rw [ellipticTransfer] at h
  exact (mem_closure_iff_frequently.1 (support_deriv_subset h)).mono
    fun _ hX ↦ right_ne_zero_of_smul hX

/-- Where the transfer is not zero, the determinant is positive. -/
theorem det_pos_of_ellipticTransfer_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ellipticTransfer θ M ≠ 0) : 0 < M.det :=
  have ⟨_, hX⟩ := (frequently_transferProfile_ne_zero h).exists
  pos_of_transferProfile_ne_zero hX

/-- Where the transfer is not zero, the trace and the skew coordinate, and hence the entries of the
matrix, are bounded in terms of the determinant. -/
theorem trace_sq_add_skewCoord_sq_le_of_ellipticTransfer_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ellipticTransfer θ M ≠ 0) : M.trace ^ 2 + M.skewCoord ^ 2 ≤ 6 * M.det := by
  have hcl : IsClosed {X : ℝ | M.trace ^ 2 + X ^ 2 ≤ 6 * M.det} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact hcl.mem_of_frequently_of_tendsto ((frequently_transferProfile_ne_zero h).mono
    fun X hX ↦ (sq_add_sq_mem_Ioo_of_transferProfile_ne_zero hX).2.le) tendsto_id

/-- Where the transfer is not zero, `θ` is not zero at some `w` with `|w|²` comparable to the
determinant. -/
theorem exists_ne_zero_of_ellipticTransfer_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ellipticTransfer θ M ≠ 0) :
    ∃ w : ℂ, θ w ≠ 0 ∧ M.det ≤ 2 * ‖w‖ ^ 2 ∧ 2 * ‖w‖ ^ 2 ≤ 3 * M.det := by
  obtain ⟨X, hX⟩ := (frequently_transferProfile_ne_zero h).exists
  obtain ⟨h1, h2⟩ := sq_add_sq_mem_Ioo_of_transferProfile_ne_zero hX
  have hw : 4 * ‖(⟨M.trace / 2, X / 2⟩ : ℂ)‖ ^ 2 = M.trace ^ 2 + X ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  exact ⟨_, ne_zero_of_transferProfile_ne_zero hX, by linarith, by linarith⟩

private theorem isCompact_setOf_det_mem_Icc {a b : ℝ} (ha : 0 < a) :
    IsCompact {g : G | g.val.det ∈ Icc a b ∧
      g.val.trace ^ 2 + g.val.skewCoord ^ 2 ≤ 6 * g.val.det} := by
  have hcl : IsClosed {M : Matrix (Fin 2) (Fin 2) ℝ | M.det ∈ Icc a b ∧
      M.trace ^ 2 + M.skewCoord ^ 2 ≤ 6 * M.det} :=
    (isClosed_Icc.preimage (continuous_id.matrix_det)).inter
      (isClosed_le ((continuous_id.matrix_trace.pow 2).add (continuous_skewCoord.pow 2))
        (continuous_const.mul continuous_id.matrix_det))
  refine (GeneralLinearGroup.isCompact_setOf_abs_apply_le_and_le_abs_det
    √(4 * b) ha).of_isClosed_subset
    (hcl.preimage Units.continuous_val) fun g hg ↦ ⟨fun i j ↦ Real.abs_le_sqrt ?_,
      hg.1.1.trans (le_abs_self _)⟩
  obtain ⟨⟨-, h1⟩, h2⟩ := hg
  rw [trace_fin_two, skewCoord_def, det_fin_two] at h2
  rw [det_fin_two] at h1
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    nlinarith [sq_nonneg (g.val 0 0), sq_nonneg (g.val 0 1), sq_nonneg (g.val 1 0),
      sq_nonneg (g.val 1 1)]

/-- If the support of `θ` in `ℂˣ` is contained in an annulus, the transfer has compact support in
`GL₂(ℝ)`. -/
theorem hasCompactSupport_ellipticTransfer {r R : ℝ} (hr : 0 < r)
    (hθ : ∀ w : ℂ, w ≠ 0 → θ w ≠ 0 → ‖w‖ ∈ Icc r R) :
    HasCompactSupport fun g : G ↦ ellipticTransfer θ g := by
  refine .intro (isCompact_setOf_det_mem_Icc (a := 2 * r ^ 2 / 3) (b := 2 * R ^ 2) (by positivity))
    fun g hg ↦ ?_
  by_contra h
  have h0 := det_pos_of_ellipticTransfer_ne_zero h
  obtain ⟨w, hw, h2, h3⟩ := exists_ne_zero_of_ellipticTransfer_ne_zero h
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h2
    linarith
  obtain ⟨h4, h5⟩ := hθ w hw0 hw
  have h6 : r ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
  have h7 : ‖w‖ ^ 2 ≤ R ^ 2 := by gcongr
  exact hg ⟨⟨by linarith, by linarith⟩,
    trace_sq_add_skewCoord_sq_le_of_ellipticTransfer_ne_zero h⟩

/-- The transfer is compactly supported modulo the centre, for every `θ`. -/
theorem exists_isCompact_support_ellipticTransfer_subset_mul_center (θ : ℂ → E) :
    ∃ C : Set G, IsCompact C ∧
      Function.support (fun g : G ↦ ellipticTransfer θ g) ⊆ C * (Subgroup.center G : Set G) := by
  refine ⟨_, isCompact_setOf_det_mem_Icc (b := 1) one_pos, fun g hg ↦ ?_⟩
  have h0 := det_pos_of_ellipticTransfer_ne_zero hg
  have h1 := trace_sq_add_skewCoord_sq_le_of_ellipticTransfer_ne_zero hg
  have hs : √g.val.det ^ 2 = g.val.det := sq_sqrt h0.le
  let r : ℝˣ := Units.mk0 √g.val.det (sqrt_pos.2 h0).ne'
  have hz : GeneralLinearGroup.scalar (Fin 2) r ∈ Subgroup.center G :=
    GeneralLinearGroup.center_eq_range_scalar.ge ⟨r, rfl⟩
  have hv : (g * (GeneralLinearGroup.scalar (Fin 2) r)⁻¹ : G).val = (√g.val.det)⁻¹ • g.val := by
    ext i j
    simp only [← map_inv, Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, mul_diagonal,
      Units.val_inv_eq_inv_val, r, Units.val_mk0, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hd : ((√g.val.det)⁻¹ • g.val).det = 1 := by
    rw [det_smul, Fintype.card_fin, inv_pow, hs, inv_mul_cancel₀ h0.ne']
  refine ⟨_, ⟨?_, ?_⟩, _, hz, inv_mul_cancel_right _ _⟩
  · rw [hv, hd]; simp
  · rw [hv, hd, skewCoord_smul, trace_smul, smul_eq_mul, mul_pow, mul_pow, inv_pow, hs, ← mul_add,
      inv_mul_le_iff₀ h0]
    linarith

/-! ### Orbital integrals -/

/-- **The averaged constant term of the transfer vanishes.** At the identity this is the vanishing
of the unipotent orbital integral. -/
theorem averagedConstantTerm_ellipticTransfer_eq_zero (hθ : ContDiffOn ℝ 1 θ {0}ᶜ)
    (lam : Measure ℝ) [lam.IsAddHaarMeasure] (κ : Measure (GLSpecialOrthogonal (Fin 2) ℝ))
    (t : Fin 2 → ℝˣ) :
    (finTwoMeasure lam).averagedConstantTerm κ (fun g : G ↦ ellipticTransfer θ g)
      (GeneralLinearGroup.diagonal t) = 0 := by
  rw [averagedConstantTerm_def]
  refine integral_eq_zero_of_ae (ae_of_all _ fun k ↦ ?_)
  let F (X : ℝ) : E := deriv (fun X ↦ X • transferProfile θ (t 0 + t 1) X (t 0 * t 1)) X
  have h (x : ℝ) : ellipticTransfer θ ((k : G)⁻¹ * (GeneralLinearGroup.diagonal t *
      upperRightHom x) * k : G) = F (-t 0 * x) := by
    have hM : (GeneralLinearGroup.diagonal t * upperRightHom x : G).val =
        diagonal (fun i ↦ (t i : ℝ)) * !![1, x; 0, 1] := by
      simp
    have h1 : (diagonal (fun i ↦ (t i : ℝ)) * !![1, x; 0, 1]).trace = t 0 + t 1 := by
      simp [trace_fin_two]
    have h2 : (diagonal (fun i ↦ (t i : ℝ)) * !![1, x; 0, 1]).det = t 0 * t 1 := by simp
    rw [Units.val_mul, Units.val_mul, coe_units_inv, ellipticTransfer_rotation_conj', hM,
      ellipticTransfer, h1, h2, skewCoord_diagonal_mul_unipotent, neg_mul]
  have h0 : (t 0 : ℝ) * t 1 ≠ 0 := mul_ne_zero (t 0).ne_zero (t 1).ne_zero
  simp only [Pi.zero_apply]
  rw [integral_finTwoMeasure_coe lam fun g : G ↦ ellipticTransfer θ
    ((k : G)⁻¹ * (GeneralLinearGroup.diagonal t * g) * k : G)]
  simp only [h, ← smul_eq_mul (-(t 0 : ℝ))]
  rw [Measure.integral_comp_smul lam F, integral_deriv_transferProfile lam hθ _ h0, smul_zero]

/-- Orbital integrals of the transfer as integrals over the skew coordinate. -/
private theorem integral_orbit_eq (hθ : ContDiffOn ℝ 1 θ {0}ᶜ) (μ : Measure G)
    {H : Subgroup G} (ν : Measure H) {g : G} (hH : H ≤ Subgroup.centralizer {g}) :
    ∫ h : G, ellipticTransfer θ h ∂μ.orbitalMeasure ν hH =
      ∫ X, deriv (fun X ↦ X • transferProfile θ g.val.trace X g.val.det) X
        ∂(μ.orbitalMeasure ν hH).map (fun h : G ↦ skewCoord h) := by
  have hc := (contDiff_smul_transferProfile hθ g.val.trace
    (GeneralLinearGroup.det_ne_zero g)).continuous_deriv le_rfl
  rw [integral_map measurable_skewCoord_coe_units.aemeasurable hc.aestronglyMeasurable,
    integral_orbitalMeasure _ _ _ (continuous_ellipticTransfer_coe hθ).aestronglyMeasurable,
    integral_orbitalMeasure _ _ _ (by
      exact (hc.comp (continuous_skewCoord.comp Units.continuous_val)).aestronglyMeasurable)]
  congr 1 with x
  rw [ellipticTransfer, Units.val_mul, Units.val_mul, trace_units_conj', det_units_conj']

/-- **The hyperbolic orbital integrals of the transfer vanish.** -/
theorem integral_orbitalMeasure_ellipticTransfer_eq_zero_of_isHyperbolic
    (hθ : ContDiffOn ℝ 1 θ {0}ᶜ) (μ : Measure G) [μ.IsHaarMeasure] {g : G} (hg : g.IsHyperbolic)
    (ν : Measure (Subgroup.centralizer {g})) [ν.IsHaarMeasure] :
    ∫ h : G, ellipticTransfer θ h ∂μ.orbitalMeasure ν le_rfl = 0 := by
  obtain ⟨C, -, -, hC⟩ := exists_map_skewCoord_orbitalMeasure_centralizer μ hg ν
  rw [integral_orbit_eq hθ, hC, integral_smul_measure,
    integral_deriv_transferProfile volume hθ _ (GeneralLinearGroup.det_ne_zero g), smul_zero]

/-- **The elliptic orbital integrals of the transfer.** For Haar measures on `GL₂(ℝ)` and on its
centre there is a constant `C > 0` such that, for every function `θ` on `ℂ` that is continuously
differentiable away from `0` and invariant under complex conjugation, the orbital integral of the
transfer of `θ` at an elliptic element with eigenvalues `w` and `conj w` is `- C θ(w)`. -/
theorem exists_integral_orbitalMeasure_ellipticTransfer [CompleteSpace E]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure (Subgroup.center G)) [ν.IsHaarMeasure] :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : ℂ → E, ContDiffOn ℝ 1 θ {0}ᶜ → (∀ w, θ (starRingEnd ℂ w) = θ w) →
      ∀ g : G, g.IsElliptic →
      ∫ h : G, ellipticTransfer θ h ∂μ.orbitalMeasure ν (Subgroup.center_le_centralizer {g}) =
        -(C • θ ⟨g.val.trace / 2, √(-g.val.discr) / 2⟩) := by
  obtain ⟨C, hC0, hC1, hC⟩ := exists_map_skewCoord_orbitalMeasure_center μ ν
  refine ⟨2 * C.toReal, mul_pos two_pos (ENNReal.toReal_pos hC0 hC1), fun θ hθ hθe g hg ↦ ?_⟩
  have hs : √(-g.val.discr) ^ 2 = -g.val.discr := sq_sqrt (neg_pos.2 hg).le
  have hp : 0 < √(-g.val.discr) := sqrt_pos.2 (neg_pos.2 hg)
  rw [integral_orbit_eq hθ, hC g hg, integral_smul_measure,
    setIntegral_deriv_transferProfile hθ _ (GeneralLinearGroup.det_ne_zero g) hp.le]
  generalize √(-g.val.discr) = y at hs hp ⊢
  have h4 : g.val.trace ^ 2 + y ^ 2 = 4 * g.val.det := by
    rw [hs, discr_fin_two]; ring
  have hdet : 0 < g.val.det := by nlinarith [sq_nonneg g.val.trace]
  rw [transferProfile_of_sq_add_sq_eq hdet h4,
    transferProfile_of_sq_add_sq_eq hdet (by rw [neg_sq]; exact h4)]
  have he : θ ⟨g.val.trace / 2, -y / 2⟩ = θ ⟨g.val.trace / 2, y / 2⟩ := by
    rw [← hθe]
    congr 1
    apply Complex.ext
    · simp
    · simp only [Complex.conj_im]
      ring
  rw [he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← two_smul ℝ, smul_neg,
    smul_smul, smul_smul]
  congr 2
  field_simp

end TauCeti.GL2
