/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Basic
public import TauCeti.Topology.VectorBundle.Contractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected

/-!
# Complex vector bundles along the thrice-punctured sphere are trivial

Let `E` be a complex vector bundle over a space `X`, with finite-dimensional model fibre `F`, and
let `f` be a continuous map from the thrice-punctured sphere `S = ℂ ∖ {0, 1}`
(`TauCeti.ThricePuncturedSphere`) to `X`, such as a Floer pair of pants `u` into a symplectic
manifold, with `E` its tangent bundle made complex by an almost complex structure. This file shows
that `E` has a continuous frame along `f`: a family of complex-linear isomorphisms
`φ z : F ≃ E (f z)` whose values depend continuously on `z` in the total space
(`TauCeti.ThricePuncturedSphere.exists_continuous_frame`). Equivalently, the pullback `f^* E` is a
trivial bundle over `S`. Such a frame identifies vector fields along `f` with maps `S → F`, which is
how a linear operator on sections of `f^* E`, such as the linearized Floer operator along a pair of
pants in a manifold, is read as an operator on maps into a fixed vector space.

The surface `S` is not contractible, so this is not a case of the triviality of bundles over
contractible bases (`TauCeti.exists_continuous_frame`). It holds because the automorphisms of a
complex vector space form a path-connected group
(`ContinuousLinearEquiv.exists_continuous_path_refl`); for real bundles it fails, since the
orientation of `f^* E` may be reversed around a loop of `S`.

## The argument

The real axis cuts `S` into the closed upper and lower halves `S₊ = {0 ≤ im z}` and
`S₋ = {im z ≤ 0}`. Each is a closed half-plane with the two boundary points `0` and `1` removed,
star-shaped about `i` or `-i`, hence contractible, so `E` has a frame `ψ₊` along `f` on `S₊` and a
frame `ψ₋` along `f` on `S₋`. On the common boundary, the real points
`(-∞, 0) ∪ (0, 1) ∪ (1, ∞)` of `S`, they differ by the continuous transition
`g = ψ₋⁻¹ ψ₊` with values in the automorphisms of `F`.

The transition extends to a continuous map `ĝ` on the whole of `S`, although the three
components of its domain are separated by the punctures. On each component `J` the transition is
contracted to the identity: along the segment from a point `r` of `J` to a fixed point `c` of
`J`, followed by a path of automorphisms from `g c` back to the identity. A continuous retraction
`r` of `S` onto `J`, such as `z ↦ -‖z‖` for `J = (-∞, 0)`, and a continuous time `θ` which
vanishes on `J` and is `1` on the other two components, such as `z ↦ (1 + re z / ‖z‖) / 2` for
`J = (-∞, 0)`, give a continuous map on `S` which is `g` on `J` and the identity on the other
components. The product of the three maps is `ĝ`. Then `ψ₊` on `S₊` and `ψ₋ ∘ ĝ` on `S₋` agree
on the real axis and glue to a frame.

## Main results

* `TauCeti.ThricePuncturedSphere.exists_continuous_frame`: a complex vector bundle with
  finite-dimensional model fibre has a continuous frame along every continuous map from
  `ℂ ∖ {0, 1}`.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.2, Proposition 1.11, on bundles glued from
  trivial bundles over two pieces by a clutching function, which is trivial when the clutching
  function can be deformed to the identity, as it always can into the path-connected group
  `GL_n(ℂ)` over contractible pieces of the overlap.
-/

public section

noncomputable section

open Bundle Set

namespace TauCeti.ThricePuncturedSphere

/-! ### Extending a family of automorphisms from the real points -/

section Extension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The point of `ℂ ∖ {0, 1}` given by a real number other than `0` and `1`. -/
private def realPoint (x : ℝ) (hx : x ≠ 0 ∧ x ≠ 1) : ThricePuncturedSphere :=
  ⟨x, by exact_mod_cast hx⟩

/-- A real point of `ℂ ∖ {0, 1}` is the real number of its real part. -/
private theorem coe_eq_ofReal_re {z : ThricePuncturedSphere} (hz : (z : ℂ).im = 0) :
    (z : ℂ) = ((z : ℂ).re : ℂ) :=
  Complex.ext (by simp) (by simp [hz])

/-- At a real point `z` of `ℂ ∖ {0, 1}`, `z - 1` is the real number `re z - 1`. -/
private theorem coe_sub_one_eq_ofReal {z : ThricePuncturedSphere} (hz : (z : ℂ).im = 0) :
    (z : ℂ) - 1 = (((z : ℂ).re - 1 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, ← coe_eq_ofReal_re hz]

/-- **One component at a time.** Let `g` be a continuous family of automorphisms of `F` on the
real points of `ℂ ∖ {0, 1}`, let `J` be a convex set of real numbers containing neither `0` nor
`1`, `r` a continuous map of `ℂ ∖ {0, 1}` into `J` and `θ` a continuous time. Then there is a
continuous family of automorphisms on the whole of `ℂ ∖ {0, 1}` which is `g z` at the points `z`
with `θ z = 0` and `z = r z`, and the identity at the points with `θ z = 1`: along `θ`, the value
`g (r z)` is carried to the identity along the segment from `r z` to a point `c` of `J`, followed by
a path of automorphisms from `g c` to the identity. -/
private theorem exists_continuous_component {g : ThricePuncturedSphere → F ≃L[ℂ] F}
    (hg : ContinuousOn (fun z ↦ (g z : F →L[ℂ] F)) {z : ThricePuncturedSphere | (z : ℂ).im = 0})
    {J : Set ℝ} (hJ : Convex ℝ J) (hJ₀ : (0 : ℝ) ∉ J) (hJ₁ : (1 : ℝ) ∉ J) {c : ℝ} (hc : c ∈ J)
    {r : ThricePuncturedSphere → ℝ} (hr : Continuous r) (hrJ : ∀ z, r z ∈ J)
    {θ : ThricePuncturedSphere → unitInterval} (hθ : Continuous θ) :
    ∃ h : ThricePuncturedSphere → F ≃L[ℂ] F, Continuous (fun z ↦ (h z : F →L[ℂ] F)) ∧
      (∀ z, θ z = 0 → (z : ℂ) = r z → h z = g z) ∧
        ∀ z, θ z = 1 → h z = ContinuousLinearEquiv.refl ℂ F := by
  have hJ' : ∀ x ∈ J, x ≠ 0 ∧ x ≠ 1 := fun x hx ↦
    ⟨fun h ↦ hJ₀ (h ▸ hx), fun h ↦ hJ₁ (h ▸ hx)⟩
  -- The point at time `θ z` of the segment from `r z` to `c`.
  set s : ThricePuncturedSphere → ℝ := fun z ↦ (1 - θ z) * r z + θ z * c with hs
  have hsJ : ∀ z, s z ∈ J := fun z ↦
    hJ (hrJ z) hc (sub_nonneg.2 (θ z).property.2) (θ z).property.1 (by ring)
  set p : ThricePuncturedSphere → ThricePuncturedSphere := fun z ↦
    realPoint (s z) (hJ' _ (hsJ z)) with hp
  have hpc : Continuous p := by
    refine Continuous.subtype_mk (Complex.continuous_ofReal.comp ?_) _
    exact ((continuous_const.sub (continuous_subtypeVal.comp hθ)).mul hr).add
      ((continuous_subtypeVal.comp hθ).mul continuous_const)
  -- A path of automorphisms from the identity to the inverse of the value at `c`.
  obtain ⟨Q, hQc, hQ₀, hQ₁⟩ :=
    ContinuousLinearEquiv.exists_continuous_path_refl (g (realPoint c (hJ' c hc))).symm
  refine ⟨fun z ↦ (Q (θ z)).trans (g (p z)), ?_, fun z hz hzr ↦ ?_, fun z hz ↦ ?_⟩
  · have hgp : Continuous fun z ↦ (g (p z) : F →L[ℂ] F) :=
      hg.comp_continuous hpc fun z ↦ by simp [hp, realPoint]
    exact (hgp.clm_comp (hQc.comp hθ)).congr fun z ↦ by simp
  · have hpz : p z = z := Subtype.ext <| by simp [hp, hs, realPoint, hz, hzr]
    dsimp only
    rw [hz, hQ₀, hpz]
    ext v
    simp
  · have hpz : p z = realPoint c (hJ' c hc) := Subtype.ext <| by simp [hp, hs, realPoint, hz]
    dsimp only
    rw [hz, hQ₁, hpz]
    ext v
    simp

/-- The time which is `0` on the real points of `(-∞, 0)` and `1` on those of `(0, ∞)`. -/
private def leftTime (z : ThricePuncturedSphere) : unitInterval :=
  projIcc 0 1 zero_le_one ((1 + (z : ℂ).re / ‖(z : ℂ)‖) / 2)

/-- The time which is `0` on the real points of `(1, ∞)` and `1` on those of `(-∞, 1)`. -/
private def rightTime (z : ThricePuncturedSphere) : unitInterval :=
  projIcc 0 1 zero_le_one ((1 - ((z : ℂ) - 1).re / ‖(z : ℂ) - 1‖) / 2)

private theorem continuous_leftTime : Continuous leftTime := by
  refine continuous_projIcc.comp ((continuous_const.add ?_).div_const 2)
  exact (Complex.continuous_re.comp continuous_subtypeVal).div
    (continuous_norm.comp continuous_subtypeVal) fun z ↦ norm_ne_zero_iff.2 z.property.1

private theorem continuous_rightTime : Continuous rightTime := by
  refine continuous_projIcc.comp ((continuous_const.sub ?_).div_const 2)
  exact (Complex.continuous_re.comp (continuous_subtypeVal.sub continuous_const)).div
    (continuous_norm.comp (continuous_subtypeVal.sub continuous_const))
      fun z ↦ norm_ne_zero_iff.2 (sub_ne_zero.2 z.property.2)

private theorem leftTime_of_neg {z : ThricePuncturedSphere} (hz : (z : ℂ).im = 0)
    (hneg : (z : ℂ).re < 0) : leftTime z = 0 := by
  have h : (z : ℂ).re / ‖(z : ℂ)‖ = -1 := by
    rw [coe_eq_ofReal_re hz, Complex.norm_real, Real.norm_of_nonpos hneg.le, Complex.ofReal_re,
      div_neg, div_self hneg.ne]
  simp [leftTime, h]

private theorem leftTime_of_pos {z : ThricePuncturedSphere} (hz : (z : ℂ).im = 0)
    (hpos : 0 < (z : ℂ).re) : leftTime z = 1 := by
  have h : (z : ℂ).re / ‖(z : ℂ)‖ = 1 := by
    rw [coe_eq_ofReal_re hz, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.ofReal_re,
      div_self hpos.ne']
  simp [leftTime, h]

private theorem rightTime_of_gt {z : ThricePuncturedSphere} (hz : (z : ℂ).im = 0)
    (hgt : 1 < (z : ℂ).re) : rightTime z = 0 := by
  have h : ((z : ℂ) - 1).re / ‖(z : ℂ) - 1‖ = 1 := by
    rw [coe_sub_one_eq_ofReal hz, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Complex.ofReal_re, div_self (by linarith)]
  rw [rightTime, h]
  norm_num

private theorem rightTime_of_lt {z : ThricePuncturedSphere} (hz : (z : ℂ).im = 0)
    (hlt : (z : ℂ).re < 1) : rightTime z = 1 := by
  have h : ((z : ℂ) - 1).re / ‖(z : ℂ) - 1‖ = -1 := by
    rw [coe_sub_one_eq_ofReal hz, Complex.norm_real, Real.norm_of_nonpos (by linarith),
      Complex.ofReal_re, div_neg, div_self (by linarith)]
  rw [rightTime, h]
  norm_num

/-- The positive distance `min (‖z‖, ‖z - 1‖, 1/2) / 2` used to retract `ℂ ∖ {0, 1}` onto
`(0, 1)`. -/
private def middleGap (z : ThricePuncturedSphere) : ℝ :=
  min (min ‖(z : ℂ)‖ ‖(z : ℂ) - 1‖) (1 / 2) / 2

private theorem middleGap_pos (z : ThricePuncturedSphere) : 0 < middleGap z := by
  have h₀ : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.property.1
  have h₁ : 0 < ‖(z : ℂ) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 z.property.2)
  unfold middleGap
  positivity

private theorem middleGap_le (z : ThricePuncturedSphere) : middleGap z ≤ 1 / 4 := by
  have := min_le_right (min ‖(z : ℂ)‖ ‖(z : ℂ) - 1‖) (1 / 2)
  unfold middleGap
  linarith

/-- The retraction of `ℂ ∖ {0, 1}` onto `(0, 1)`: the real part clamped to
`[middleGap z, 1 - middleGap z]`. -/
private def middleRetraction (z : ThricePuncturedSphere) : ℝ :=
  max (middleGap z) (min (z : ℂ).re (1 - middleGap z))

private theorem continuous_middleGap : Continuous middleGap := by
  unfold middleGap
  fun_prop

private theorem continuous_middleRetraction : Continuous middleRetraction :=
  continuous_middleGap.max ((Complex.continuous_re.comp continuous_subtypeVal).min
    (continuous_const.sub continuous_middleGap))

/-- The time which is `0` on the real points of `(0, 1)` and `1` on those of `(-∞, 0)` and of
`(1, ∞)`. -/
private def middleTime (z : ThricePuncturedSphere) : unitInterval :=
  projIcc 0 1 zero_le_one (1 - (leftTime z : ℝ) * rightTime z)

private theorem continuous_middleTime : Continuous middleTime :=
  continuous_projIcc.comp (continuous_const.sub ((continuous_subtypeVal.comp
    continuous_leftTime).mul (continuous_subtypeVal.comp continuous_rightTime)))

private theorem middleRetraction_mem (z : ThricePuncturedSphere) :
    middleRetraction z ∈ Ioo (0 : ℝ) 1 := by
  have h₀ := middleGap_pos z
  have h₁ := middleGap_le z
  refine ⟨lt_max_of_lt_left h₀, max_lt (by linarith) ?_⟩
  exact (min_le_right _ _).trans_lt (by linarith)

private theorem middleRetraction_of_mem {z : ThricePuncturedSphere}
    (h₀ : 0 < (z : ℂ).re) (h₁ : (z : ℂ).re < 1) (hz : (z : ℂ).im = 0) :
    middleRetraction z = (z : ℂ).re := by
  have hn₀ : ‖(z : ℂ)‖ = (z : ℂ).re := by
    rw [coe_eq_ofReal_re hz, Complex.norm_real, Real.norm_of_nonneg h₀.le, Complex.ofReal_re]
  have hn₁ : ‖(z : ℂ) - 1‖ = 1 - (z : ℂ).re := by
    rw [coe_sub_one_eq_ofReal hz, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
    ring
  have hg : middleGap z ≤ (z : ℂ).re / 2 ∧ middleGap z ≤ (1 - (z : ℂ).re) / 2 := by
    unfold middleGap
    rw [hn₀, hn₁]
    constructor
    · gcongr
      exact (min_le_left _ _).trans (min_le_left _ _)
    · gcongr
      exact (min_le_left _ _).trans (min_le_right _ _)
  unfold middleRetraction
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- **Extension from the real points.** A continuous family of automorphisms of a
finite-dimensional complex space `F` on the real points `(-∞, 0) ∪ (0, 1) ∪ (1, ∞)` of
`ℂ ∖ {0, 1}` is the restriction of a continuous family of automorphisms on the whole of
`ℂ ∖ {0, 1}`. -/
private theorem exists_continuous_eq_of_im_eq_zero {g : ThricePuncturedSphere → F ≃L[ℂ] F}
    (hg : ContinuousOn (fun z ↦ (g z : F →L[ℂ] F)) {z : ThricePuncturedSphere | (z : ℂ).im = 0}) :
    ∃ h : ThricePuncturedSphere → F ≃L[ℂ] F, Continuous (fun z ↦ (h z : F →L[ℂ] F)) ∧
      ∀ z : ThricePuncturedSphere, (z : ℂ).im = 0 → h z = g z := by
  -- The component `(-∞, 0)`, retracted onto by `z ↦ -‖z‖`.
  obtain ⟨h₁, hc₁, hg₁, hr₁⟩ := exists_continuous_component hg (convex_Iio 0) (lt_irrefl 0)
    (not_lt.2 zero_le_one) (show (-1 : ℝ) ∈ Iio 0 by norm_num)
    (r := fun z ↦ -‖(z : ℂ)‖) (by fun_prop)
    (fun z ↦ neg_neg_iff_pos.2 (norm_pos_iff.2 z.property.1)) continuous_leftTime
  -- The component `(1, ∞)`, retracted onto by `z ↦ 1 + ‖z - 1‖`.
  obtain ⟨h₃, hc₃, hg₃, hr₃⟩ := exists_continuous_component hg (convex_Ioi 1)
    (not_lt.2 zero_le_one) (lt_irrefl 1) (show (2 : ℝ) ∈ Ioi 1 by norm_num)
    (r := fun z ↦ 1 + ‖(z : ℂ) - 1‖) (by fun_prop)
    (fun z ↦ lt_add_of_pos_right _ (norm_pos_iff.2 (sub_ne_zero.2 z.property.2)))
    continuous_rightTime
  -- The component `(0, 1)`, retracted onto by clamping the real part.
  obtain ⟨h₂, hc₂, hg₂, hr₂⟩ := exists_continuous_component hg (convex_Ioo 0 1)
    (fun h ↦ lt_irrefl _ h.1) (fun h ↦ lt_irrefl _ h.2) (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
    continuous_middleRetraction middleRetraction_mem continuous_middleTime
  refine ⟨fun z ↦ (h₁ z).trans ((h₂ z).trans (h₃ z)), ?_, fun z hz ↦ ?_⟩
  · exact ((hc₃.clm_comp hc₂).clm_comp hc₁).congr fun z ↦ by simp
  have hre : (z : ℂ).re ≠ 0 := fun h ↦ z.property.1 (Complex.ext h hz)
  have hre₁ : (z : ℂ).re ≠ 1 := fun h ↦ z.property.2 (Complex.ext h hz)
  have hcoe := coe_eq_ofReal_re hz
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · -- On `(-∞, 0)` only the first factor is active.
    dsimp only
    have hl := leftTime_of_neg hz hneg
    have hr := rightTime_of_lt hz (hneg.trans zero_lt_one)
    rw [hg₁ z hl (by rw [hcoe, Complex.norm_real, Real.norm_of_nonpos hneg.le, neg_neg]),
      hr₂ z (by simp [middleTime, hl, hr]), hr₃ z hr]
    ext v
    simp
  rcases lt_or_gt_of_ne hre₁ with hlt | hgt
  · -- On `(0, 1)` only the second factor is active.
    dsimp only
    have hl := leftTime_of_pos hz hpos
    have hr := rightTime_of_lt hz hlt
    rw [hr₁ z hl,
      hg₂ z (by simp [middleTime, hl, hr]) (by rw [middleRetraction_of_mem hpos hlt hz, ← hcoe]),
      hr₃ z hr]
    ext v
    simp
  · -- On `(1, ∞)` only the third factor is active.
    dsimp only
    have hl := leftTime_of_pos hz hpos
    have hr := rightTime_of_gt hz hgt
    rw [hr₁ z hl, hr₂ z (by simp [middleTime, hl, hr]), hg₃ z hr (by
      rw [coe_sub_one_eq_ofReal hz, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      simpa using hcoe)]
    ext v
    simp

end Extension

/-! ### Frames along maps of the thrice-punctured sphere -/

section Frame

variable {X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

/-- The closed upper half `{0 ≤ im w}` of `ℂ ∖ {0, 1}`, as a subset of `ℂ`. -/
private def upperHalf : Set ℂ := {w | (w ≠ 0 ∧ w ≠ 1) ∧ 0 ≤ w.im}

/-- The closed lower half `{im w ≤ 0}` of `ℂ ∖ {0, 1}`, as a subset of `ℂ`. -/
private def lowerHalf : Set ℂ := {w | (w ≠ 0 ∧ w ≠ 1) ∧ w.im ≤ 0}

/-- A point of `ℂ` with nonzero imaginary part is neither `0` nor `1`. -/
private theorem ne_zero_and_ne_one_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) : w ≠ 0 ∧ w ≠ 1 :=
  ⟨fun h ↦ hw (by simp [h]), fun h ↦ hw (by simp [h])⟩

/-- The closed upper half of `ℂ ∖ {0, 1}` is star-shaped about `i`: the segment from `i` to a
point of it leaves the real axis at once, so it meets neither `0` nor `1`. -/
private theorem starConvex_upperHalf : StarConvex ℝ Complex.I upperHalf := by
  intro w hw a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by simpa using hab
    simpa using hw
  have him : 0 < (a • Complex.I + b • w).im := by
    simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
    nlinarith [mul_nonneg hb hw.2]
  exact ⟨ne_zero_and_ne_one_of_im_ne_zero him.ne', him.le⟩

/-- The closed lower half of `ℂ ∖ {0, 1}` is star-shaped about `-i`. -/
private theorem starConvex_lowerHalf : StarConvex ℝ (-Complex.I) lowerHalf := by
  intro w hw a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by simpa using hab
    simpa using hw
  have him : (a • -Complex.I + b • w).im < 0 := by
    simp only [Complex.add_im, Complex.smul_im, Complex.neg_im, Complex.I_im, smul_eq_mul, mul_neg,
      mul_one]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hb hw.2]
  exact ⟨ne_zero_and_ne_one_of_im_ne_zero him.ne, him.le⟩

/-- A frame of `E` along `f` over a star-shaped set of points of `ℂ ∖ {0, 1}`, which is
contractible. -/
private theorem exists_frame_of_starConvex {f : ThricePuncturedSphere → X} (hf : Continuous f)
    {T : Set ℂ} {c : ℂ} (hT : StarConvex ℝ c T) (hcT : c ∈ T) (hT₀₁ : ∀ w ∈ T, w ≠ 0 ∧ w ≠ 1) :
    ∃ ψ : ∀ w : T, F ≃L[ℂ] E (f ⟨w, hT₀₁ w w.property⟩),
      Continuous fun q : T × F ↦ TotalSpace.mk' F (f ⟨q.1, hT₀₁ _ q.1.property⟩) (ψ q.1 q.2) := by
  have := hT.contractibleSpace ⟨c, hcT⟩
  exact exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E)
    (hf.comp (continuous_subtypeVal.subtype_mk _))

omit [TopologicalSpace X] [FiniteDimensional ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)] in
/-- **Gluing frames along the real axis.** A frame `a` of `E` along `f` over the closed upper half
`{0 ≤ im z}` of `ℂ ∖ {0, 1}` and a frame `b` over the closed lower half `{im z ≤ 0}` which agree
at the real points glue to a continuous frame along `f`. -/
private theorem continuous_frame_of_halves {f : ThricePuncturedSphere → X}
    {a : ∀ z : ThricePuncturedSphere, 0 ≤ (z : ℂ).im → F ≃L[ℂ] E (f z)}
    {b : ∀ z : ThricePuncturedSphere, (z : ℂ).im ≤ 0 → F ≃L[ℂ] E (f z)}
    (ha : Continuous fun q : {q : ThricePuncturedSphere × F // 0 ≤ (q.1 : ℂ).im} ↦
      TotalSpace.mk' F (f q.val.1) (a q.val.1 q.property q.val.2))
    (hb : Continuous fun q : {q : ThricePuncturedSphere × F // (q.1 : ℂ).im ≤ 0} ↦
      TotalSpace.mk' F (f q.val.1) (b q.val.1 q.property q.val.2))
    (hab : ∀ (z : ThricePuncturedSphere) (h : (z : ℂ).im = 0), a z h.ge = b z h.le) :
    Continuous fun q : ThricePuncturedSphere × F ↦ TotalSpace.mk' F (f q.1)
      ((if h : 0 ≤ (q.1 : ℂ).im then a q.1 h else b q.1 (not_le.1 h).le) q.2) := by
  -- Both frames, extended by zero vectors off their halves.
  set Φu : ThricePuncturedSphere × F → TotalSpace F E := fun q ↦
    if h : 0 ≤ (q.1 : ℂ).im then TotalSpace.mk' F (f q.1) (a q.1 h q.2)
    else TotalSpace.mk' F (f q.1) 0 with hΦu
  set Φl : ThricePuncturedSphere × F → TotalSpace F E := fun q ↦
    if h : (q.1 : ℂ).im ≤ 0 then TotalSpace.mk' F (f q.1) (b q.1 h q.2)
    else TotalSpace.mk' F (f q.1) 0 with hΦl
  have him : Continuous fun q : ThricePuncturedSphere × F ↦ (q.1 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtypeVal.comp continuous_fst)
  have hU : IsClosed {q : ThricePuncturedSphere × F | 0 ≤ (q.1 : ℂ).im} :=
    isClosed_le continuous_const him
  have hL : IsClosed {q : ThricePuncturedSphere × F | (q.1 : ℂ).im ≤ 0} :=
    isClosed_le him continuous_const
  have hLU : {q : ThricePuncturedSphere × F | ¬0 ≤ (q.1 : ℂ).im} ⊆ {q | (q.1 : ℂ).im ≤ 0} :=
    fun q (hq : ¬0 ≤ (q.1 : ℂ).im) ↦ (not_le.1 hq).le
  have hΦuc : ContinuousOn Φu {q | 0 ≤ (q.1 : ℂ).im} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ha.congr fun q ↦ ?_
    simp only [Set.domRestrict_apply, hΦu]
    rw [dite_eq_left (show 0 ≤ (q.val.1 : ℂ).im from q.property)]
  have hΦlc : ContinuousOn Φl {q | (q.1 : ℂ).im ≤ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hb.congr fun q ↦ ?_
    simp only [Set.domRestrict_apply, hΦl]
    rw [dite_eq_left (show (q.val.1 : ℂ).im ≤ 0 from q.property)]
  have key : (fun q : ThricePuncturedSphere × F ↦ TotalSpace.mk' F (f q.1)
      ((if h : 0 ≤ (q.1 : ℂ).im then a q.1 h else b q.1 (not_le.1 h).le) q.2)) =
      fun q ↦ if 0 ≤ (q.1 : ℂ).im then Φu q else Φl q := by
    funext q
    by_cases h : 0 ≤ (q.1 : ℂ).im
    · simp [hΦu, h]
    · simp [hΦl, h, (not_le.1 h).le]
  rw [key]
  refine continuous_if (fun q hq ↦ ?_) (hΦuc.mono (closure_minimal subset_rfl hU))
    (hΦlc.mono (closure_minimal hLU hL))
  -- The frontier of the upper half is the real axis, where the two frames agree.
  rw [frontier_eq_closure_inter_closure] at hq
  have h₀ : (q.1 : ℂ).im = 0 :=
    le_antisymm (closure_minimal hLU hL hq.2) (closure_minimal subset_rfl hU hq.1)
  simp [hΦu, hΦl, h₀, hab q.1 h₀]

/-- **Complex vector bundles along the thrice-punctured sphere are trivial.** A complex vector
bundle `E` with finite-dimensional model fibre `F` has a continuous frame along every continuous
map `f` from `ℂ ∖ {0, 1}`: complex-linear isomorphisms `φ z : F ≃ E (f z)` whose values depend
continuously on `z` in the total space. -/
theorem exists_continuous_frame {f : ThricePuncturedSphere → X} (hf : Continuous f) :
    ∃ φ : ∀ z, F ≃L[ℂ] E (f z),
      Continuous fun q : ThricePuncturedSphere × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2) := by
  -- Frames over the closed upper and lower halves, which are star-shaped.
  obtain ⟨ψu, hψu⟩ := exists_frame_of_starConvex (F := F) (E := E) hf starConvex_upperHalf
    (show Complex.I ∈ upperHalf from ⟨ne_zero_and_ne_one_of_im_ne_zero (by simp), by simp⟩)
    fun _ hw ↦ hw.1
  obtain ⟨ψl, hψl⟩ := exists_frame_of_starConvex (F := F) (E := E) hf starConvex_lowerHalf
    (show -Complex.I ∈ lowerHalf from ⟨ne_zero_and_ne_one_of_im_ne_zero (by simp), by simp⟩)
    fun _ hw ↦ hw.1
  let a : ∀ z : ThricePuncturedSphere, 0 ≤ (z : ℂ).im → F ≃L[ℂ] E (f z) :=
    fun z h ↦ ψu ⟨z, z.property, h⟩
  let b : ∀ z : ThricePuncturedSphere, (z : ℂ).im ≤ 0 → F ≃L[ℂ] E (f z) :=
    fun z h ↦ ψl ⟨z, z.property, h⟩
  -- Their transition on the real points is continuous.
  let R := {z : ThricePuncturedSphere | (z : ℂ).im = 0}
  have hR : ∀ y : R, ((y : ThricePuncturedSphere) : ℂ).im = 0 := fun y ↦ y.property
  let g : ThricePuncturedSphere → F ≃L[ℂ] F := fun z ↦
    if h : (z : ℂ).im = 0 then (a z h.ge).trans (b z h.le).symm else ContinuousLinearEquiv.refl ℂ F
  have hg : ContinuousOn (fun z ↦ (g z : F →L[ℂ] F)) R := by
    have ha : Continuous fun q : R × F ↦ TotalSpace.mk' F (f q.1) (a q.1 (hR q.1).ge q.2) :=
      hψu.comp ((((continuous_subtypeVal.comp continuous_subtypeVal).comp continuous_fst).subtype_mk
        _).prodMk continuous_snd)
    have hb : Continuous fun q : R × F ↦ TotalSpace.mk' F (f q.1) (b q.1 (hR q.1).le q.2) :=
      hψl.comp ((((continuous_subtypeVal.comp continuous_subtypeVal).comp continuous_fst).subtype_mk
        _).prodMk continuous_snd)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_trans_symm_of_continuous_frame (f := fun y : R ↦ f y)
      (φ := fun y ↦ a y (hR y).ge) (ψ := fun y ↦ b y (hR y).le) ha hb).congr
      fun y ↦ by simp [g, hR y]
  -- The transition extends to the whole surface, and corrects the lower frame to the upper one
  -- on the real axis.
  obtain ⟨ĝ, hĝc, hĝ⟩ := exists_continuous_eq_of_im_eq_zero hg
  refine ⟨fun z ↦ if h : 0 ≤ (z : ℂ).im then a z h else (ĝ z).trans (b z (not_le.1 h).le),
    continuous_frame_of_halves (a := a) (b := fun z h ↦ (ĝ z).trans (b z h))
    (hψu.comp (((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).subtype_mk
      fun q : {q : ThricePuncturedSphere × F // 0 ≤ (q.1 : ℂ).im} ↦
        ⟨q.val.1.property, q.property⟩).prodMk (continuous_snd.comp continuous_subtypeVal)))
    ((hψl.comp (((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).subtype_mk
      fun q : {q : ThricePuncturedSphere × F // (q.1 : ℂ).im ≤ 0} ↦
        ⟨q.val.1.property, q.property⟩).prodMk
        ((hĝc.comp (continuous_fst.comp continuous_subtypeVal)).clm_apply
          (continuous_snd.comp continuous_subtypeVal)))).congr fun q ↦ by simp [b])
    fun z h ↦ ?_⟩
  ext v
  simp [hĝ z h, g, h]

end Frame

end TauCeti.ThricePuncturedSphere
