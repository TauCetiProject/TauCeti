/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Basic
public import TauCeti.Topology.VectorBundle.Contractible
public import TauCeti.Topology.Circle.Normalize
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.ClosedHalfPlanes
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
trivial bundle over `S`. Such a frame identifies continuous sections of `f^* E` with continuous
maps `S → F`. Reading a differential operator on sections of `f^* E`, such as the linearized Floer
operator along a pair of pants in a manifold, as an operator on maps into a fixed vector space
needs a differentiable frame, for which this continuous frame is the topological starting point.

The surface `S` is not contractible, so this is not a case of the triviality of bundles over
contractible bases (`TauCeti.exists_continuous_frame`). It holds because the automorphisms of a
complex vector space form a path-connected group
(`ContinuousLinearEquiv.exists_continuous_path_refl`); for real bundles it fails, since the
orientation of `f^* E` may be reversed around a loop of `S`.

The frame can be prescribed on the ends of `S`, up to a twist at one of them
(`TauCeti.ThricePuncturedSphere.exists_continuous_frame_eq_of_ends_up_to_loop`). Given frames
`ψ₀`, `ψ₁` and `χ` along `f`, continuous on the ends `‖z‖ ≤ ε` at `0`, `‖z - 1‖ ≤ ε` at `1` and
`R ≤ ‖z‖` at `∞` (with `ε < 1 / 2` and `1 + ε ≤ R`), there is a continuous frame `φ` along `f`
equal to `ψ₀` and to `ψ₁` on the first two ends, and equal to `χ z ∘ h u` on the third, for a
continuous loop `h` of automorphisms of `F` evaluated at the direction
`u = Complex.circleDirection z = z / ‖z‖`. In the cylindrical end
coordinate `z = 2 e^(-2π(s + i t))` at `∞` the direction is `e^(-2π i t)`, so the twist depends on
the angular coordinate `t` alone: if `χ` converges along the end to a frame along a loop, so does
`φ`. This is the form in which a frame of `u^* TM` along a Floer pair of pants `u` is chosen with
given asymptotic frames along the orbits, up to a loop of automorphisms at the output orbit. The
twist cannot be dropped: if a frame along `f` agreed with frames prescribed on all three ends, the
transitions to these from a fixed global frame would be restrictions of one continuous family of
automorphisms of `F` on `S`, so the winding numbers of their determinants along the three
boundary circles would satisfy one linear relation, which general prescribed frames violate.

## The argument

The real axis cuts `S` into the closed upper and lower halves `S₊ = {0 ≤ im z}` and
`S₋ = {im z ≤ 0}`. Each is a closed half-plane with the two boundary points `0` and `1` removed,
star-shaped about `i` or `-i` (`TauCeti.ThricePuncturedSphere.starConvex_setOf_mul_im`), hence
contractible, so `E` has a frame `ψ₊` along `f` on `S₊` and a frame `ψ₋` along `f` on `S₋`. On
the common boundary, the real points `(-∞, 0) ∪ (0, 1) ∪ (1, ∞)` of `S`, they differ by the
continuous transition `g = ψ₋⁻¹ ψ₊` with values in the automorphisms of `F`.

The transition extends to a continuous map `ĝ` on the whole of `S`, although the three
components of its domain are separated by the punctures. On each component `J` the transition is
contracted to the identity: along the segment from a point `r` of `J` to a fixed point `c` of
`J`, followed by a path of automorphisms from `g c` back to the identity. A continuous retraction
`r` of `S` onto `J`, such as `z ↦ -‖z‖` for `J = (-∞, 0)`, and a continuous time `θ` which
vanishes on `J` and is `1` on the other two components, such as `z ↦ (1 + re z / ‖z‖) / 2` for
`J = (-∞, 0)`, give a continuous map on `S` which is `g` on `J` and the identity on the other
components. The product of the three maps is `ĝ`. Then `ψ₊` on `S₊` and `ψ₋ ∘ ĝ` on `S₋` agree
on the real axis and glue to a frame.

For prescribed ends, the transitions `g₀`, `g₁` from a global frame `φ₀` to `ψ₀`, `ψ₁` are
extended from the two discs to the whole of `S`. A continuous retraction of `ℂ ∖ {0}` onto the
disc `‖z‖ ≤ ε` which sends the disc `‖z - 1‖ ≤ ε` to the point `ε` (radial projection, with the
direction turned to the positive real axis near `1`) extends `g₀`; a path of automorphisms from
`g₀ ε` back to the identity makes the extension the identity near `1`. Exchanging `0` and `1` by
`z ↦ 1 - z` gives the same for `g₁`, and the product of the two extensions is `g₀` near `0` and
`g₁` near `1`. Beyond the circle `‖z‖ = R` this extension `G` is replaced by the transition `g`
to `χ` composed with the loop `h u = g(R u)⁻¹ G(R u)`; the two agree on the circle. Composing
`φ₀` with the resulting family of automorphisms gives `φ`.

## Main results

* `TauCeti.ThricePuncturedSphere.exists_continuous_frame`: a complex vector bundle with
  finite-dimensional model fibre has a continuous frame along every continuous map from
  `ℂ ∖ {0, 1}`.
* `TauCeti.ThricePuncturedSphere.exists_continuous_frame_eq_of_ends_up_to_loop`: such a frame can be
  chosen equal to given frames on the ends at `0` and `1`, and to a given frame twisted by a loop
  of automorphisms depending only on the angle on the end at `∞`.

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

/-- At a real point `z` of `ℂ ∖ {0, 1}`, `‖z‖ = |re z|`. -/
private theorem norm_coe_of_im_eq_zero {z : ThricePuncturedSphere} (hz : (z : ℂ).im = 0) :
    ‖(z : ℂ)‖ = |(z : ℂ).re| :=
  (Complex.abs_re_eq_norm.2 hz).symm

/-- At a real point `z` of `ℂ ∖ {0, 1}`, `‖z - 1‖ = |re z - 1|`. -/
private theorem norm_coe_sub_one_of_im_eq_zero {z : ThricePuncturedSphere}
    (hz : (z : ℂ).im = 0) : ‖(z : ℂ) - 1‖ = |(z : ℂ).re - 1| := by
  simpa using (Complex.abs_re_eq_norm.2 (by simpa using hz : ((z : ℂ) - 1).im = 0)).symm

/-- **Carrying a family to the identity.** Let `g` be a family of automorphisms of `F`,
continuous on a set `K` of `ℂ ∖ {0, 1}`, let `p` be a continuous map of `ℂ ∖ {0, 1}` into `K`,
`c` a point of `ℂ ∖ {0, 1}` and `θ` a continuous time. Then there is a continuous family of
automorphisms on the whole of `ℂ ∖ {0, 1}` which is `g z` at the points `z` with `θ z = 0` and
`p z = z`, and the identity at the points with `θ z = 1` and `p z = c`: it is the point at time
`θ z` of a path of automorphisms from the identity to the inverse of `g c`, followed by
`g (p z)`. -/
private theorem exists_continuous_eq_and_eq_refl {g : ThricePuncturedSphere → F ≃L[ℂ] F}
    {K : Set ThricePuncturedSphere} (hg : ContinuousOn (fun z ↦ (g z : F →L[ℂ] F)) K)
    {p : ThricePuncturedSphere → ThricePuncturedSphere} (hp : Continuous p) (hpK : ∀ z, p z ∈ K)
    (c : ThricePuncturedSphere) {θ : ThricePuncturedSphere → unitInterval} (hθ : Continuous θ) :
    ∃ h : ThricePuncturedSphere → F ≃L[ℂ] F, Continuous (fun z ↦ (h z : F →L[ℂ] F)) ∧
      (∀ z, θ z = 0 → p z = z → h z = g z) ∧
        ∀ z, θ z = 1 → p z = c → h z = ContinuousLinearEquiv.refl ℂ F := by
  obtain ⟨Q, hQc, hQ₀, hQ₁⟩ := ContinuousLinearEquiv.exists_continuous_path_refl (g c).symm
  refine ⟨fun z ↦ (Q (θ z)).trans (g (p z)), ?_, fun z hz hpz ↦ ?_, fun z hz hpz ↦ ?_⟩
  · exact ((hg.comp_continuous hp hpK).clm_comp (hQc.comp hθ)).congr fun z ↦ by simp
  · dsimp only
    rw [hz, hQ₀, hpz]
    ext v
    simp
  · dsimp only
    rw [hz, hQ₁, hpz]
    ext v
    simp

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
  obtain ⟨h, hhc, hh₀, hh₁⟩ := exists_continuous_eq_and_eq_refl hg hpc
    (fun z ↦ by simp [hp, realPoint]) (realPoint c (hJ' c hc)) hθ
  exact ⟨h, hhc, fun z hz hzr ↦ hh₀ z hz (Subtype.ext <| by simp [hp, hs, realPoint, hz, hzr]),
    fun z hz ↦ hh₁ z hz (Subtype.ext <| by simp [hp, hs, realPoint, hz])⟩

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
    rw [norm_coe_of_im_eq_zero hz, abs_of_neg hneg, div_neg, div_self hneg.ne]
  simp [leftTime, h]

private theorem leftTime_of_pos {z : ThricePuncturedSphere} (hz : (z : ℂ).im = 0)
    (hpos : 0 < (z : ℂ).re) : leftTime z = 1 := by
  have h : (z : ℂ).re / ‖(z : ℂ)‖ = 1 := by
    rw [norm_coe_of_im_eq_zero hz, abs_of_pos hpos, div_self hpos.ne']
  simp [leftTime, h]

private theorem rightTime_of_gt {z : ThricePuncturedSphere} (hz : (z : ℂ).im = 0)
    (hgt : 1 < (z : ℂ).re) : rightTime z = 0 := by
  have h : ((z : ℂ) - 1).re / ‖(z : ℂ) - 1‖ = 1 := by
    rw [norm_coe_sub_one_of_im_eq_zero hz, abs_of_pos (by linarith)]
    exact div_self (by simp; linarith)
  rw [rightTime, h]
  norm_num

private theorem rightTime_of_lt {z : ThricePuncturedSphere} (hz : (z : ℂ).im = 0)
    (hlt : (z : ℂ).re < 1) : rightTime z = 1 := by
  have h : ((z : ℂ) - 1).re / ‖(z : ℂ) - 1‖ = -1 := by
    rw [norm_coe_sub_one_of_im_eq_zero hz, abs_of_neg (by linarith)]
    exact div_neg_self (by simp; linarith)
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
  have hn₀ : ‖(z : ℂ)‖ = (z : ℂ).re := by rw [norm_coe_of_im_eq_zero hz, abs_of_pos h₀]
  have hn₁ : ‖(z : ℂ) - 1‖ = 1 - (z : ℂ).re := by
    rw [norm_coe_sub_one_of_im_eq_zero hz, abs_of_neg (by linarith), neg_sub]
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
    rw [hg₁ z hl (by rwa [norm_coe_of_im_eq_zero hz, abs_of_neg hneg, neg_neg]),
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
      rw [norm_coe_sub_one_of_im_eq_zero hz, abs_of_pos (by linarith)]
      simpa using hcoe)]
    ext v
    simp

end Extension

/-! ### Extending a family of automorphisms from the ends -/

section DiscExtension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The time `(t - ε) / (1 - 2 ε)` clamped to `[0, 1]`, which is `0` for `t ≤ ε` and `1` for
`1 - ε ≤ t`. -/
private def ramp (ε t : ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one ((t - ε) / (1 - 2 * ε))

private theorem continuous_ramp (ε : ℝ) : Continuous (ramp ε) :=
  continuous_projIcc.comp (by fun_prop)

private theorem ramp_eq_zero {ε t : ℝ} (hε : ε ≤ 1 / 2) (ht : t ≤ ε) : ramp ε t = 0 := by
  have h : (t - ε) / (1 - 2 * ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact Subtype.ext <| by simp [ramp, projIcc_of_le_left _ h]

private theorem ramp_eq_one {ε t : ℝ} (hε : ε < 1 / 2) (ht : 1 - ε ≤ t) : ramp ε t = 1 := by
  have h : 1 ≤ (t - ε) / (1 - 2 * ε) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact Subtype.ext <| by simp [ramp, projIcc_of_right_le _ h]

/-- The time which is `1` on the disc `‖z - 1‖ ≤ ε` and `0` off the disc `‖z - 1‖ < 1 - ε`. -/
private def freezeWeight (ε : ℝ) (z : ℂ) : unitInterval :=
  unitInterval.symm (ramp ε ‖z - 1‖)

private theorem freezeWeight_eq_zero {ε : ℝ} (hε : ε < 1 / 2) {z : ℂ} (hz : 1 - ε ≤ ‖z - 1‖) :
    (freezeWeight ε z : ℝ) = 0 := by
  simp [freezeWeight, ramp_eq_one hε hz]

private theorem freezeWeight_eq_one {ε : ℝ} (hε : ε < 1 / 2) {z : ℂ} (hz : ‖z - 1‖ ≤ ε) :
    (freezeWeight ε z : ℝ) = 1 := by
  simp [freezeWeight, ramp_eq_zero hε.le hz]

/-- The direction `(1 - λ) z + λ ‖z‖` for the weight `λ = freezeWeight ε z`, which turns the
direction of `z` to the positive real axis near `1`. -/
private def frozenDir (ε : ℝ) (z : ℂ) : ℂ :=
  ((1 - freezeWeight ε z : ℝ) : ℂ) * z + ((freezeWeight ε z * ‖z‖ : ℝ) : ℂ)

private theorem continuous_frozenDir (ε : ℝ) : Continuous (frozenDir ε) := by
  have : Continuous fun z ↦ (freezeWeight ε z : ℝ) :=
    continuous_subtypeVal.comp (unitInterval.continuous_symm.comp
      ((continuous_ramp ε).comp (by fun_prop)))
  unfold frozenDir
  fun_prop

private theorem frozenDir_ne_zero {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) {z : ℂ} (hz : z ≠ 0) :
    frozenDir ε z ≠ 0 := by
  by_cases h : ‖z - 1‖ < 1 - ε
  · -- Near `1` the real part of `z` is positive, and so is that of the direction.
    have hre : 0 < z.re := by
      have := (Complex.abs_re_le_norm (z - 1)).trans_lt h
      rw [Complex.sub_re, Complex.one_re, abs_lt] at this
      linarith
    have hle : z.re ≤ ‖z‖ := Complex.re_le_norm z
    intro h0
    have := congrArg Complex.re h0
    simp only [frozenDir, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
      Complex.zero_re] at this
    nlinarith [unitInterval.nonneg (freezeWeight ε z), unitInterval.le_one (freezeWeight ε z)]
  · simpa [frozenDir, freezeWeight_eq_zero hε (not_lt.1 h)] using hz

/-- The retraction `z ↦ min ‖z‖ ε · d / ‖d‖` of `ℂ ∖ {0}` onto the punctured disc `‖z‖ ≤ ε`, with
`d = frozenDir ε z`. It fixes that disc and sends the disc `‖z - 1‖ ≤ ε` to the point `ε`. -/
private def frozenRetraction (ε : ℝ) (z : ℂ) : ℂ :=
  ((min ‖z‖ ε / ‖frozenDir ε z‖ : ℝ) : ℂ) * frozenDir ε z

private theorem norm_frozenRetraction {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) {z : ℂ}
    (hz : z ≠ 0) : ‖frozenRetraction ε z‖ = min ‖z‖ ε := by
  have hd := norm_ne_zero_iff.2 (frozenDir_ne_zero hε₀.le hε hz)
  rw [frozenRetraction, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (le_min (norm_nonneg z) hε₀.le) (norm_nonneg _)),
    div_mul_cancel₀ _ hd]

private theorem frozenRetraction_of_norm_le {ε : ℝ} (hε : ε < 1 / 2) {z : ℂ} (hz : z ≠ 0)
    (hzε : ‖z‖ ≤ ε) : frozenRetraction ε z = z := by
  have h₁ : 1 - ε ≤ ‖z - 1‖ := by
    linarith [norm_sub_norm_le (1 : ℂ) z, norm_sub_rev (1 : ℂ) z, norm_one (α := ℂ)]
  have hd : frozenDir ε z = z := by simp [frozenDir, freezeWeight_eq_zero hε h₁]
  rw [frozenRetraction, hd, min_eq_left hzε, div_self (norm_ne_zero_iff.2 hz), Complex.ofReal_one,
    one_mul]

private theorem frozenRetraction_of_norm_sub_one_le {ε : ℝ} (hε : ε < 1 / 2) {z : ℂ}
    (hz : ‖z - 1‖ ≤ ε) : frozenRetraction ε z = ε := by
  have h₁ : 1 - ε ≤ ‖z‖ := by
    linarith [norm_le_norm_sub_add (1 : ℂ) z, norm_sub_rev (1 : ℂ) z, norm_one (α := ℂ)]
  have hz₀ : 0 < ‖z‖ := by linarith
  have hd : frozenDir ε z = (‖z‖ : ℂ) := by simp [frozenDir, freezeWeight_eq_one hε hz]
  rw [frozenRetraction, hd, min_eq_right (by linarith), Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hz₀, ← Complex.ofReal_mul, div_mul_cancel₀ _ hz₀.ne']

/-- **A retraction onto the disc about `0`.** For `0 < ε < 1 / 2` there is a continuous map of
`ℂ ∖ {0, 1}` into the points `‖z‖ ≤ ε` which fixes them and sends the disc `‖z - 1‖ ≤ ε` to the
point `ε`. -/
private theorem exists_continuous_retraction {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    ∃ p : ThricePuncturedSphere → ThricePuncturedSphere, Continuous p ∧
      (∀ z, ‖(p z : ℂ)‖ ≤ ε) ∧ (∀ z : ThricePuncturedSphere, ‖(z : ℂ)‖ ≤ ε → p z = z) ∧
        ∀ z : ThricePuncturedSphere, ‖(z : ℂ) - 1‖ ≤ ε → (p z : ℂ) = ε := by
  have hp (z : ThricePuncturedSphere) :
      frozenRetraction ε z ≠ 0 ∧ frozenRetraction ε z ≠ 1 := by
    have hn := norm_frozenRetraction hε₀ hε z.property.1
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, norm_zero] at hn
      exact (lt_min (norm_pos_iff.2 z.property.1) hε₀).ne hn
    · rw [h, norm_one] at hn
      linarith [min_le_right ‖(z : ℂ)‖ ε]
  refine ⟨fun z ↦ ⟨frozenRetraction ε z, hp z⟩, ?_, fun z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · refine Continuous.subtype_mk ?_ _
    refine Continuous.mul (Complex.continuous_ofReal.comp ?_)
      ((continuous_frozenDir ε).comp continuous_subtypeVal)
    exact ((continuous_norm.comp continuous_subtypeVal).min continuous_const).div
      (continuous_norm.comp ((continuous_frozenDir ε).comp continuous_subtypeVal))
      fun z ↦ norm_ne_zero_iff.2 (frozenDir_ne_zero hε₀.le hε z.property.1)
  · exact (norm_frozenRetraction hε₀ hε z.property.1).trans_le (min_le_right _ _)
  · exact Subtype.ext (frozenRetraction_of_norm_le hε z.property.1 hz)
  · exact frozenRetraction_of_norm_sub_one_le hε hz

/-- **Extension from the disc about `0`.** A continuous family of automorphisms of `F` on the
points `‖z‖ ≤ ε` of `ℂ ∖ {0, 1}`, for `ε < 1 / 2`, is the restriction of a continuous family of
automorphisms on the whole of `ℂ ∖ {0, 1}` which is the identity on the disc `‖z - 1‖ ≤ ε`. -/
private theorem exists_continuous_eq_of_norm_le {g : ThricePuncturedSphere → F ≃L[ℂ] F} {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε < 1 / 2)
    (hg : ContinuousOn (fun z ↦ (g z : F →L[ℂ] F)) {z : ThricePuncturedSphere | ‖(z : ℂ)‖ ≤ ε}) :
    ∃ A : ThricePuncturedSphere → F ≃L[ℂ] F, Continuous (fun z ↦ (A z : F →L[ℂ] F)) ∧
      (∀ z : ThricePuncturedSphere, ‖(z : ℂ)‖ ≤ ε → A z = g z) ∧
        ∀ z : ThricePuncturedSphere, ‖(z : ℂ) - 1‖ ≤ ε → A z = ContinuousLinearEquiv.refl ℂ F := by
  obtain ⟨p, hpc, hpε, hp₀, hp₁⟩ := exists_continuous_retraction hε₀ hε
  -- The image `ε` of the disc about `1`.
  let c : ThricePuncturedSphere :=
    ⟨(ε : ℂ), by exact_mod_cast hε₀.ne', by exact_mod_cast (show ε ≠ 1 by linarith)⟩
  -- The time which is `0` on the disc about `0` and `1` on the disc about `1`.
  let τ : ThricePuncturedSphere → unitInterval := fun z ↦ ramp ε ‖(z : ℂ)‖
  have hτ : Continuous τ := (continuous_ramp ε).comp (by fun_prop)
  obtain ⟨A, hAc, hA₀, hA₁⟩ := exists_continuous_eq_and_eq_refl hg hpc hpε c hτ
  refine ⟨A, hAc, fun z hz ↦ hA₀ z (ramp_eq_zero hε.le hz) (hp₀ z hz),
    fun z hz ↦ hA₁ z (ramp_eq_one hε ?_) (Subtype.ext (hp₁ z hz))⟩
  linarith [norm_le_norm_sub_add (1 : ℂ) z, norm_sub_rev (1 : ℂ) (z : ℂ), norm_one (α := ℂ)]

/-- **Extension from the discs about `0` and `1`.** Continuous families of automorphisms of `F` on
the points `‖z‖ ≤ ε` and on the points `‖z - 1‖ ≤ ε` of `ℂ ∖ {0, 1}`, for `ε < 1 / 2`, are the
restrictions of one continuous family of automorphisms on the whole of `ℂ ∖ {0, 1}`. -/
private theorem exists_continuous_eq_of_norm_le_of_norm_sub_one_le
    {g₀ g₁ : ThricePuncturedSphere → F ≃L[ℂ] F} {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2)
    (hg₀ : ContinuousOn (fun z ↦ (g₀ z : F →L[ℂ] F)) {z : ThricePuncturedSphere | ‖(z : ℂ)‖ ≤ ε})
    (hg₁ : ContinuousOn (fun z ↦ (g₁ z : F →L[ℂ] F))
      {z : ThricePuncturedSphere | ‖(z : ℂ) - 1‖ ≤ ε}) :
    ∃ G : ThricePuncturedSphere → F ≃L[ℂ] F, Continuous (fun z ↦ (G z : F →L[ℂ] F)) ∧
      (∀ z : ThricePuncturedSphere, ‖(z : ℂ)‖ ≤ ε → G z = g₀ z) ∧
        ∀ z : ThricePuncturedSphere, ‖(z : ℂ) - 1‖ ≤ ε → G z = g₁ z := by
  obtain ⟨A, hAc, hA₀, hA₁⟩ := exists_continuous_eq_of_norm_le hε₀ hε hg₀
  -- The extension from the disc about `1`, through the exchange `z ↦ 1 - z` of `0` and `1`.
  obtain ⟨B, hBc, hB₁, hB₀⟩ := exists_continuous_eq_of_norm_le (g := fun z ↦ g₁ (mob01 z)) hε₀ hε
    (hg₁.comp mob01.continuous.continuousOn fun z hz ↦ by simpa [norm_sub_rev] using hz)
  refine ⟨fun z ↦ (B (mob01 z)).trans (A z), ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (hAc.clm_comp (hBc.comp mob01.continuous)).congr fun z ↦ by simp
  · dsimp only
    rw [hB₀ _ (by simpa [norm_sub_rev] using hz), hA₀ z hz]
    ext v
    simp
  · dsimp only
    rw [hB₁ _ (by simpa [norm_sub_rev] using hz), hA₁ z hz, mob01_mob01]
    ext v
    simp

/-- The point `R u` of the circle `‖z‖ = R` in `ℂ`, for `0 ≤ R`, has norm `R`. -/
private theorem norm_ofReal_mul_coe_circle {R : ℝ} (hR : 0 ≤ R) (u : Circle) :
    ‖(R : ℂ) * u‖ = R := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hR]

/-- The point `R u` of `ℂ ∖ {0, 1}` on the circle `‖z‖ = R`, for `1 < R`. -/
private def circlePoint {R : ℝ} (hR : 1 < R) (u : Circle) : ThricePuncturedSphere :=
  ⟨(R : ℂ) * u, by
    have hn := norm_ofReal_mul_coe_circle (by linarith : (0 : ℝ) ≤ R) u
    exact ⟨fun h ↦ by rw [h, norm_zero] at hn; linarith,
      fun h ↦ by rw [h, norm_one] at hn; linarith⟩⟩

private theorem coe_circlePoint {R : ℝ} (hR : 1 < R) (u : Circle) :
    ((circlePoint hR u : ThricePuncturedSphere) : ℂ) = R * u :=
  rfl

private theorem norm_circlePoint {R : ℝ} (hR : 1 < R) (u : Circle) :
    ‖((circlePoint hR u : ThricePuncturedSphere) : ℂ)‖ = R := by
  rw [coe_circlePoint, norm_ofReal_mul_coe_circle (by linarith)]

private theorem continuous_circlePoint {R : ℝ} (hR : 1 < R) : Continuous (circlePoint hR) :=
  Continuous.subtype_mk (continuous_const.mul continuous_subtypeVal) _

/-- **Extension from the three ends.** Let `g₀`, `g₁` and `g` be families of automorphisms of `F`,
continuous on the points `‖z‖ ≤ ε`, `‖z - 1‖ ≤ ε` and `R ≤ ‖z‖` of `ℂ ∖ {0, 1}` respectively, with
`ε < 1 / 2` and `1 + ε ≤ R`, the inverses of `g` being continuous as well. There is a continuous
family of automorphisms on the whole of `ℂ ∖ {0, 1}` which is `g₀` and `g₁` on the first two
sets, and which on the third is `g` composed with a continuous loop `h` of automorphisms of `F`
evaluated at the direction `Complex.circleDirection z = z / ‖z‖`. -/
private theorem exists_continuous_eq_of_ends_up_to_loop
    {g₀ g₁ g : ThricePuncturedSphere → F ≃L[ℂ] F}
    {ε R : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) (hR : 1 + ε ≤ R)
    (hg₀ : ContinuousOn (fun z ↦ (g₀ z : F →L[ℂ] F)) {z : ThricePuncturedSphere | ‖(z : ℂ)‖ ≤ ε})
    (hg₁ : ContinuousOn (fun z ↦ (g₁ z : F →L[ℂ] F))
      {z : ThricePuncturedSphere | ‖(z : ℂ) - 1‖ ≤ ε})
    (hg : ContinuousOn (fun z ↦ (g z : F →L[ℂ] F)) {z : ThricePuncturedSphere | R ≤ ‖(z : ℂ)‖})
    (hg' : ContinuousOn (fun z ↦ ((g z).symm : F →L[ℂ] F))
      {z : ThricePuncturedSphere | R ≤ ‖(z : ℂ)‖}) :
    ∃ ĝ : ThricePuncturedSphere → F ≃L[ℂ] F, Continuous (fun z ↦ (ĝ z : F →L[ℂ] F)) ∧
      (∀ z : ThricePuncturedSphere, ‖(z : ℂ)‖ ≤ ε → ĝ z = g₀ z) ∧
      (∀ z : ThricePuncturedSphere, ‖(z : ℂ) - 1‖ ≤ ε → ĝ z = g₁ z) ∧
      ∃ h : Circle → F ≃L[ℂ] F, Continuous (fun u ↦ (h u : F →L[ℂ] F)) ∧
        ∀ z : ThricePuncturedSphere, R ≤ ‖(z : ℂ)‖ →
          ĝ z = (h (Complex.circleDirection z)).trans (g z) := by
  have hR₁ : 1 < R := by linarith
  obtain ⟨G, hGc, hG₀, hG₁⟩ := exists_continuous_eq_of_norm_le_of_norm_sub_one_le hε₀ hε hg₀ hg₁
  -- The twist `h u = g⁻¹ ∘ G` at the point `R u` of the circle `‖z‖ = R`.
  let p := circlePoint hR₁
  let h : Circle → F ≃L[ℂ] F := fun u ↦ (G (p u)).trans (g (p u)).symm
  have hhc : Continuous fun u ↦ (h u : F →L[ℂ] F) :=
    ((hg'.comp_continuous (continuous_circlePoint hR₁) fun u ↦ (norm_circlePoint hR₁ u).ge).clm_comp
      (hGc.comp (continuous_circlePoint hR₁))).congr fun u ↦ ContinuousLinearEquiv.comp_coe _ _
  have hpd {z : ThricePuncturedSphere} (hz : ‖(z : ℂ)‖ = R) :
      p (Complex.circleDirection z) = z := by
    refine Subtype.ext ?_
    rw [coe_circlePoint, ← hz, Complex.ofReal_norm_mul_circleDirection]
  have hdc : Continuous fun z : ThricePuncturedSphere ↦ Complex.circleDirection z :=
    continuous_iff_continuousAt.2 fun z ↦
      (Complex.continuousAt_circleDirection z.property.1).comp continuous_subtypeVal.continuousAt
  -- Inside the circle `‖z‖ = R` the family is `G`, beyond it `g ∘ h`; they agree on the circle.
  let ĝ : ThricePuncturedSphere → F ≃L[ℂ] F := fun z ↦
    if ‖(z : ℂ)‖ ≤ R then G z else (h (Complex.circleDirection z)).trans (g z)
  have hĝ : Continuous fun z ↦ (ĝ z : F →L[ℂ] F) := by
    refine (continuous_if_le (continuous_norm.comp continuous_subtypeVal) continuous_const
      hGc.continuousOn ((hg.clm_comp (hhc.comp hdc).continuousOn).congr
        fun z _ ↦ ContinuousLinearEquiv.comp_coe _ _) fun z hz ↦ ?_).congr fun z ↦ ?_
    · have hGz : G z = (h (Complex.circleDirection z)).trans (g z) := by
        simp only [h, hpd hz]
        ext v
        simp
      simp [hGz]
    · simp only [ĝ, Function.comp_apply]
      split_ifs <;> simp
  refine ⟨ĝ, hĝ, fun z hz ↦ ?_, fun z hz ↦ ?_, h, hhc, fun z hz ↦ ?_⟩
  · simp [ĝ, show ‖(z : ℂ)‖ ≤ R by linarith, hG₀ z hz]
  · simp [ĝ, show ‖(z : ℂ)‖ ≤ R by linarith [norm_le_norm_sub_add (z : ℂ) 1, norm_one (α := ℂ)],
      hG₁ z hz]
  · by_cases hzR : ‖(z : ℂ)‖ ≤ R
    · simp only [ĝ, hzR, ite_true, h, hpd (le_antisymm hzR hz)]
      ext v
      simp
    · simp [ĝ, hzR]

end DiscExtension

/-! ### Frames along maps of the thrice-punctured sphere -/

section Frame

variable {X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

/-- A frame of `E` along `f` over the closed half `0 ≤ ε · im z` of `ℂ ∖ {0, 1}`, which is
star-shaped about `ε · i` and hence contractible. -/
private theorem exists_frame_of_mul_im {f : ThricePuncturedSphere → X} (hf : Continuous f)
    {ε : ℝ} (hε : ε ≠ 0) :
    ∃ ψ : ∀ w : {w : ℂ | (w ≠ 0 ∧ w ≠ 1) ∧ 0 ≤ ε * w.im}, F ≃L[ℂ] E (f ⟨w, w.property.1⟩),
      Continuous fun q : {w : ℂ | (w ≠ 0 ∧ w ≠ 1) ∧ 0 ≤ ε * w.im} × F ↦
        TotalSpace.mk' F (f ⟨q.1, q.1.property.1⟩) (ψ q.1 q.2) := by
  have := (starConvex_setOf_mul_im hε).contractibleSpace ⟨_, mul_I_mem_setOf_mul_im hε⟩
  exact exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E)
    (hf.comp (continuous_subtypeVal.subtype_mk _))

omit [TopologicalSpace X] [FiniteDimensional ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)] in
/-- A frame `ψ` of `E` along `f` over the closed half `0 ≤ ε · im z` of `ℂ ∖ {0, 1}`, evaluated
along a continuous map `p` into that half and a continuous family of vectors `v`, is
continuous. -/
private theorem continuous_frame_comp {f : ThricePuncturedSphere → X} {ε : ℝ}
    {ψ : ∀ w : {w : ℂ | (w ≠ 0 ∧ w ≠ 1) ∧ 0 ≤ ε * w.im}, F ≃L[ℂ] E (f ⟨w, w.property.1⟩)}
    (hψ : Continuous fun q : {w : ℂ | (w ≠ 0 ∧ w ≠ 1) ∧ 0 ≤ ε * w.im} × F ↦
      TotalSpace.mk' F (f ⟨q.1, q.1.property.1⟩) (ψ q.1 q.2))
    {Y : Type*} [TopologicalSpace Y] {p : Y → ThricePuncturedSphere} (hp : Continuous p)
    (hpε : ∀ y, 0 ≤ ε * (p y : ℂ).im) {v : Y → F} (hv : Continuous v) :
    Continuous fun y ↦ TotalSpace.mk' F (f (p y)) (ψ ⟨p y, (p y).property, hpε y⟩ (v y)) :=
  hψ.comp (((continuous_subtypeVal.comp hp).subtype_mk _).prodMk hv)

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
  -- On the real axis the two frames agree.
  exact continuous_if_le continuous_const (by fun_prop) hΦuc hΦlc fun q hq ↦ by
    simp [hΦu, hΦl, ← hq, hab q.1 hq.symm]

/-- **Complex vector bundles along the thrice-punctured sphere are trivial.** A complex vector
bundle `E` with finite-dimensional model fibre `F` has a continuous frame along every continuous
map `f` from `ℂ ∖ {0, 1}`: complex-linear isomorphisms `φ z : F ≃ E (f z)` whose values depend
continuously on `z` in the total space. -/
theorem exists_continuous_frame {f : ThricePuncturedSphere → X} (hf : Continuous f) :
    ∃ φ : ∀ z, F ≃L[ℂ] E (f z),
      Continuous fun q : ThricePuncturedSphere × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2) := by
  -- Frames over the closed upper and lower halves `0 ≤ im z` and `0 ≤ -im z`, which are
  -- star-shaped.
  obtain ⟨ψu, hψu⟩ := exists_frame_of_mul_im (F := F) (E := E) hf one_ne_zero
  obtain ⟨ψl, hψl⟩ := exists_frame_of_mul_im (F := F) (E := E) hf (neg_ne_zero.2 one_ne_zero)
  have hu {z : ThricePuncturedSphere} (h : 0 ≤ (z : ℂ).im) : 0 ≤ 1 * (z : ℂ).im := by linarith
  have hl {z : ThricePuncturedSphere} (h : (z : ℂ).im ≤ 0) : 0 ≤ -1 * (z : ℂ).im := by linarith
  let a : ∀ z : ThricePuncturedSphere, 0 ≤ (z : ℂ).im → F ≃L[ℂ] E (f z) :=
    fun z h ↦ ψu ⟨z, z.property, hu h⟩
  let b : ∀ z : ThricePuncturedSphere, (z : ℂ).im ≤ 0 → F ≃L[ℂ] E (f z) :=
    fun z h ↦ ψl ⟨z, z.property, hl h⟩
  -- Their transition on the real points is continuous.
  let R := {z : ThricePuncturedSphere | (z : ℂ).im = 0}
  have hR : ∀ y : R, ((y : ThricePuncturedSphere) : ℂ).im = 0 := fun y ↦ y.property
  let g : ThricePuncturedSphere → F ≃L[ℂ] F := fun z ↦
    if h : (z : ℂ).im = 0 then (a z h.ge).trans (b z h.le).symm else ContinuousLinearEquiv.refl ℂ F
  have hg : ContinuousOn (fun z ↦ (g z : F →L[ℂ] F)) R := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_trans_symm_of_continuous_frame (f := fun y : R ↦ f y)
      (φ := fun y ↦ a y (hR y).ge) (ψ := fun y ↦ b y (hR y).le)
      (continuous_frame_comp hψu (by fun_prop) (fun q ↦ hu (hR q.1).ge) continuous_snd)
      (continuous_frame_comp hψl (by fun_prop) (fun q ↦ hl (hR q.1).le) continuous_snd)).congr
      fun y ↦ by simp [g, hR y]
  -- The transition extends to the whole surface, and corrects the lower frame to the upper one
  -- on the real axis.
  obtain ⟨ĝ, hĝc, hĝ⟩ := exists_continuous_eq_of_im_eq_zero hg
  refine ⟨fun z ↦ if h : 0 ≤ (z : ℂ).im then a z h else (ĝ z).trans (b z (not_le.1 h).le),
    continuous_frame_of_halves (a := a) (b := fun z h ↦ (ĝ z).trans (b z h))
    (continuous_frame_comp hψu (by fun_prop) (fun q : {q : ThricePuncturedSphere × F //
      0 ≤ (q.1 : ℂ).im} ↦ hu q.property) continuous_subtypeVal.snd)
    ((continuous_frame_comp hψl (by fun_prop) (fun q ↦ hl q.property)
      (v := fun q : {q : ThricePuncturedSphere × F // (q.1 : ℂ).im ≤ 0} ↦ ĝ q.val.1 q.val.2)
      ((hĝc.comp (by fun_prop)).clm_apply (by fun_prop))).congr fun q ↦ by simp [b])
    fun z h ↦ ?_⟩
  ext v
  simp [hĝ z h, g, h]

/-- **Frames along the thrice-punctured sphere with prescribed ends.** Let `ψ₀`, `ψ₁` and `χ` be
frames of a complex vector bundle `E` along a continuous map `f` from `ℂ ∖ {0, 1}`, continuous on
the end `‖z‖ ≤ ε` at `0`, the end `‖z - 1‖ ≤ ε` at `1` and the end `R ≤ ‖z‖` at `∞`, with
`ε < 1 / 2` and `1 + ε ≤ R`. There is a continuous frame `φ` along `f` which is `ψ₀` on the end at
`0` and `ψ₁` on the end at `1`, and which on the end at `∞` is `χ` twisted by a continuous loop
of automorphisms `h` of `F` evaluated at the direction `Complex.circleDirection z = z / ‖z‖`:
`φ z = χ z ∘ h (z / ‖z‖)`.

The twist cannot be avoided in general: if a frame along `f` agreed with frames prescribed on all
three ends, the winding numbers of the determinants of the transitions to them from a global
frame, along the three boundary circles, would satisfy one linear relation. -/
theorem exists_continuous_frame_eq_of_ends_up_to_loop {f : ThricePuncturedSphere → X}
    (hf : Continuous f)
    {ε R : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) (hR : 1 + ε ≤ R) {ψ₀ ψ₁ χ : ∀ z, F ≃L[ℂ] E (f z)}
    (hψ₀ : ContinuousOn (fun q : ThricePuncturedSphere × F ↦ TotalSpace.mk' F (f q.1) (ψ₀ q.1 q.2))
      ({z : ThricePuncturedSphere | ‖(z : ℂ)‖ ≤ ε} ×ˢ univ))
    (hψ₁ : ContinuousOn (fun q : ThricePuncturedSphere × F ↦ TotalSpace.mk' F (f q.1) (ψ₁ q.1 q.2))
      ({z : ThricePuncturedSphere | ‖(z : ℂ) - 1‖ ≤ ε} ×ˢ univ))
    (hχ : ContinuousOn (fun q : ThricePuncturedSphere × F ↦ TotalSpace.mk' F (f q.1) (χ q.1 q.2))
      ({z : ThricePuncturedSphere | R ≤ ‖(z : ℂ)‖} ×ˢ univ)) :
    ∃ φ : ∀ z, F ≃L[ℂ] E (f z),
      Continuous (fun q : ThricePuncturedSphere × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) ∧
      (∀ z : ThricePuncturedSphere, ‖(z : ℂ)‖ ≤ ε → φ z = ψ₀ z) ∧
      (∀ z : ThricePuncturedSphere, ‖(z : ℂ) - 1‖ ≤ ε → φ z = ψ₁ z) ∧
      ∃ h : Circle → F ≃L[ℂ] F, Continuous (fun u ↦ (h u : F →L[ℂ] F)) ∧
        ∀ z : ThricePuncturedSphere, R ≤ ‖(z : ℂ)‖ →
          φ z = (h (Complex.circleDirection z)).trans (χ z) := by
  -- A global frame, corrected by the extension `ĝ` of the transitions to the prescribed frames.
  obtain ⟨φ₀, hφ₀⟩ := exists_continuous_frame (F := F) (E := E) hf
  obtain ⟨ĝ, hĝ, hĝ₀, hĝ₁, h, hhc, hĝR⟩ := exists_continuous_eq_of_ends_up_to_loop hε₀ hε hR
    (continuousOn_trans_symm_of_continuousOn_frame hψ₀ hφ₀.continuousOn)
    (continuousOn_trans_symm_of_continuousOn_frame hψ₁ hφ₀.continuousOn)
    (continuousOn_trans_symm_of_continuousOn_frame hχ hφ₀.continuousOn)
    ((continuousOn_trans_symm_of_continuousOn_frame hφ₀.continuousOn hχ).congr fun z _ ↦ by
      ext v
      simp)
  refine ⟨fun z ↦ (ĝ z).trans (φ₀ z), ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, h, hhc,
    fun z hz ↦ ?_⟩
  · exact (hφ₀.comp (continuous_fst.prodMk ((hĝ.comp continuous_fst).clm_apply
      continuous_snd))).congr fun q ↦ by simp
  all_goals ext v
  · simp [hĝ₀ z hz]
  · simp [hĝ₁ z hz]
  · simp [hĝR z hz]

end Frame

end TauCeti.ThricePuncturedSphere
