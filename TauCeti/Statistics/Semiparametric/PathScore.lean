/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.Function.LpSeminorm.RadonNikodym
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Scores of paths of measures

In semiparametric statistics, the precision with which a parameter can be estimated is measured
along one-dimensional submodels: curves `t ↦ Q t` of measures through `Q 0 = P`. Such a *path* is
differentiable at `0` when its square-root densities are differentiable in `L²`; the derivative
is `½ g √q_0`, where `g` is the *score* of the path, and the closed span of the scores of a family
of paths is its tangent space.

`MeasureTheory.Measure.HasPathScore ν Q g` says that the path `Q` is differentiable in quadratic
mean from the right at `0` with score `g`, relative to a reference measure `ν` dominating every
`Q t`: with `q_t` the real Radon–Nikodym derivative of `Q t` with respect to `ν`,

  `t⁻¹ ‖√q_t - √q_0 - (t / 2) g √q_0‖_{L²(ν)} → 0` as `t ↓ 0`

(van der Vaart, (25.13), p. 362). The norm is Mathlib's `eLpNorm`, which is infinite for a
remainder that is not square integrable or not almost everywhere strongly measurable; as a
consequence the general properties of path scores below assume no measurability of `g`. The
limit uses `t > 0`; for `t < 0` only domination `Q t ≪ ν` is required.

The first properties of path scores (van der Vaart, Lemma 25.14, p. 363) follow:

* in `L²(ν)` the square-root densities `t ↦ √q_t` have right derivative `(g √q_0) / 2` at `0`;
* a path score is square integrable under `Q 0`; the right derivative of the total mass
  `(Q t).real Set.univ` is `∫ g ∂Q 0`, so the score has mean zero when the mass is constant
  near `0` (in particular, for probability measures);
* a path score is unique up to `Q 0`-null sets, and any such modification is again a score;
* the scores do not depend on the reference measure, among σ-finite measures dominating the
  path: the density relative to `ν + ν'` is `q_t · dν/d(ν + ν')`, and multiplication by
  `√(dν/d(ν + ν'))` is an isometry of `L²`
  (`MeasureTheory.eLpNorm_two_sqrt_toReal_rnDeriv_smul`).

The basic example is the *bounded tilt* `dP_t = (1 + t g) dP` of `P` in an essentially bounded
direction `g` (van der Vaart, Example 25.16, p. 364): its score relative to `P` is `g`, and its
measures are probability measures when `P` is one and `∫ g dP = 0`.

## Main definitions

* `MeasureTheory.Measure.pathRemainder ν Q g t`: the remainder `√q_t - √q_0 - (t / 2) g √q_0`.
* `MeasureTheory.Measure.HasPathScore ν Q g`: the path `Q` is differentiable in quadratic mean
  from the right at `0` with score `g`, relative to `ν`.
* `MeasureTheory.Measure.tiltPath P g C t`: the bounded tilt `(1 + t g) P`, cut off to `P` when
  `|t| C ≥ 1`.

## Main results

* `MeasureTheory.Measure.HasPathScore.hasDerivWithinAt_toLp_sqrt`: the square-root densities are
  right differentiable at `0` in `L²(ν)`, with derivative `(g √q_0) / 2`.
* `MeasureTheory.Measure.HasPathScore.memLp`,
  `MeasureTheory.Measure.HasPathScore.integral_eq_zero`: a path score is in `L²(Q 0)` and
  has mean zero along finite paths with constant mass near `0`.
* `MeasureTheory.Measure.HasPathScore.hasDerivWithinAt_measureReal_univ`: the right derivative
  of the total mass is the integral of the score.
* `MeasureTheory.Measure.HasPathScore.ae_eq`, `MeasureTheory.Measure.HasPathScore.congr_ae`:
  uniqueness of path scores up to `Q 0`-null sets.
* `MeasureTheory.Measure.hasPathScore_iff_of_absolutelyContinuous`: independence of the
  reference measure.
* `MeasureTheory.Measure.hasPathScore_tiltPath`,
  `MeasureTheory.Measure.isProbabilityMeasure_tiltPath`: bounded tilts are paths with score `g`,
  through probability measures for mean-zero `g`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §25.3,
  pp. 362–364.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] {ν P : Measure X} {Q : ℝ → Measure X} {g g' : X → ℝ}
  {C t : ℝ}

/-- The remainder `√q_t - √q_0 - (t / 2) g √q_0` at `t` of the square-root densities of the path
`t ↦ Q t` against a candidate score `g`, with `q_t` the real Radon–Nikodym derivative of `Q t`
with respect to `ν`. The path has score `g` when its `L²(ν)` norm is `o(t)` as `t ↓ 0`
(`MeasureTheory.Measure.HasPathScore`). -/
def pathRemainder (ν : Measure X) (Q : ℝ → Measure X) (g : X → ℝ) (t : ℝ) : X → ℝ :=
  fun x ↦ √((Q t).rnDeriv ν x).toReal - √((Q 0).rnDeriv ν x).toReal
    - t / 2 * g x * √((Q 0).rnDeriv ν x).toReal

theorem pathRemainder_apply (ν : Measure X) (Q : ℝ → Measure X) (g : X → ℝ) (t : ℝ) (x : X) :
    pathRemainder ν Q g t x = √((Q t).rnDeriv ν x).toReal - √((Q 0).rnDeriv ν x).toReal
      - t / 2 * g x * √((Q 0).rnDeriv ν x).toReal := by
  simp only [pathRemainder]

/-- The remainder is the root-density difference minus its proposed linear term. -/
theorem pathRemainder_eq_sub (ν : Measure X) (Q : ℝ → Measure X) (g : X → ℝ) (t : ℝ) :
    pathRemainder ν Q g t =
      ((fun x ↦ √((Q t).rnDeriv ν x).toReal) - fun x ↦ √((Q 0).rnDeriv ν x).toReal) -
        t • (2 : ℝ)⁻¹ • (fun x ↦ g x * √((Q 0).rnDeriv ν x).toReal) := by
  ext x
  simp [pathRemainder_apply, div_eq_mul_inv, mul_assoc]

/-- The difference of two remainders is the linear term for the difference of the scores. -/
theorem pathRemainder_sub_pathRemainder (ν : Measure X) (Q : ℝ → Measure X)
    (g g' : X → ℝ) (t : ℝ) :
    pathRemainder ν Q g t - pathRemainder ν Q g' t =
      t • (2 : ℝ)⁻¹ • (fun x ↦ (g' x - g x) * √((Q 0).rnDeriv ν x).toReal) := by
  rw [pathRemainder_eq_sub, pathRemainder_eq_sub]
  ext x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The path `t ↦ Q t` of measures is *differentiable in quadratic mean from the right at `0`
with score `g`*, relative to a reference measure `ν` dominating every `Q t`: with `q_t` the real
Radon–Nikodym derivative of `Q t` with respect to `ν`,
`t⁻¹ ‖√q_t - √q_0 - (t / 2) g √q_0‖_{L²(ν)} → 0` as `t ↓ 0`.

The remainder is measured by `eLpNorm`, which is `∞` for a function that is not square
integrable (or not almost everywhere strongly measurable), so no junk value of an integral can
make it small. For `t < 0` only domination `Q t ≪ ν` is required. -/
@[mk_iff]
structure HasPathScore (ν : Measure X) (Q : ℝ → Measure X) (g : X → ℝ) : Prop where
  /-- Every measure on the path is absolutely continuous with respect to the reference
  measure. -/
  absolutelyContinuous (t : ℝ) : Q t ≪ ν
  /-- The normalized remainder of the square-root densities tends to `0` as `t ↓ 0`. -/
  tendsto : Tendsto (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * eLpNorm (pathRemainder ν Q g t) 2 ν)
    (𝓝[>] 0) (𝓝 0)

/-- A constant path has score `0`. -/
theorem hasPathScore_const (hP : P ≪ ν) : HasPathScore ν (fun _ ↦ P) 0 where
  absolutelyContinuous _ := hP
  tendsto := by
    unfold pathRemainder
    simp

namespace HasPathScore

/-- The remainder of a path with a score is square integrable for all small `t > 0`. -/
theorem eventually_memLp_pathRemainder (h : HasPathScore ν Q g) :
    ∀ᶠ t in 𝓝[>] 0, MemLp (pathRemainder ν Q g t) 2 ν := by
  filter_upwards [h.tendsto.eventually_lt_const zero_lt_one,
    self_mem_nhdsWithin] with t ht ht0
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  rw [htop, ENNReal.mul_top (by simpa using ht0)] at ht
  exact not_top_lt ht

/-- For a path of finite measures with score `g`, the function `g * √q_0` is in `L²(ν)`. -/
theorem memLp_mul_sqrt [∀ t, IsFiniteMeasure (Q t)] (h : HasPathScore ν Q g) :
    MemLp (fun x ↦ g x * √((Q 0).rnDeriv ν x).toReal) 2 ν := by
  obtain ⟨t, hR, ht⟩ := (h.eventually_memLp_pathRemainder.and self_mem_nhdsWithin).exists
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hdiff := (((memLp_two_sqrt_toReal_rnDeriv (Q t) ν).sub
    (memLp_two_sqrt_toReal_rnDeriv (Q 0) ν)).sub hR).const_smul (2 / t)
  rw [pathRemainder_eq_sub, sub_sub_cancel, smul_smul, smul_smul] at hdiff
  simpa [div_eq_mul_inv, ht0, mul_assoc] using hdiff

/-- The remainder identity also holds for the corresponding classes in `L²(ν)`. -/
private theorem toLp_pathRemainder [∀ t, IsFiniteMeasure (Q t)] (h : HasPathScore ν Q g)
    {t : ℝ} (hR : MemLp (pathRemainder ν Q g t) 2 ν) :
    hR.toLp _ = (memLp_two_sqrt_toReal_rnDeriv (Q t) ν).toLp _ -
      (memLp_two_sqrt_toReal_rnDeriv (Q 0) ν).toLp _ -
        t • (2 : ℝ)⁻¹ • h.memLp_mul_sqrt.toLp _ := by
  rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub, ← MemLp.toLp_sub]
  apply (MemLp.toLp_eq_toLp_iff _ _).mpr
  exact .of_forall (congrFun (pathRemainder_eq_sub ν Q g t))

/-- **The root densities are differentiable in `L²`.** For a path of finite measures with score
`g`, the classes of the root densities `√q_t` in `L²(ν)` have right derivative `(1 / 2) g √q_0`
at `0`. -/
theorem hasDerivWithinAt_toLp_sqrt [∀ t, IsFiniteMeasure (Q t)]
    (h : HasPathScore ν Q g) :
    HasDerivWithinAt (fun t ↦ (memLp_two_sqrt_toReal_rnDeriv (Q t) ν).toLp _)
      ((2 : ℝ)⁻¹ • h.memLp_mul_sqrt.toLp _) (Ici 0) 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto]
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    h.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin, h.eventually_memLp_pathRemainder] with t ht hR
  rw [Function.comp_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt ht)), sub_zero,
    Real.norm_of_nonneg (le_of_lt ht), ← h.toLp_pathRemainder hR, Lp.norm_toLp]

/-- **Path scores are square integrable** (van der Vaart, Lemma 25.14, first assertion): a path
score lies in `L²(Q 0)`. No measurability of `g` is assumed: it follows from the finiteness of
the remainder norms. -/
theorem memLp [SigmaFinite ν] [∀ t, IsFiniteMeasure (Q t)] (h : HasPathScore ν Q g) :
    MemLp g 2 (Q 0) := by
  have hG : MemLp (fun x ↦ √((Q 0).rnDeriv ν x).toReal * g x) 2 ν :=
    h.memLp_mul_sqrt.ae_eq (ae_of_all _ fun _ ↦ mul_comm _ _)
  exact (eLpNorm_two_sqrt_toReal_rnDeriv_smul (h.absolutelyContinuous 0) g).symm.trans_lt hG

/-- The right derivative of the total mass of a finite-measure path is the integral of its
score (the squared-norm argument of van der Vaart, Lemma 25.14). -/
theorem hasDerivWithinAt_measureReal_univ [SigmaFinite ν] [∀ t, IsFiniteMeasure (Q t)]
    (h : HasPathScore ν Q g) :
    HasDerivWithinAt (fun t ↦ (Q t).real univ) (∫ x, g x ∂Q 0) (Ici 0) 0 := by
  have hsq (t : ℝ) : ‖(memLp_two_sqrt_toReal_rnDeriv (Q t) ν).toLp _‖ ^ 2 = (Q t).real univ :=
    norm_sq_toLp_sqrt_toReal_rnDeriv (h.absolutelyContinuous t)
  have hd := h.hasDerivWithinAt_toLp_sqrt.norm_sq
  simp only [hsq] at hd
  convert hd using 1
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
    L2.inner_def]
  rw [← integral_rnDeriv_smul (h.absolutelyContinuous 0)]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_sqrt_toReal_rnDeriv (Q 0) ν).coeFn_toLp,
    h.memLp_mul_sqrt.coeFn_toLp] with x h₁ h₂
  simp only [h₁, h₂, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg, mul_comm]

/-- **A path score has mean zero.** For a path of finite measures whose total mass is constant
for small `t > 0`, a score has integral `0` for `Q 0` (van der Vaart, Lemma 25.14). -/
theorem integral_eq_zero [SigmaFinite ν] [∀ t, IsFiniteMeasure (Q t)] (h : HasPathScore ν Q g)
    (hmass : ∀ᶠ t in 𝓝[>] 0, Q t univ = Q 0 univ) : ∫ x, g x ∂Q 0 = 0 := by
  have hconst : HasDerivWithinAt (fun t ↦ (Q t).real univ) 0 (Ioi 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) ((Q 0).real univ)).congr_of_eventuallyEq
      (hmass.mono fun t ht ↦ congrArg ENNReal.toReal ht) rfl
  exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _
    h.hasDerivWithinAt_measureReal_univ.Ioi_of_Ici hconst

/-- A score of a path of probability measures is square integrable and has mean zero. -/
theorem memLp_integral_eq_zero [SigmaFinite ν] [∀ t, IsProbabilityMeasure (Q t)]
    (h : HasPathScore ν Q g) : MemLp g 2 (Q 0) ∧ ∫ x, g x ∂Q 0 = 0 :=
  ⟨h.memLp, h.integral_eq_zero (.of_forall fun t ↦ by rw [measure_univ, measure_univ])⟩

/-- A path score may be changed on a `Q 0`-null set: it is determined only as an element of
`L²(Q 0)`. -/
theorem congr_ae (h : HasPathScore ν Q g) (hgg' : g =ᵐ[Q 0] g') : HasPathScore ν Q g' where
  absolutelyContinuous := h.absolutelyContinuous
  tendsto := by
    -- `ν`-almost everywhere, either `q_0` vanishes or `g = g'`; without a Lebesgue decomposition
    -- the density `q_0` is `0` everywhere
    have hae : ∀ᵐ x ∂ν, (Q 0).rnDeriv ν x ≠ 0 → g x = g' x := by
      by_cases hd : (Q 0).HaveLebesgueDecomposition ν
      · rw [← withDensity_rnDeriv_eq (Q 0) ν (h.absolutelyContinuous 0)] at hgg'
        exact (ae_withDensity_iff ((Q 0).measurable_rnDeriv ν)).mp hgg'
      · simp [rnDeriv_of_not_haveLebesgueDecomposition hd]
    refine h.tendsto.congr fun t ↦ ?_
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [hae] with x hx
    simp only [pathRemainder_apply]
    by_cases h0 : (Q 0).rnDeriv ν x = 0
    · simp [h0]
    · rw [hx h0]

/-- Changing a score on a `Q 0`-null set preserves the path-score predicate. -/
theorem _root_.MeasureTheory.Measure.hasPathScore_congr_ae (hgg' : g =ᵐ[Q 0] g') :
    HasPathScore ν Q g ↔ HasPathScore ν Q g' :=
  ⟨fun h ↦ h.congr_ae hgg', fun h ↦ h.congr_ae hgg'.symm⟩

/-- **Uniqueness of path scores**: two scores of the same path agree `Q 0`-almost everywhere.
Together with `MeasureTheory.Measure.HasPathScore.congr_ae`, a path score is determined exactly as
an element of `L²(Q 0)`. -/
theorem ae_eq [SigmaFinite ν] [SigmaFinite (Q 0)] (h : HasPathScore ν Q g)
    (h' : HasPathScore ν Q g') : g =ᵐ[Q 0] g' := by
  set r := pathRemainder ν Q
  set D : X → ℝ := fun x ↦ (g x - g' x) * √((Q 0).rnDeriv ν x).toReal
  -- `D = (2 / t) (r g' t - r g t)`, so `‖D‖ ≤ 2 t⁻¹ (‖r g t‖ + ‖r g' t‖)`, which tends to `0`
  have hle : ∀ t > 0, eLpNorm D 2 ν ≤ 2 * (ENNReal.ofReal t⁻¹ * eLpNorm (r g t) 2 ν +
      ENNReal.ofReal t⁻¹ * eLpNorm (r g' t) 2 ν) := by
    intro t ht
    have hD : D = (2 / t) • (r g' t - r g t) := by
      simp [r, pathRemainder_sub_pathRemainder, smul_smul, div_eq_mul_inv, ht.ne',
        mul_assoc, D]
    have h2t : ENNReal.ofReal (2 / t) = 2 * ENNReal.ofReal t⁻¹ := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    rw [hD, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity), h2t, mul_assoc, add_comm,
      ← mul_add]
    gcongr
    exact eLpNorm_sub_le one_le_two
  have hlim : Tendsto (fun t : ℝ ↦ 2 * (ENNReal.ofReal t⁻¹ * eLpNorm (r g t) 2 ν +
      ENNReal.ofReal t⁻¹ * eLpNorm (r g' t) 2 ν)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (h.tendsto.add h'.tendsto) (Or.inr ENNReal.ofNat_ne_top)
  have hD0 : D =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp
    (nonpos_iff_eq_zero.mp (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hle)))
  filter_upwards [(h.absolutelyContinuous 0).ae_le hD0,
    toReal_rnDeriv_pos (h.absolutelyContinuous 0)] with x hx hpos
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (Real.sqrt_pos.mpr hpos).ne')

end HasPathScore

section Dominating

variable {ν' : Measure X} [SigmaFinite ν] [SigmaFinite ν'] [∀ t, SigmaFinite (Q t)]

/-- If every `Q t` is dominated by `ν`, the remainder relative to another measure `ν'` is
`√(dν/dν')` times the remainder relative to `ν`, almost everywhere for `ν'`. -/
theorem pathRemainder_ae_eq_sqrt_toReal_rnDeriv_smul (hQ : ∀ t, Q t ≪ ν) (g : X → ℝ)
    (t : ℝ) :
    pathRemainder ν' Q g t =ᵐ[ν']
      fun x ↦ √(ν.rnDeriv ν' x).toReal • pathRemainder ν Q g t x := by
  filter_upwards [sqrt_toReal_rnDeriv_mul_sqrt_toReal_rnDeriv (κ := ν') (hQ t),
    sqrt_toReal_rnDeriv_mul_sqrt_toReal_rnDeriv (κ := ν') (hQ 0)] with x ht h0
  rw [pathRemainder_apply, pathRemainder_apply, ← ht, ← h0, smul_eq_mul]
  ring

/-- If `ν ≪ ν'` and every `Q t` is dominated by `ν`, the remainders relative to `ν` and to `ν'`
have the same `L²` norm. -/
theorem eLpNorm_pathRemainder_of_absolutelyContinuous (hν : ν ≪ ν') (hQ : ∀ t, Q t ≪ ν)
    (g : X → ℝ) (t : ℝ) :
    eLpNorm (pathRemainder ν' Q g t) 2 ν' = eLpNorm (pathRemainder ν Q g t) 2 ν := by
  rw [eLpNorm_congr_ae (pathRemainder_ae_eq_sqrt_toReal_rnDeriv_smul hQ g t),
    eLpNorm_two_sqrt_toReal_rnDeriv_smul hν]

end Dominating

/-- Enlarging the reference measure to `κ ≫ ν` does not change the path scores of a path
dominated by `ν`. -/
theorem hasPathScore_iff_of_dominating_absolutelyContinuous {κ : Measure X} [SigmaFinite ν]
    [SigmaFinite κ] [∀ t, SigmaFinite (Q t)] (hνκ : ν ≪ κ) (hQ : ∀ t, Q t ≪ ν) :
    HasPathScore κ Q g ↔ HasPathScore ν Q g := by
  simp only [hasPathScore_iff, eLpNorm_pathRemainder_of_absolutelyContinuous hνκ hQ g]
  exact and_congr_left' ⟨fun _ ↦ hQ, fun _ t ↦ (hQ t).trans hνκ⟩

/-- **Independence of the reference measure.** If every `Q t` is absolutely continuous with
respect to both `ν` and `ν'`, the path scores relative to `ν` and to `ν'` coincide. -/
theorem hasPathScore_iff_of_absolutelyContinuous {ν' : Measure X} [SigmaFinite ν] [SigmaFinite ν']
    [∀ t, SigmaFinite (Q t)] (hQ : ∀ t, Q t ≪ ν) (hQ' : ∀ t, Q t ≪ ν') :
    HasPathScore ν Q g ↔ HasPathScore ν' Q g := by
  rw [← hasPathScore_iff_of_dominating_absolutelyContinuous (κ := ν + ν')
      (Measure.AbsolutelyContinuous.rfl.add_right ν') hQ,
    ← hasPathScore_iff_of_dominating_absolutelyContinuous (κ := ν + ν')
      ((Measure.AbsolutelyContinuous.rfl.add_right ν).trans (add_comm ν' ν).le.absolutelyContinuous)
      hQ']

/-! ### Bounded tilts -/

/-- The *bounded tilt* of `P` in the direction `g`: the measure `dP_t = (1 + t g) dP` when
`|t| C < 1`, and `P` otherwise. For `|g| ≤ C` the cut-off keeps the density `1 + t g` positive;
only small `t` matter for the score of the path. -/
def tiltPath (P : Measure X) (g : X → ℝ) (C t : ℝ) : Measure X :=
  if |t| * C < 1 then P.withDensity fun x ↦ ENNReal.ofReal (1 + t * g x) else P

theorem tiltPath_of_lt (h : |t| * C < 1) :
    tiltPath P g C t = P.withDensity fun x ↦ ENNReal.ofReal (1 + t * g x) := by
  simp [tiltPath, h]

theorem tiltPath_of_le (h : 1 ≤ |t| * C) : tiltPath P g C t = P := by
  simp [tiltPath, h.not_gt]

/-- The tilt in the zero direction is `P` itself, the density being `1`. -/
@[simp]
theorem tiltPath_zero_left (P : Measure X) (C t : ℝ) : tiltPath P 0 C t = P := by
  simp [tiltPath]

@[simp]
theorem tiltPath_zero_right (P : Measure X) (g : X → ℝ) (C : ℝ) : tiltPath P g C 0 = P := by
  simp [tiltPath]

/-- A bounded tilt of `P` by a mean-zero direction is a probability measure. -/
theorem isProbabilityMeasure_tiltPath [IsProbabilityMeasure P] (hg : AEStronglyMeasurable g P)
    (hC : ∀ᵐ x ∂P, |g x| ≤ C) (hmean : ∫ x, g x ∂P = 0) (t : ℝ) :
    IsProbabilityMeasure (tiltPath P g C t) := by
  by_cases ht : |t| * C < 1
  · rw [tiltPath_of_lt ht]
    have hgi : Integrable g P := Integrable.of_bound hg C (by simpa using hC)
    have hint : Integrable (fun x ↦ 1 + t * g x) P := (integrable_const 1).add (hgi.const_mul t)
    have hpos : 0 ≤ᵐ[P] fun x ↦ 1 + t * g x := by
      filter_upwards [hC] with x hx
      have : |t * g x| ≤ |t| * C := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg t)
      simp only [Pi.zero_apply]
      linarith [neg_abs_le (t * g x)]
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint hpos, integral_add (integrable_const 1)
        (hgi.const_mul t), integral_const_mul, hmean]
    simp
  · rw [tiltPath_of_le (not_lt.mp ht)]
    infer_instance

/-- For `0 < t` with `t |C| < 1`, the remainder of the bounded tilt is
`√(1 + t g) - 1 - t g / 2`, of absolute value at most `(t g)² / 2 ≤ t² C² / 2`. -/
private theorem eLpNorm_tiltPath_remainder_le [IsFiniteMeasure P] (hg : AEStronglyMeasurable g P)
    (hC : ∀ᵐ x ∂P, |g x| ≤ C) (ht : 0 < t) (htC : t * |C| < 1) :
    eLpNorm (pathRemainder P (tiltPath P g C) g t) 2 P ≤
      P univ ^ (2⁻¹ : ℝ) * ENNReal.ofReal (t ^ 2 * C ^ 2 / 2) := by
  have htC' : t * C ≤ t * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) ht.le
  unfold pathRemainder
  rw [tiltPath_zero_right, tiltPath_of_lt (by rw [abs_of_pos ht]; linarith)]
  have hf : AEMeasurable (fun x ↦ ENNReal.ofReal (1 + t * g x)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.add
      (hg.aemeasurable.const_mul t))
  have hs : ∀ μ : Measure X, Measurable fun x ↦ √(μ.rnDeriv P x).toReal :=
    fun μ ↦ (μ.measurable_rnDeriv P).ennreal_toReal.sqrt
  have hr : ∀ᵐ x ∂P, ‖√((P.withDensity fun x ↦ ENNReal.ofReal (1 + t * g x)).rnDeriv P x).toReal
      - √(P.rnDeriv P x).toReal - t / 2 * g x * √(P.rnDeriv P x).toReal‖ ≤
        t ^ 2 * C ^ 2 / 2 := by
    filter_upwards [rnDeriv_withDensity₀ P hf, P.rnDeriv_self, hC] with x h₁ h₀ hx
    rw [h₁, h₀]
    have hu : |t * g x| ≤ t * C := by
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left hx ht.le
    have hu1 : 0 ≤ 1 + t * g x := by linarith [neg_abs_le (t * g x)]
    have hsq : (t * g x) ^ 2 ≤ t ^ 2 * C ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq' (by linarith [neg_abs_le (t * g x)]) (le_of_abs_le hu)
    simp only [ENNReal.toReal_ofReal hu1, ENNReal.toReal_one, Real.sqrt_one, mul_one,
      Real.norm_eq_abs]
    -- with `s = √(1 + u)`, the remainder is `-(s - 1)² / 2`, and `(s - 1)² ≤ (s² - 1)² = u²`
    set u := t * g x
    rw [abs_le]
    constructor <;> nlinarith [Real.sq_sqrt hu1, mul_nonneg (sq_nonneg (√(1 + u) - 1))
      (by positivity : (0 : ℝ) ≤ √(1 + u) ^ 2 + 2 * √(1 + u))]
  have := eLpNorm_le_of_ae_bound (p := 2) (((hs _).sub (hs P)).aestronglyMeasurable.sub
    ((hg.const_mul (t / 2)).mul (hs P).aestronglyMeasurable)) hr
  rwa [ENNReal.toReal_ofNat] at this

/-- **Bounded tilts** (van der Vaart, Example 25.16): for a finite measure `P` and an essentially
bounded direction `g`, the bounded tilts `t ↦ tiltPath P g C t` form a path with score `g`
relative to `P`. When moreover `P` is a probability measure and `∫ g dP = 0`, every tilt is a
probability measure (`MeasureTheory.Measure.isProbabilityMeasure_tiltPath`). -/
theorem hasPathScore_tiltPath [IsFiniteMeasure P] (hg : AEStronglyMeasurable g P)
    (hC : ∀ᵐ x ∂P, |g x| ≤ C) : HasPathScore P (tiltPath P g C) g where
  absolutelyContinuous t := by
    by_cases ht : |t| * C < 1
    · rw [tiltPath_of_lt ht]
      exact withDensity_absolutelyContinuous _ _
    · rw [tiltPath_of_le (not_lt.mp ht)]
  tendsto := by
    -- squeeze the normalized remainder between `0` and `‖1‖_{L²(P)} t C² / 2`
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t * |C| < 1 := by
      refine (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (nhdsWithin_le_nhds ?_)
      exact ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually
        (gt_mem_nhds zero_lt_one)
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal t⁻¹ * eLpNorm (pathRemainder P (tiltPath P g C) g t) 2 P ≤
          P univ ^ (2⁻¹ : ℝ) * ENNReal.ofReal (t * C ^ 2 / 2) := by
      filter_upwards [hsmall] with t ⟨ht, htC⟩
      refine (mul_le_mul_right (eLpNorm_tiltPath_remainder_le hg hC ht htC) _).trans_eq ?_
      rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
      congr 2
      field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ zero_le) hbound
    have h0 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (t * C ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa using (ENNReal.tendsto_ofReal ((continuous_id.mul continuous_const).div_const 2
        |>.tendsto 0) :)
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (by finiteness))

end MeasureTheory.Measure
