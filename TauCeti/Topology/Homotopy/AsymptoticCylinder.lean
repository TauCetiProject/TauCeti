/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Path
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# The free homotopy of loops traced by a cylinder with asymptotic loops

Let `w : ℝ × ℝ → X` be a continuous map of the cylinder, with coordinates `(s, t)`, whose
restrictions `t ↦ w (s, t)` to `[0, 1]` are loops (`w (s, 0) = w (s, 1)`), and which converges to a
loop `γ₀` at `x` as `s → -∞` and to a loop `γ₁` at `y` as `s → +∞`, in the sense that
`w (s, t') → γ₀ t` as `s → -∞` and `t' → t` together, and `w (s, t') → γ₁ t` as `s → +∞` and
`t' → t` together. This is the convergence of a finite-energy Floer cylinder to its asymptotic
orbits, and of a plane, read in polar coordinates, to its centre and to its asymptotic orbit. It
follows from uniform convergence of the loops `w (s, ·)` to the continuous loops `γ₀` and `γ₁`
(`TendstoUniformly.tendsto_comp`).

Reparametrizing `s ∈ ℝ` by `r ∈ (0, 1)` through the logit coordinate `s = log (r / (1 - r))`
and closing up with the two limits gives a homotopy of loops whose base point moves, from `γ₀` to
`γ₁` (`TauCeti.asymptoticLoopHomotopy`): its loop at time `r ∈ (0, 1)` is the loop of `w` at
height `s = log (r / (1 - r))` (`TauCeti.asymptoticLoopHomotopy_apply_of_mem_Ioo`), and its loops
at times `0` and `1` are `γ₀` and `γ₁`. The same logit coordinate reparametrizes a connecting
trajectory of a flow into a path (`Flow.connectingPath`); here every height carries a whole loop.
A free homotopy of loops is the form of a cylinder taken by the transport of caps of loops
(`TauCeti.Floer.RawCap.transportAlong`), which is how the caps of a plane are obtained from its
end loops (`TauCeti.Floer.PSSPlane.rawCap`). A stationary cylinder, all of whose loops are one
loop `γ`, traces the constant homotopy of `γ` (`TauCeti.asymptoticLoopHomotopy_eq_refl`).
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The logit coordinate `r ↦ log (r / (1 - r))`, which identifies `(0, 1)` with `ℝ`. -/
private noncomputable def logitCoord (r : I) : ℝ :=
  Real.log (r / (1 - r))

private theorem continuousAt_logitCoord {r : I} (h₀ : 0 < (r : ℝ)) (h₁ : (r : ℝ) < 1) :
    ContinuousAt logitCoord r :=
  (Real.continuousOn_log_div_one_sub.continuousAt (Ioo_mem_nhds h₀ h₁)).comp
    continuous_subtypeVal.continuousAt

/-- The logit coordinate tends to `-∞` at `0`, away from `0`. -/
private theorem tendsto_logitCoord_zero :
    Tendsto logitCoord (𝓝[{r | (r : ℝ) ≠ 0}] 0) atBot :=
  Real.tendsto_log_div_one_sub_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
    ⟨(continuous_subtypeVal.tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun r hr ↦ lt_of_le_of_ne r.property.1 (Ne.symm hr)⟩)

/-- The logit coordinate tends to `+∞` at `1`, away from `1`. -/
private theorem tendsto_logitCoord_one :
    Tendsto logitCoord (𝓝[{r | (r : ℝ) ≠ 1}] 1) atTop :=
  Real.tendsto_log_div_one_sub_nhdsLT_one.comp (tendsto_nhdsWithin_iff.2
    ⟨(continuous_subtypeVal.tendsto 1).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun r hr ↦ lt_of_le_of_ne r.property.2 hr⟩)

variable (w : ℝ × ℝ → X) (γ₀ : Path x x) (γ₁ : Path y y)

/-- The map of the square underlying `TauCeti.asymptoticLoopHomotopy`: the loop `γ₀` at time `0`,
the loop `γ₁` at time `1`, and the loop of `w` at height `log (r / (1 - r))` at time `r` in
between. -/
private noncomputable def asymptoticLoopFun (p : I × I) : X :=
  if (p.1 : ℝ) = 0 then γ₀ p.2 else if (p.1 : ℝ) = 1 then γ₁ p.2 else w (logitCoord p.1, p.2)

variable {w γ₀ γ₁}

/-- At an endpoint `a` of the unit interval, where the loops of `w` converge to the loop `γ` along
the filter `l` of heights, the map of the square converges to the value of `γ`, provided that the
logit coordinate tends to `l` at `a`. -/
private theorem continuousAt_asymptoticLoopFun_of_endpoint {z : X} {γ : Path z z} {a : I}
    {l : Filter ℝ} (hγ : ∀ t, asymptoticLoopFun w γ₀ γ₁ (a, t) = γ t)
    (hne : ∀ᶠ r in 𝓝[{r : I | (r : ℝ) ≠ a}] a,
      ∀ s, asymptoticLoopFun w γ₀ γ₁ (r, s) = w (logitCoord r, s))
    (hl : Tendsto logitCoord (𝓝[{r | (r : ℝ) ≠ a}] a) l)
    (hlim : ∀ t : I, Tendsto w (l ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) (t : I) :
    ContinuousAt (asymptoticLoopFun w γ₀ γ₁) (a, t) := by
  -- Split the neighbourhoods of `(a, t)` into the edge `r = a` and its complement.
  have hsplit : 𝓝 (a, t) = 𝓝[{p : I × I | (p.1 : ℝ) = a}] (a, t) ⊔
      𝓝[{p : I × I | (p.1 : ℝ) ≠ a}] (a, t) := by
    rw [← nhdsWithin_union, show {p : I × I | (p.1 : ℝ) = a} ∪ {p | (p.1 : ℝ) ≠ a} = univ from
      eq_univ_of_forall fun p ↦ em _, nhdsWithin_univ]
  rw [ContinuousAt, hγ, hsplit]
  refine Tendsto.sup ?_ ?_
  · -- On the edge the map is the loop `γ`.
    refine (((γ.continuous.comp continuous_snd).tendsto (a, t)).mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun p hp ↦ ?_)
    obtain ⟨r, s⟩ := p
    rw [Function.comp_apply, ← hγ s]
    congr 2
    exact Subtype.ext hp.symm
  · -- Off the edge it is the loop of `w` at a height tending to `l`.
    have hfst : Tendsto Prod.fst (𝓝[{p : I × I | (p.1 : ℝ) ≠ a}] (a, t))
        (𝓝[{r : I | (r : ℝ) ≠ a}] a) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun p hp ↦ hp⟩
    refine Tendsto.congr' ((hfst.eventually hne).mono fun p hp ↦ (hp p.2).symm)
      ((hlim t).comp (Tendsto.prodMk (hl.comp hfst) ?_))
    exact (continuous_subtypeVal.continuousAt.comp continuous_snd.continuousAt).mono_left
        nhdsWithin_le_nhds

private theorem asymptoticLoopFun_of_ne (r : I) (h₀ : (r : ℝ) ≠ 0) (h₁ : (r : ℝ) ≠ 1) (t : I) :
    asymptoticLoopFun w γ₀ γ₁ (r, t) = w (logitCoord r, t) := by
  simp [asymptoticLoopFun, h₀, h₁]

private theorem continuous_asymptoticLoopFun (hw : Continuous w)
    (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))) :
    Continuous (asymptoticLoopFun w γ₀ γ₁) := by
  refine continuous_iff_continuousAt.2 fun ⟨r, t⟩ ↦ ?_
  by_cases hr₀ : (r : ℝ) = 0
  · obtain rfl : r = 0 := Subtype.ext hr₀
    refine continuousAt_asymptoticLoopFun_of_endpoint (fun s ↦ by simp [asymptoticLoopFun]) ?_
      tendsto_logitCoord_zero h₀ t
    filter_upwards [self_mem_nhdsWithin, ((continuous_subtypeVal.tendsto (0 : I)).eventually_ne
      (zero_ne_one' ℝ)).filter_mono nhdsWithin_le_nhds] with r' hr'₀ hr'₁
    exact asymptoticLoopFun_of_ne r' hr'₀ hr'₁
  by_cases hr₁ : (r : ℝ) = 1
  · obtain rfl : r = 1 := Subtype.ext hr₁
    refine continuousAt_asymptoticLoopFun_of_endpoint (fun s ↦ by simp [asymptoticLoopFun]) ?_
      tendsto_logitCoord_one h₁ t
    filter_upwards [self_mem_nhdsWithin, ((continuous_subtypeVal.tendsto (1 : I)).eventually_ne
      (one_ne_zero' ℝ)).filter_mono nhdsWithin_le_nhds] with r' hr'₁ hr'₀
    exact asymptoticLoopFun_of_ne r' hr'₀ hr'₁
  -- In the interior the map is the loop of `w` at the logit height, near `(r, t)`.
  have hopen : IsOpen {p : I × I | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1} :=
    (isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_fst)).inter
      (isOpen_lt (continuous_subtypeVal.comp continuous_fst) continuous_const)
  have hmem : (r, t) ∈ {p : I × I | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1} :=
    ⟨lt_of_le_of_ne r.property.1 (Ne.symm hr₀), lt_of_le_of_ne r.property.2 hr₁⟩
  refine ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem)
    fun p hp ↦ (asymptoticLoopFun_of_ne p.1 hp.1.ne' hp.2.ne p.2).symm)
  exact hw.continuousAt.comp ((((continuousAt_logitCoord hmem.1 hmem.2).comp
    continuous_fst.continuousAt)).prodMk
      (continuous_subtypeVal.continuousAt.comp continuous_snd.continuousAt))

/-- **The free homotopy of loops traced by a cylinder with asymptotic loops.** Let
`w : ℝ × ℝ → X` be continuous, with loops `t ↦ w (s, t)` on `[0, 1]`, converging to the loop `γ₀`
as `s → -∞` and to the loop `γ₁` as `s → +∞`, jointly with the angular coordinate. Then the
loops of `w`, reparametrized by the logit coordinate `s = log (r / (1 - r))` of `r ∈ (0, 1)`, and
closed up by `γ₀` at `r = 0` and `γ₁` at `r = 1`, form a homotopy of loops from `γ₀` to `γ₁`
whose base point moves along `r ↦ w (log (r / (1 - r)), 0)`. -/
noncomputable def asymptoticLoopHomotopy (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))) :
    ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1 where
  toFun := asymptoticLoopFun w γ₀ γ₁
  continuous_toFun := continuous_asymptoticLoopFun hw h₀ h₁
  map_zero_left t := by simp [asymptoticLoopFun]
  map_one_left t := by simp [asymptoticLoopFun]
  prop' r := by
    simp only [ContinuousMap.coe_mk]
    by_cases hr₀ : (r : ℝ) = 0
    · simp [asymptoticLoopFun, hr₀]
    by_cases hr₁ : (r : ℝ) = 1
    · simp [asymptoticLoopFun, hr₁]
    simpa [asymptoticLoopFun_of_ne r hr₀ hr₁] using hloop (logitCoord r)

private theorem asymptoticLoopHomotopy_apply (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1)) (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))) (p : I × I) :
    asymptoticLoopHomotopy hw hloop h₀ h₁ p = asymptoticLoopFun w γ₀ γ₁ p :=
  (rfl)

/-- At a time `r ∈ (0, 1)`, the loop of `TauCeti.asymptoticLoopHomotopy` is the loop of the
cylinder at the height `log (r / (1 - r))`. -/
theorem asymptoticLoopHomotopy_apply_of_mem_Ioo (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1)) (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))) {r : I} (hr : (r : ℝ) ∈ Ioo 0 1)
    (t : I) :
    asymptoticLoopHomotopy hw hloop h₀ h₁ (r, t) = w (Real.log (r / (1 - r)), t) := by
  rw [asymptoticLoopHomotopy_apply, asymptoticLoopFun_of_ne r hr.1.ne' hr.2.ne t, logitCoord]

/-- **A stationary cylinder traces the constant homotopy.** If every loop of the cylinder is the
loop `γ`, the free homotopy of loops it traces is the constant homotopy of `γ`. -/
theorem asymptoticLoopHomotopy_eq_refl {γ : Path x x} (hw : Continuous w)
    (hloop : ∀ s, w (s, 0) = w (s, 1)) (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) (hγ : ∀ s (t : I), w (s, t) = γ t) :
    asymptoticLoopHomotopy hw hloop h₀ h₁ =
      ContinuousMap.HomotopyWith.refl (P := fun g : C(I, X) ↦ g 0 = g 1) γ.toContinuousMap
        (γ.source.trans γ.target.symm) := by
  ext ⟨r, t⟩
  rw [asymptoticLoopHomotopy_apply, ContinuousMap.HomotopyWith.refl_apply]
  by_cases hr₀ : (r : ℝ) = 0
  · simp [asymptoticLoopFun, hr₀]
  by_cases hr₁ : (r : ℝ) = 1
  · simp [asymptoticLoopFun, hr₁]
  simp [asymptoticLoopFun_of_ne r hr₀ hr₁, hγ]

end TauCeti
