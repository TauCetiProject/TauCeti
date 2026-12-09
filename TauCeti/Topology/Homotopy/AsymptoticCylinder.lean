/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Path
public import TauCeti.Topology.Homotopy.TimeReparam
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
at times `0` and `1` are `γ₀` and `γ₁`; these loops determine it
(`TauCeti.eq_asymptoticLoopHomotopy`), as the maps at the times `r ∈ (0, 1)` determine any
homotopy (`TauCeti.homotopyWith_ext_of_mem_Ioo`). The same logit coordinate reparametrizes a
connecting trajectory of a flow into a path (`Flow.connectingPath`); here every height carries a
whole loop.
A free homotopy of loops is the form of a cylinder taken by the transport of caps of loops
(`TauCeti.Floer.RawCap.transportAlong`), which is how the caps of a plane are obtained from its
end loops (`TauCeti.Floer.PSSPlane.rawCap`). A stationary cylinder, all of whose loops are one
loop `γ`, traces the constant homotopy of `γ` (`TauCeti.asymptoticLoopHomotopy_eq_refl`).

For a family of cylinders `w μ`, continuous jointly in the member `μ` and the point, whose loops
converge to their asymptotic loops locally uniformly in `μ`, the free homotopies of the members
are continuous jointly in `μ` and the point of the square
(`TauCeti.continuous_asymptoticLoopHomotopy_family`). This is how a moduli space of Floer
cylinders or planes with fixed asymptotics becomes a deformation of free homotopies of loops,
along which transported caps do not change.

Cutting a cylinder `w` at a height `a` splits its free homotopy into those traced by its two
halves, below and above `a`, whose loops at the logit height `σ` are the loops of `w` at the heights
`min σ a` and `max σ a`: their concatenation is the free homotopy of `w` with its time
reparametrized by a self-map of `[0, 1]` fixing `0` and `1`
(`TauCeti.exists_trans_eq_reparamTime_of_cut`). This is how the class of a Floer solution splits
when a cylinder breaks off along one of its ends.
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

private theorem asymptoticLoopFun_of_ne (r : I) (h₀ : (r : ℝ) ≠ 0) (h₁ : (r : ℝ) ≠ 1) (t : I) :
    asymptoticLoopFun w γ₀ γ₁ (r, t) = w (logitCoord r, t) := by
  simp [asymptoticLoopFun, h₀, h₁]

section Family

variable {Λ : Type*} [TopologicalSpace Λ]

/-- At an endpoint `a` of the unit interval, where the loops of the members `w μ` of a family of
cylinders converge to loops `γ μ` along the filter `l` of heights, locally uniformly in the
member, the maps of the square converge to the value of `γ`, provided that the logit coordinate
tends to `l` at `a`. -/
private theorem continuousAt_asymptoticLoopFun_of_endpoint {x y z : Λ → X}
    {w : Λ → ℝ × ℝ → X} {γ₀ : ∀ μ, Path (x μ) (x μ)} {γ₁ : ∀ μ, Path (y μ) (y μ)}
    {γ : ∀ μ, Path (z μ) (z μ)} {a : I} {l : Filter ℝ}
    (hγ : ∀ μ t, asymptoticLoopFun (w μ) (γ₀ μ) (γ₁ μ) (a, t) = γ μ t)
    (hγc : Continuous fun q : Λ × I ↦ γ q.1 q.2)
    (hne : ∀ᶠ r in 𝓝[{r : I | (r : ℝ) ≠ a}] a,
      ∀ μ s, asymptoticLoopFun (w μ) (γ₀ μ) (γ₁ μ) (r, s) = w μ (logitCoord r, s))
    (hl : Tendsto logitCoord (𝓝[{r | (r : ℝ) ≠ a}] a) l)
    (hlim : ∀ μ (t : I), Tendsto (fun q : Λ × ℝ × ℝ ↦ w q.1 q.2) (𝓝 μ ×ˢ (l ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (γ μ t))) (μ : Λ) (t : I) :
    ContinuousAt (fun q : Λ × I × I ↦ asymptoticLoopFun (w q.1) (γ₀ q.1) (γ₁ q.1) q.2)
      (μ, a, t) := by
  -- Split the neighbourhoods of `(μ, a, t)` into the edge `r = a` and its complement.
  have hsplit : 𝓝 (μ, a, t) = 𝓝[{q : Λ × I × I | (q.2.1 : ℝ) = a}] (μ, a, t) ⊔
      𝓝[{q : Λ × I × I | (q.2.1 : ℝ) ≠ a}] (μ, a, t) := by
    rw [← nhdsWithin_union, show {q : Λ × I × I | (q.2.1 : ℝ) = a} ∪ {q | (q.2.1 : ℝ) ≠ a} =
      univ from eq_univ_of_forall fun q ↦ em _, nhdsWithin_univ]
  rw [ContinuousAt, hγ, hsplit]
  refine Tendsto.sup ?_ ?_
  · -- On the edge the maps are the loops `γ μ`.
    refine ((hγc.comp (continuous_fst.prodMk continuous_snd.snd)).tendsto (μ, a, t) |>.mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun q hq ↦ ?_)
    obtain ⟨ν, r, s⟩ := q
    rw [Function.comp_apply, ← hγ ν s]
    congr 2
    exact Subtype.ext hq.symm
  · -- Off the edge they are the loops of the members at a height tending to `l`.
    have hfst : Tendsto (fun q : Λ × I × I ↦ q.2.1) (𝓝[{q : Λ × I × I | (q.2.1 : ℝ) ≠ a}]
        (μ, a, t)) (𝓝[{r : I | (r : ℝ) ≠ a}] a) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.fst.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun q hq ↦ hq⟩
    refine Tendsto.congr' ((hfst.eventually hne).mono fun q hq ↦ (hq q.1 q.2.2).symm)
      ((hlim μ t).comp (Tendsto.prodMk ((continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds)
        (Tendsto.prodMk (hl.comp hfst) ?_)))
    exact (continuous_subtypeVal.continuousAt.comp continuous_snd.snd.continuousAt).mono_left
      nhdsWithin_le_nhds

/-- **Joint continuity of the maps of the square of a family of cylinders.** For a family of
cylinders `w μ`, continuous jointly in the member and the point, whose loops converge to loops
`γ₀ μ` and `γ₁ μ` at `∓∞` locally uniformly in the member, the maps of the square underlying
`TauCeti.asymptoticLoopHomotopy` are continuous jointly in the member and the point. -/
private theorem continuous_asymptoticLoopFun_family {x y : Λ → X} {w : Λ → ℝ × ℝ → X}
    {γ₀ : ∀ μ, Path (x μ) (x μ)} {γ₁ : ∀ μ, Path (y μ) (y μ)}
    (hw : Continuous fun q : Λ × ℝ × ℝ ↦ w q.1 q.2)
    (hγ₀ : Continuous fun q : Λ × I ↦ γ₀ q.1 q.2) (hγ₁ : Continuous fun q : Λ × I ↦ γ₁ q.1 q.2)
    (h₀ : ∀ μ (t : I), Tendsto (fun q : Λ × ℝ × ℝ ↦ w q.1 q.2) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (γ₀ μ t)))
    (h₁ : ∀ μ (t : I), Tendsto (fun q : Λ × ℝ × ℝ ↦ w q.1 q.2) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (γ₁ μ t))) :
    Continuous fun q : Λ × I × I ↦ asymptoticLoopFun (w q.1) (γ₀ q.1) (γ₁ q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨μ, r, t⟩ ↦ ?_
  by_cases hr₀ : (r : ℝ) = 0
  · obtain rfl : r = 0 := Subtype.ext hr₀
    refine continuousAt_asymptoticLoopFun_of_endpoint (fun _ _ ↦ by simp [asymptoticLoopFun])
      hγ₀ ?_ tendsto_logitCoord_zero h₀ μ t
    filter_upwards [self_mem_nhdsWithin, ((continuous_subtypeVal.tendsto (0 : I)).eventually_ne
      (zero_ne_one' ℝ)).filter_mono nhdsWithin_le_nhds] with r' hr'₀ hr'₁
    exact fun _ ↦ asymptoticLoopFun_of_ne r' hr'₀ hr'₁
  by_cases hr₁ : (r : ℝ) = 1
  · obtain rfl : r = 1 := Subtype.ext hr₁
    refine continuousAt_asymptoticLoopFun_of_endpoint (fun _ _ ↦ by simp [asymptoticLoopFun])
      hγ₁ ?_ tendsto_logitCoord_one h₁ μ t
    filter_upwards [self_mem_nhdsWithin, ((continuous_subtypeVal.tendsto (1 : I)).eventually_ne
      (one_ne_zero' ℝ)).filter_mono nhdsWithin_le_nhds] with r' hr'₁ hr'₀
    exact fun _ ↦ asymptoticLoopFun_of_ne r' hr'₀ hr'₁
  -- In the interior the maps are the loops of the members at the logit height, near `(r, t)`.
  have hopen : IsOpen {q : Λ × I × I | 0 < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < 1} :=
    (isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd.fst)).inter
      (isOpen_lt (continuous_subtypeVal.comp continuous_snd.fst) continuous_const)
  have hmem : (μ, r, t) ∈ {q : Λ × I × I | 0 < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < 1} :=
    ⟨lt_of_le_of_ne r.property.1 (Ne.symm hr₀), lt_of_le_of_ne r.property.2 hr₁⟩
  refine ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem)
    fun q hq ↦ (asymptoticLoopFun_of_ne q.2.1 hq.1.ne' hq.2.ne q.2.2).symm)
  have hlogit : ContinuousAt (fun q : Λ × I × I ↦ logitCoord q.2.1) (μ, r, t) :=
    (continuousAt_logitCoord hmem.1 hmem.2).comp (f := fun q : Λ × I × I ↦ q.2.1)
      continuous_snd.fst.continuousAt
  exact hw.continuousAt.comp (continuous_fst.continuousAt.prodMk (hlogit.prodMk
    (continuous_subtypeVal.continuousAt.comp continuous_snd.snd.continuousAt)))

end Family

private theorem continuous_asymptoticLoopFun (hw : Continuous w)
    (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))) :
    Continuous (asymptoticLoopFun w γ₀ γ₁) :=
  -- the constant family over a point
  (continuous_asymptoticLoopFun_family (Λ := Unit) (w := fun _ ↦ w) (γ₀ := fun _ ↦ γ₀)
    (γ₁ := fun _ ↦ γ₁) (hw.comp continuous_snd) (γ₀.continuous.comp continuous_snd)
    (γ₁.continuous.comp continuous_snd) (fun _ t ↦ (h₀ t).comp tendsto_snd)
    (fun _ t ↦ (h₁ t).comp tendsto_snd)).comp
    ((continuous_const : Continuous fun _ : I × I ↦ ()).prodMk continuous_id)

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

/-- **A homotopy is determined by its maps at the times `r ∈ (0, 1)`**, since its maps at the
times `0` and `1` are its ends. -/
theorem homotopyWith_ext_of_mem_Ioo {Y : Type*} [TopologicalSpace Y] {f₀ f₁ : C(Y, X)}
    {P : C(Y, X) → Prop} {F G : ContinuousMap.HomotopyWith f₀ f₁ P}
    (h : ∀ (r : I) (y : Y), (r : ℝ) ∈ Ioo 0 1 → F (r, y) = G (r, y)) : F = G := by
  ext ⟨r, y⟩
  rcases eq_or_ne r 0 with rfl | hr₀
  · simp
  rcases eq_or_ne r 1 with rfl | hr₁
  · simp
  exact h r y ⟨unitInterval.pos_iff_ne_zero.2 hr₀, unitInterval.lt_one_iff_ne_one.2 hr₁⟩

/-- **A characterization of `TauCeti.asymptoticLoopHomotopy`.** A free homotopy of loops from `γ₀`
to `γ₁` whose loop at every time `r ∈ (0, 1)` is the loop of the cylinder at the height
`log (r / (1 - r))` is the free homotopy traced by the cylinder. -/
theorem eq_asymptoticLoopHomotopy (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
    (h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    {F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1}
    (hF : ∀ r t : I, (r : ℝ) ∈ Ioo 0 1 → F (r, t) = w (Real.log (r / (1 - r)), t)) :
    F = asymptoticLoopHomotopy hw hloop h₀ h₁ :=
  homotopyWith_ext_of_mem_Ioo fun r t hr ↦ by
    rw [hF r t hr, asymptoticLoopHomotopy_apply_of_mem_Ioo hw hloop h₀ h₁ hr t]

/-- **The free homotopies traced by a continuous family of cylinders depend continuously on the
member.** Let `w μ` be cylinders, for `μ` in a topological space `Λ`, continuous jointly in `μ` and
the point, whose loops converge to loops `γ₀ μ` as `s → -∞` and `γ₁ μ` as `s → +∞`, jointly with
the angular coordinate and locally uniformly in `μ`, where `γ₀` and `γ₁` are continuous in `μ`
and the angle. Then the free homotopies of loops `TauCeti.asymptoticLoopHomotopy` of the members
are continuous jointly in `μ` and the point of the square. -/
theorem continuous_asymptoticLoopHomotopy_family {Λ : Type*} [TopologicalSpace Λ]
    {x y : Λ → X} {w : Λ → ℝ × ℝ → X} {γ₀ : ∀ μ, Path (x μ) (x μ)} {γ₁ : ∀ μ, Path (y μ) (y μ)}
    (hw : ∀ μ, Continuous (w μ)) (hloop : ∀ μ s, w μ (s, 0) = w μ (s, 1))
    (h₀ : ∀ μ (t : I), Tendsto (w μ) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ μ t)))
    (h₁ : ∀ μ (t : I), Tendsto (w μ) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ μ t)))
    (hW : Continuous fun q : Λ × ℝ × ℝ ↦ w q.1 q.2)
    (hγ₀ : Continuous fun q : Λ × I ↦ γ₀ q.1 q.2) (hγ₁ : Continuous fun q : Λ × I ↦ γ₁ q.1 q.2)
    (H₀ : ∀ μ (t : I), Tendsto (fun q : Λ × ℝ × ℝ ↦ w q.1 q.2) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (γ₀ μ t)))
    (H₁ : ∀ μ (t : I), Tendsto (fun q : Λ × ℝ × ℝ ↦ w q.1 q.2) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (γ₁ μ t))) :
    Continuous fun q : Λ × I × I ↦
      asymptoticLoopHomotopy (hw q.1) (hloop q.1) (h₀ q.1) (h₁ q.1) q.2 :=
  continuous_asymptoticLoopFun_family hW hγ₀ hγ₁ H₀ H₁

/-- Equal cylinders trace equal free homotopies of loops, whatever the proofs of their
hypotheses. -/
theorem asymptoticLoopHomotopy_congr {w' : ℝ × ℝ → X} (h : w = w') {hw : Continuous w}
    {hloop : ∀ s, w (s, 0) = w (s, 1)} {h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t))}
    {h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))} {hw' : Continuous w'}
    {hloop' : ∀ s, w' (s, 0) = w' (s, 1)}
    {h₀' : ∀ t : I, Tendsto w' (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t))}
    {h₁' : ∀ t : I, Tendsto w' (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))} :
    asymptoticLoopHomotopy hw hloop h₀ h₁ = asymptoticLoopHomotopy hw' hloop' h₀' h₁' := by
  subst h
  rfl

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


/-- The logit `u ↦ log (u / (1 - u))` is monotone on the open unit interval, being the inverse of
the sigmoid there. -/
private theorem log_div_one_sub_le_log_div_one_sub {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (huv : u ≤ v) : Real.log (u / (1 - u)) ≤ Real.log (v / (1 - v)) :=
  (Real.log_div_one_sub_le_iff hu.1 hu.2).2 (by rwa [Real.sigmoid_log_div_one_sub hv.1 hv.2])

/-- The logit of the smaller of two points of `(0, 1)` is the smaller of their logits. -/
private theorem log_div_one_sub_min {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    Real.log (min u v / (1 - min u v)) =
      min (Real.log (u / (1 - u))) (Real.log (v / (1 - v))) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (log_div_one_sub_le_log_div_one_sub hu hv h)]
  · rw [min_eq_right h, min_eq_right (log_div_one_sub_le_log_div_one_sub hv hu h)]

/-- The logit of the larger of two points of `(0, 1)` is the larger of their logits. -/
private theorem log_div_one_sub_max {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    Real.log (max u v / (1 - max u v)) =
      max (Real.log (u / (1 - u))) (Real.log (v / (1 - v))) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, max_eq_right (log_div_one_sub_le_log_div_one_sub hu hv h)]
  · rw [max_eq_left h, max_eq_left (log_div_one_sub_le_log_div_one_sub hv hu h)]

/-- **Cutting a cylinder at a height.** Let `F` be a free homotopy of loops from `γ₀` to `γ₁` whose
loop at every time `r ∈ (0, 1)` is the loop of the cylinder `w` at the height
`σ = log (r / (1 - r))`, as for `TauCeti.asymptoticLoopHomotopy`, and cut `w` at the height `a`,
whose loop is `ℓ`. Let `F₀` be a free homotopy of loops from `γ₀` to `ℓ` whose loop at every time
`r ∈ (0, 1)` is the loop of `w` at the height `min σ a`, and `F₁` one from `ℓ` to `γ₁` whose loop
at `r` is the loop of `w` at the height `max σ a`: the free homotopies traced by the two halves of
the cylinder below and above the height `a`. Then `F₀` followed by `F₁` is `F` with its time
reparametrized by a self-map of `[0, 1]` fixing `0` and `1`. -/
theorem exists_trans_eq_reparamTime_of_cut {w : ℝ × ℝ → X} {z : X} (a : ℝ) {ℓ : Path z z}
    (hℓ : ∀ t : I, ℓ t = w (a, t))
    {F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1}
    {F₀ : ContinuousMap.HomotopyWith γ₀.toContinuousMap ℓ.toContinuousMap fun g ↦ g 0 = g 1}
    {F₁ : ContinuousMap.HomotopyWith ℓ.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1}
    (hF : ∀ r t : I, (r : ℝ) ∈ Ioo 0 1 → F (r, t) = w (Real.log (r / (1 - r)), t))
    (hF₀ : ∀ r t : I, (r : ℝ) ∈ Ioo 0 1 → F₀ (r, t) = w (min (Real.log (r / (1 - r))) a, t))
    (hF₁ : ∀ r t : I, (r : ℝ) ∈ Ioo 0 1 → F₁ (r, t) = w (max (Real.log (r / (1 - r))) a, t)) :
    ∃ (ρ : I → I) (hρ : Continuous ρ) (hρ₀ : ρ 0 = 0) (hρ₁ : ρ 1 = 1),
      F₀.trans F₁ = F.reparamTime ρ hρ hρ₀ hρ₁ := by
  -- The cut is at the time `α` of `F`, the sigmoid of `a`; the first half of the concatenation
  -- runs through the times `min (2r) α` of `F`, the second through `max (2r - 1) α`.
  set α := Real.sigmoid a
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨Real.sigmoid_pos a, Real.sigmoid_lt_one a⟩
  have hαa : Real.log (α / (1 - α)) = a := Real.log_sigmoid_div_one_sub a
  let ρ : I → I := fun r ↦
    Set.projIcc 0 1 zero_le_one (max (min (2 * (r : ℝ)) α) (2 * (r : ℝ) - 1))
  have hρc : Continuous ρ := continuous_projIcc.comp (by fun_prop)
  have hρ (r : I) : (ρ r : ℝ) = max (min (2 * (r : ℝ)) α) (2 * (r : ℝ) - 1) := by
    refine congrArg Subtype.val (Set.projIcc_of_mem _ ⟨?_, ?_⟩)
    · exact le_max_of_le_left (le_min (by linarith [r.property.1]) hα.1.le)
    · exact max_le ((min_le_right _ _).trans hα.2.le) (by linarith [r.property.2])
  refine ⟨ρ, hρc, Subtype.ext ?_, Subtype.ext ?_, homotopyWith_ext_of_mem_Ioo fun r t hr ↦ ?_⟩
  · rw [hρ]; norm_num [hα.1.le]
  · rw [hρ]; norm_num [hα.2.le]
  rw [ContinuousMap.HomotopyWith.trans_apply, ContinuousMap.HomotopyWith.reparamTime_apply]
  split_ifs with h
  · -- The first half, at the time `2r` of `F₀`.
    have hρr : (ρ r : ℝ) = min (2 * (r : ℝ)) α :=
      (hρ r).trans (max_eq_left (le_min (by linarith) (by linarith [hα.1])))
    rcases (show 2 * (r : ℝ) < 1 ∨ 2 * (r : ℝ) = 1 by
      rcases h.lt_or_eq with h' | h' <;> [left; right] <;> linarith) with h₂ | h₂
    · have hmem : (ρ r : ℝ) ∈ Ioo 0 1 := by
        rw [hρr]; exact ⟨lt_min (by linarith [hr.1]) hα.1, (min_le_right _ _).trans_lt hα.2⟩
      rw [hF₀ _ t ⟨mul_pos two_pos hr.1, h₂⟩, hF _ t hmem, hρr,
        log_div_one_sub_min ⟨by linarith [hr.1], h₂⟩ hα, hαa]
    · have h₁ : (⟨2 * r, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨r.property.1, h⟩⟩ : I) =
          1 :=
        Subtype.ext h₂
      have hρα : (ρ r : ℝ) = α := by rw [hρr, h₂, min_eq_right hα.2.le]
      rw [h₁, ContinuousMap.HomotopyWith.apply_one, Path.coe_toContinuousMap, hℓ,
        hF _ t (by rw [hρα]; exact hα), hρα, hαa]
  · -- The second half, at the time `2r - 1` of `F₁`.
    have hρr : (ρ r : ℝ) = max (2 * (r : ℝ) - 1) α := by
      rw [hρ, min_eq_right (by linarith [hα.2] : α ≤ 2 * (r : ℝ)), max_comm]
    have hmem : (ρ r : ℝ) ∈ Ioo 0 1 := by
      rw [hρr]; exact ⟨lt_max_of_lt_right hα.1, max_lt (by linarith [hr.2]) hα.2⟩
    rw [hF₁ _ t ⟨by linarith, by linarith [hr.2]⟩, hF _ t hmem, hρr,
      log_div_one_sub_max ⟨by linarith, by linarith [hr.2]⟩ hα, hαa]

end TauCeti
