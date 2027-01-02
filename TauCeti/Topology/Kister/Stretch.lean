/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain.InnerRadius
public import TauCeti.Analysis.Convex.Sequence.Interpolation
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Rescaling
public import TauCeti.Topology.ContinuousLimit
public import TauCeti.Topology.Kister.Family
public import TauCeti.Topology.UnitInterval.DyadicRamp

/-!
# The radial part of Kister's deformation

For a self-embedding `g` of a finite dimensional real normed space fixing `0`, the inner radii of
`g` on the balls of integer radius, interpolated linearly, give a profile `stretch g`. The radial
map with this profile maps the ball of radius `m` into `g` of that ball. On the nonnegative reals
the profile is joined to the identity by profiles `shrink g t`, continuously in `g` and `t`; when
the space is nontrivial they increase strictly.

## Main definitions

* `TauCeti.Kister.stretch`, `TauCeti.Kister.shrink`: the profile and its homotopy to the identity.
* `TauCeti.Kister.stretchFamily`: the continuous family of radial maps with profile `stretch g`.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199, Theorem 1.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised from `ℝⁿ` with the supremum norm to finite dimensional real normed spaces.
-/

public section

noncomputable section

open Set Topology Filter Metric Function

namespace TauCeti.Kister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inner radius of `g` on the ball of radius `i`. -/
def radiusAt (g : ZeroEmbedding E) (i : ℕ) : ℝ := innerRadius g.val i

theorem radiusAt_def (g : ZeroEmbedding E) (i : ℕ) : radiusAt g i = innerRadius g.val i := (rfl)

@[simp]
theorem radiusAt_zero (g : ZeroEmbedding E) : radiusAt g 0 = 0 := by
  rw [radiusAt_def, Nat.cast_zero, innerRadius_zero g.property.2]

theorem radiusAt_nonneg (g : ZeroEmbedding E) (i : ℕ) : 0 ≤ radiusAt g i :=
  radiusAt_def g i ▸ innerRadius_nonneg _ _

/-- The piecewise linear function sending each `m : ℕ` to `radiusAt g m`, and vanishing on the
negative reals. -/
def stretch (g : ZeroEmbedding E) (s : ℝ) : ℝ := linearInterpolate (radiusAt g) (max s 0)

theorem stretch_def (g : ZeroEmbedding E) (s : ℝ) :
    stretch g s = linearInterpolate (radiusAt g) (max s 0) := (rfl)

@[simp]
theorem stretch_natCast (g : ZeroEmbedding E) (m : ℕ) : stretch g m = radiusAt g m := by
  rw [stretch_def, max_eq_left (Nat.cast_nonneg m), linearInterpolate_natCast]

theorem stretch_zero (g : ZeroEmbedding E) : stretch g 0 = 0 := by
  simpa using stretch_natCast g 0

@[simp]
theorem stretch_of_nonpos (g : ZeroEmbedding E) {s : ℝ} (hs : s ≤ 0) : stretch g s = 0 := by
  rw [stretch_def, max_eq_right hs]
  simpa using linearInterpolate_natCast (radiusAt g) 0

theorem stretch_nonneg (g : ZeroEmbedding E) (s : ℝ) : 0 ≤ stretch g s := by
  have h := linearInterpolate_mono (f := fun n : ℕ => (0 : ℝ) + 0 * n) (g := radiusAt g)
    (fun n => by simpa using radiusAt_nonneg g n) (le_max_right s 0)
  rwa [linearInterpolate_affine, zero_mul, add_zero] at h

variable [FiniteDimensional ℝ E]

theorem continuous_radiusAt (i : ℕ) : Continuous fun g : ZeroEmbedding E => radiusAt g i := by
  simp only [radiusAt_def]
  refine continuous_const.innerRadius (fun _ => Nat.cast_nonneg i) ?_
  simpa only [ZeroEmbedding.toFamily_apply] using
    (ZeroEmbedding.toFamily E).continuous_uncurry.continuousOn

theorem radiusAt_lt_radiusAt_succ [Nontrivial E] (g : ZeroEmbedding E) (i : ℕ) :
    radiusAt g i < radiusAt g (i + 1) :=
  innerRadius_lt_of_lt rfl (by exact_mod_cast i.lt_succ_self)
    g.val.continuous.continuousOn g.property.1.injOn
    ⟨0, mem_closedBall_self (Nat.cast_nonneg i), g.val_apply_zero⟩

theorem monotone_radiusAt (g : ZeroEmbedding E) : Monotone (radiusAt g) := by
  cases subsingleton_or_nontrivial E
  · intro i j _
    simp only [radiusAt_def, innerRadius_of_subsingleton, le_refl]
  exact monotone_nat_of_le_succ fun i => (radiusAt_lt_radiusAt_succ g i).le

theorem closedBall_radiusAt_subset (g : ZeroEmbedding E) (i : ℕ) :
    closedBall 0 (radiusAt g i) ⊆ g.val '' closedBall 0 i :=
  closedBall_innerRadius_subset rfl g.val.continuous.continuousOn
    g.property.1.injOn ⟨0, mem_closedBall_self (Nat.cast_nonneg i), g.val_apply_zero⟩

theorem continuous_stretch : Continuous fun w : ZeroEmbedding E × ℝ => stretch w.1 w.2 := by
  simp only [stretch_def]
  exact (continuous_snd.max continuous_const).linearInterpolate
    (f := fun w : ZeroEmbedding E × ℝ => radiusAt w.1)
    fun n => (continuous_radiusAt n).comp continuous_fst

/-- On a nontrivial space the profile `stretch g` increases strictly on the nonnegative reals. -/
theorem stretch_lt_of_lt [Nontrivial E] (g : ZeroEmbedding E) {s s' : ℝ} (hs : 0 ≤ s)
    (h : s < s') : stretch g s < stretch g s' := by
  rw [stretch_def, stretch_def, max_eq_left hs, max_eq_left (hs.trans h.le)]
  exact (strictMono_nat_of_lt_succ (radiusAt_lt_radiusAt_succ g)).linearInterpolate h

theorem monotone_stretch (g : ZeroEmbedding E) : Monotone (stretch g) := fun s s' h => by
  rw [stretch_def, stretch_def]
  exact (monotone_radiusAt g).linearInterpolate (max_le_max h le_rfl)

/-- The profile after `m` steps: the identity up to `m`, then `stretch g` shifted to match. -/
private def stage (g : ZeroEmbedding E) (m : ℕ) (s : ℝ) : ℝ :=
  min s m + (stretch g (max s m) - radiusAt g m)

omit [FiniteDimensional ℝ E] in
private theorem stage_zero (g : ZeroEmbedding E) {s : ℝ} (hs : 0 ≤ s) :
    stage g 0 s = stretch g s := by
  simp [stage, max_eq_left hs, min_eq_right hs]

omit [FiniteDimensional ℝ E] in
private theorem stage_of_le (g : ZeroEmbedding E) {m : ℕ} {s : ℝ} (h : s ≤ m) :
    stage g m s = s := by
  rw [stage, min_eq_left h, max_eq_right h, stretch_natCast, sub_self, add_zero]

private theorem stage_lt_of_lt [Nontrivial E] (g : ZeroEmbedding E) (m : ℕ) {s s' : ℝ}
    (h : s < s') : stage g m s < stage g m s' := by
  rcases le_or_gt s' m with hm | hm
  · rwa [stage_of_le g (h.le.trans hm), stage_of_le g hm]
  refine add_lt_add_of_le_of_lt (min_le_min h.le le_rfl) (sub_lt_sub_right ?_ _)
  refine stretch_lt_of_lt g (le_max_of_le_right (Nat.cast_nonneg m)) ?_
  rw [max_eq_left hm.le]
  exact max_lt h hm

private theorem stretch_sub_le_stage (g : ZeroEmbedding E) {m M : ℕ} (hm : m ≤ M) {s : ℝ}
    (hs : 0 ≤ s) : stretch g s - radiusAt g M ≤ stage g m s := by
  have h₁ : stretch g s ≤ stretch g (max s m) := monotone_stretch g (le_max_left _ _)
  have h₂ := monotone_radiusAt g hm
  have h₃ : 0 ≤ min s (m : ℝ) := le_min hs (Nat.cast_nonneg m)
  rw [stage]
  linarith

private theorem continuous_stage (m : ℕ) :
    Continuous fun w : ZeroEmbedding E × ℝ => stage w.1 m w.2 :=
  (continuous_snd.min continuous_const).add
    ((continuous_stretch.comp (continuous_fst.prodMk (continuous_snd.max continuous_const))).sub
      ((continuous_radiusAt m).comp continuous_fst))

/-- The weights of the successive stages at time `t`: `1`, then the dyadic ramps. -/
private def rampWeight (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => dyadicRamp m t

private theorem rampWeight_nonneg (t : ℝ) : ∀ m, 0 ≤ rampWeight t m
  | 0 => zero_le_one
  | m + 1 => dyadicRamp_nonneg m t

private theorem rampWeight_succ_le (t : ℝ) : ∀ m, rampWeight t (m + 1) ≤ rampWeight t m
  | 0 => dyadicRamp_le_one 0 t
  | m + 1 => dyadicRamp_succ_le m t

private theorem sum_rampWeight (t : ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range M, (rampWeight t m - rampWeight t (m + 1)) + rampWeight t M = 1 := by
  rw [Finset.sum_range_sub', sub_add_cancel, rampWeight]

/-- The profiles interpolating, at time `t`, between the first `M` stages. -/
private def interpolate (g : ZeroEmbedding E) (t : ℝ) (M : ℕ) (s : ℝ) : ℝ :=
  stretch g s + ∑ m ∈ Finset.range M, dyadicRamp m t * (stage g (m + 1) s - stage g m s)

omit [FiniteDimensional ℝ E] in
private theorem interpolate_zero (g : ZeroEmbedding E) (t s : ℝ) :
    interpolate g t 0 s = stretch g s := by
  rw [interpolate, Finset.sum_range_zero, add_zero]

omit [FiniteDimensional ℝ E] in
private theorem interpolate_succ (g : ZeroEmbedding E) (t : ℝ) (M : ℕ) (s : ℝ) :
    interpolate g t (M + 1) s =
      interpolate g t M s + dyadicRamp M t * (stage g (M + 1) s - stage g M s) := by
  rw [interpolate, interpolate, Finset.sum_range_succ, add_assoc]

omit [FiniteDimensional ℝ E] in
/-- On the nonnegative reals the interpolation is an average of the stages. -/
private theorem interpolate_eq_sum_stage (g : ZeroEmbedding E) (t : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (M : ℕ) : interpolate g t M s =
      ∑ m ∈ Finset.range M, (rampWeight t m - rampWeight t (m + 1)) * stage g m s +
        rampWeight t M * stage g M s := by
  have e (m : ℕ) : dyadicRamp m t * (stage g (m + 1) s - stage g m s) =
      (rampWeight t (m + 1) * stage g (m + 1) s - rampWeight t m * stage g m s) +
        (rampWeight t m - rampWeight t (m + 1)) * stage g m s := by
    rw [show rampWeight t (m + 1) = dyadicRamp m t from rfl]
    ring
  rw [interpolate, ← stage_zero g hs, Finset.sum_congr rfl fun m _ => e m,
    Finset.sum_add_distrib, Finset.sum_range_sub fun m => rampWeight t m * stage g m s,
    show rampWeight t 0 = 1 from rfl]
  ring

/-- The homotopy of profiles from `stretch g` at time `0` to, on the nonnegative reals, the identity
at time `1`. -/
def shrink (g : ZeroEmbedding E) (t s : ℝ) : ℝ := interpolate g t ⌈s⌉₊ s

omit [FiniteDimensional ℝ E] in
private theorem interpolate_stable (g : ZeroEmbedding E) (t : ℝ) {s : ℝ} {M M' : ℕ} (h : s ≤ M)
    (hM : M ≤ M') : interpolate g t M' s = interpolate g t M s := by
  induction M', hM using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h₁ : s ≤ (k : ℝ) := h.trans (by exact_mod_cast hk)
    have h₂ : s ≤ ((k + 1 : ℕ) : ℝ) := h₁.trans (by exact_mod_cast k.le_succ)
    rw [interpolate_succ, ih, stage_of_le g h₁, stage_of_le g h₂, sub_self, mul_zero, add_zero]

omit [FiniteDimensional ℝ E] in
/-- The profile `shrink g t` at `s` is `stretch g s` plus the increments of the successive stages,
each weighted by its dyadic ramp at time `t`. -/
theorem shrink_eq_stretch_add_sum_range (g : ZeroEmbedding E) (t s : ℝ) :
    shrink g t s = stretch g s + ∑ m ∈ Finset.range ⌈s⌉₊, dyadicRamp m t *
      ((min s (m + 1 : ℕ) + (stretch g (max s (m + 1 : ℕ)) - radiusAt g (m + 1))) -
        (min s m + (stretch g (max s m) - radiusAt g m))) :=
  (rfl)

omit [FiniteDimensional ℝ E] in
private theorem shrink_eq (g : ZeroEmbedding E) (t : ℝ) {s : ℝ} {M : ℕ} (h : s ≤ M) :
    shrink g t s = interpolate g t M s :=
  (interpolate_stable g t (Nat.le_ceil s) (Nat.ceil_le.mpr h)).symm

private theorem continuous_interpolate (M : ℕ) :
    Continuous fun w : ZeroEmbedding E × ℝ × ℝ => interpolate w.1 w.2.1 M w.2.2 := by
  have h2 : Continuous fun w : ZeroEmbedding E × ℝ × ℝ => (w.1, w.2.2) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  exact (continuous_stretch.comp h2).add (continuous_finsetSum _ fun m _ =>
    ((continuous_dyadicRamp m).comp (continuous_fst.comp continuous_snd)).mul
      (((continuous_stage (m + 1)).comp h2).sub ((continuous_stage m).comp h2)))

theorem continuous_shrink :
    Continuous fun w : ZeroEmbedding E × ℝ × ℝ => shrink w.1 w.2.1 w.2.2 :=
  continuous_of_forall_le_eq continuous_interpolate
    (fun _ => (continuous_snd.comp continuous_snd).continuousAt.isBoundedUnder_le)
    fun _ w hw => shrink_eq w.1 w.2.1 hw

private theorem interpolate_lt_of_lt [Nontrivial E] (g : ZeroEmbedding E) (t : ℝ) {s s' : ℝ}
    (hs : 0 ≤ s) (h : s < s') (M : ℕ) : interpolate g t M s < interpolate g t M s' := by
  rw [interpolate_eq_sum_stage g t hs, interpolate_eq_sum_stage g t (hs.trans h.le)]
  have hlt (m : ℕ) : stage g m s < stage g m s' := stage_lt_of_lt g m h
  have hw (m : ℕ) : 0 ≤ rampWeight t m - rampWeight t (m + 1) :=
    sub_nonneg.mpr (rampWeight_succ_le t m)
  have hle : ∑ m ∈ Finset.range M, (rampWeight t m - rampWeight t (m + 1)) * stage g m s ≤
      ∑ m ∈ Finset.range M, (rampWeight t m - rampWeight t (m + 1)) * stage g m s' :=
    Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hlt m).le (hw m)
  rcases (rampWeight_nonneg t M).lt_or_eq with hpos | hzero
  · exact add_lt_add_of_le_of_lt hle (mul_lt_mul_of_pos_left (hlt M) hpos)
  -- otherwise some earlier weight is positive
  have hne : ∑ m ∈ Finset.range M, (rampWeight t m - rampWeight t (m + 1)) ≠ 0 := by
    have := sum_rampWeight t M
    rw [← hzero, add_zero] at this
    exact this ▸ one_ne_zero
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [← hzero, zero_mul, zero_mul, add_zero, add_zero]
  exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hlt k).le (hw k))
    ⟨m, hm, mul_lt_mul_of_pos_left (hlt m) ((hw m).lt_of_ne hm0.symm)⟩

omit [FiniteDimensional ℝ E] in
@[simp]
theorem shrink_of_nonpos (g : ZeroEmbedding E) (t : ℝ) {s : ℝ} (hs : s ≤ 0) : shrink g t s = 0 := by
  rw [shrink, Nat.ceil_eq_zero.mpr hs, interpolate_zero, stretch_of_nonpos g hs]

/-- On a nontrivial space the profiles `shrink g t` increase strictly on the nonnegative reals. -/
theorem shrink_lt_of_lt [Nontrivial E] (g : ZeroEmbedding E) (t : ℝ) {s s' : ℝ} (hs : 0 ≤ s)
    (h : s < s') : shrink g t s < shrink g t s' := by
  obtain ⟨M, hM⟩ := exists_nat_gt s'
  rw [shrink_eq g t (h.trans hM).le, shrink_eq g t hM.le]
  exact interpolate_lt_of_lt g t hs h M

omit [FiniteDimensional ℝ E] in
theorem shrink_zero_right (g : ZeroEmbedding E) (t : ℝ) : shrink g t 0 = 0 := by
  rw [shrink_eq g t (M := 0) (by simp), interpolate_zero, stretch_zero]

omit [FiniteDimensional ℝ E] in
/-- At time `0` the homotopy of profiles is `stretch g`. -/
@[simp]
theorem shrink_zero_left (g : ZeroEmbedding E) : shrink g 0 = stretch g := by
  funext s
  have h (M : ℕ) : interpolate g 0 M s = stretch g s := by
    induction M with
    | zero => exact interpolate_zero g 0 s
    | succ M ih => rw [interpolate_succ, ih, dyadicRamp_zero, zero_mul, add_zero]
  exact h _

omit [FiniteDimensional ℝ E] in
/-- From time `1` on the homotopy of profiles is the identity on the nonnegative reals. -/
@[simp]
theorem shrink_of_one_le (g : ZeroEmbedding E) {t s : ℝ} (ht : 1 ≤ t) (hs : 0 ≤ s) :
    shrink g t s = s := by
  have h (m : ℕ) : dyadicRamp m t = 1 := dyadicRamp_eq_one (by
    have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
    linarith)
  simp only [shrink, interpolate, h, one_mul]
  rw [Finset.sum_range_sub fun m => stage g m s, stage_zero g hs, add_sub_cancel,
    stage_of_le g (Nat.le_ceil s)]

private theorem stretch_sub_le_interpolate (g : ZeroEmbedding E) (t : ℝ) {M : ℕ} {s : ℝ}
    (hs : 0 ≤ s) : stretch g s - radiusAt g M ≤ interpolate g t M s := by
  set L := stretch g s - radiusAt g M
  rw [interpolate_eq_sum_stage g t hs]
  calc L = ∑ m ∈ Finset.range M, (rampWeight t m - rampWeight t (m + 1)) * L +
        rampWeight t M * L := by
        rw [← Finset.sum_mul, ← add_mul, sum_rampWeight, one_mul]
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
          (stretch_sub_le_stage g (Finset.mem_range.mp hm).le hs)
          (sub_nonneg.mpr (rampWeight_succ_le t m)))
        (mul_le_mul_of_nonneg_left (stretch_sub_le_stage g le_rfl hs) (rampWeight_nonneg t M))

/-- Before the `M`-th ramp starts, the profile `shrink g t` is at least `stretch g` up to the
constant `radiusAt g M`. -/
theorem stretch_sub_radiusAt_le_shrink (g : ZeroEmbedding E) {t : ℝ} {M : ℕ}
    (ht : t ≤ 1 - (2 : ℝ)⁻¹ ^ M) (s : ℝ) : stretch g s - radiusAt g M ≤ shrink g t s := by
  rcases le_or_gt s 0 with hs0 | hs0
  · -- on the nonpositive reals both profiles vanish
    rw [stretch_of_nonpos g hs0, shrink_of_nonpos g t hs0, zero_sub, neg_nonpos]
    exact radiusAt_nonneg g M
  have hs : 0 ≤ s := hs0.le
  have hstab : interpolate g t (max M ⌈s⌉₊) s = interpolate g t M s :=
    eq_of_dyadicRamp_eq_zero (u := fun k => interpolate g t k s)
      (fun k h0 => by rw [interpolate_succ, h0, zero_mul, add_zero]) ht (le_max_left _ _)
  rw [shrink_eq g t (M := max M ⌈s⌉₊)
    ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)), hstab]
  exact stretch_sub_le_interpolate g t hs

/-- On a nontrivial space the profile of a surjective embedding is unbounded. -/
theorem exists_le_stretch [Nontrivial E] (g : ZeroEmbedding E) (hg : Surjective g.val) (R : ℝ) :
    ∃ s, 0 ≤ s ∧ R ≤ stretch g s := by
  have hK : IsCompact (closedBall (0 : E) (max R 0)) := isCompact_closedBall _ _
  obtain ⟨m, hm⟩ := hK.elim_directed_cover (fun m : ℕ => g.val '' ball 0 m)
    (fun m => (ZeroEmbedding.isOpenEmbedding g).isOpenMap _ isOpen_ball)
    (fun y _ => by
      obtain ⟨x, rfl⟩ := hg y
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.mpr ⟨m, x, mem_ball_zero_iff.mpr hm, rfl⟩)
    (Monotone.directed_le fun a b hab =>
      image_mono (ball_subset_ball (by exact_mod_cast hab)))
  refine ⟨m, Nat.cast_nonneg m, (le_max_left R 0).trans ?_⟩
  rw [stretch_natCast, radiusAt_def]
  exact (closedBall_subset_image_iff_le_innerRadius rfl
    g.val.continuous.continuousOn g.property.1.injOn
    ⟨0, mem_closedBall_self (Nat.cast_nonneg m), g.val_apply_zero⟩).mp
    (hm.trans (image_mono ball_subset_closedBall))

/-- The radial map with profile `shrink g t` is injective. -/
theorem radialMap_shrink_injective (g : ZeroEmbedding E) (t : ℝ) :
    Injective (radialMap (E := E) (shrink g t)) := by
  cases subsingleton_or_nontrivial E
  · exact injective_of_subsingleton _
  exact radialMap_injective_of_strictMonoOn (shrink_zero_right g t).ge fun _ hs _ _ h =>
    shrink_lt_of_lt g t hs h

/-- The radial map with profile `shrink g t` is surjective if `g` is. -/
theorem radialMap_shrink_surjective (g : ZeroEmbedding E) (hg : Surjective g.val) (t : ℝ) :
    Surjective (radialMap (E := E) (shrink g t)) := by
  rcases lt_or_ge t 1 with h | h
  swap
  · exact fun y => ⟨y, radialMap_eq_self (shrink_of_one_le g h (norm_nonneg y))⟩
  cases subsingleton_or_nontrivial E
  · exact fun y => ⟨y, Subsingleton.elim _ _⟩
  refine radialMap_surjective_of_continuousOn (shrink_zero_right g t).le (continuous_shrink.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn fun R => ?_
  obtain ⟨M, hM⟩ := exists_le_one_sub_inv_two_pow h
  obtain ⟨s, hs, hR⟩ := exists_le_stretch g hg (R + radiusAt g M)
  exact ⟨s, hs, by linarith [stretch_sub_radiusAt_le_shrink g hM s]⟩

variable (E) in
/-- The radial maps with profile `stretch g`: `x` is sent radially to norm `stretch g ‖x‖`. -/
def stretchFamily : EmbeddingFamily E (ZeroEmbedding E) where
  toFun g := radialMap (stretch g)
  continuous_uncurry := continuous_snd.radialMap
    (continuous_stretch.comp (continuous_fst.prodMk continuous_snd.norm))
    fun w _ => stretch_zero w.1
  injective g := shrink_zero_left g ▸ radialMap_shrink_injective g 0
  map_zero _ := radialMap_zero _

@[simp]
theorem stretchFamily_apply (g : ZeroEmbedding E) (x : E) :
    stretchFamily E g x = radialMap (stretch g) x :=
  (rfl)

/-- The radial family maps the ball of integer radius `k` into `g` of that ball. -/
theorem image_stretchFamily_closedBall_subset (g : ZeroEmbedding E) (k : ℕ) :
    stretchFamily E g '' closedBall 0 k ⊆ g.val '' closedBall 0 k := by
  refine Subset.trans ?_ (closedBall_radiusAt_subset g k)
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [stretchFamily_apply, norm_radialMap (stretch_zero g) (stretch_nonneg g _), ← stretch_natCast]
  exact monotone_stretch g hx

/-- The radial family of a surjective embedding is surjective. -/
theorem stretchFamily_surjective (g : ZeroEmbedding E) (hg : Surjective g.val) :
    Surjective (stretchFamily E g) := by
  rw [funext (stretchFamily_apply g), ← shrink_zero_left]
  exact radialMap_shrink_surjective g hg 0

omit [FiniteDimensional ℝ E] in
/-- Near the origin the radial map with profile `stretch g` is the dilation by
`radiusAt g 1`. -/
theorem radialMap_stretch_eq_smul (g : ZeroEmbedding E) {x : E} (hx : ‖x‖ ≤ 1) :
    radialMap (stretch g) x = radiusAt g 1 • x := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [radialMap_zero, smul_zero]
  have h : stretch g ‖x‖ = radiusAt g 1 * ‖x‖ := by
    rw [stretch_def, max_eq_left (norm_nonneg x),
      linearInterpolate_of_mem_Icc (n := 0) _ ⟨by simp, by simpa using hx⟩, radiusAt_zero]
    simp [mul_comm]
  rw [radialMap_def, h, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h0)]

end TauCeti.Kister
