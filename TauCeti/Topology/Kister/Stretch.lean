/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Interpolation
public import TauCeti.Topology.ContinuousLimit
public import TauCeti.Topology.Kister.Radial
public import TauCeti.Topology.UnitInterval.DyadicRamp

/-!
# The radial part of Kister's deformation

For a self-embedding `g` of a finite dimensional real normed space fixing `0`, the inner radii of
`g` on the balls of integer radius, interpolated linearly, give a profile `stretch g`. The radial
map with this profile maps the ball of radius `m` into `g` of that ball. On the nonnegative reals
the profile is joined to the identity by profiles `shrink g t`, strictly increasing when the space
is nontrivial, continuously in `g` and `t`.

## Main definitions

* `TauCeti.Kister.ZeroEmbedding`: the continuous injections fixing `0`.
* `TauCeti.Kister.stretch`, `TauCeti.Kister.shrink`: the profile and its isotopy to the identity.
* `TauCeti.Kister.initial`: the continuous family of radial maps with profile `stretch g`.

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

variable {E : Type*} [NormedAddCommGroup E]

/-- The continuous injections of `E` into itself fixing the origin, with the compact-open
topology. For a finite dimensional real normed space these are open embeddings
(`ZeroEmbedding.isOpenEmbedding`). -/
abbrev ZeroEmbedding (E : Type*) [NormedAddCommGroup E] : Type _ :=
  {g : C(E, E) // Injective g ∧ g 0 = 0}

namespace ZeroEmbedding

variable (E) in
/-- The tautological continuous family parametrised by all injections fixing the origin. -/
def toFamily [LocallyCompactPair E E] : EmbeddingFamily E (ZeroEmbedding E) where
  toFun g x := g.val x
  continuous_uncurry := continuous_eval.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  injective g := g.property.1
  map_zero g := g.property.2

@[simp]
theorem toFamily_apply [LocallyCompactPair E E] (g : ZeroEmbedding E) (x : E) :
    toFamily E g x = g.val x :=
  (rfl)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isOpenEmbedding (g : ZeroEmbedding E) : IsOpenEmbedding g.val :=
  g.val.continuous.isOpenEmbedding_of_injective (E := E) (F := E) g.property.1 rfl

end ZeroEmbedding

variable [NormedSpace ℝ E]

/-- The inner radius of `g` on the ball of radius `i`. -/
def radiusAt (g : ZeroEmbedding E) (i : ℕ) : ℝ := innerRadius g.val i

theorem radiusAt_def (g : ZeroEmbedding E) (i : ℕ) : radiusAt g i = innerRadius g.val i := (rfl)

@[simp]
theorem radiusAt_zero (g : ZeroEmbedding E) : radiusAt g 0 = 0 := by
  refine le_antisymm ?_ (innerRadius_nonneg _ _)
  simpa [radiusAt_def, g.property.2] using
    innerRadius_le (k := g.val) (a := ((0 : ℕ) : ℝ)) (x := (0 : E)) (by simp)

/-- The piecewise linear function sending each `m : ℕ` to `radiusAt g m`, and vanishing on the
negative reals. -/
def stretch (g : ZeroEmbedding E) (s : ℝ) : ℝ := linearInterpolate (radiusAt g) (max s 0)

theorem stretch_def (g : ZeroEmbedding E) (s : ℝ) :
    stretch g s = linearInterpolate (radiusAt g) (max s 0) := (rfl)

@[simp]
theorem stretch_natCast (g : ZeroEmbedding E) (m : ℕ) : stretch g m = radiusAt g m := by
  rw [stretch_def, max_eq_left (Nat.cast_nonneg m), linearInterpolate_natCast]

@[simp]
theorem stretch_zero (g : ZeroEmbedding E) : stretch g 0 = 0 := by
  simpa using stretch_natCast g 0

theorem stretch_nonneg (g : ZeroEmbedding E) (s : ℝ) : 0 ≤ stretch g s := by
  have h := linearInterpolate_mono (f := fun n : ℕ => (0 : ℝ) + 0 * n) (g := radiusAt g)
    (fun n => by simpa [radiusAt_def] using innerRadius_nonneg g.val n) (le_max_right s 0)
  rwa [linearInterpolate_affine, zero_mul, add_zero] at h

variable [FiniteDimensional ℝ E]

theorem continuous_radiusAt (i : ℕ) : Continuous fun g : ZeroEmbedding E => radiusAt g i :=
  continuous_const.innerRadius (fun _ => Nat.cast_nonneg i)
    (ZeroEmbedding.toFamily E).continuous_uncurry.continuousOn

theorem radiusAt_lt [Nontrivial E] (g : ZeroEmbedding E) (i : ℕ) :
    radiusAt g i < radiusAt g (i + 1) :=
  innerRadius_lt_of_lt (Nat.cast_nonneg i) (by exact_mod_cast i.lt_succ_self)
    g.val.continuous.continuousOn g.property.1.injOn g.property.2

theorem monotone_radiusAt (g : ZeroEmbedding E) : Monotone (radiusAt g) := by
  cases subsingleton_or_nontrivial E
  · intro i j _
    simp only [radiusAt_def, innerRadius_def,
      sphere_eq_empty_of_subsingleton (x := (0 : E)) one_ne_zero, image_empty, le_refl]
  exact monotone_nat_of_le_succ fun i => (radiusAt_lt g i).le

theorem closedBall_radiusAt_subset (g : ZeroEmbedding E) (i : ℕ) :
    closedBall 0 (radiusAt g i) ⊆ g.val '' closedBall 0 i :=
  closedBall_innerRadius_subset (Nat.cast_nonneg i) g.val.continuous.continuousOn
    g.property.1.injOn g.property.2

theorem continuous_stretch : Continuous fun w : ZeroEmbedding E × ℝ => stretch w.1 w.2 := by
  simp only [stretch_def]
  exact (continuous_snd.max continuous_const).linearInterpolate
    (f := fun w : ZeroEmbedding E × ℝ => radiusAt w.1)
    fun n => (continuous_radiusAt n).comp continuous_fst

/-- The profile `stretch g` increases strictly on the nonnegative reals. -/
theorem stretch_lt_of_lt [Nontrivial E] (g : ZeroEmbedding E) {s s' : ℝ} (hs : 0 ≤ s)
    (h : s < s') : stretch g s < stretch g s' := by
  rw [stretch_def, stretch_def, max_eq_left hs, max_eq_left (hs.trans h.le)]
  exact (strictMono_nat_of_lt_succ (radiusAt_lt g)).linearInterpolate h

theorem monotone_stretch (g : ZeroEmbedding E) : Monotone (stretch g) := by
  intro s s' h
  cases subsingleton_or_nontrivial E
  · have h0 : radiusAt g = fun _ => 0 := funext fun i => by
      simp only [radiusAt_def, innerRadius_def,
        sphere_eq_empty_of_subsingleton (x := (0 : E)) one_ne_zero, image_empty, Real.sInf_empty]
    have h1 (x : ℝ) : linearInterpolate (fun _ : ℕ => (0 : ℝ)) x = 0 := by
      simp [linearInterpolate_def]
    rw [stretch_def, stretch_def, h0, h1, h1]
  exact (strictMono_nat_of_lt_succ (radiusAt_lt g)).linearInterpolate.monotone
    (max_le_max h le_rfl)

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

/-- The profiles interpolating, at time `t`, between the first `M` stages. -/
private def interpolate (g : ZeroEmbedding E) (t : ℝ) : ℕ → ℝ → ℝ
  | 0, s => stretch g s
  | M + 1, s => interpolate g t M s + dyadicRamp M t * (stage g (M + 1) s - stage g M s)

omit [FiniteDimensional ℝ E] in
private theorem interpolate_zero (g : ZeroEmbedding E) (t s : ℝ) :
    interpolate g t 0 s = stretch g s := (rfl)

omit [FiniteDimensional ℝ E] in
private theorem interpolate_succ (g : ZeroEmbedding E) (t : ℝ) (M : ℕ) (s : ℝ) :
    interpolate g t (M + 1) s =
      interpolate g t M s + dyadicRamp M t * (stage g (M + 1) s - stage g M s) := (rfl)

/-- The isotopy of profiles from `stretch g` at time `0` to, on the nonnegative reals, the identity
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
private theorem shrink_eq (g : ZeroEmbedding E) (t : ℝ) {s : ℝ} {M : ℕ} (h : s ≤ M) :
    shrink g t s = interpolate g t M s :=
  (interpolate_stable g t (Nat.le_ceil s) (Nat.ceil_le.mpr h)).symm

private theorem continuous_interpolate (M : ℕ) :
    Continuous fun w : ZeroEmbedding E × ℝ × ℝ => interpolate w.1 w.2.1 M w.2.2 := by
  have h2 : Continuous fun w : ZeroEmbedding E × ℝ × ℝ => (w.1, w.2.2) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  induction M with
  | zero =>
    simp only [interpolate_zero]
    exact continuous_stretch.comp h2
  | succ M ih =>
    simp only [interpolate_succ]
    exact ih.add (((continuous_dyadicRamp M).comp (continuous_fst.comp continuous_snd)).mul
      (((continuous_stage (M + 1)).comp h2).sub ((continuous_stage M).comp h2)))

theorem continuous_shrink :
    Continuous fun w : ZeroEmbedding E × ℝ × ℝ => shrink w.1 w.2.1 w.2.2 :=
  continuous_of_forall_le_eq continuous_interpolate (continuous_snd.comp continuous_snd)
    fun _ w hw => shrink_eq w.1 w.2.1 hw

private theorem interpolate_spec [Nontrivial E] (g : ZeroEmbedding E) (t : ℝ) {s s' : ℝ}
    (hs : 0 ≤ s) (h : s < s') (M : ℕ) :
    interpolate g t M s < interpolate g t M s' ∧
      dyadicRamp M t * (stage g M s' - stage g M s) ≤
        interpolate g t M s' - interpolate g t M s := by
  induction M with
  | zero =>
    rw [interpolate_zero, interpolate_zero, stage_zero g hs, stage_zero g (hs.trans h.le)]
    have h₁ := stretch_lt_of_lt g hs h
    exact ⟨h₁, mul_le_of_le_one_left (sub_nonneg.mpr h₁.le) (dyadicRamp_le_one _ _)⟩
  | succ M ih =>
    have hP' := stage_lt_of_lt g (M + 1) h
    have h₁ : dyadicRamp (M + 1) t * (stage g (M + 1) s' - stage g (M + 1) s) ≤
        dyadicRamp M t * (stage g (M + 1) s' - stage g (M + 1) s) :=
      mul_le_mul_of_nonneg_right (dyadicRamp_succ_le M t) (sub_nonneg.mpr hP'.le)
    have e : interpolate g t (M + 1) s' - interpolate g t (M + 1) s =
        (interpolate g t M s' - interpolate g t M s -
            dyadicRamp M t * (stage g M s' - stage g M s)) +
          dyadicRamp M t * (stage g (M + 1) s' - stage g (M + 1) s) := by
      simp only [interpolate_succ]
      ring
    refine ⟨?_, ?_⟩
    · rw [← sub_pos, e]
      rcases (dyadicRamp_nonneg M t).lt_or_eq with hpos | hzero
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ih.2) (mul_pos hpos (sub_pos.mpr hP'))
      · rw [← hzero, zero_mul, zero_mul, sub_zero, add_zero]
        exact sub_pos.mpr ih.1
    · rw [e]
      have := ih.2
      linarith

/-- The profiles `shrink g t` increase strictly on the nonnegative reals. -/
theorem shrink_lt_of_lt [Nontrivial E] (g : ZeroEmbedding E) (t : ℝ) {s s' : ℝ} (hs : 0 ≤ s)
    (h : s < s') : shrink g t s < shrink g t s' := by
  obtain ⟨M, hM⟩ := exists_nat_gt s'
  rw [shrink_eq g t (h.trans hM).le, shrink_eq g t hM.le]
  exact (interpolate_spec g t hs h M).1

omit [FiniteDimensional ℝ E] in
@[simp]
theorem shrink_zero_right (g : ZeroEmbedding E) (t : ℝ) : shrink g t 0 = 0 := by
  rw [shrink_eq g t (M := 0) (by simp), interpolate_zero, stretch_zero]

omit [FiniteDimensional ℝ E] in
/-- At time `0` the isotopy of profiles is `stretch g`. -/
@[simp]
theorem shrink_zero_left (g : ZeroEmbedding E) : shrink g 0 = stretch g := by
  funext s
  have h (M : ℕ) : interpolate g 0 M s = stretch g s := by
    induction M with
    | zero => exact interpolate_zero g 0 s
    | succ M ih => rw [interpolate_succ, ih, dyadicRamp_zero, zero_mul, add_zero]
  exact h _

omit [FiniteDimensional ℝ E] in
/-- At time `1` the isotopy of profiles is the identity on the nonnegative reals. -/
@[simp]
theorem shrink_one_left (g : ZeroEmbedding E) {s : ℝ} (hs : 0 ≤ s) : shrink g 1 s = s := by
  have h (M : ℕ) : interpolate g 1 M s = stage g M s := by
    induction M with
    | zero => rw [interpolate_zero, stage_zero g hs]
    | succ M ih =>
      have h1 : dyadicRamp M 1 = 1 := dyadicRamp_eq_one (by
        have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (M + 1) := by positivity
        linarith)
      rw [interpolate_succ, ih, h1, one_mul, add_sub_cancel]
  rw [shrink, h, stage_of_le g (Nat.le_ceil s)]

private theorem stretch_sub_le_interpolate (g : ZeroEmbedding E) (t : ℝ) {M : ℕ} {s : ℝ}
    (hs : 0 ≤ s) : stretch g s - radiusAt g M ≤ interpolate g t M s := by
  set L := stretch g s - radiusAt g M
  have key (k : ℕ) (hk : k ≤ M) : L ≤ interpolate g t k s ∧
      (1 - dyadicRamp k t) * L + dyadicRamp k t * stage g k s ≤ interpolate g t k s := by
    induction k with
    | zero =>
      have h0 : L ≤ stretch g s := by
        have := innerRadius_nonneg g.val M
        rw [← radiusAt_def] at this
        linarith
      refine ⟨by rwa [interpolate_zero], ?_⟩
      rw [interpolate_zero, stage_zero g hs]
      have := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (dyadicRamp_le_one 0 t))
      linear_combination this
    | succ k ih =>
      obtain ⟨-, h₃⟩ := ih (k.le_succ.trans hk)
      have hS' : L ≤ stage g (k + 1) s := stretch_sub_le_stage g hk hs
      have h₄ : (1 - dyadicRamp (k + 1) t) * L + dyadicRamp (k + 1) t * stage g (k + 1) s ≤
          interpolate g t (k + 1) s := by
        have : (dyadicRamp k t - dyadicRamp (k + 1) t) * L ≤
            (dyadicRamp k t - dyadicRamp (k + 1) t) * stage g (k + 1) s :=
          mul_le_mul_of_nonneg_left hS' (sub_nonneg.mpr (dyadicRamp_succ_le k t))
        rw [interpolate_succ]
        linear_combination h₃ + this
      refine ⟨le_trans ?_ h₄, h₄⟩
      have := mul_le_mul_of_nonneg_left hS' (dyadicRamp_nonneg (k + 1) t)
      linear_combination this
  exact (key M le_rfl).1

/-- Before the `M`-th ramp starts, the profile `shrink g t` is at least `stretch g` up to the
constant `radiusAt g M`. -/
theorem stretch_sub_radiusAt_le_shrink (g : ZeroEmbedding E) {t : ℝ} {M : ℕ}
    (ht : t ≤ 1 - (2 : ℝ)⁻¹ ^ M) (s : ℝ) : stretch g s - radiusAt g M ≤ shrink g t s := by
  rcases le_or_gt s 0 with hs0 | hs0
  · -- on the nonpositive reals both profiles vanish
    have h0 : stretch g s = 0 := by
      rw [stretch_def, max_eq_right hs0]
      simpa using linearInterpolate_natCast (radiusAt g) 0
    rw [shrink, Nat.ceil_eq_zero.mpr hs0, interpolate_zero, h0, zero_sub, neg_nonpos]
    exact radiusAt_def g M ▸ innerRadius_nonneg _ _
  have hs : 0 ≤ s := hs0.le
  have hstab : interpolate g t (max M ⌈s⌉₊) s = interpolate g t M s :=
    eq_of_dyadicRamp_eq_zero (u := fun k => interpolate g t k s)
      (fun k h0 => by rw [interpolate_succ, h0, zero_mul, add_zero]) ht (le_max_left _ _)
  rw [shrink_eq g t (M := max M ⌈s⌉₊)
    ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)), hstab]
  exact stretch_sub_le_interpolate g t hs

private theorem radialMap_stretch_injective (g : ZeroEmbedding E) :
    Injective (radialMap (E := E) (stretch g)) := by
  cases subsingleton_or_nontrivial E
  · exact injective_of_subsingleton _
  exact radialMap_injective (stretch_zero g) fun s hs _ _ h => stretch_lt_of_lt g hs h

variable (E) in
/-- The first family of the construction: `x` is sent radially to norm `stretch g ‖x‖`. -/
def initial : EmbeddingFamily E (ZeroEmbedding E) where
  toFun g := radialMap (stretch g)
  continuous_uncurry := continuous_snd.radialMap
    (continuous_stretch.comp (continuous_fst.prodMk continuous_snd.norm))
    fun w _ => stretch_zero w.1
  injective := radialMap_stretch_injective
  map_zero _ := radialMap_zero _

@[simp]
theorem initial_apply (g : ZeroEmbedding E) (x : E) : initial E g x = radialMap (stretch g) x :=
  (rfl)

/-- The first family maps the ball of integer radius `k` into `g` of that ball. -/
theorem initial_image_subset (g : ZeroEmbedding E) (k : ℕ) :
    initial E g '' closedBall 0 k ⊆ g.val '' closedBall 0 k := by
  refine Subset.trans ?_ (closedBall_radiusAt_subset g k)
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [initial_apply, norm_radialMap (stretch_zero g) (stretch_nonneg g _), ← stretch_natCast]
  exact monotone_stretch g hx

/-- The profile of a surjective embedding is unbounded. -/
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
  exact (closedBall_subset_image_iff (Nat.cast_nonneg m)
    g.val.continuous.continuousOn g.property.1.injOn g.property.2).mp
    (hm.trans (image_mono ball_subset_closedBall))

/-- The first family of a surjective embedding is surjective. -/
theorem surjective_initial (g : ZeroEmbedding E) (hg : Surjective g.val) :
    Surjective (initial E g) := by
  cases subsingleton_or_nontrivial E
  · exact fun y => ⟨y, Subsingleton.elim _ _⟩
  rw [funext (initial_apply g)]
  exact radialMap_surjective (stretch_zero g)
    (continuous_stretch.comp (Continuous.prodMk_right g)).continuousOn (exists_le_stretch g hg)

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
