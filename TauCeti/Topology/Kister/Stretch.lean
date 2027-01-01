/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Kister.Isotopy
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval

/-!
# The radial part of Kister's deformation

For a self-embedding `g` of a finite dimensional real normed space fixing `0`, the radii of the
largest balls inside the images of the balls of integer radius, interpolated linearly, give a
profile `stretch g`. The radial map with this profile maps the ball of radius `m` into `g` of that
ball, and it is isotopic to the identity through radial maps, continuously in `g`.

## Main definitions

* `TauCeti.Kister.ZeroEmbedding`: the self-embeddings fixing `0`.
* `TauCeti.Kister.stretch`, `TauCeti.Kister.shrink`: the profile and its isotopy to the identity.
* `TauCeti.Kister.initial`: the continuous family of radial maps with profile `stretch g`.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199, Theorem 1.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Function

namespace TauCeti.Kister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The self-embeddings of `E` fixing the origin, with the compact-open topology. A continuous
injective map between finite dimensional spaces of the same dimension is an open embedding
(`ZeroEmbedding.isOpenEmbedding`). -/
abbrev ZeroEmbedding (E : Type*) [NormedAddCommGroup E] : Type _ :=
  {g : C(E, E) // Injective g ∧ g 0 = 0}

namespace ZeroEmbedding

theorem isOpenEmbedding (g : ZeroEmbedding E) : IsOpenEmbedding g.val :=
  g.val.continuous.isOpenEmbedding_of_injective (E := E) (F := E) g.property.1 rfl

variable (E) in
/-- The tautological continuous family parametrised by all self-embeddings fixing the origin. -/
def toFamily : EmbeddingFamily E (ZeroEmbedding E) where
  toFun g x := g.val x
  continuous_uncurry := continuous_eval.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  injective g := g.property.1
  map_zero g := g.property.2

end ZeroEmbedding

/-- The ramp which is `0` up to time `1 - 2⁻ᵐ` and `1` from time `1 - 2⁻⁽ᵐ⁺¹⁾` on; the `m`-th
isotopy of the construction is run along it. -/
def step (m : ℕ) (t : ℝ) : ℝ := max 0 (min 1 ((t - (1 - (2 : ℝ)⁻¹ ^ m)) * 2 ^ (m + 1)))

theorem continuous_step (m : ℕ) : Continuous (step m) :=
  continuous_const.max (continuous_const.min
    ((continuous_id.sub continuous_const).mul continuous_const))

theorem step_nonneg (m : ℕ) (t : ℝ) : 0 ≤ step m t := le_max_left _ _

theorem step_le_one (m : ℕ) (t : ℝ) : step m t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem step_eq_zero {m : ℕ} {t : ℝ} (h : t ≤ 1 - (2 : ℝ)⁻¹ ^ m) : step m t = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem step_eq_one {m : ℕ} {t : ℝ} (h : 1 - (2 : ℝ)⁻¹ ^ (m + 1) ≤ t) : step m t = 1 := by
  have e : ((1 - (2 : ℝ)⁻¹ ^ (m + 1)) - (1 - (2 : ℝ)⁻¹ ^ m)) * 2 ^ (m + 1) = 1 := by
    have h2 : (2 : ℝ)⁻¹ ^ (m + 1) * 2 ^ (m + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    have h3 : (2 : ℝ)⁻¹ ^ m = 2 * (2 : ℝ)⁻¹ ^ (m + 1) := by
      rw [pow_succ]; ring
    rw [h3]
    linear_combination h2
  have h1 : 1 ≤ (t - (1 - (2 : ℝ)⁻¹ ^ m)) * 2 ^ (m + 1) := by
    rw [← e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [step, min_eq_left h1, max_eq_right zero_le_one]

theorem inv_two_pow_succ_le (m : ℕ) : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) m.le_succ

theorem step_antitone (m : ℕ) (t : ℝ) : step (m + 1) t ≤ step m t := by
  rcases le_total t (1 - (2 : ℝ)⁻¹ ^ (m + 1)) with h | h
  · rw [step_eq_zero h]; exact step_nonneg _ _
  · rw [step_eq_one h]; exact step_le_one _ _

theorem exists_le_one_sub {t : ℝ} (ht : t < 1) : ∃ M : ℕ, t ≤ 1 - (2 : ℝ)⁻¹ ^ M := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ht) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  exact ⟨M, by linarith⟩

variable [Nontrivial E]

/-- The inner radius of `g` on the ball of radius `i`. -/
def radiusAt (g : ZeroEmbedding E) (i : ℕ) : ℝ := innerRadius g.val i

omit [Nontrivial E] in
theorem continuous_radiusAt (i : ℕ) : Continuous fun g : ZeroEmbedding E => radiusAt g i :=
  continuous_innerRadius continuous_const (fun _ => Nat.cast_nonneg i)
    (ZeroEmbedding.toFamily E).continuous_uncurry.continuousOn

theorem radiusAt_lt (g : ZeroEmbedding E) (i : ℕ) : radiusAt g i < radiusAt g (i + 1) :=
  innerRadius_strictMono (Nat.cast_nonneg i) (by exact_mod_cast i.lt_succ_self)
    g.val.continuous.continuousOn
    g.property.1.injOn g.property.2

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem radiusAt_zero (g : ZeroEmbedding E) : radiusAt g 0 = 0 := by
  refine le_antisymm ?_ (innerRadius_nonneg _)
  have := innerRadius_le (k := g.val) (a := ((0 : ℕ) : ℝ)) (x := (0 : E)) (by simp)
  simpa [radiusAt, g.property.2] using this

omit [Nontrivial E] in
theorem monotone_radiusAt (g : ZeroEmbedding E) : Monotone (radiusAt g) := by
  cases subsingleton_or_nontrivial E
  · intro i j _
    simp [radiusAt, innerRadius, sphere_eq_empty_of_subsingleton one_ne_zero]
  exact monotone_nat_of_le_succ fun i => (radiusAt_lt g i).le

omit [Nontrivial E] in
theorem closedBall_radiusAt_subset (g : ZeroEmbedding E) (i : ℕ) :
    closedBall 0 (radiusAt g i) ⊆ g.val '' closedBall 0 i :=
  closedBall_innerRadius_subset (Nat.cast_nonneg i) g.val.continuous.continuousOn
    g.property.1.injOn g.property.2

/-- The contribution of the interval `[i, i + 1]` to `stretch g`. -/
def segment (g : ZeroEmbedding E) (i : ℕ) (s : ℝ) : ℝ :=
  (radiusAt g (i + 1) - radiusAt g i) * max 0 (min (s - i) 1)

/-- The piecewise linear function sending each `m : ℕ` to `radiusAt g m`. -/
def stretch (g : ZeroEmbedding E) (s : ℝ) : ℝ := ∑ i ∈ Finset.range ⌈s⌉₊, segment g i s

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem segment_eq_zero (g : ZeroEmbedding E) {i : ℕ} {s : ℝ} (h : s ≤ i) : segment g i s = 0 := by
  rw [segment, max_eq_left ((min_le_left _ _).trans (by linarith)), mul_zero]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem stretch_eq_sum (g : ZeroEmbedding E) {s : ℝ} {M : ℕ} (h : s ≤ M) :
    stretch g s = ∑ i ∈ Finset.range M, segment g i s := by
  refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.ceil_le.mpr h)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  exact segment_eq_zero g (Nat.ceil_le.mp hi)

omit [Nontrivial E] in
theorem continuous_stretch : Continuous fun w : ZeroEmbedding E × ℝ => stretch w.1 w.2 := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt w.2
  have hc : Continuous fun v : ZeroEmbedding E × ℝ => ∑ i ∈ Finset.range M, segment v.1 i v.2 :=
    continuous_finsetSum _ fun i _ =>
      (((continuous_radiusAt (i + 1)).comp continuous_fst).sub
        ((continuous_radiusAt i).comp continuous_fst)).mul
        (continuous_const.max ((continuous_snd.sub continuous_const).min continuous_const))
  refine hc.continuousAt.congr ?_
  filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hM] with v hv
  exact (stretch_eq_sum v.1 (le_of_lt hv)).symm

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem stretch_natCast (g : ZeroEmbedding E) (m : ℕ) : stretch g m = radiusAt g m := by
  rw [stretch_eq_sum g le_rfl]
  have : ∀ i ∈ Finset.range m, segment g i m = radiusAt g (i + 1) - radiusAt g i := by
    intro i hi
    have h : (i : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hi
    rw [segment, min_eq_right (by linarith), max_eq_right zero_le_one, mul_one]
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (radiusAt g), radiusAt_zero, sub_zero]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem stretch_zero (g : ZeroEmbedding E) : stretch g 0 = 0 := by
  simpa [radiusAt_zero] using stretch_natCast g 0

theorem stretch_strictMono (g : ZeroEmbedding E) {s s' : ℝ} (hs : 0 ≤ s) (h : s < s') :
    stretch g s < stretch g s' := by
  obtain ⟨M, hM⟩ := exists_nat_gt s'
  rw [stretch_eq_sum g (h.trans hM).le, stretch_eq_sum g hM.le]
  have hd : ∀ i : ℕ, 0 ≤ radiusAt g (i + 1) - radiusAt g i := fun i =>
    sub_nonneg.mpr (radiusAt_lt g i).le
  refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (min_le_min (by linarith) le_rfl)) (hd i)) ⟨⌊s⌋₊, ?_, ?_⟩
  · rw [Finset.mem_range]
    exact_mod_cast (Nat.floor_le hs).trans_lt (h.trans hM)
  · refine mul_lt_mul_of_pos_left ?_ (sub_pos.mpr (radiusAt_lt g _))
    have h₁ : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs
    have h₂ : s < ⌊s⌋₊ + 1 := Nat.lt_floor_add_one s
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))

omit [Nontrivial E] in
theorem stretch_nonneg (g : ZeroEmbedding E) (s : ℝ) : 0 ≤ stretch g s :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (monotone_radiusAt g i.le_succ)) (le_max_left _ _)

attribute [local irreducible] stretch radiusAt

/-- The profile after `m` steps: the identity up to `m`, then `stretch g` shifted to match. -/
def stage (g : ZeroEmbedding E) (m : ℕ) (s : ℝ) : ℝ :=
  min s m + (stretch g (max s m) - radiusAt g m)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem stage_zero (g : ZeroEmbedding E) {s : ℝ} (hs : 0 ≤ s) : stage g 0 s = stretch g s := by
  simp [stage, max_eq_left hs, min_eq_right hs, radiusAt_zero]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem stage_of_le (g : ZeroEmbedding E) {m : ℕ} {s : ℝ} (h : s ≤ m) : stage g m s = s := by
  rw [stage, min_eq_left h, max_eq_right h, stretch_natCast, sub_self, add_zero]

theorem stage_strictMono (g : ZeroEmbedding E) (m : ℕ) {s s' : ℝ} (hs : 0 ≤ s) (h : s < s') :
    stage g m s < stage g m s' := by
  rcases le_or_gt s' m with hm | hm
  · rwa [stage_of_le g (h.le.trans hm), stage_of_le g hm]
  · refine add_lt_add_of_le_of_lt (min_le_min h.le le_rfl) (sub_lt_sub_right ?_ _)
    refine stretch_strictMono g (le_max_of_le_left hs) ?_
    rw [max_eq_left hm.le]
    exact max_lt h hm

theorem stretch_sub_le_stage (g : ZeroEmbedding E) {m M : ℕ} (hm : m ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    stretch g s - radiusAt g M ≤ stage g m s := by
  have h₁ : stretch g s ≤ stretch g (max s m) := by
    rcases (le_max_left s (m : ℝ)).lt_or_eq with h | h
    · exact (stretch_strictMono g hs h).le
    · exact (congrArg (stretch g) h).le
  have h₂ := monotone_radiusAt g hm
  have h₃ : 0 ≤ min s (m : ℝ) := le_min hs (Nat.cast_nonneg m)
  rw [stage]
  linarith

omit [Nontrivial E] in
theorem continuous_stage (m : ℕ) : Continuous fun w : ZeroEmbedding E × ℝ => stage w.1 m w.2 :=
  (continuous_snd.min continuous_const).add
    ((continuous_stretch.comp (continuous_fst.prodMk (continuous_snd.max continuous_const))).sub
      ((continuous_radiusAt m).comp continuous_fst))

/-- The profiles interpolating, at time `t`, between the first `M` stages. -/
def interpolate (g : ZeroEmbedding E) (t : ℝ) : ℕ → ℝ → ℝ
  | 0, s => stretch g s
  | M + 1, s => interpolate g t M s + step M t * (stage g (M + 1) s - stage g M s)

/-- The isotopy of profiles from `stretch g` at time `0` to the identity at time `1`. -/
def shrink (g : ZeroEmbedding E) (t s : ℝ) : ℝ := interpolate g t ⌈s⌉₊ s

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem interpolate_stable (g : ZeroEmbedding E) (t : ℝ) {s : ℝ} {M M' : ℕ} (h : s ≤ M)
    (hM : M ≤ M') : interpolate g t M' s = interpolate g t M s := by
  induction M', hM using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h₁ : s ≤ (k : ℝ) := h.trans (by exact_mod_cast hk)
    have h₂ : s ≤ ((k + 1 : ℕ) : ℝ) := h₁.trans (by exact_mod_cast k.le_succ)
    rw [interpolate, ih, stage_of_le g h₁, stage_of_le g h₂, sub_self, mul_zero, add_zero]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem shrink_eq (g : ZeroEmbedding E) (t : ℝ) {s : ℝ} {M : ℕ} (h : s ≤ M) :
    shrink g t s = interpolate g t M s :=
  (interpolate_stable g t (Nat.le_ceil s) (Nat.ceil_le.mpr h)).symm

omit [Nontrivial E] in
theorem continuous_interpolate (M : ℕ) :
    Continuous fun w : ZeroEmbedding E × ℝ × ℝ => interpolate w.1 w.2.1 M w.2.2 := by
  have h2 : Continuous fun w : ZeroEmbedding E × ℝ × ℝ => (w.1, w.2.2) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  induction M with
  | zero =>
    simp only [interpolate]
    exact continuous_stretch.comp h2
  | succ M ih =>
    simp only [interpolate]
    exact ih.add (((continuous_step M).comp (continuous_fst.comp continuous_snd)).mul
      (((continuous_stage (M + 1)).comp h2).sub ((continuous_stage M).comp h2)))

omit [Nontrivial E] in
theorem continuous_shrink :
    Continuous fun w : ZeroEmbedding E × ℝ × ℝ => shrink w.1 w.2.1 w.2.2 := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt w.2.2
  refine (continuous_interpolate M).continuousAt.congr ?_
  filter_upwards [(isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).mem_nhds hM]
    with v hv
  exact (shrink_eq v.1 v.2.1 (le_of_lt hv)).symm

theorem interpolate_spec (g : ZeroEmbedding E) (t : ℝ) {s s' : ℝ} (hs : 0 ≤ s) (h : s < s')
    (M : ℕ) :
    interpolate g t M s < interpolate g t M s' ∧
      step M t * (stage g M s' - stage g M s) ≤ interpolate g t M s' - interpolate g t M s := by
  induction M with
  | zero =>
    rw [stage_zero g hs, stage_zero g (hs.trans h.le)]
    have h₁ := stretch_strictMono g hs h
    exact ⟨h₁, mul_le_of_le_one_left (sub_nonneg.mpr h₁.le) (step_le_one _ _)⟩
  | succ M ih =>
    have hP' := stage_strictMono g (M + 1) hs h
    have h₁ : step (M + 1) t * (stage g (M + 1) s' - stage g (M + 1) s) ≤
        step M t * (stage g (M + 1) s' - stage g (M + 1) s) :=
      mul_le_mul_of_nonneg_right (step_antitone M t) (sub_nonneg.mpr hP'.le)
    have e : interpolate g t (M + 1) s' - interpolate g t (M + 1) s =
        (interpolate g t M s' - interpolate g t M s - step M t * (stage g M s' - stage g M s)) +
          step M t * (stage g (M + 1) s' - stage g (M + 1) s) := by
      simp only [interpolate]; ring
    refine ⟨?_, ?_⟩
    · rw [← sub_pos, e]
      rcases (step_nonneg M t).lt_or_eq with hpos | hzero
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ih.2)
          (mul_pos hpos (sub_pos.mpr hP'))
      · rw [← hzero, zero_mul, zero_mul, sub_zero, add_zero]
        exact sub_pos.mpr ih.1
    · rw [e]
      have := ih.2
      linarith

theorem shrink_strictMono (g : ZeroEmbedding E) (t : ℝ) {s s' : ℝ} (hs : 0 ≤ s) (h : s < s') :
    shrink g t s < shrink g t s' := by
  obtain ⟨M, hM⟩ := exists_nat_gt s'
  rw [shrink_eq g t (h.trans hM).le, shrink_eq g t hM.le]
  exact (interpolate_spec g t hs h M).1

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem shrink_zero_right (g : ZeroEmbedding E) (t : ℝ) : shrink g t 0 = 0 := by
  rw [shrink_eq g t (M := 0) (by simp)]
  exact stretch_zero g

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem interpolate_at_zero (g : ZeroEmbedding E) {s : ℝ} (M : ℕ) :
    interpolate g 0 M s = stretch g s := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have h : step M 0 = 0 := step_eq_zero (by
      have : (2 : ℝ)⁻¹ ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith)
    rw [interpolate, ih, h, zero_mul, add_zero]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem interpolate_at_one (g : ZeroEmbedding E) {s : ℝ} (hs : 0 ≤ s) (M : ℕ) :
    interpolate g 1 M s = stage g M s := by
  induction M with
  | zero => exact (stage_zero g hs).symm
  | succ M ih =>
    have h : step M 1 = 1 := step_eq_one (by
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (M + 1) := by positivity
      linarith)
    rw [interpolate, ih, h, one_mul, add_sub_cancel]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem shrink_at_one (g : ZeroEmbedding E) {s : ℝ} (hs : 0 ≤ s) : shrink g 1 s = s := by
  rw [shrink, interpolate_at_one g hs, stage_of_le g (Nat.le_ceil s)]

theorem stretch_sub_le_interpolate (g : ZeroEmbedding E) (t : ℝ) {M : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    stretch g s - radiusAt g M ≤ interpolate g t M s := by
  have key : ∀ k ≤ M, stretch g s - radiusAt g M ≤ interpolate g t k s ∧
      (1 - step k t) * (stretch g s - radiusAt g M) +
        step k t * stage g k s ≤ interpolate g t k s := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : stretch g s - radiusAt g M ≤ stretch g s := by
        have := monotone_radiusAt g (Nat.zero_le M)
        rw [radiusAt_zero] at this
        linarith
      refine ⟨h0, ?_⟩
      rw [stage_zero g hs]
      change _ ≤ stretch g s
      have := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (step_le_one 0 t))
      linear_combination this
    | succ k ih =>
      intro hk
      obtain ⟨-, h₃⟩ := ih (k.le_succ.trans hk)
      have hS := stretch_sub_le_stage g (k.le_succ.trans hk) hs
      have hS' := stretch_sub_le_stage g hk hs
      set L := stretch g s - radiusAt g M
      have hanti := step_antitone k t
      have h₄ : (1 - step (k + 1) t) * L + step (k + 1) t * stage g (k + 1) s ≤
          interpolate g t (k + 1) s := by
        have e : interpolate g t (k + 1) s =
            interpolate g t k s + step k t * (stage g (k + 1) s - stage g k s) := rfl
        have : (step k t - step (k + 1) t) * L ≤
            (step k t - step (k + 1) t) * stage g (k + 1) s :=
          mul_le_mul_of_nonneg_left hS' (sub_nonneg.mpr hanti)
        rw [e]
        linear_combination h₃ + this
      have h₅ : L ≤ interpolate g t (k + 1) s := by
        refine le_trans ?_ h₄
        have := mul_le_mul_of_nonneg_left hS' (step_nonneg (k + 1) t)
        linear_combination this
      exact ⟨h₅, h₄⟩
  exact (key M le_rfl).1

/-- The radial map with profile `stretch g`. -/
def radialFamily (g : ZeroEmbedding E) (x : E) : E := radial (stretch g) x

variable (E) in
/-- The first family of the construction: `x` is sent radially to norm `stretch g ‖x‖`. -/
def initial : EmbeddingFamily E (ZeroEmbedding E) where
  toFun := radialFamily
  continuous_uncurry := by
    have hρ : Continuous fun w : (ZeroEmbedding E × E) × ℝ => stretch w.1.1 w.2 := by
      have h : Continuous fun w : (ZeroEmbedding E × E) × ℝ => (w.1.1, w.2) :=
        (continuous_fst.comp continuous_fst).prodMk continuous_snd
      exact continuous_stretch.comp h
    simp only [radialFamily]
    exact continuous_radial (Q := ZeroEmbedding E × E) (ρ := fun w => stretch w.1) hρ
      (fun w => stretch_zero _) continuous_snd
  injective g := injective_radial (stretch_zero g) fun _ _ => stretch_strictMono g
  map_zero g := by simp [radialFamily, radial]

theorem initial_image_subset (g : ZeroEmbedding E) (k : ℕ) :
    initial E g '' closedBall 0 k ⊆ g.val '' closedBall 0 k := by
  refine Subset.trans ?_ (closedBall_radiusAt_subset g k)
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  change ‖radial (stretch g) x‖ ≤ _
  rw [norm_radial (stretch_zero g) fun s _ => stretch_nonneg g s, ← stretch_natCast]
  rcases hx.lt_or_eq with h | h
  · exact (stretch_strictMono g (norm_nonneg _) h).le
  · rw [h]

end TauCeti.Kister
