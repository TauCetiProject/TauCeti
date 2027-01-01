/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Kister.Stretch

/-!
# Kister's theorem on self-embeddings of Euclidean space

The self-embeddings of a finite dimensional real normed space `E` which fix `0`, with the
compact-open topology, deform into the homeomorphisms fixing `0`, keeping homeomorphisms
surjective throughout. Starting from the radial family `initial E g`, which maps the ball of each
integer radius `m` into `g` of that ball, the isotopy lemma is applied inductively to enlarge the
image until it agrees with that of `g`; the isotopies stabilise on every bounded set. This is the
main ingredient of Kister's theorem that a topological microbundle contains a fibre bundle.

## Main results

* `TauCeti.Kister.exists_deformation`: the deformation of embeddings into homeomorphisms.
* `TauCeti.Kister.exists_extension`: every embedding agrees near `0` with a homeomorphism
  depending continuously on the embedding.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199, Theorem 1.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Function

namespace TauCeti.Kister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section

variable [Nontrivial E]

attribute [local irreducible] stretch radiusAt

/-- The invariant of the construction: after `m` steps the family still maps the ball of radius
`k > m` into the image of that ball under `g`. -/
private def Good (m : ℕ) (A : EmbeddingFamily E (ZeroEmbedding E)) : Prop :=
  ∀ g : ZeroEmbedding E, ∀ k : ℕ, m + 1 ≤ k → A g '' closedBall 0 k ⊆ g.val '' closedBall 0 k

omit [Nontrivial E] in
private theorem Good.range_subset {m : ℕ} {A : EmbeddingFamily E (ZeroEmbedding E)} (hA : Good m A)
    (g : ZeroEmbedding E) : range (A g) ⊆ range (ZeroEmbedding.toFamily E g) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (max ‖x‖ (m + 1))
  have h₁ : m + 1 ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  obtain ⟨z, -, hz⟩ := hA g k h₁ ⟨x, mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hk), rfl⟩
  exact ⟨z, hz⟩

omit [Nontrivial E] in
private theorem exists_next (m : ℕ) (A : EmbeddingFamily E (ZeroEmbedding E)) (hA : Good m A)
    (hm : ∀ g : ZeroEmbedding E,
      A g '' closedBall 0 (m + 1 : ℕ) ⊆ g.val '' closedBall 0 (m + 1 : ℕ)) :
    ∃ φ : ZeroEmbedding E → ℝ → E ≃ₜ E,
      Continuous (fun w : ZeroEmbedding E × ℝ × E => φ w.1 w.2.1 w.2.2) ∧
      (∀ g, φ g 0 = Homeomorph.refl E) ∧
      (∀ g : ZeroEmbedding E, g.val '' closedBall 0 (m + 1 : ℕ) ⊆
        φ g 1 '' (A g '' closedBall 0 (m + 1 : ℕ))) ∧
      (∀ (g : ZeroEmbedding E) t, ∀ y ∉ g.val '' closedBall 0 (m + 2 : ℕ), φ g t y = y) ∧
      ∀ (g : ZeroEmbedding E) t, ∀ y ∈ A g '' closedBall 0 (m : ℕ), φ g t y = y :=
  exists_isotopy (ZeroEmbedding.toFamily E) A hA.range_subset (a := (m : ℕ)) (b := (m + 1 : ℕ))
    (c := (m + 1 : ℕ)) (d := (m + 2 : ℕ)) (Nat.cast_nonneg m)
    (by exact_mod_cast m.lt_succ_self) (by exact_mod_cast (m + 1).lt_succ_self) hm

variable (E) in
/-- The data after `m` steps of the construction. -/
private structure Stage (m : ℕ) where
  /-- the family obtained so far -/
  family : EmbeddingFamily E (ZeroEmbedding E)
  /-- it satisfies the invariant -/
  good : Good m family

omit [Nontrivial E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem Stage.image_subset {m : ℕ} (S : Stage E m) (g : ZeroEmbedding E) :
    S.family g '' closedBall 0 (m + 1 : ℕ) ⊆ g.val '' closedBall 0 (m + 1 : ℕ) :=
  S.good g _ le_rfl

/-- The isotopy used in step `m`, chosen by `exists_next`. -/
private def Stage.isotopy {m : ℕ} (S : Stage E m) : ZeroEmbedding E → ℝ → E ≃ₜ E :=
  (exists_next m S.family S.good S.image_subset).choose

omit [Nontrivial E] in
private theorem Stage.isotopy_spec {m : ℕ} (S : Stage E m) :
    Continuous (fun w : ZeroEmbedding E × ℝ × E => S.isotopy w.1 w.2.1 w.2.2) ∧
      (∀ g, S.isotopy g 0 = Homeomorph.refl E) ∧
      (∀ g : ZeroEmbedding E, g.val '' closedBall 0 (m + 1 : ℕ) ⊆
        S.isotopy g 1 '' (S.family g '' closedBall 0 (m + 1 : ℕ))) ∧
      (∀ (g : ZeroEmbedding E) t, ∀ y ∉ g.val '' closedBall 0 (m + 2 : ℕ), S.isotopy g t y = y) ∧
      ∀ (g : ZeroEmbedding E) t, ∀ y ∈ S.family g '' closedBall 0 (m : ℕ), S.isotopy g t y = y :=
  (exists_next m S.family S.good S.image_subset).choose_spec

omit [Nontrivial E] in
private theorem Stage.continuous_isotopy {m : ℕ} (S : Stage E m) :
    Continuous fun w : ZeroEmbedding E × ℝ × E => S.isotopy w.1 w.2.1 w.2.2 :=
  S.isotopy_spec.1

omit [Nontrivial E] in
private theorem Stage.isotopy_zero_apply {m : ℕ} (S : Stage E m) (g : ZeroEmbedding E) (x : E) :
    S.isotopy g 0 x = x := by
  rw [S.isotopy_spec.2.1 g, Homeomorph.refl_apply, id_eq]

omit [Nontrivial E] in
private theorem Stage.fix_zero {m : ℕ} (S : Stage E m) (g : ZeroEmbedding E) (t : ℝ) :
    S.isotopy g t 0 = 0 :=
  S.isotopy_spec.2.2.2.2 g t 0 ⟨0, mem_closedBall_self (Nat.cast_nonneg m), S.family.map_zero g⟩

/-- One step of the construction: compose with the time-one map of the isotopy. -/
private def Stage.next {m : ℕ} (S : Stage E m) : Stage E (m + 1) where
  family :=
    { toFun := fun g x => S.isotopy g 1 (S.family g x)
      continuous_uncurry := S.continuous_isotopy.comp
        (continuous_fst.prodMk (continuous_const.prodMk S.family.continuous_uncurry))
      injective := fun g => (S.isotopy g 1).injective.comp (S.family.injective g)
      map_zero := fun g => by rw [S.family.map_zero, S.fix_zero] }
  good g k hk := by
    rintro _ ⟨x, hx, rfl⟩
    refine (S.isotopy g 1).toEquiv.mapsTo_of_forall_notMem_apply_eq (S.isotopy_spec.2.2.2.1 g 1)
      (image_mono (closedBall_subset_closedBall (by exact_mod_cast hk))) ?_
    exact S.good g k (by omega) ⟨x, hx, rfl⟩

variable (E) in
/-- The sequence of families of the construction, starting from `initial E`. -/
private def stages : (m : ℕ) → Stage E m
  | 0 => ⟨initial E, fun g k _ => initial_image_subset g k⟩
  | m + 1 => (stages m).next

/-- The family at time `t` after `M` steps, each isotopy run along its ramp. -/
private def moving (g : ZeroEmbedding E) (t : ℝ) : ℕ → E → E
  | 0, x => initial E g x
  | M + 1, x => (stages E M).isotopy g (step M t) (moving g t M x)

private theorem moving_of_le (g : ZeroEmbedding E) {t : ℝ} {M : ℕ} (h : 1 - (2 : ℝ)⁻¹ ^ M ≤ t)
    (x : E) : moving g t M x = (stages E M).family g x := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have h' : 1 - (2 : ℝ)⁻¹ ^ M ≤ t := le_trans (by
      have := inv_two_pow_succ_le M
      linarith) h
    rw [moving, ih h', step_eq_one h]
    rfl

private theorem stages_stable (g : ZeroEmbedding E) {x : E} {M : ℕ} (h : ‖x‖ ≤ M) (t : ℝ) :
    (stages E M).isotopy g t ((stages E M).family g x) = (stages E M).family g x :=
  (stages E M).isotopy_spec.2.2.2.2 g t _ ⟨x, mem_closedBall_zero_iff.mpr h, rfl⟩

private theorem moving_stable (g : ZeroEmbedding E) (t : ℝ) {x : E} {M M' : ℕ} (h : ‖x‖ ≤ M)
    (hM : M ≤ M') : moving g t M' x = moving g t M x := by
  induction M', hM using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hk' : ‖x‖ ≤ (k : ℝ) := h.trans (by exact_mod_cast hk)
    rcases le_total t (1 - (2 : ℝ)⁻¹ ^ k) with ht | ht
    · rw [moving, step_eq_zero ht, (stages E k).isotopy_zero_apply, ih]
    · rw [moving, ← ih, moving_of_le g ht, stages_stable g hk']

/-- The limit of the construction: an isotopy from `initial E g` to an embedding with the same
image as `g`. -/
private def alpha (g : ZeroEmbedding E) (t : ℝ) (x : E) : E := moving g t ⌈‖x‖⌉₊ x

private theorem alpha_eq (g : ZeroEmbedding E) (t : ℝ) {x : E} {M : ℕ} (h : ‖x‖ ≤ M) :
    alpha g t x = moving g t M x :=
  (moving_stable g t (Nat.le_ceil _) (Nat.ceil_le.mpr h)).symm

private theorem continuous_moving (M : ℕ) :
    Continuous fun w : ZeroEmbedding E × ℝ × E => moving w.1 w.2.1 M w.2.2 := by
  induction M with
  | zero =>
    exact (initial E).continuous_uncurry.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  | succ M ih =>
    exact (stages E M).continuous_isotopy.comp (continuous_fst.prodMk
      (((continuous_step M).comp (continuous_fst.comp continuous_snd)).prodMk ih))

private theorem continuous_alpha :
    Continuous fun w : ZeroEmbedding E × ℝ × E => alpha w.1 w.2.1 w.2.2 := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt ‖w.2.2‖
  refine (continuous_moving M).continuousAt.congr ?_
  filter_upwards [(isOpen_lt (continuous_snd.comp continuous_snd).norm
    continuous_const).mem_nhds hM] with v hv
  exact (alpha_eq v.1 v.2.1 (le_of_lt hv)).symm

private theorem moving_injective (g : ZeroEmbedding E) (t : ℝ) (M : ℕ) :
    Injective (moving g t M) := by
  induction M with
  | zero => exact (initial E).injective g
  | succ M ih => exact ((stages E M).isotopy g _).injective.comp ih

private theorem injective_alpha (g : ZeroEmbedding E) (t : ℝ) : Injective (alpha g t) := by
  intro x y h
  obtain ⟨M, hM⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
  rw [alpha_eq g t ((le_max_left _ _).trans hM), alpha_eq g t ((le_max_right _ _).trans hM)] at h
  exact moving_injective g t M h

private theorem alpha_zero_right (g : ZeroEmbedding E) (t : ℝ) : alpha g t 0 = 0 := by
  rw [alpha_eq g t (M := 0) (by simp)]
  exact (initial E).map_zero g

private theorem moving_at_zero (g : ZeroEmbedding E) (M : ℕ) (x : E) :
    moving g 0 M x = initial E g x := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have h : step M 0 = 0 := step_eq_zero (by
      have : (2 : ℝ)⁻¹ ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith)
    rw [moving, ih, h, (stages E M).isotopy_zero_apply]

private theorem alpha_one_eq (g : ZeroEmbedding E) {x : E} {M : ℕ} (h : ‖x‖ ≤ M) :
    alpha g 1 x = (stages E M).family g x := by
  rw [alpha_eq g 1 h, moving_of_le g]
  have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ M := by positivity
  linarith

private theorem range_alpha_one (g : ZeroEmbedding E) : range (alpha g 1) = range g.val := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨M, hM⟩ := exists_nat_ge ‖x‖
    rw [alpha_one_eq g hM]
    exact (stages E M).good.range_subset g (mem_range_self x)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
    have hz : g.val z ∈ g.val '' closedBall 0 (m + 1 : ℕ) :=
      ⟨z, mem_closedBall_zero_iff.mpr (hm.trans (by exact_mod_cast m.le_succ)), rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := (stages E m).isotopy_spec.2.2.1 g hz
    refine ⟨x, ?_⟩
    rw [alpha_one_eq g (mem_closedBall_zero_iff.mp hx)]
    exact h

/-- The radial family of a surjective embedding is surjective. -/
private theorem surjective_initial (g : ZeroEmbedding E) (hg : Surjective g.val) :
    Surjective (initial E g) := by
  refine surjective_radial (stretch_zero g) (continuous_stretch.comp
    (Continuous.prodMk_right g)) fun R => ?_
  have hK : IsCompact (closedBall (0 : E) (max R 0)) := isCompact_closedBall _ _
  have ho : IsOpenMap g.val := (ZeroEmbedding.toFamily E).isOpenMap g
  obtain ⟨m, hm⟩ := hK.elim_directed_cover (fun m : ℕ => g.val '' ball 0 m)
      (fun m => ho _ isOpen_ball)
    (fun y _ => by
      obtain ⟨x, rfl⟩ := hg y
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.mpr ⟨m, x, mem_ball_zero_iff.mpr hm, rfl⟩)
    (Monotone.directed_le fun a b hab =>
      image_mono (ball_subset_ball (by exact_mod_cast hab)))
  refine ⟨m, Nat.cast_nonneg m, (le_max_left R 0).trans ?_⟩
  rw [stretch_natCast]
  delta radiusAt
  exact (closedBall_subset_image_iff (Nat.cast_nonneg m)
    g.val.continuous.continuousOn g.property.1.injOn g.property.2).mp
    (hm.trans (image_mono ball_subset_closedBall))
private theorem surjective_alpha (g : ZeroEmbedding E) (hg : Surjective g.val) {t : ℝ}
    (ht : t ≤ 1) :
    Surjective (alpha g t) := by
  rcases ht.lt_or_eq with h | rfl
  swap
  · rw [← range_eq_univ, range_alpha_one, range_eq_univ]
    exact hg
  have hinit := surjective_initial g hg
  have hmoving : ∀ M, Surjective (moving g t M) := by
    intro M
    induction M with
    | zero => exact hinit
    | succ M ih => exact ((stages E M).isotopy g _).surjective.comp ih
  obtain ⟨M, hM⟩ := exists_le_one_sub h
  intro y
  obtain ⟨x, hx⟩ := hmoving M y
  obtain ⟨M', hM'⟩ := exists_nat_ge ‖x‖
  refine ⟨x, ?_⟩
  rw [alpha_eq g t (M := max M M') (hM'.trans (by exact_mod_cast le_max_right _ _)), ← hx]
  have key : ∀ k, M ≤ k → moving g t k x = moving g t M x := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have h0 : step k t = 0 := step_eq_zero (hM.trans (by
        have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        linarith))
      rw [moving, h0, (stages E k).isotopy_zero_apply, ih]
  exact key _ (le_max_left _ _)

/-- The radial isotopy from `initial E g` to the identity. -/
private def beta (g : ZeroEmbedding E) (t : ℝ) (x : E) : E := radial (shrink g t) x

omit [Nontrivial E] in
private theorem continuous_beta :
    Continuous fun w : ZeroEmbedding E × ℝ × E => beta w.1 w.2.1 w.2.2 :=
  continuous_radial (Q := ZeroEmbedding E × ℝ × E) (ρ := fun w => shrink w.1 w.2.1)
    (continuous_shrink.comp ((continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk continuous_snd)))
    (fun _ => shrink_zero_right _ _) (continuous_snd.comp continuous_snd)

private theorem injective_beta (g : ZeroEmbedding E) (t : ℝ) : Injective (beta g t) :=
  injective_radial (shrink_zero_right g t) fun _ _ => shrink_strictMono g t

private theorem beta_at_zero (g : ZeroEmbedding E) (x : E) : beta g 0 x = initial E g x := by
  have h : shrink g 0 = stretch g := funext fun s => interpolate_at_zero g _
  rw [beta, h]; rfl

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem beta_at_one (g : ZeroEmbedding E) (x : E) : beta g 1 x = x :=
  radial_of_eq (shrink_at_one g (norm_nonneg x))

private theorem surjective_beta (g : ZeroEmbedding E) (hg : Surjective g.val) {t : ℝ} (ht : t ≤ 1) :
    Surjective (beta g t) := by
  rcases ht.lt_or_eq with h | rfl
  swap
  · exact fun y => ⟨y, beta_at_one g y⟩
  refine surjective_radial (shrink_zero_right g t) (continuous_shrink.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))) fun R => ?_
  obtain ⟨M, hM⟩ := exists_le_one_sub h
  have hs := surjective_initial g hg
  obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (x := (0 : E)).mpr
    (le_max_right (R + radiusAt g M) 0)
  obtain ⟨x, hx⟩ := hs u
  have hR : R + radiusAt g M ≤ stretch g ‖x‖ := by
    have hn : ‖initial E g x‖ = stretch g ‖x‖ :=
      norm_radial (stretch_zero g) (fun s _ => stretch_nonneg g s) x
    rw [← hn, hx, mem_sphere_zero_iff_norm.mp hu]
    exact le_max_left _ _
  have heq : shrink g t ‖x‖ = interpolate g t (max M ⌈‖x‖⌉₊) ‖x‖ :=
    shrink_eq g t ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _))
  have hstab : ∀ k, M ≤ k → interpolate g t k ‖x‖ = interpolate g t M ‖x‖ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have h0 : step k t = 0 := step_eq_zero (hM.trans (by
        have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        linarith))
      rw [interpolate, h0, zero_mul, add_zero, ih]
  refine ⟨‖x‖, norm_nonneg _, ?_⟩
  rw [heq, hstab _ (le_max_left _ _)]
  have := stretch_sub_le_interpolate g t (M := M) (norm_nonneg x)
  linarith

/-- The limit family `alpha g 1`. -/
private def final : EmbeddingFamily E (ZeroEmbedding E) :=
  ⟨fun g x => alpha g 1 x, continuous_alpha.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
    fun g => injective_alpha g 1, fun g => alpha_zero_right g 1⟩

/-- `g` read in the coordinates of `alpha g 1`, which has the same image. -/
private def reparam (g : ZeroEmbedding E) (x : E) : E := final.inv g (g.val x)

private theorem mem_range_final (g : ZeroEmbedding E) (x : E) : g.val x ∈ range (final g) := by
  change g.val x ∈ range (alpha g 1)
  rw [range_alpha_one]
  exact mem_range_self x

private theorem alpha_reparam (g : ZeroEmbedding E) (x : E) : alpha g 1 (reparam g x) = g.val x :=
  final.apply_inv (mem_range_final g x)

private theorem continuous_reparam :
    Continuous fun w : ZeroEmbedding E × E => reparam w.1 w.2 :=
  final.continuousOn_inv.comp_continuous
    (continuous_fst.prodMk (ZeroEmbedding.toFamily E).continuous_uncurry)
    fun w => mem_range_final w.1 w.2

private theorem reparam_zero (g : ZeroEmbedding E) : reparam g 0 = 0 := by
  change final.inv g (g.val 0) = 0
  rw [g.property.2, final.inv_zero]

private theorem bijective_reparam (g : ZeroEmbedding E) : Bijective (reparam g) := by
  refine ⟨fun x y h => g.property.1 ?_, fun y => ?_⟩
  · rw [← alpha_reparam, ← alpha_reparam, h]
  have : alpha g 1 y ∈ range g.val := range_alpha_one g ▸ mem_range_self y
  obtain ⟨x, hx⟩ := this
  exact ⟨x, injective_alpha g 1 (by rw [alpha_reparam, hx])⟩

/-- The deformation of `g`: first run `alpha` backwards from time `1` to time `0`, then `beta`
from `0` to `1`, both precomposed with `reparam g`. -/
private def deform (g : ZeroEmbedding E) (t : ℝ) (x : E) : E :=
  if t ≤ 1 / 2 then alpha g (1 - 2 * t) (reparam g x) else beta g (2 * t - 1) (reparam g x)

private theorem continuous_deform :
    Continuous fun w : (ZeroEmbedding E × unitInterval) × E => deform w.1.1 w.1.2 w.2 := by
  have ht : Continuous fun w : (ZeroEmbedding E × unitInterval) × E => (w.1.2 : ℝ) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
  have hg : Continuous fun w : (ZeroEmbedding E × unitInterval) × E => w.1.1 :=
    continuous_fst.comp continuous_fst
  have hk : Continuous fun w : (ZeroEmbedding E × unitInterval) × E => reparam w.1.1 w.2 :=
    continuous_reparam.comp (hg.prodMk continuous_snd)
  refine Continuous.if_le
    (continuous_alpha.comp (hg.prodMk ((continuous_const.sub (ht.const_mul 2)).prodMk hk)))
    (continuous_beta.comp (hg.prodMk (((ht.const_mul 2).sub continuous_const).prodMk hk)))
    ht continuous_const fun w hw => ?_
  have h₁ : (1 : ℝ) - 2 * (w.1.2 : ℝ) = 0 := by rw [hw]; norm_num
  have h₂ : (2 : ℝ) * (w.1.2 : ℝ) - 1 = 0 := by rw [hw]; norm_num
  rw [h₁, h₂, beta_at_zero]
  exact moving_at_zero _ _ _

private theorem injective_deform (g : ZeroEmbedding E) (t : ℝ) : Injective (deform g t) := by
  intro x y h
  simp only [deform] at h
  split_ifs at h
  exacts [(bijective_reparam g).1 (injective_alpha g _ h),
    (bijective_reparam g).1 (injective_beta g _ h)]

private theorem deform_apply_zero (g : ZeroEmbedding E) (t : ℝ) : deform g t 0 = 0 := by
  simp only [deform, reparam_zero]
  split_ifs
  exacts [alpha_zero_right _ _, by simp [beta, radial]]

private theorem deform_zero (g : ZeroEmbedding E) (x : E) : deform g 0 x = g.val x := by
  rw [deform, ite_eq_left (by norm_num), mul_zero, sub_zero, alpha_reparam]

private theorem surjective_deform_one (g : ZeroEmbedding E) : Surjective (deform g 1) := by
  intro y
  obtain ⟨x, hx⟩ := (bijective_reparam g).2 y
  refine ⟨x, ?_⟩
  rw [deform, ite_eq_right (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, beta_at_one, hx]

private theorem surjective_deform (g : ZeroEmbedding E) (hg : Surjective g.val) {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : Surjective (deform g t) := by
  intro y
  by_cases h : t ≤ 1 / 2
  · obtain ⟨z, hz⟩ := surjective_alpha g hg (t := 1 - 2 * t) (by linarith) y
    obtain ⟨x, hx⟩ := (bijective_reparam g).2 z
    exact ⟨x, by rw [deform, ite_eq_left h, hx, hz]⟩
  · obtain ⟨z, hz⟩ := surjective_beta g hg (t := 2 * t - 1) (by linarith) y
    obtain ⟨x, hx⟩ := (bijective_reparam g).2 z
    exact ⟨x, by rw [deform, ite_eq_right h, hx, hz]⟩

end

variable (E) in
/-- **Kister's theorem.** The self-embeddings of a finite dimensional real normed space fixing the
origin, with the compact-open topology, deform into the surjective ones: there is a homotopy `F`
from the identity whose end takes values in the surjective embeddings, that is, in the
homeomorphisms fixing `0`, and which keeps surjective embeddings surjective at all times. -/
theorem exists_deformation :
    ∃ F : C(ZeroEmbedding E × unitInterval, ZeroEmbedding E),
      (∀ g, F (g, 0) = g) ∧ (∀ g, Surjective (F (g, 1)).val) ∧
        ∀ g t, Surjective g.val → Surjective (F (g, t)).val := by
  cases subsingleton_or_nontrivial E
  · exact ⟨ContinuousMap.fst, fun _ => rfl, fun g y => ⟨y, Subsingleton.elim _ _⟩,
      fun _ _ h => h⟩
  let F : C(ZeroEmbedding E × unitInterval, ZeroEmbedding E) :=
    ⟨fun w => ⟨⟨deform w.1 w.2, continuous_deform.comp (Continuous.prodMk_right w)⟩,
        injective_deform _ _, deform_apply_zero _ _⟩,
      (ContinuousMap.curry ⟨fun w : (ZeroEmbedding E × unitInterval) × E =>
        deform w.1.1 w.1.2 w.2, continuous_deform⟩).continuous.subtype_mk _⟩
  exact ⟨F, fun g => Subtype.ext (ContinuousMap.ext fun x => deform_zero g x),
    fun g => surjective_deform_one g,
    fun g t hg => surjective_deform g hg t.property.1 t.property.2⟩

omit [FiniteDimensional ℝ E] in
private theorem radialFamily_eq_smul (g : ZeroEmbedding E) {x : E} (hx : ‖x‖ < 1) :
    radialFamily g x = radiusAt g 1 • x := by
  by_cases h0 : x = 0
  · rw [h0, smul_zero]
    simp [radialFamily, radial]
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr h0
  have h : stretch g ‖x‖ = radiusAt g 1 * ‖x‖ := by
    rw [stretch_eq_sum g (M := 1) (by rw [Nat.cast_one]; exact hx.le), Finset.sum_range_one,
      segment, Nat.cast_zero, sub_zero, min_eq_left hx.le, max_eq_right (norm_nonneg _), zero_add,
      radiusAt_zero, sub_zero]
  rw [radialFamily, radial, h, mul_div_cancel_right₀ _ hxp.ne']

variable (E) in
/-- **Kister's extension theorem.** Every self-embedding `g` of a finite dimensional real normed
space fixing `0` agrees near `0` with a homeomorphism `v ↦ Φ (g, v)` fixing `0`, depending
continuously on `g` and agreeing with `g` near `(g, 0)` jointly in `g` and the point. -/
theorem exists_extension :
    ∃ Φ : ZeroEmbedding E × E → E, Continuous Φ ∧
      (∀ g, Bijective fun v => Φ (g, v)) ∧ (∀ g, Φ (g, 0) = 0) ∧
        ∀ g, ∀ᶠ w in 𝓝 (g, (0 : E)), Φ w = w.1.val w.2 := by
  cases subsingleton_or_nontrivial E
  · refine ⟨fun w => w.1.val w.2, continuous_eval.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd),
      fun g => ⟨g.property.1, fun y => ⟨y, Subsingleton.elim _ _⟩⟩, fun g => g.property.2,
      fun g => Eventually.of_forall fun _ => rfl⟩
  have hr : ∀ g : ZeroEmbedding E, radiusAt g 1 ≠ 0 := fun g => by
    have h := radiusAt_lt g 0
    rw [radiusAt_zero] at h
    exact h.ne'
  let S := stages E 0
  refine ⟨fun w => S.isotopy w.1 1 (radiusAt w.1 1 • reparam w.1 w.2),
    S.continuous_isotopy.comp (continuous_fst.prodMk (continuous_const.prodMk
      (((continuous_radiusAt 1).comp continuous_fst).smul continuous_reparam))),
    fun g => ?_, fun g => ?_, fun g => ?_⟩
  · exact (S.isotopy g 1).bijective.comp
      ((MulAction.bijective₀ (hr g)).comp (bijective_reparam g))
  · change S.isotopy g 1 (radiusAt g 1 • reparam g 0) = 0
    rw [reparam_zero, smul_zero]
    exact S.fix_zero g 1
  · have h : ∀ᶠ w in 𝓝 (g, (0 : E)), ‖reparam w.1 w.2‖ < 1 := by
      refine continuous_reparam.norm.continuousAt.eventually_lt_const ?_
      change ‖reparam g 0‖ < 1
      rw [reparam_zero, norm_zero]
      exact zero_lt_one
    filter_upwards [h] with w hw
    have h3 : alpha w.1 1 (reparam w.1 w.2) =
        S.isotopy w.1 1 (radialFamily w.1 (reparam w.1 w.2)) := by
      rw [alpha_one_eq w.1 (M := 1) (by rw [Nat.cast_one]; exact hw.le)]
      rfl
    change S.isotopy w.1 1 (radiusAt w.1 1 • reparam w.1 w.2) = w.1.val w.2
    rw [← radialFamily_eq_smul w.1 hw, ← h3, alpha_reparam]

end TauCeti.Kister
