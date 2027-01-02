/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Kister.Stretch
public import Mathlib.Topology.Homotopy.Basic
import TauCeti.Data.Set.Function
import TauCeti.Topology.Kister.Isotopy

/-!
# Kister's theorem on self-embeddings of Euclidean space

The self-embeddings of a finite dimensional real normed space `E` which fix `0`, with the
compact-open topology, deform into the homeomorphisms fixing `0`, keeping homeomorphisms surjective
throughout. Starting from the radial family `stretchFamily E g`, which maps the ball of each integer
radius `m` into `g` of that ball, the isotopy lemma is applied inductively to enlarge the image
until it agrees with that of `g`; the isotopies stabilise on every bounded set. This is the main
ingredient of Kister's theorem that a topological microbundle contains a fibre bundle.

## Main results

* `TauCeti.Kister.exists_deformation`: the deformation of embeddings into homeomorphisms.
* `TauCeti.Kister.exists_extension`: every embedding agrees near `0` with a homeomorphism
  depending continuously on the embedding.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199, Theorem 1.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised from `ℝⁿ` with the supremum norm to finite dimensional real normed spaces.
-/

public section

noncomputable section

open Set Topology Filter Metric Function unitInterval

namespace TauCeti.Kister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section

/-- The invariant of the construction: after `m` steps the family still maps the ball of radius
`k > m` into the image of that ball under `g`. -/
private def Good (m : ℕ) (A : EmbeddingFamily E (ZeroEmbedding E)) : Prop :=
  ∀ g : ZeroEmbedding E, ∀ k : ℕ, m + 1 ≤ k → A g '' closedBall 0 k ⊆ g.val '' closedBall 0 k

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem Good.range_subset {m : ℕ} {A : EmbeddingFamily E (ZeroEmbedding E)}
    (hA : Good m A) (g : ZeroEmbedding E) : range (A g) ⊆ range g.val := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (max ‖x‖ (m + 1))
  have h₁ : m + 1 ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  obtain ⟨z, -, hz⟩ := hA g k h₁ ⟨x, mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hk), rfl⟩
  exact ⟨z, hz⟩

variable (E) in
/-- The data after `m` steps of the construction. -/
private structure Stage (m : ℕ) where
  /-- the family obtained so far -/
  family : EmbeddingFamily E (ZeroEmbedding E)
  /-- it satisfies the invariant -/
  good : Good m family

/-- The isotopy used in step `m`, chosen together with its properties by `exists_isotopy`. -/
private def Stage.isotopySpec {m : ℕ} (S : Stage E m) :=
  Classical.indefiniteDescription _
    (exists_isotopy (ZeroEmbedding.toFamily E) S.family (a := (m : ℕ)) (b := (m + 1 : ℕ))
      (c := (m + 1 : ℕ)) (d := (m + 2 : ℕ)) (Nat.cast_nonneg m)
      (by exact_mod_cast m.lt_succ_self) (by exact_mod_cast (m + 1).lt_succ_self) fun g => by
        rw [funext (ZeroEmbedding.toFamily_apply g)]
        exact S.good g _ le_rfl)

/-- The isotopy used in step `m`. -/
private def Stage.isotopy {m : ℕ} (S : Stage E m) : ZeroEmbedding E → ℝ → E ≃ₜ E :=
  S.isotopySpec.val

private theorem Stage.continuous_isotopy {m : ℕ} (S : Stage E m) :
    Continuous fun w : ZeroEmbedding E × ℝ × E => S.isotopy w.1 w.2.1 w.2.2 :=
  S.isotopySpec.property.1

private theorem Stage.isotopy_zero_apply {m : ℕ} (S : Stage E m) (g : ZeroEmbedding E) (x : E) :
    S.isotopy g 0 x = x := by
  rw [Stage.isotopy, S.isotopySpec.property.2.1 g, Homeomorph.refl_apply, id_eq]

private theorem Stage.image_subset_isotopy {m : ℕ} (S : Stage E m) (g : ZeroEmbedding E) :
    g.val '' closedBall 0 (m + 1 : ℕ) ⊆
      S.isotopy g 1 '' (S.family g '' closedBall 0 (m + 1 : ℕ)) := by
  have h := S.isotopySpec.property.2.2.1 g
  rwa [funext (ZeroEmbedding.toFamily_apply g)] at h

private theorem Stage.isotopy_of_notMem {m : ℕ} (S : Stage E m) (g : ZeroEmbedding E) (t : ℝ)
    {y : E} (hy : y ∉ g.val '' closedBall 0 (m + 2 : ℕ)) : S.isotopy g t y = y := by
  refine S.isotopySpec.property.2.2.2.1 g t y ?_
  rwa [funext (ZeroEmbedding.toFamily_apply g)]

private theorem Stage.isotopy_of_mem {m : ℕ} (S : Stage E m) (g : ZeroEmbedding E) (t : ℝ)
    {y : E} (hy : y ∈ S.family g '' closedBall 0 (m : ℕ)) : S.isotopy g t y = y :=
  S.isotopySpec.property.2.2.2.2 g t y hy

private theorem Stage.fix_zero {m : ℕ} (S : Stage E m) (g : ZeroEmbedding E) (t : ℝ) :
    S.isotopy g t 0 = 0 :=
  S.isotopy_of_mem g t ⟨0, mem_closedBall_self (Nat.cast_nonneg m), S.family.map_zero g⟩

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
    refine ((S.isotopy g 1).injective.apply_mem_iff_of_eq_self
      (fun _ hy => S.isotopy_of_notMem g 1 hy)
      (image_mono (closedBall_subset_closedBall (by exact_mod_cast hk))) _).2 ?_
    exact S.good g k (by omega) ⟨x, hx, rfl⟩

private theorem Stage.next_family_apply {m : ℕ} (S : Stage E m) (g : ZeroEmbedding E) (x : E) :
    S.next.family g x = S.isotopy g 1 (S.family g x) := (rfl)

variable (E) in
/-- The sequence of families of the construction, starting from `stretchFamily E`. -/
private def stages : (m : ℕ) → Stage E m
  | 0 => ⟨stretchFamily E, fun g k _ => image_stretchFamily_closedBall_subset g k⟩
  | m + 1 => (stages m).next

private theorem stages_zero_family : (stages E 0).family = stretchFamily E := (rfl)

private theorem stages_succ (m : ℕ) : stages E (m + 1) = (stages E m).next := (rfl)

/-- The family at time `t` after `M` steps, each isotopy run along its ramp. -/
private def moving (g : ZeroEmbedding E) (t : ℝ) : ℕ → E → E
  | 0, x => stretchFamily E g x
  | M + 1, x => (stages E M).isotopy g (dyadicRamp M t) (moving g t M x)

private theorem moving_zero (g : ZeroEmbedding E) (t : ℝ) (x : E) :
    moving g t 0 x = stretchFamily E g x := (rfl)

private theorem moving_succ (g : ZeroEmbedding E) (t : ℝ) (M : ℕ) (x : E) :
    moving g t (M + 1) x = (stages E M).isotopy g (dyadicRamp M t) (moving g t M x) := (rfl)

private theorem moving_of_le (g : ZeroEmbedding E) {t : ℝ} {M : ℕ}
    (h : 1 - (2 : ℝ)⁻¹ ^ M ≤ t) (x : E) : moving g t M x = (stages E M).family g x := by
  induction M with
  | zero => rw [moving_zero, stages_zero_family]
  | succ M ih =>
    have h' : 1 - (2 : ℝ)⁻¹ ^ M ≤ t := le_trans (by
      have : (2 : ℝ)⁻¹ ^ (M + 1) ≤ (2 : ℝ)⁻¹ ^ M :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) M.le_succ
      linarith) h
    rw [moving_succ, ih h', dyadicRamp_eq_one h, stages_succ, Stage.next_family_apply]

private theorem moving_stable (g : ZeroEmbedding E) (t : ℝ) {x : E} {M M' : ℕ} (h : ‖x‖ ≤ M)
    (hM : M ≤ M') : moving g t M' x = moving g t M x := by
  induction M', hM using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hk' : ‖x‖ ≤ (k : ℝ) := h.trans (by exact_mod_cast hk)
    rcases le_total t (1 - (2 : ℝ)⁻¹ ^ k) with ht | ht
    · rw [moving_succ, dyadicRamp_eq_zero ht, (stages E k).isotopy_zero_apply, ih]
    · rw [moving_succ, ← ih, moving_of_le g ht,
        (stages E k).isotopy_of_mem g _ ⟨x, mem_closedBall_zero_iff.mpr hk', rfl⟩]

/-- The limit of the construction: an isotopy from `stretchFamily E g` to an embedding with the same
image as `g`. -/
private def alpha (g : ZeroEmbedding E) (t : ℝ) (x : E) : E := moving g t ⌈‖x‖⌉₊ x

private theorem alpha_eq (g : ZeroEmbedding E) (t : ℝ) {x : E} {M : ℕ} (h : ‖x‖ ≤ M) :
    alpha g t x = moving g t M x :=
  (moving_stable g t (Nat.le_ceil _) (Nat.ceil_le.mpr h)).symm

private theorem continuous_moving (M : ℕ) :
    Continuous fun w : ZeroEmbedding E × ℝ × E => moving w.1 w.2.1 M w.2.2 := by
  induction M with
  | zero =>
    simp only [moving_zero]
    exact (stretchFamily E).continuous_uncurry.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  | succ M ih =>
    simp only [moving_succ]
    exact (stages E M).continuous_isotopy.comp (continuous_fst.prodMk
      (((continuous_dyadicRamp M).comp (continuous_fst.comp continuous_snd)).prodMk ih))

private theorem continuous_alpha :
    Continuous fun w : ZeroEmbedding E × ℝ × E => alpha w.1 w.2.1 w.2.2 :=
  continuous_of_forall_le_eq continuous_moving (continuous_snd.comp continuous_snd).norm
    fun _ w hw => alpha_eq w.1 w.2.1 hw

private theorem moving_injective (g : ZeroEmbedding E) (t : ℝ) (M : ℕ) :
    Injective (moving g t M) := by
  induction M with
  | zero =>
    rw [funext (moving_zero g t)]
    exact (stretchFamily E).injective g
  | succ M ih =>
    rw [funext (moving_succ g t M)]
    exact ((stages E M).isotopy g _).injective.comp ih

private theorem injective_alpha (g : ZeroEmbedding E) (t : ℝ) : Injective (alpha g t) := by
  intro x y h
  obtain ⟨M, hM⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
  rw [alpha_eq g t ((le_max_left _ _).trans hM), alpha_eq g t ((le_max_right _ _).trans hM)] at h
  exact moving_injective g t M h

private theorem alpha_zero_right (g : ZeroEmbedding E) (t : ℝ) : alpha g t 0 = 0 := by
  rw [alpha_eq g t (M := 0) (by simp), moving_zero]
  exact (stretchFamily E).map_zero g

private theorem alpha_zero_left (g : ZeroEmbedding E) (x : E) :
    alpha g 0 x = stretchFamily E g x := by
  have h (M : ℕ) : moving g 0 M x = stretchFamily E g x := by
    induction M with
    | zero => exact moving_zero g 0 x
    | succ M ih => rw [moving_succ, ih, dyadicRamp_zero, (stages E M).isotopy_zero_apply]
  exact h _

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
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := (stages E m).image_subset_isotopy g hz
    refine ⟨x, ?_⟩
    rw [alpha_one_eq g (mem_closedBall_zero_iff.mp hx), stages_succ, Stage.next_family_apply]
    exact h

private theorem surjective_alpha (g : ZeroEmbedding E) (hg : Surjective g.val) {t : ℝ}
    (ht : t ≤ 1) : Surjective (alpha g t) := by
  rcases ht.lt_or_eq with h | rfl
  swap
  · rw [← range_eq_univ, range_alpha_one, range_eq_univ]
    exact hg
  have hmoving (M : ℕ) : Surjective (moving g t M) := by
    induction M with
    | zero =>
      rw [funext (moving_zero g t)]
      exact stretchFamily_surjective g hg
    | succ M ih =>
      rw [funext (moving_succ g t M)]
      exact ((stages E M).isotopy g _).surjective.comp ih
  obtain ⟨M, hM⟩ := exists_le_one_sub_inv_two_pow h
  intro y
  obtain ⟨x, hx⟩ := hmoving M y
  obtain ⟨M', hM'⟩ := exists_nat_ge ‖x‖
  refine ⟨x, ?_⟩
  rw [alpha_eq g t (M := max M M') (hM'.trans (by exact_mod_cast le_max_right _ _)), ← hx]
  exact eq_of_dyadicRamp_eq_zero (u := fun k => moving g t k x)
    (fun k h0 => by rw [moving_succ, h0, (stages E k).isotopy_zero_apply]) hM (le_max_left _ _)

/-- The radial isotopy from `stretchFamily E g` to the identity. -/
private def beta (g : ZeroEmbedding E) (t : ℝ) (x : E) : E := radialMap (shrink g t) x

private theorem continuous_beta :
    Continuous fun w : ZeroEmbedding E × ℝ × E => beta w.1 w.2.1 w.2.2 :=
  (continuous_snd.comp continuous_snd).radialMap
    (continuous_shrink.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd).norm)))
    fun _ _ => shrink_zero_right _ _

private theorem injective_beta (g : ZeroEmbedding E) (t : ℝ) : Injective (beta g t) := by
  cases subsingleton_or_nontrivial E
  · exact injective_of_subsingleton _
  exact radialMap_injective (shrink_zero_right g t) fun _ hs _ _ h => shrink_lt_of_lt g t hs h

private theorem beta_zero_left (g : ZeroEmbedding E) (x : E) :
    beta g 0 x = stretchFamily E g x := by
  rw [beta, shrink_zero_left, stretchFamily_apply]

omit [FiniteDimensional ℝ E] in
private theorem beta_one_left (g : ZeroEmbedding E) (x : E) : beta g 1 x = x :=
  radialMap_eq_self (shrink_one_left g (norm_nonneg x))

private theorem surjective_beta (g : ZeroEmbedding E) (hg : Surjective g.val) {t : ℝ}
    (ht : t ≤ 1) : Surjective (beta g t) := by
  rcases ht.lt_or_eq with h | rfl
  swap
  · exact fun y => ⟨y, beta_one_left g y⟩
  cases subsingleton_or_nontrivial E
  · exact fun y => ⟨y, Subsingleton.elim _ _⟩
  refine radialMap_surjective (shrink_zero_right g t) (continuous_shrink.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn fun R => ?_
  obtain ⟨M, hM⟩ := exists_le_one_sub_inv_two_pow h
  obtain ⟨s, hs, hR⟩ := exists_le_stretch g hg (R + radiusAt g M)
  exact ⟨s, hs, by linarith [stretch_sub_radiusAt_le_shrink g hM s]⟩

/-- The limit family `alpha g 1`. -/
private def final : EmbeddingFamily E (ZeroEmbedding E) :=
  ⟨fun g x => alpha g 1 x, continuous_alpha.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
    fun g => injective_alpha g 1, fun g => alpha_zero_right g 1⟩

private theorem final_apply (g : ZeroEmbedding E) (x : E) : final g x = alpha g 1 x := (rfl)

/-- `g` read in the coordinates of `alpha g 1`, which has the same image. -/
private def reparam (g : ZeroEmbedding E) (x : E) : E := final.inv g (g.val x)

private theorem mem_range_final (g : ZeroEmbedding E) (x : E) : g.val x ∈ range (final g) := by
  rw [funext (final_apply g), range_alpha_one]
  exact mem_range_self x

private theorem alpha_reparam (g : ZeroEmbedding E) (x : E) :
    alpha g 1 (reparam g x) = g.val x := by
  rw [← final_apply, reparam, final.apply_inv (mem_range_final g x)]

private theorem continuous_reparam :
    Continuous fun w : ZeroEmbedding E × E => reparam w.1 w.2 := by
  have hg : Continuous fun w : ZeroEmbedding E × E => w.1.val w.2 :=
    continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  exact final.continuousOn_inv.comp_continuous (continuous_fst.prodMk hg) fun w =>
    final.mem_totalRange_iff.2 (mem_range_final w.1 w.2)

private theorem reparam_zero (g : ZeroEmbedding E) : reparam g 0 = 0 := by
  rw [reparam, g.property.2, final.inv_zero]

private theorem bijective_reparam (g : ZeroEmbedding E) : Bijective (reparam g) := by
  refine ⟨fun x y h => g.property.1 ?_, fun y => ?_⟩
  · rw [← alpha_reparam, ← alpha_reparam, h]
  have : alpha g 1 y ∈ range g.val := range_alpha_one g ▸ mem_range_self y
  obtain ⟨x, hx⟩ := this
  exact ⟨x, injective_alpha g 1 (by rw [alpha_reparam, hx])⟩

/-- The property kept throughout the deformation: every map is injective, fixes `0`, and is
surjective if the embedding being deformed is. -/
private def Slice (h : C(ZeroEmbedding E × E, E)) : Prop :=
  ∀ g : ZeroEmbedding E, Injective (fun x => h (g, x)) ∧ h (g, 0) = 0 ∧
    (Surjective g.val → Surjective fun x => h (g, x))

/-- `alpha` precomposed with `reparam`, as a map of pairs. -/
private def alphaMap (s : ℝ) : C(ZeroEmbedding E × E, E) :=
  ⟨fun w => alpha w.1 s (reparam w.1 w.2), continuous_alpha.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_reparam))⟩

private theorem alphaMap_apply (s : ℝ) (w : ZeroEmbedding E × E) :
    alphaMap s w = alpha w.1 s (reparam w.1 w.2) := (rfl)

/-- The homotopy running `alpha`. -/
private def alphaHomotopy :
    ContinuousMap.HomotopyWith (alphaMap (E := E) 0) (alphaMap 1) Slice where
  toFun z := alpha z.2.1 z.1 (reparam z.2.1 z.2.2)
  continuous_toFun := continuous_alpha.comp ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_reparam.comp continuous_snd)))
  map_zero_left _ := (rfl)
  map_one_left _ := (rfl)
  prop' t g := ⟨fun _ _ h => (bijective_reparam g).1 (injective_alpha g t h),
    (congrArg (alpha g t) (reparam_zero g)).trans (alpha_zero_right g t),
    fun hg y => by
      obtain ⟨z, hz⟩ := surjective_alpha g hg t.property.2 y
      obtain ⟨x, hx⟩ := (bijective_reparam g).2 z
      exact ⟨x, (congrArg (alpha g t) hx).trans hz⟩⟩

/-- `reparam` as a map of pairs, the end of the deformation. -/
private def reparamMap : C(ZeroEmbedding E × E, E) :=
  ⟨fun w => reparam w.1 w.2, continuous_reparam⟩

private theorem reparamMap_apply (w : ZeroEmbedding E × E) :
    reparamMap w = reparam w.1 w.2 := (rfl)

/-- The homotopy running `beta`, from the same map as `alphaHomotopy`. -/
private def betaHomotopy :
    ContinuousMap.HomotopyWith (alphaMap (E := E) 0) reparamMap Slice where
  toFun z := beta z.2.1 z.1 (reparam z.2.1 z.2.2)
  continuous_toFun := continuous_beta.comp ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_reparam.comp continuous_snd)))
  map_zero_left w := (beta_zero_left _ _).trans (alpha_zero_left _ _).symm
  map_one_left _ := beta_one_left _ _
  prop' t g := ⟨fun _ _ h => (bijective_reparam g).1 (injective_beta g t h),
    (congrArg (beta g t) (reparam_zero g)).trans (radialMap_zero _),
    fun hg y => by
      obtain ⟨z, hz⟩ := surjective_beta g hg t.property.2 y
      obtain ⟨x, hx⟩ := (bijective_reparam g).2 z
      exact ⟨x, (congrArg (beta g t) hx).trans hz⟩⟩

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
  -- run `alpha` backwards from `g` to the radial family, then `beta` to the identity
  let H := alphaHomotopy.symm.trans (betaHomotopy (E := E))
  have hH : Continuous fun z : (ZeroEmbedding E × unitInterval) × E => H (z.1.2, (z.1.1, z.2)) :=
    H.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  let F : C(ZeroEmbedding E × unitInterval, ZeroEmbedding E) :=
    ⟨fun w => ⟨⟨fun x => H (w.2, (w.1, x)), hH.comp (Continuous.prodMk_right w)⟩,
        (H.prop w.2 w.1).1, (H.prop w.2 w.1).2.1⟩,
      (ContinuousMap.curry ⟨_, hH⟩).continuous.subtype_mk _⟩
  -- the value of `F` is by construction that of the concatenated homotopy `H`
  have hF (g : ZeroEmbedding E) (t : unitInterval) (x : E) : (F (g, t)).val x = H (t, (g, x)) :=
    (rfl)
  refine ⟨F, fun g => Subtype.ext (ContinuousMap.ext fun x => ?_), fun g y => ?_,
    fun g t hg y => ?_⟩
  · rw [hF, H.apply_zero, alphaMap_apply, alpha_reparam]
  · obtain ⟨x, hx⟩ := (bijective_reparam g).2 y
    exact ⟨x, by rw [hF, H.apply_one, reparamMap_apply, hx]⟩
  · obtain ⟨x, hx⟩ := (H.prop t g).2.2 hg y
    exact ⟨x, (hF g t x).trans hx⟩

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
  have hr (g : ZeroEmbedding E) : radiusAt g 1 ≠ 0 := by
    have h := radiusAt_lt_radiusAt_succ g 0
    rw [radiusAt_zero] at h
    exact h.ne'
  let S := stages E 0
  refine ⟨fun w => S.isotopy w.1 1 (radiusAt w.1 1 • reparam w.1 w.2),
    S.continuous_isotopy.comp (continuous_fst.prodMk (continuous_const.prodMk
      (((continuous_radiusAt 1).comp continuous_fst).smul continuous_reparam))),
    fun g => (S.isotopy g 1).bijective.comp
      ((MulAction.bijective₀ (hr g)).comp (bijective_reparam g)),
    fun g => by
      dsimp only
      rw [reparam_zero, smul_zero, S.fix_zero],
    fun g => ?_⟩
  have h : ∀ᶠ w in 𝓝 (g, (0 : E)), ‖reparam w.1 w.2‖ < 1 :=
    continuous_reparam.norm.continuousAt.eventually_lt_const
      (by dsimp only; rw [reparam_zero, norm_zero]; exact zero_lt_one)
  filter_upwards [h] with w hw
  have h1 : alpha w.1 1 (reparam w.1 w.2) =
      S.isotopy w.1 1 (stretchFamily E w.1 (reparam w.1 w.2)) := by
    rw [alpha_one_eq w.1 (M := 1) (by rw [Nat.cast_one]; exact hw.le), stages_succ,
      Stage.next_family_apply, stages_zero_family]
  rw [← radialMap_stretch_eq_smul w.1 hw.le, ← stretchFamily_apply, ← h1, alpha_reparam]

end TauCeti.Kister
