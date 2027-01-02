/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Kister.Stretch
import TauCeti.Data.Set.Function
import TauCeti.Topology.Kister.Isotopy
import TauCeti.Topology.UnitInterval.DyadicRamp
public import TauCeti.Topology.Homeomorph.CompactOpen
import TauCeti.Topology.ContinuousLimit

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
private def Good (m : ℕ) (A : ZeroFixingInjectionFamily E (ZeroFixingInjection E)) : Prop :=
  ∀ g : ZeroFixingInjection E, ∀ k : ℕ, m + 1 ≤ k → A g '' closedBall 0 k ⊆ g.val '' closedBall 0 k

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem Good.range_subset {m : ℕ} {A : ZeroFixingInjectionFamily E (ZeroFixingInjection E)}
    (hA : Good m A) (g : ZeroFixingInjection E) : range (A g) ⊆ range g.val := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (max ‖x‖ (m + 1))
  have h₁ : m + 1 ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  obtain ⟨z, -, hz⟩ := hA g k h₁ ⟨x, mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hk), rfl⟩
  exact ⟨z, hz⟩

variable (E) in
/-- The data after `m` steps of the construction. -/
private structure Stage (m : ℕ) where
  /-- the family obtained so far -/
  family : ZeroFixingInjectionFamily E (ZeroFixingInjection E)
  /-- it satisfies the invariant -/
  good : Good m family

/-- The slice over `p` at time `t` of an ambient isotopy of `P × E` which preserves `P`. -/
private def slice {P : Type*} [TopologicalSpace P] (Φ : AmbientIsotopy (P × E))
    (hΦ : ∀ t w, (Φ.toContinuousMap (t, w)).1 = w.1) (t : I) (p : P) : E ≃ₜ E where
  toFun x := (Φ.homeomorph t (p, x)).2
  invFun y := ((Φ.homeomorph t).symm (p, y)).2
  left_inv x := by
    have h : (p, (Φ.homeomorph t (p, x)).2) = Φ.homeomorph t (p, x) :=
      Prod.ext (by simp [hΦ]) rfl
    change ((Φ.homeomorph t).symm (p, (Φ.homeomorph t (p, x)).2)).2 = x
    rw [h, Homeomorph.symm_apply_apply]
  right_inv y := by
    have h : ((Φ.homeomorph t).symm (p, y)).1 = p := by
      have := hΦ t ((Φ.homeomorph t).symm (p, y))
      rwa [← AmbientIsotopy.homeomorph_apply, Homeomorph.apply_symm_apply, eq_comm] at this
    have h' : (p, ((Φ.homeomorph t).symm (p, y)).2) = (Φ.homeomorph t).symm (p, y) :=
      Prod.ext h.symm rfl
    change (Φ.homeomorph t (p, ((Φ.homeomorph t).symm (p, y)).2)).2 = y
    rw [h', Homeomorph.apply_symm_apply]
  continuous_toFun := continuous_snd.comp
    ((Φ.homeomorph t).continuous.comp (Continuous.prodMk_right p))
  continuous_invFun := continuous_snd.comp
    ((Φ.homeomorph t).symm.continuous.comp (Continuous.prodMk_right p))

/-- The isotopy used in step `m`, chosen together with its properties by `exists_isotopy`. -/
private def Stage.isotopySpec {m : ℕ} (S : Stage E m) :=
  Classical.indefiniteDescription _
    (exists_isotopy (ZeroFixingInjection.toFamily E) S.family (a := (m : ℕ)) (b := (m + 1 : ℕ))
      (c := (m + 1 : ℕ)) (d := (m + 2 : ℕ)) (Nat.cast_nonneg m)
      (by exact_mod_cast m.lt_succ_self) (by exact_mod_cast (m + 1).lt_succ_self) fun g => by
        rw [funext (ZeroFixingInjection.toFamily_apply g)]
        exact (S.good g _ le_rfl).trans (image_mono (closedBall_subset_ball
          (by exact_mod_cast (m + 1).lt_succ_self))))

/-- The isotopy used in step `m`. -/
private def Stage.isotopy {m : ℕ} (S : Stage E m) (g : ZeroFixingInjection E) (t : I) : E ≃ₜ E :=
  slice S.isotopySpec.val S.isotopySpec.property.1 t g

private theorem Stage.isotopy_apply {m : ℕ} (S : Stage E m) (g : ZeroFixingInjection E) (t : I)
    (x : E) : S.isotopy g t x = (S.isotopySpec.val.toContinuousMap (t, (g, x))).2 := by
  rw [← AmbientIsotopy.homeomorph_apply]
  rfl

private theorem Stage.continuous_isotopy {m : ℕ} (S : Stage E m) :
    Continuous fun w : ZeroFixingInjection E × I × E => S.isotopy w.1 w.2.1 w.2.2 := by
  simp only [Stage.isotopy_apply]
  exact continuous_snd.comp (S.isotopySpec.val.toContinuousMap.continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

private theorem Stage.isotopy_zero_apply {m : ℕ} (S : Stage E m) (g : ZeroFixingInjection E)
    (x : E) : S.isotopy g 0 x = x := by
  rw [Stage.isotopy_apply, AmbientIsotopy.map_zero_left]

private theorem Stage.image_subset_isotopy {m : ℕ} (S : Stage E m) (g : ZeroFixingInjection E) :
    g.val '' closedBall 0 (m + 1 : ℕ) ⊆
      S.isotopy g 1 '' (S.family g '' closedBall 0 (m + 1 : ℕ)) := by
  have h := S.isotopySpec.property.2.1 g
  rw [funext (ZeroFixingInjection.toFamily_apply g)] at h
  have e : ⇑(S.isotopy g 1) = fun x => (S.isotopySpec.val.final (g, x)).2 :=
    funext fun x => by rw [Stage.isotopy_apply, AmbientIsotopy.final_apply]
  rwa [e]

private theorem Stage.isotopy_of_notMem {m : ℕ} (S : Stage E m) (g : ZeroFixingInjection E) (t : I)
    {y : E} (hy : y ∉ g.val '' ball 0 (m + 2 : ℕ)) : S.isotopy g t y = y := by
  rw [← funext (ZeroFixingInjection.toFamily_apply g)] at hy
  rw [Stage.isotopy_apply, S.isotopySpec.property.2.2.1 t g y hy]

private theorem Stage.isotopy_of_mem {m : ℕ} (S : Stage E m) (g : ZeroFixingInjection E) (t : I)
    {y : E} (hy : y ∈ S.family g '' closedBall 0 (m : ℕ)) : S.isotopy g t y = y := by
  rw [Stage.isotopy_apply, S.isotopySpec.property.2.2.2 t g y hy]

private theorem Stage.fix_zero {m : ℕ} (S : Stage E m) (g : ZeroFixingInjection E) (t : I) :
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
      (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by exact_mod_cast hk)))) _).2 ?_
    exact S.good g k (by omega) ⟨x, hx, rfl⟩

private theorem Stage.next_family_apply {m : ℕ} (S : Stage E m) (g : ZeroFixingInjection E)
    (x : E) :
    S.next.family g x = S.isotopy g 1 (S.family g x) := (rfl)

variable (E) in
/-- The sequence of families of the construction, starting from `stretchFamily E`. -/
private def stages : (m : ℕ) → Stage E m
  | 0 => ⟨stretchFamily E, fun g k _ => image_stretchFamily_closedBall_subset g k⟩
  | m + 1 => (stages m).next

private theorem stages_zero_family : (stages E 0).family = stretchFamily E := (rfl)

private theorem stages_succ (m : ℕ) : stages E (m + 1) = (stages E m).next := (rfl)

/-- The family at time `t` after `M` steps, each isotopy run along its ramp. -/
private def moving (g : ZeroFixingInjection E) (t : I) : ℕ → E → E
  | 0, x => stretchFamily E g x
  | M + 1, x => (stages E M).isotopy g (dyadicRamp M t) (moving g t M x)

private theorem moving_zero (g : ZeroFixingInjection E) (t : I) (x : E) :
    moving g t 0 x = stretchFamily E g x := (rfl)

private theorem moving_succ (g : ZeroFixingInjection E) (t : I) (M : ℕ) (x : E) :
    moving g t (M + 1) x = (stages E M).isotopy g (dyadicRamp M t) (moving g t M x) := (rfl)

private theorem moving_of_le (g : ZeroFixingInjection E) {t : I} {M : ℕ}
    (h : dyadicTime M ≤ t) (x : E) : moving g t M x = (stages E M).family g x := by
  induction M with
  | zero => rw [moving_zero, stages_zero_family]
  | succ M ih =>
    rw [moving_succ, ih ((monotone_dyadicTime M.le_succ).trans h), dyadicRamp_eq_one_iff.mpr h,
      stages_succ, Stage.next_family_apply]

private theorem moving_stable (g : ZeroFixingInjection E) (t : I) {x : E} {M M' : ℕ} (h : ‖x‖ ≤ M)
    (hM : M ≤ M') : moving g t M' x = moving g t M x := by
  induction M', hM using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hk' : ‖x‖ ≤ (k : ℝ) := h.trans (by exact_mod_cast hk)
    rcases le_total (t : ℝ) (dyadicTime k) with ht | ht
    · rw [moving_succ, dyadicRamp_eq_zero_iff.mpr ht, (stages E k).isotopy_zero_apply, ih]
    · rw [moving_succ, ← ih, moving_of_le g ht,
        (stages E k).isotopy_of_mem g _ ⟨x, mem_closedBall_zero_iff.mpr hk', rfl⟩]

/-- The limit of the construction: an isotopy from `stretchFamily E g` to an embedding with the same
image as `g`. -/
private def alpha (g : ZeroFixingInjection E) (t : I) (x : E) : E := moving g t ⌈‖x‖⌉₊ x

private theorem alpha_eq (g : ZeroFixingInjection E) (t : I) {x : E} {M : ℕ} (h : ‖x‖ ≤ M) :
    alpha g t x = moving g t M x :=
  (moving_stable g t (Nat.le_ceil _) (Nat.ceil_le.mpr h)).symm

private theorem continuous_moving (M : ℕ) :
    Continuous fun w : ZeroFixingInjection E × I × E => moving w.1 w.2.1 M w.2.2 := by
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
    Continuous fun w : ZeroFixingInjection E × I × E => alpha w.1 w.2.1 w.2.2 :=
  continuous_of_forall_le_eq continuous_moving
    (fun _ => (continuous_snd.comp continuous_snd).norm.continuousAt.isBoundedUnder_le)
    fun _ w hw => alpha_eq w.1 w.2.1 hw

private theorem moving_injective (g : ZeroFixingInjection E) (t : I) (M : ℕ) :
    Injective (moving g t M) := by
  induction M with
  | zero =>
    rw [funext (moving_zero g t)]
    exact (stretchFamily E).injective g
  | succ M ih =>
    rw [funext (moving_succ g t M)]
    exact ((stages E M).isotopy g _).injective.comp ih

private theorem injective_alpha (g : ZeroFixingInjection E) (t : I) : Injective (alpha g t) := by
  intro x y h
  obtain ⟨M, hM⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
  rw [alpha_eq g t ((le_max_left _ _).trans hM), alpha_eq g t ((le_max_right _ _).trans hM)] at h
  exact moving_injective g t M h

private theorem alpha_zero_right (g : ZeroFixingInjection E) (t : I) : alpha g t 0 = 0 := by
  rw [alpha_eq g t (M := 0) (by simp), moving_zero]
  exact (stretchFamily E).map_zero g

private theorem alpha_zero_left (g : ZeroFixingInjection E) (x : E) :
    alpha g 0 x = stretchFamily E g x :=
  eq_of_dyadicRamp_eq_zero (u := fun k => moving g 0 k x) (M := 0)
    (fun k h0 => by rw [moving_succ, h0, (stages E k).isotopy_zero_apply])
    (by rw [Set.Icc.coe_zero]; exact dyadicTime_nonneg 0) (Nat.zero_le _)

private theorem alpha_one_eq (g : ZeroFixingInjection E) {x : E} {M : ℕ} (h : ‖x‖ ≤ M) :
    alpha g 1 x = (stages E M).family g x := by
  rw [alpha_eq g 1 h, moving_of_le g]
  rw [Set.Icc.coe_one]
  exact dyadicTime_le_one M

private theorem range_alpha_one (g : ZeroFixingInjection E) : range (alpha g 1) = range g.val := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨M, hM⟩ := exists_nat_ge ‖x‖
    rw [alpha_one_eq g hM]
    exact (stages E M).good.range_subset g (mem_range_self x)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp (show z ∈ ⋃ n : ℕ, ball (0 : E) (n + 1) by
      rw [iUnion_ball_nat_succ]
      exact mem_univ z)
    have hz : g.val z ∈ g.val '' closedBall 0 (m + 1 : ℕ) :=
      ⟨z, by simpa using ball_subset_closedBall hm, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := (stages E m).image_subset_isotopy g hz
    refine ⟨x, ?_⟩
    rw [alpha_one_eq g (mem_closedBall_zero_iff.mp hx), stages_succ, Stage.next_family_apply]
    exact h

private theorem surjective_alpha (g : ZeroFixingInjection E) (hg : Surjective g.val) (t : I) :
    Surjective (alpha g t) := by
  rcases (le_one' : t ≤ 1).lt_or_eq with h | rfl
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
  obtain ⟨M, hM⟩ := exists_le_dyadicTime (show (t : ℝ) < 1 by exact_mod_cast h)
  intro y
  obtain ⟨x, hx⟩ := hmoving M y
  obtain ⟨M', hM'⟩ := exists_nat_ge ‖x‖
  refine ⟨x, ?_⟩
  rw [alpha_eq g t (M := max M M') (hM'.trans (by exact_mod_cast le_max_right _ _)), ← hx]
  exact eq_of_dyadicRamp_eq_zero (u := fun k => moving g t k x)
    (fun k h0 => by rw [moving_succ, h0, (stages E k).isotopy_zero_apply]) hM (le_max_left _ _)

/-- The radial isotopy from `stretchFamily E g` to the identity. -/
private def beta (g : ZeroFixingInjection E) (t : I) (x : E) : E := radialMap (shrink g t) x

private theorem continuous_beta :
    Continuous fun w : ZeroFixingInjection E × I × E => beta w.1 w.2.1 w.2.2 :=
  (continuous_snd.comp continuous_snd).radialMap
    (continuous_shrink.comp (continuous_fst.prodMk
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd).norm)))
    fun _ _ => shrink_zero_right _ _

private theorem beta_zero_left (g : ZeroFixingInjection E) (x : E) :
    beta g 0 x = stretchFamily E g x := by
  rw [beta, Set.Icc.coe_zero, shrink_zero_left, stretchFamily_apply]

omit [FiniteDimensional ℝ E] in
private theorem beta_one_left (g : ZeroFixingInjection E) (x : E) : beta g 1 x = x :=
  radialMap_eq_self (shrink_of_one_le g (by rw [Set.Icc.coe_one]) (norm_nonneg x))

/-- The limit family `alpha g 1`. -/
private def final : ZeroFixingInjectionFamily E (ZeroFixingInjection E) :=
  ⟨fun g x => alpha g 1 x, continuous_alpha.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)),
    fun g => injective_alpha g 1, fun g => alpha_zero_right g 1⟩

private theorem final_apply (g : ZeroFixingInjection E) (x : E) : final g x = alpha g 1 x := (rfl)

/-- `g` read in the coordinates of `alpha g 1`, which has the same image. -/
private def reparam (g : ZeroFixingInjection E) (x : E) : E :=
  final.pull (ZeroFixingInjection.toFamily E) g x

private theorem mem_range_final (g : ZeroFixingInjection E) (x : E) :
    ZeroFixingInjection.toFamily E g x ∈ range (final g) := by
  rw [ZeroFixingInjection.toFamily_apply, funext (final_apply g), range_alpha_one]
  exact mem_range_self x

private theorem alpha_reparam (g : ZeroFixingInjection E) (x : E) :
    alpha g 1 (reparam g x) = g.val x := by
  rw [← final_apply, reparam, final.apply_pull (mem_range_final g x),
    ZeroFixingInjection.toFamily_apply]

private theorem continuous_reparam :
    Continuous fun w : ZeroFixingInjection E × E => reparam w.1 w.2 := by
  rw [← continuousOn_univ]
  exact final.continuousOn_pull.mono fun w _ => mem_range_final w.1 w.2

private theorem reparam_zero (g : ZeroFixingInjection E) : reparam g 0 = 0 :=
  final.pull_zero _ g

private theorem bijective_reparam (g : ZeroFixingInjection E) : Bijective (reparam g) :=
  final.bijective_pull (h := ZeroFixingInjection.toFamily E) (p := g) (by
    rw [funext (ZeroFixingInjection.toFamily_apply g), funext (final_apply g), range_alpha_one])

/-- The property kept throughout the deformation: every map is injective, fixes `0`, and is
surjective if the embedding being deformed is. -/
private def Slice (h : C(ZeroFixingInjection E × E, E)) : Prop :=
  ∀ g : ZeroFixingInjection E, Injective (fun x => h (g, x)) ∧ h (g, 0) = 0 ∧
    (Surjective g.val → Surjective fun x => h (g, x))

/-- A family of maps which is injective, fixes `0`, and is surjective if the embedding is, keeps
these properties after precomposition with `reparam`. -/
private theorem slice_reparam (g : ZeroFixingInjection E) {f : E → E} (hf : Injective f)
    (h0 : f 0 = 0)
    (hs : Surjective g.val → Surjective f) :
    Injective (fun x => f (reparam g x)) ∧ f (reparam g 0) = 0 ∧
      (Surjective g.val → Surjective fun x => f (reparam g x)) :=
  ⟨hf.comp (bijective_reparam g).1, by rw [reparam_zero, h0],
    fun hg => (hs hg).comp (bijective_reparam g).2⟩

/-- `alpha` precomposed with `reparam`, as a map of pairs. -/
private def alphaMap (s : I) : C(ZeroFixingInjection E × E, E) :=
  ⟨fun w => alpha w.1 s (reparam w.1 w.2), continuous_alpha.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_reparam))⟩

private theorem alphaMap_apply (s : I) (w : ZeroFixingInjection E × E) :
    alphaMap s w = alpha w.1 s (reparam w.1 w.2) := (rfl)

/-- The homotopy running `alpha`. -/
private def alphaHomotopy :
    ContinuousMap.HomotopyWith (alphaMap (E := E) 0) (alphaMap 1) Slice where
  toFun z := alpha z.2.1 z.1 (reparam z.2.1 z.2.2)
  continuous_toFun := continuous_alpha.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_reparam.comp continuous_snd)))
  map_zero_left w := by
    dsimp only
    rw [alphaMap_apply]
  map_one_left w := by
    dsimp only
    rw [alphaMap_apply]
  prop' t g := slice_reparam g (injective_alpha g t) (alpha_zero_right g t)
    fun hg => surjective_alpha g hg t

/-- `reparam` as a map of pairs, the end of the deformation. -/
private def reparamMap : C(ZeroFixingInjection E × E, E) :=
  ⟨fun w => reparam w.1 w.2, continuous_reparam⟩

private theorem reparamMap_apply (w : ZeroFixingInjection E × E) :
    reparamMap w = reparam w.1 w.2 := (rfl)

/-- The homotopy running `beta`, from the same map as `alphaHomotopy`. -/
private def betaHomotopy :
    ContinuousMap.HomotopyWith (alphaMap (E := E) 0) reparamMap Slice where
  toFun z := beta z.2.1 z.1 (reparam z.2.1 z.2.2)
  continuous_toFun := continuous_beta.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_reparam.comp continuous_snd)))
  map_zero_left w := by
    dsimp only
    rw [alphaMap_apply, beta_zero_left, alpha_zero_left]
  map_one_left w := by
    dsimp only
    rw [reparamMap_apply, beta_one_left]
  prop' t g := slice_reparam g (radialMap_shrink_injective g t) (radialMap_zero _)
    fun hg => radialMap_shrink_surjective g hg t

end

variable (E) in
/-- **Kister's theorem.** The self-embeddings of a finite dimensional real normed space fixing the
origin, with the compact-open topology, deform into the surjective ones: there is a homotopy `F`
from the identity whose end takes values in the surjective embeddings, that is, in the
homeomorphisms fixing `0`, and which keeps surjective embeddings surjective at all times. -/
theorem exists_deformation :
    ∃ F : C(ZeroFixingInjection E × unitInterval, ZeroFixingInjection E),
      (∀ g, F (g, 0) = g) ∧ (∀ g, Surjective (F (g, 1)).val) ∧
        ∀ g t, Surjective g.val → Surjective (F (g, t)).val := by
  -- run `alpha` backwards from `g` to the radial family, then `beta` to the identity
  let H := alphaHomotopy.symm.trans (betaHomotopy (E := E))
  have hH : Continuous fun z : (ZeroFixingInjection E × I) × E => H (z.1.2, (z.1.1, z.2)) :=
    H.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  let F : C(ZeroFixingInjection E × unitInterval, ZeroFixingInjection E) :=
    ⟨fun w => ⟨⟨fun x => H (w.2, (w.1, x)), hH.comp (Continuous.prodMk_right w)⟩,
        (H.prop w.2 w.1).1, (H.prop w.2 w.1).2.1⟩,
      (ContinuousMap.curry ⟨_, hH⟩).continuous.subtype_mk _⟩
  -- the value of `F` is by construction that of the concatenated homotopy `H`
  have hF (g : ZeroFixingInjection E) (t : I) (x : E) : (F (g, t)).val x = H (t, (g, x)) :=
    (rfl)
  refine ⟨F, fun g => Subtype.ext (ContinuousMap.ext fun x => ?_), fun g y => ?_,
    fun g t hg y => ?_⟩
  · rw [hF, H.apply_zero, alphaMap_apply, alpha_reparam]
  · obtain ⟨x, hx⟩ := (bijective_reparam g).2 y
    exact ⟨x, by rw [hF, H.apply_one, reparamMap_apply, hx]⟩
  · obtain ⟨x, hx⟩ := (H.prop t g).2.2 hg y
    exact ⟨x, (hF g t x).trans hx⟩

variable (E) in
/-- The extension theorem for the underlying map of pairs. -/
private theorem exists_extension_aux :
    ∃ Φ : ZeroFixingInjection E × E → E, Continuous Φ ∧
      (∀ g, Bijective fun v => Φ (g, v)) ∧ (∀ g, Φ (g, 0) = 0) ∧
        ∀ g, ∀ᶠ w in 𝓝 (g, (0 : E)), Φ w = w.1.val w.2 := by
  cases subsingleton_or_nontrivial E
  · refine ⟨fun w => w.1.val w.2, continuous_eval.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd),
      fun g => ⟨g.property.1, fun y => ⟨y, Subsingleton.elim _ _⟩⟩, fun g => g.property.2,
      fun g => Eventually.of_forall fun _ => rfl⟩
  have hr (g : ZeroFixingInjection E) : innerRadius g.val 1 ≠ 0 :=
    (innerRadius_pos_of_injOn
      ((isCompact_sphere _ _).image_of_continuousOn g.val.continuous.continuousOn).isClosed
      g.property.1.injOn ⟨0, mem_ball_self one_pos, g.val_apply_zero⟩).ne'
  have hrc : Continuous fun g : ZeroFixingInjection E => innerRadius g.val 1 := by
    refine continuous_const.innerRadius (fun _ => zero_le_one) ?_
    simpa only [ZeroFixingInjection.toFamily_apply] using
      (ZeroFixingInjection.toFamily E).continuous_uncurry.continuousOn
  let S := stages E 0
  refine ⟨fun w => S.isotopy w.1 1 (innerRadius w.1.val 1 • reparam w.1 w.2),
    S.continuous_isotopy.comp (continuous_fst.prodMk (continuous_const.prodMk
      ((hrc.comp continuous_fst).smul continuous_reparam))),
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

variable (E) in
/-- **Kister's extension theorem.** Every continuous self-injection `g` of a finite dimensional real
normed space fixing `0` agrees near `0` with a homeomorphism `Φ g` fixing `0`, depending
continuously on `g` in the topology of the space of homeomorphisms, and `Φ w.1 w.2 = w.1.val w.2`
for all `w` near `(g, 0)`. -/
theorem exists_extension :
    ∃ Φ : C(ZeroFixingInjection E, E ≃ₜ E), (∀ g, Φ g 0 = 0) ∧
      ∀ g, ∀ᶠ w in 𝓝 (g, (0 : E)), Φ w.1 w.2 = w.1.val w.2 := by
  obtain ⟨Ψ, hΨ, hbij, h0, hgerm⟩ := exists_extension_aux E
  have hc (g : ZeroFixingInjection E) : Continuous fun v => Ψ (g, v) :=
    hΨ.comp (Continuous.prodMk_right g)
  have hopen (g : ZeroFixingInjection E) : IsOpenMap fun v => Ψ (g, v) :=
    ((hc g).isOpenEmbedding_of_injective (E := E) (F := E) (hbij g).1 rfl).isOpenMap
  let Φ (g : ZeroFixingInjection E) : E ≃ₜ E :=
    (Equiv.ofBijective _ (hbij g)).toHomeomorphOfContinuousOpen (hc g) (hopen g)
  exact ⟨⟨Φ, continuous_homeomorph_of_continuous_uncurry rfl hΨ⟩, h0, hgerm⟩

end TauCeti.Kister
