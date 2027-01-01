/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.Compact
public import TauCeti.Topology.Constructions.ClippedProjection
public import TauCeti.Topology.Separation.InvFunOn
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain.Parametrized

/-!
# Families of self-embeddings of a normed space

The first half of Kister's theorem on embeddings of Euclidean space works with continuous families
`e p : E → E` of injective maps fixing `0`, where `E` is a finite dimensional real normed space.
By invariance of domain every member is open, the graph of the ranges is open, and the inverses
depend continuously on the parameter. The second ingredient is the inner radius of such a map on
the ball of radius `a`: the radius of the largest centred ball inside the image.

## Main definitions

* `TauCeti.Kister.EmbeddingFamily`: a continuous family of injective self-maps fixing `0`.
* `TauCeti.Kister.innerRadius`: the infimum of `‖k x‖` over the sphere of radius `a`.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Function
open scoped Pointwise

namespace TauCeti.Kister

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace P]

/-- A continuous family, parametrised by `P`, of injective self-maps of `E` fixing the origin.
By invariance of domain each member is an open embedding. -/
structure EmbeddingFamily (E P : Type*) [NormedAddCommGroup E] [TopologicalSpace P] where
  /-- the map belonging to a parameter -/
  toFun : P → E → E
  /-- the family is jointly continuous -/
  continuous_uncurry : Continuous fun w : P × E => toFun w.1 w.2
  /-- every member is injective -/
  injective : ∀ p, Injective (toFun p)
  /-- every member fixes the origin -/
  map_zero : ∀ p, toFun p 0 = 0

instance : CoeFun (EmbeddingFamily E P) fun _ => P → E → E := ⟨EmbeddingFamily.toFun⟩

namespace EmbeddingFamily

variable (e : EmbeddingFamily E P)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem continuous_apply (p : P) : Continuous (e p) :=
  e.continuous_uncurry.comp (Continuous.prodMk_right p)

theorem isOpen_image_uncurry {O : Set (P × E)} (hO : IsOpen O) :
    IsOpen ((fun w : P × E => (w.1, e w.1 w.2)) '' O) :=
  hO.image_fst_prodMk_of_continuousOn_of_injOn e.continuous_uncurry.continuousOn
    (fun w _ v _ h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      refine Prod.ext h₁ (e.injective w.1 (h₂.trans ?_))
      rw [h₁]) rfl

theorem isOpenMap (p : P) : IsOpenMap (e p) :=
  ((e.continuous_apply p).isOpenEmbedding_of_injective (E := E) (F := E)
    (e.injective p) rfl).isOpenMap

/-- The inverse of a member of the family, extended arbitrarily outside its range. -/
def inv (p : P) (y : E) : E := invFun (e p) y

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem inv_apply (p : P) (x : E) : e.inv p (e p x) = x :=
  leftInverse_invFun (e.injective p) x

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem apply_inv {p : P} {y : E} (hy : y ∈ range (e p)) : e p (e.inv p y) = y :=
  invFun_eq hy

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem inv_zero (p : P) : e.inv p 0 = 0 := by
  conv_lhs => rw [← e.map_zero p]
  exact e.inv_apply p 0

/-- The set of pairs `(p, y)` with `y` in the range of the member `e p`. -/
def graph : Set (P × E) := {w | w.2 ∈ range (e w.1)}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem graph_eq_range : e.graph = range fun w : P × E => (w.1, e w.1 w.2) := by
  ext ⟨p, y⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(p, x), Prod.ext rfl hx⟩
  · rintro ⟨⟨q, x⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨x, rfl⟩

theorem isOpen_graph : IsOpen e.graph := by
  rw [graph_eq_range, ← image_univ]
  exact e.isOpen_image_uncurry isOpen_univ

theorem continuousOn_inv : ContinuousOn (fun w : P × E => e.inv w.1 w.2) e.graph := by
  rw [graph_eq_range]
  exact continuous_snd.comp_continuousOn
    (IsOpenMap.continuousOn_range_of_leftInverse
      (f := fun w : P × E => (w.1, e w.1 w.2)) (finv := fun w => (w.1, e.inv w.1 w.2))
      (fun _ => e.isOpen_image_uncurry) fun w => Prod.ext rfl (e.inv_apply w.1 w.2))

theorem isClosed_image_closedBall {b : P → ℝ} (hb : Continuous b) :
    IsClosed {w : P × E | w.2 ∈ e w.1 '' closedBall 0 (b w.1)} := by
  have h : {w : P × E | w.2 ∈ e w.1 '' closedBall 0 (b w.1)} =
      Prod.fst '' {w : (P × E) × E | ‖w.2‖ ≤ b w.1.1 ∧ e w.1.1 w.2 = w.1.2} := by
    ext ⟨p, y⟩
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨((p, y), x), ⟨mem_closedBall_zero_iff.mp hx, hxy⟩, rfl⟩
    · rintro ⟨⟨w, x⟩, ⟨hx, hxy⟩, rfl⟩
      exact ⟨x, mem_closedBall_zero_iff.mpr hx, hxy⟩
  rw [h]
  have hbc : Continuous fun w : (P × E) × E => b w.1.1 :=
    hb.comp (continuous_fst.comp continuous_fst)
  refine IsClosed.isClosed_image_fst_of_locally_subset_isCompact
    ((isClosed_le continuous_snd.norm hbc).inter (isClosed_eq
      (e.continuous_uncurry.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst))) fun x => ?_
  refine ⟨{w : P × E | b w.1 < b x.1 + 1},
    (isOpen_lt (hb.comp continuous_fst) continuous_const).mem_nhds (lt_add_one _),
    closedBall 0 (b x.1 + 1), isCompact_closedBall _ _, fun w hw hwx => ?_⟩
  exact mem_closedBall_zero_iff.mpr (hw.1.trans (le_of_lt hwx))

/-- The family `h` read in the coordinates of `e`: the map `x ↦ (e p)⁻¹ (h p x)`. -/
def pull (h : EmbeddingFamily E P) (p : P) (x : E) : E := e.inv p (h p x)

variable {h : EmbeddingFamily E P}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem apply_pull (hsub : ∀ p, range (h p) ⊆ range (e p)) (p : P) (x : E) :
    e p (e.pull h p x) = h p x :=
  e.apply_inv (hsub p (mem_range_self x))

theorem continuous_pull (hsub : ∀ p, range (h p) ⊆ range (e p)) :
    Continuous fun w : P × E => e.pull h w.1 w.2 :=
  e.continuousOn_inv.comp_continuous (continuous_fst.prodMk h.continuous_uncurry)
    fun w => hsub w.1 (mem_range_self w.2)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem injective_pull (hsub : ∀ p, range (h p) ⊆ range (e p)) (p : P) :
    Injective (e.pull h p) := fun x y hxy => by
  have := congrArg (e p) hxy
  rw [e.apply_pull hsub, e.apply_pull hsub] at this
  exact h.injective p this

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pull_zero (p : P) : e.pull h p 0 = 0 := by
  rw [pull, h.map_zero, e.inv_zero]

end EmbeddingFamily

/-- The infimum of `‖k x‖` over the sphere `‖x‖ = a`. For `k` continuous and injective on the
closed ball of radius `a` with `k 0 = 0`, this is the radius of the largest closed ball about the
origin inside the image of that ball (`closedBall_subset_image_iff`). -/
def innerRadius (k : E → E) (a : ℝ) : ℝ :=
  sInf ((fun u => ‖k (a • u)‖) '' sphere (0 : E) 1)

section Radius

variable [Nontrivial E] {k : E → E}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem innerRadius_le {a : ℝ} {x : E} (hx : ‖x‖ = a) : innerRadius k a ≤ ‖k x‖ := by
  have ha : 0 ≤ a := hx ▸ norm_nonneg x
  cases subsingleton_or_nontrivial E
  · simp [innerRadius, sphere_eq_empty_of_subsingleton one_ne_zero]
  have hbdd : BddBelow ((fun u => ‖k (a • u)‖) '' sphere (0 : E) 1) :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _⟩
  have h : x ∈ a • sphere (0 : E) 1 := by
    rw [smul_sphere a (0 : E) zero_le_one, smul_zero, Real.norm_of_nonneg ha, mul_one]
    exact mem_sphere_zero_iff_norm.mpr hx
  obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp h
  exact csInf_le hbdd ⟨u, hu, rfl⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem innerRadius_nonneg (a : ℝ) : 0 ≤ innerRadius k a :=
  Real.sInf_nonneg (by rintro _ ⟨u, -, rfl⟩; exact norm_nonneg _)

theorem exists_innerRadius_eq {a : ℝ} (ha : 0 ≤ a) (hk : ContinuousOn k (closedBall 0 a)) :
    ∃ x : E, ‖x‖ = a ∧ ‖k x‖ = innerRadius k a := by
  have hm : MapsTo (fun u => a • u) (sphere (0 : E) 1) (closedBall 0 a) := fun u hu => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha,
      mem_sphere_zero_iff_norm.mp hu, mul_one]
  have hc : IsCompact ((fun u => ‖k (a • u)‖) '' sphere (0 : E) 1) :=
    (isCompact_sphere _ _).image_of_continuousOn
      (hk.comp (continuous_const_smul a).continuousOn hm).norm
  obtain ⟨u, hu, h⟩ := hc.sInf_mem ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _)
  refine ⟨a • u, ?_, h⟩
  rw [norm_smul, Real.norm_of_nonneg ha, mem_sphere_zero_iff_norm.mp hu, mul_one]

theorem innerRadius_pos {a : ℝ} (ha : 0 < a) (hk : ContinuousOn k (closedBall 0 a))
    (hi : InjOn k (closedBall 0 a)) (h0 : k 0 = 0) : 0 < innerRadius k a := by
  obtain ⟨x, hx, h⟩ := exists_innerRadius_eq ha.le hk
  rw [← h, norm_pos_iff]
  intro hkx
  have : x = 0 := hi (mem_closedBall_zero_iff.mpr hx.le) (mem_closedBall_self ha.le)
    (hkx.trans h0.symm)
  rw [this, norm_zero] at hx
  exact ha.ne hx

omit [Nontrivial E] in
theorem closedBall_innerRadius_subset {a : ℝ} (ha : 0 ≤ a) (hk : ContinuousOn k (closedBall 0 a))
    (hi : InjOn k (closedBall 0 a)) (h0 : k 0 = 0) :
    closedBall 0 (innerRadius k a) ⊆ k '' closedBall 0 a := by
  cases subsingleton_or_nontrivial E
  · exact fun y _ => ⟨0, mem_closedBall_self ha, h0.trans (Subsingleton.elim _ _)⟩
  rcases ha.lt_or_eq with ha' | rfl
  swap
  · have h : innerRadius k 0 = 0 := le_antisymm
      (by simpa [h0] using innerRadius_le (k := k) (x := (0 : E)) norm_zero)
      (innerRadius_nonneg _)
    rw [h, closedBall_zero, image_singleton, h0]
  have hm : 0 < innerRadius k a := innerRadius_pos ha' hk hi h0
  have hcl : IsClosed (k '' closedBall 0 a) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hk).isClosed
  have hball : ball 0 (innerRadius k a) ⊆ k '' ball 0 a := by
    refine (convex_ball _ _).isPreconnected.subset_left_of_subset_union
      (isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := E) (hk.mono ball_subset_closedBall)
      (hi.mono ball_subset_closedBall) rfl) hcl.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_
      ⟨0, mem_ball_self hm, 0, mem_ball_self ha', h0⟩
    intro y hy
    by_cases h : y ∈ k '' closedBall 0 a
    · obtain ⟨x, hx, rfl⟩ := h
      rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with hlt | heq
      · exact Or.inl ⟨x, mem_ball_zero_iff.mpr hlt, rfl⟩
      · exact absurd (mem_ball_zero_iff.mp hy) (not_lt.mpr (innerRadius_le heq))
    · exact Or.inr h
  rw [← closure_ball _ hm.ne']
  exact closure_minimal (hball.trans (image_mono ball_subset_closedBall)) hcl

theorem closedBall_subset_image_iff {a r : ℝ} (ha : 0 ≤ a)
    (hk : ContinuousOn k (closedBall 0 a)) (hi : InjOn k (closedBall 0 a)) (h0 : k 0 = 0) :
    closedBall 0 r ⊆ k '' closedBall 0 a ↔ r ≤ innerRadius k a := by
  rcases lt_or_ge r 0 with hr | _
  · exact ⟨fun _ => hr.le.trans (innerRadius_nonneg _),
      fun _ => by rw [closedBall_eq_empty.mpr hr]; exact empty_subset _⟩
  refine ⟨fun h => ?_, fun h => (closedBall_subset_closedBall h).trans
    (closedBall_innerRadius_subset ha hk hi h0)⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, hx, hkx⟩ := exists_innerRadius_eq ha hk
  have hxa : x ∈ closedBall (0 : E) a := mem_closedBall_zero_iff.mpr hx.le
  let l : E → E := invFunOn k (closedBall 0 a)
  have hl : ∀ y ∈ ball (0 : E) r, l y ∈ closedBall 0 a ∧ k (l y) = y := fun y hy =>
    invFunOn_pos (h (ball_subset_closedBall hy))
  have hsubr : ball (0 : E) r ⊆ k '' closedBall 0 a := ball_subset_closedBall.trans h
  have hli : InjOn l (ball 0 r) := (invFunOn_injOn_image k _).mono hsubr
  have hlc : ContinuousOn l (ball 0 r) :=
    (hk.continuousOn_invFunOn_image_of_isCompact (isCompact_closedBall _ _) Subset.rfl hi
      (by simp)).mono hsubr
  have hopen : IsOpen (l '' ball 0 r) :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := E) hlc hli rfl
  have hsub : l '' ball 0 r ⊆ closedBall 0 a := image_subset_iff.mpr fun y hy => (hl y hy).1
  have hkxr : k x ∈ ball (0 : E) r := mem_ball_zero_iff.mpr (hkx.trans_lt hlt)
  have hlx : l (k x) = x := hi.leftInvOn_invFunOn hxa
  have hint : x ∈ interior (closedBall (0 : E) a) :=
    interior_maximal hsub hopen ⟨k x, hkxr, hlx⟩
  rw [interior_closedBall', mem_ball_zero_iff, hx] at hint
  exact lt_irrefl _ hint

theorem innerRadius_strictMono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hk : ContinuousOn k (closedBall 0 b)) (hi : InjOn k (closedBall 0 b)) (h0 : k 0 = 0) :
    innerRadius k a < innerRadius k b := by
  have hsa : closedBall (0 : E) a ⊆ closedBall 0 b := closedBall_subset_closedBall hab.le
  have hsub : closedBall 0 (innerRadius k a) ⊆ k '' ball 0 b :=
    (closedBall_innerRadius_subset ha (hk.mono hsa) (hi.mono hsa) h0).trans
      (image_mono (closedBall_subset_ball hab))
  have hopen : IsOpen (k '' ball 0 b) :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := E) (hk.mono ball_subset_closedBall)
      (hi.mono ball_subset_closedBall) rfl
  obtain ⟨δ, hδ, h⟩ :=
    (isCompact_closedBall (0 : E) (innerRadius k a)).exists_cthickening_subset_open hopen hsub
  rw [cthickening_closedBall hδ.le (innerRadius_nonneg _)] at h
  have := (closedBall_subset_image_iff (ha.trans hab.le)
    hk hi h0).mp (h.trans (image_mono ball_subset_closedBall))
  linarith

end Radius

/-- The inner radius depends continuously on a parameter, as long as the maps are jointly
continuous on the balls involved. -/
theorem continuous_innerRadius {P : Type*} [TopologicalSpace P] {k : P → E → E} {a : P → ℝ}
    (ha : Continuous a) (ha0 : ∀ p, 0 ≤ a p)
    (hk : ContinuousOn (fun w : P × E => k w.1 w.2) {w | ‖w.2‖ ≤ a w.1}) :
    Continuous fun p => innerRadius (k p) (a p) := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have e : (fun p => innerRadius (k p) (a p)) = fun p =>
      sInf ((fun u : sphere (0 : E) 1 => ‖k p (a p • u.val)‖) '' univ) := by
    funext p
    rw [image_univ]
    exact congrArg sInf (image_eq_range _ _)
  rw [e]
  refine isCompact_univ.continuous_sInf
    (f := fun p (u : sphere (0 : E) 1) => ‖k p (a p • u.val)‖) ?_
  have hm : Continuous fun w : P × sphere (0 : E) 1 => (w.1, a w.1 • w.2.val) :=
    continuous_fst.prodMk ((ha.comp continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd))
  refine (hk.comp_continuous hm fun w => ?_).norm
  change ‖a w.1 • w.2.val‖ ≤ a w.1
  rw [norm_smul, Real.norm_of_nonneg (ha0 _), mem_sphere_zero_iff_norm.mp w.2.property, mul_one]

end TauCeti.Kister
