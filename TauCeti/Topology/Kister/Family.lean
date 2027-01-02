/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain.Parametrized
public import TauCeti.Analysis.Normed.Module.Ball.ImageContainment
public import TauCeti.Analysis.Normed.Module.Ball.InnerRadius
public import TauCeti.Topology.Constructions.ClippedProjection
public import TauCeti.Topology.Homeomorph.CompactQuotient

/-!
# Families of self-embeddings of a normed space

The first half of Kister's theorem on embeddings of Euclidean space works with continuous families
`e p : E → E` of injective maps fixing `0`. When `E` is a finite dimensional real normed space,
invariance of domain shows that every member is an open embedding, that the graph of the ranges is
open and that the inverses depend continuously on the parameter. The inner radius of such a map on
the ball of radius `a ≥ 0` is then the radius of the largest centred closed ball inside its image,
for nontrivial `E`.

## Main definitions

* `TauCeti.Kister.EmbeddingFamily`: a continuous family of injective self-maps fixing `0`.
* `TauCeti.Kister.EmbeddingFamily.pull`: one family read in the coordinates of another.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised from `ℝⁿ` with the supremum norm to finite dimensional real normed spaces.
-/

public section

noncomputable section

open Set Topology Filter Metric Function

namespace TauCeti.Kister

variable {E P : Type*} [NormedAddCommGroup E] [TopologicalSpace P]

/-- A continuous family, parametrised by `P`, of injective self-maps of `E` fixing the origin. For a
finite dimensional real normed space `E` each member is an open embedding
(`EmbeddingFamily.isOpenMap`). -/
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

attribute [simp] map_zero

variable (e : EmbeddingFamily E P)

/-- Two families with the same members are equal. -/
@[ext]
theorem ext {e f : EmbeddingFamily E P} (h : ∀ p x, e p x = f p x) : e = f := by
  cases e
  cases f
  congr
  exact funext fun p => funext (h p)

theorem continuous_apply (p : P) : Continuous (e p) :=
  e.continuous_uncurry.comp (Continuous.prodMk_right p)

/-- The inverse of a member of the family, extended arbitrarily outside its range. -/
def inv (p : P) (y : E) : E := invFun (e p) y

@[simp, grind =]
theorem inv_apply (p : P) (x : E) : e.inv p (e p x) = x :=
  leftInverse_invFun (e.injective p) x

@[simp]
theorem apply_inv {p : P} {y : E} (hy : y ∈ range (e p)) : e p (e.inv p y) = y :=
  invFun_eq hy

@[simp, grind =]
theorem inv_zero (p : P) : e.inv p 0 = 0 := by
  conv_lhs => rw [← e.map_zero p]
  exact e.inv_apply p 0

/-- The set of pairs `(p, y)` with `y` in the range of the member `e p`. -/
def graph : Set (P × E) := {w | w.2 ∈ range (e w.1)}

@[simp, grind =]
theorem mem_graph_iff {w : P × E} : w ∈ e.graph ↔ w.2 ∈ range (e w.1) := Iff.rfl

theorem graph_eq_range : e.graph = range fun w : P × E => (w.1, e w.1 w.2) := by
  ext ⟨p, y⟩
  rw [mem_graph_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(p, x), Prod.ext rfl hx⟩
  · rintro ⟨⟨q, x⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨x, rfl⟩

/-- The family `h` read in the coordinates of `e`: the map `x ↦ (e p)⁻¹ (h p x)`. It is meaningful
where `h p x` lies in the range of `e p`. -/
def pull (h : EmbeddingFamily E P) (p : P) (x : E) : E := e.inv p (h p x)

variable (h : EmbeddingFamily E P)

theorem pull_def (p : P) (x : E) : e.pull h p x = e.inv p (h p x) := (rfl)

@[simp]
theorem pull_zero (p : P) : e.pull h p 0 = 0 := by
  rw [pull_def, h.map_zero, e.inv_zero]

variable {h}

theorem apply_pull {p : P} {x : E} (hx : h p x ∈ range (e p)) : e p (e.pull h p x) = h p x := by
  rw [pull_def, e.apply_inv hx]

theorem injOn_pull (p : P) : InjOn (e.pull h p) {x | h p x ∈ range (e p)} := fun x hx y hy hxy => by
  have := congrArg (e p) hxy
  rw [e.apply_pull hx, e.apply_pull hy] at this
  exact h.injective p this

theorem isClosed_image_closedBall [ProperSpace E] {b : P → ℝ} (hb : Continuous b) :
    IsClosed {w : P × E | w.2 ∈ e w.1 '' closedBall 0 (b w.1)} := by
  have heq : {w : P × E | w.2 ∈ e w.1 '' closedBall 0 (b w.1)} =
      Prod.fst '' {w : (P × E) × E | ‖w.2‖ ≤ b w.1.1 ∧ e w.1.1 w.2 = w.1.2} := by
    ext ⟨p, y⟩
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨((p, y), x), ⟨mem_closedBall_zero_iff.mp hx, hxy⟩, rfl⟩
    · rintro ⟨⟨w, x⟩, ⟨hx, hxy⟩, rfl⟩
      exact ⟨x, mem_closedBall_zero_iff.mpr hx, hxy⟩
  rw [heq]
  have hbc : Continuous fun w : (P × E) × E => b w.1.1 :=
    hb.comp (continuous_fst.comp continuous_fst)
  refine IsClosed.isClosed_image_fst_of_locally_subset_isCompact
    ((isClosed_le continuous_snd.norm hbc).inter (isClosed_eq
      (e.continuous_uncurry.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst))) fun x => ?_
  exact ⟨{w : P × E | b w.1 < b x.1 + 1},
    (isOpen_lt (hb.comp continuous_fst) continuous_const).mem_nhds (lt_add_one _),
    closedBall 0 (b x.1 + 1), isCompact_closedBall _ _,
    fun w hw hwx => mem_closedBall_zero_iff.mpr (hw.1.trans (le_of_lt hwx))⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The parameter preserving map `(p, x) ↦ (p, e p x)` maps open sets to open sets. -/
theorem isOpen_image_fst_prodMk_uncurry {O : Set (P × E)} (hO : IsOpen O) :
    IsOpen ((fun w : P × E => (w.1, e w.1 w.2)) '' O) :=
  hO.image_fst_prodMk_of_continuousOn_of_injOn e.continuous_uncurry.continuousOn
    (fun w _ v _ h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      refine Prod.ext h₁ (e.injective w.1 (h₂.trans ?_))
      rw [h₁]) rfl

theorem isOpenMap (p : P) : IsOpenMap (e p) :=
  ((e.continuous_apply p).isOpenEmbedding_of_injective (E := E) (F := E)
    (e.injective p) rfl).isOpenMap

theorem isOpen_graph : IsOpen e.graph := by
  rw [graph_eq_range, ← image_univ]
  exact e.isOpen_image_fst_prodMk_uncurry isOpen_univ

/-- The inverses of the members of a family depend continuously on the parameter and the point, on
the open set of pairs `(p, y)` with `y` in the range of `e p`. -/
theorem continuousOn_inv : ContinuousOn (fun w : P × E => e.inv w.1 w.2) e.graph := by
  rw [graph_eq_range]
  exact continuous_snd.comp_continuousOn
    (IsOpenMap.continuousOn_range_of_leftInverse
      (f := fun w : P × E => (w.1, e w.1 w.2)) (finv := fun w => (w.1, e.inv w.1 w.2))
      (fun _ => e.isOpen_image_fst_prodMk_uncurry) fun w => Prod.ext rfl (e.inv_apply w.1 w.2))

theorem continuousOn_pull :
    ContinuousOn (fun w : P × E => e.pull h w.1 w.2) {w | h w.1 w.2 ∈ range (e w.1)} := by
  simp only [pull_def]
  exact e.continuousOn_inv.comp (continuous_fst.prodMk h.continuous_uncurry).continuousOn
    fun _ hw => hw

end EmbeddingFamily

section InnerRadius

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : E → E}

/-- A continuous injection of the closed ball of radius `a ≥ 0` fixing `0` covers the closed ball
whose radius is its inner radius. -/
theorem closedBall_innerRadius_subset {a : ℝ} (ha : 0 ≤ a) (hk : ContinuousOn k (closedBall 0 a))
    (hi : InjOn k (closedBall 0 a)) (h0 : k 0 = 0) :
    closedBall 0 (innerRadius k a) ⊆ k '' closedBall 0 a := by
  cases subsingleton_or_nontrivial E
  · exact fun y _ => ⟨0, mem_closedBall_self ha, h0.trans (Subsingleton.elim _ _)⟩
  rcases ha.lt_or_eq with ha' | rfl
  swap
  · have h : innerRadius k 0 = 0 := le_antisymm
      (by simpa [h0] using innerRadius_le (k := k) (x := (0 : E)) norm_zero)
      (innerRadius_nonneg _ _)
    rw [h, closedBall_zero, image_singleton, h0]
  have hm : 0 < innerRadius k a := by
    refine innerRadius_pos ha' (hk.mono sphere_subset_closedBall) fun x hx hkx => ?_
    have : x = 0 := hi (sphere_subset_closedBall hx) (mem_closedBall_self ha) (hkx.trans h0.symm)
    rw [this, mem_sphere_zero_iff_norm, norm_zero] at hx
    exact ha'.ne hx
  have hcl : IsClosed (k '' closedBall 0 a) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hk).isClosed
  have hball : ball 0 (innerRadius k a) ⊆ k '' ball 0 a :=
    ball_subset_image_ball
      (isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := E)
        (hk.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall) rfl) hcl
      ⟨0, mem_ball_self hm, 0, mem_ball_self ha', h0⟩ fun z hz hkz =>
        (mem_ball_zero_iff.mp hkz).not_ge (innerRadius_le (mem_sphere_zero_iff_norm.mp hz))
  rw [← closure_ball _ hm.ne']
  exact closure_minimal (hball.trans (image_mono ball_subset_closedBall)) hcl

/-- For a continuous injection of the closed ball of radius `a ≥ 0` fixing `0`, on a nontrivial
space, the inner radius is the radius of the largest centred closed ball inside the image. -/
theorem closedBall_subset_image_iff [Nontrivial E] {a r : ℝ} (ha : 0 ≤ a)
    (hk : ContinuousOn k (closedBall 0 a)) (hi : InjOn k (closedBall 0 a)) (h0 : k 0 = 0) :
    closedBall 0 r ⊆ k '' closedBall 0 a ↔ r ≤ innerRadius k a := by
  rcases lt_or_ge r 0 with hr | _
  · exact ⟨fun _ => hr.le.trans (innerRadius_nonneg _ _),
      fun _ => by rw [closedBall_eq_empty.mpr hr]; exact empty_subset _⟩
  refine ⟨fun h => ?_, fun h => (closedBall_subset_closedBall h).trans
    (closedBall_innerRadius_subset ha hk hi h0)⟩
  by_contra! hlt
  obtain ⟨x, hx, hkx⟩ := exists_innerRadius_eq ha (hk.mono sphere_subset_closedBall)
  have hxa : x ∈ closedBall (0 : E) a := mem_closedBall_zero_iff.mpr hx.le
  let e := (isCompact_closedBall (0 : E) a).imageHomeomorph hk hi
  have hint : (e ⟨x, hxa⟩ : E) ∈ interior (k '' closedBall 0 a) := by
    rw [IsCompact.imageHomeomorph_apply]
    exact interior_maximal (ball_subset_closedBall.trans h) isOpen_ball
      (mem_ball_zero_iff.mpr (hkx.trans_lt hlt))
  rw [e.coe_apply_mem_interior_iff (E := E) (F := E) rfl, interior_closedBall',
    mem_ball_zero_iff] at hint
  exact hint.ne hx

/-- The inner radius of an injective map fixing `0` increases strictly with the radius. -/
theorem innerRadius_lt_of_lt [Nontrivial E] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hk : ContinuousOn k (closedBall 0 b)) (hi : InjOn k (closedBall 0 b)) (h0 : k 0 = 0) :
    innerRadius k a < innerRadius k b := by
  have hsa : closedBall (0 : E) a ⊆ closedBall 0 b := closedBall_subset_closedBall hab.le
  have hsub : closedBall 0 (innerRadius k a) ⊆ k '' ball 0 b :=
    (closedBall_innerRadius_subset ha (hk.mono hsa) (hi.mono hsa) h0).trans
      (image_mono (closedBall_subset_ball hab))
  have hopen : IsOpen (k '' ball 0 b) :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := E)
      (hk.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall) rfl
  obtain ⟨δ, hδ, h⟩ :=
    (isCompact_closedBall (0 : E) (innerRadius k a)).exists_cthickening_subset_open hopen hsub
  rw [cthickening_closedBall hδ.le (innerRadius_nonneg _ _)] at h
  have := (closedBall_subset_image_iff (ha.trans hab.le) hk hi h0).mp
    (h.trans (image_mono ball_subset_closedBall))
  linarith

end InnerRadius

end TauCeti.Kister
