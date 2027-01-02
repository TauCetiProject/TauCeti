/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain.Parametrized
public import TauCeti.Topology.MetricSpace.ClosedBallImage

/-!
# Families of continuous self-injections fixing the origin

The first half of Kister's theorem on embeddings of Euclidean space works with continuous families
`e p : E → E` of injective maps fixing `0`. When `E` is a finite dimensional real normed space,
invariance of domain shows that every member is an open embedding, that the total range of the
family is open and that the inverses depend continuously on the parameter.

## Main definitions

* `TauCeti.Kister.ZeroFixingInjectionFamily`: a continuous family of injective self-maps fixing `0`.
* `TauCeti.Kister.ZeroFixingInjectionFamily.pull`: one family read in the coordinates of another.
* `TauCeti.Kister.ZeroFixingInjection`: the continuous injections fixing `0`, with the tautological
  family `ZeroFixingInjection.toFamily`.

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

section General

variable {E P : Type*} [TopologicalSpace E] [Zero E] [TopologicalSpace P]

/-- A continuous family, parametrised by `P`, of injective self-maps of `E` fixing the origin. For a
finite dimensional real normed space `E` each member is an open embedding
(`ZeroFixingInjectionFamily.isOpenMap`). -/
structure ZeroFixingInjectionFamily (E P : Type*) [TopologicalSpace E] [Zero E]
    [TopologicalSpace P] where
  /-- the map belonging to a parameter -/
  toFun : P → E → E
  /-- the family is jointly continuous -/
  continuous_uncurry : Continuous fun w : P × E => toFun w.1 w.2
  /-- every member is injective -/
  injective : ∀ p, Injective (toFun p)
  /-- every member fixes the origin -/
  map_zero : ∀ p, toFun p 0 = 0

instance : CoeFun (ZeroFixingInjectionFamily E P) fun _ => P → E → E :=
  ⟨ZeroFixingInjectionFamily.toFun⟩

namespace ZeroFixingInjectionFamily

attribute [simp] map_zero

variable (e : ZeroFixingInjectionFamily E P)

/-- Two families with the same members are equal. -/
@[ext]
theorem ext {e f : ZeroFixingInjectionFamily E P} (h : ∀ p x, e p x = f p x) : e = f := by
  cases e
  cases f
  congr
  exact funext fun p => funext (h p)

/-- Every member of a family is continuous. -/
theorem continuous_apply (p : P) : Continuous (e p) :=
  e.continuous_uncurry.comp (Continuous.prodMk_right p)

/-- The inverse of a member of the family, extended arbitrarily outside its range. -/
def inv (p : P) (y : E) : E := invFun (e p) y

@[simp, grind =]
theorem inv_apply_apply (p : P) (x : E) : e.inv p (e p x) = x :=
  leftInverse_invFun (e.injective p) x

@[simp]
theorem apply_inv_apply {p : P} {y : E} (hy : y ∈ range (e p)) : e p (e.inv p y) = y :=
  invFun_eq hy

@[simp, grind =]
theorem inv_zero (p : P) : e.inv p 0 = 0 := by
  conv_lhs => rw [← e.map_zero p]
  exact e.inv_apply_apply p 0

/-- The set of pairs `(p, y)` with `y` in the range of the member `e p`: the range of the map
`(p, x) ↦ (p, e p x)`. -/
def totalRange : Set (P × E) := {w | w.2 ∈ range (e w.1)}

@[simp, grind =]
theorem mem_totalRange_iff {w : P × E} : w ∈ e.totalRange ↔ w.2 ∈ range (e w.1) := Iff.rfl

theorem totalRange_eq_range : e.totalRange = range fun w : P × E => (w.1, e w.1 w.2) := by
  ext ⟨p, y⟩
  rw [mem_totalRange_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(p, x), Prod.ext rfl hx⟩
  · rintro ⟨⟨q, x⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨x, rfl⟩

/-- The family `h` read in the coordinates of `e`: the map `x ↦ (e p)⁻¹ (h p x)`. It is meaningful
where `h p x` lies in the range of `e p`. -/
def pull (h : ZeroFixingInjectionFamily E P) (p : P) (x : E) : E := e.inv p (h p x)

variable (h : ZeroFixingInjectionFamily E P)

theorem pull_def (p : P) (x : E) : e.pull h p x = e.inv p (h p x) := (rfl)

@[simp]
theorem pull_zero (p : P) : e.pull h p 0 = 0 := by
  rw [pull_def, h.map_zero, e.inv_zero]

variable {h}

@[simp]
theorem apply_pull {p : P} {x : E} (hx : h p x ∈ range (e p)) : e p (e.pull h p x) = h p x := by
  rw [pull_def, e.apply_inv_apply hx]

/-- A family read in its own coordinates is the identity. -/
@[simp]
theorem pull_self (p : P) (x : E) : e.pull e p x = x := by
  rw [pull_def, e.inv_apply_apply]

variable (h) in
/-- Reading `h` in the coordinates of `e` and then in those of `h` gives back the point. -/
theorem pull_pull {p : P} {x : E} (hx : h p x ∈ range (e p)) : h.pull e p (e.pull h p x) = x := by
  rw [h.pull_def, e.apply_pull hx, h.inv_apply_apply]

/-- If two members have the same range, reading one in the coordinates of the other is a
bijection. -/
theorem bijective_pull {p : P} (hr : range (h p) = range (e p)) : Bijective (e.pull h p) :=
  bijective_iff_has_inverse.2 ⟨h.pull e p, fun _ => e.pull_pull h (hr ▸ mem_range_self _),
    fun _ => h.pull_pull e (hr.symm ▸ mem_range_self _)⟩

theorem injOn_pull (p : P) : InjOn (e.pull h p) {x | h p x ∈ range (e p)} := fun x hx y hy hxy => by
  have := congrArg (e p) hxy
  rw [e.apply_pull hx, e.apply_pull hy] at this
  exact h.injective p this

end ZeroFixingInjectionFamily

/-- The continuous injections of `E` into itself fixing the origin, with the compact-open
topology. For a finite dimensional real normed space these are open embeddings
(`ZeroFixingInjection.isOpenEmbedding`). -/
abbrev ZeroFixingInjection (E : Type*) [TopologicalSpace E] [Zero E] : Type _ :=
  {g : C(E, E) // Injective g ∧ g 0 = 0}

namespace ZeroFixingInjection

/-- Every member of `ZeroFixingInjection E` fixes the origin. -/
@[simp]
theorem val_apply_zero (g : ZeroFixingInjection E) : g.val 0 = 0 :=
  g.property.2

variable (E) in
/-- Evaluation, as a continuous family parametrised by the continuous self-injections fixing `0`
with the compact-open topology. -/
def toFamily [LocallyCompactPair E E] : ZeroFixingInjectionFamily E (ZeroFixingInjection E) where
  toFun g x := g.val x
  continuous_uncurry := continuous_eval.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  injective g := g.property.1
  map_zero g := g.property.2

@[simp]
theorem toFamily_apply [LocallyCompactPair E E] (g : ZeroFixingInjection E) (x : E) :
    toFamily E g x = g.val x :=
  (rfl)

end ZeroFixingInjection

end General

section Normed

variable {E P : Type*} [NormedAddCommGroup E] [TopologicalSpace P]

namespace ZeroFixingInjectionFamily

variable (e : ZeroFixingInjectionFamily E P)

/-- For a radius depending upper semicontinuously on the parameter, the set of pairs `(p, y)` with
`y` in the image under `e p` of the closed ball of that radius is closed. -/
theorem isClosed_setOf_mem_image_closedBall [ProperSpace E] {b : P → ℝ}
    (hb : UpperSemicontinuous b) : IsClosed {w : P × E | w.2 ∈ e w.1 '' closedBall 0 (b w.1)} :=
  e.continuous_uncurry.continuousOn.isClosed_setOf_mem_image_closedBall hb

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The parameter preserving map `(p, x) ↦ (p, e p x)` is an open embedding, by invariance of
domain with parameters. -/
theorem isOpenEmbedding_prodMk : IsOpenEmbedding fun w : P × E => (w.1, e w.1 w.2) := by
  have h := isOpen_univ.isOpenEmbedding_restrict_fst_prodMk_of_continuousOn_of_injOn
    (f := fun w : P × E => e w.1 w.2) e.continuous_uncurry.continuousOn (fun w _ v _ h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      refine Prod.ext h₁ (e.injective w.1 (h₂.trans ?_))
      rw [h₁]) rfl
  exact h.comp (Homeomorph.Set.univ (P × E)).symm.isOpenEmbedding

/-- Every member of a family is an open map. -/
theorem isOpenMap (p : P) : IsOpenMap (e p) :=
  ((e.continuous_apply p).isOpenEmbedding_of_injective (E := E) (F := E)
    (e.injective p) rfl).isOpenMap

/-- The total range of a family is open. -/
theorem isOpen_totalRange : IsOpen e.totalRange := by
  rw [totalRange_eq_range]
  exact e.isOpenEmbedding_prodMk.isOpen_range

/-- The inverses of the members of a family depend continuously on the parameter and the point, on
the open set of pairs `(p, y)` with `y` in the range of `e p`. -/
theorem continuousOn_inv : ContinuousOn (fun w : P × E => e.inv w.1 w.2) e.totalRange := by
  rw [totalRange_eq_range]
  exact continuous_snd.comp_continuousOn
    (IsOpenMap.continuousOn_range_of_leftInverse
      (f := fun w : P × E => (w.1, e w.1 w.2)) (finv := fun w => (w.1, e.inv w.1 w.2))
      e.isOpenEmbedding_prodMk.isOpenMap fun w => Prod.ext rfl (e.inv_apply_apply w.1 w.2))

/-- Reading `h` in the coordinates of `e` is jointly continuous where `h p x` lies in the range of
`e p`. -/
theorem continuousOn_pull {h : ZeroFixingInjectionFamily E P} :
    ContinuousOn (fun w : P × E => e.pull h w.1 w.2) {w | h w.1 w.2 ∈ range (e w.1)} := by
  simp only [pull_def]
  exact e.continuousOn_inv.comp (continuous_fst.prodMk h.continuous_uncurry).continuousOn
    fun _ hw => hw

end ZeroFixingInjectionFamily

namespace ZeroFixingInjection

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- By invariance of domain, a continuous self-injection of a finite dimensional real normed space
is an open embedding. -/
theorem isOpenEmbedding (g : ZeroFixingInjection E) : IsOpenEmbedding g.val :=
  g.val.continuous.isOpenEmbedding_of_injective (E := E) (F := E) g.property.1 rfl

end ZeroFixingInjection

end Normed

end TauCeti.Kister
