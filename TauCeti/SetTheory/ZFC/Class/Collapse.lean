/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Rank
public import TauCeti.SetTheory.Ordinal.Small
public import TauCeti.SetTheory.ZFC.Class.Transitive

/-!
# The transitive collapse of a well-founded relation

Let `r` be a well-founded relation on a type `X` that is *set-like*: the predecessors `y` of each
`x`, those with `r y x`, form a small type. There is then exactly one map `c` from `X` to sets with
`c x = {c y | r y x}`, the **collapsing map** `WellFounded.collapse r` of Mostowski. Its range is a
transitive class, and a transitive set when `X` is itself small.

Two elements have the same collapse exactly when they are related by a bisimulation, so the
collapse is injective exactly when `r` is *extensional*, that is, when elements with the same
predecessors are equal. In that case it is an isomorphism from `r` onto membership on its range,
and it is the only isomorphism from `r` onto membership on a transitive class. In particular an
isomorphism between two transitive classes is the identity. The rank of the collapse of `x` is the
rank of `x` in `r`.

The type `X` is not required to be small, so that the collapse applies to relations on proper
classes, such as membership on an inner model or on an ultrapower of the universe of sets.

## Main declarations

* `WellFounded.collapse`: the collapsing map of a set-like well-founded relation.
* `WellFounded.mem_collapse`, `WellFounded.eq_collapse`: its defining property and uniqueness.
* `WellFounded.isTransitive_range_collapse`, `WellFounded.isTransitive_zfsetRange_collapse`: its
  range is a transitive class, and a transitive set when the domain is small.
* `WellFounded.isGreatest_collapse_eq_collapse`, `WellFounded.collapse_eq_collapse_iff`: having the
  same collapse is the largest bisimulation.
* `WellFounded.collapse_injective_iff`, `WellFounded.collapse_mem_collapse_iff`: for an extensional
  relation the collapse is injective and carries the relation to membership.
* `WellFounded.collapseRelIso`: the collapse of an extensional relation, as an isomorphism onto its
  range.
* `WellFounded.eq_collapse_of_isTransitive_range`, `RelIso.coe_apply_eq_collapse`,
  `RelIso.range_collapse_eq`: uniqueness of the isomorphism onto a transitive class.
* `ZFClass.IsTransitive.coe_relIso_apply`, `ZFClass.IsTransitive.eq_of_relIso`: transitive classes
  are rigid.
* `WellFounded.lift_rank_collapse`: the collapse preserves ranks.
* `WellFounded.collapse_mem_eq_id`, `WellFounded.collapse_lt_eq_toZFSet`: membership on the
  universe collapses to itself, and the order of the ordinals to the von Neumann ordinals.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 6
  (Theorem 6.15, the Mostowski collapsing theorem).
-/

public section

universe u v

namespace WellFounded

variable {X : Type v}

section Collapse

variable (r : X → X → Prop) [hwf : WellFounded r] [∀ x, Small.{u} {y // r y x}]

/-- The **collapsing map** of a well-founded relation `r` whose predecessor types are small, defined
by recursion along `r`: the collapse of `x` is the set of the collapses of the predecessors
of `x`. -/
noncomputable def collapse : X → ZFSet.{u} :=
  hwf.fix fun x ih ↦ ZFSet.range fun y : {y // r y x} ↦ ih y.val y.property

/-- The collapse of `x` is the set of the collapses of the predecessors of `x`. -/
theorem collapse_eq_range (x : X) :
    collapse r x = ZFSet.range fun y : {y // r y x} ↦ collapse r y :=
  hwf.fix_eq _ x

variable {r} {x y : X}

/-- The members of the collapse of `x` are the collapses of the predecessors of `x`. -/
@[simp]
theorem mem_collapse {z : ZFSet.{u}} : z ∈ collapse r x ↔ ∃ y, r y x ∧ collapse r y = z := by
  simp [collapse_eq_range r x]

/-- The collapse carries the relation to membership. For an extensional relation the converse
holds, see `WellFounded.collapse_mem_collapse_iff`. -/
theorem collapse_mem_collapse (h : r y x) : collapse.{u} r y ∈ collapse.{u} r x :=
  mem_collapse.2 ⟨y, h, rfl⟩

/-- **Uniqueness of the collapsing map**: a map to sets sending each `x` to the set of its values at
the predecessors of `x` is the collapsing map. -/
theorem eq_collapse {g : X → ZFSet.{u}} (hg : ∀ x z, z ∈ g x ↔ ∃ y, r y x ∧ g y = z) :
    g = collapse r := by
  funext x
  induction x using hwf.induction with
  | _ x ih =>
    ext z
    rw [hg, mem_collapse]
    exact exists_congr fun y ↦ and_congr_right fun hy ↦ by rw [ih y hy]

variable (r) in
/-- The range of the collapsing map is a transitive class. -/
theorem isTransitive_range_collapse : ZFClass.IsTransitive (Set.range (collapse.{u} r)) := by
  refine ZFClass.isTransitive_iff_coe_subset.2 ?_
  rintro _ ⟨x, rfl⟩ z hz
  obtain ⟨y, -, rfl⟩ := mem_collapse.1 hz
  exact Set.mem_range_self y

variable (r) in
/-- When the relation lives on a small type, the range of the collapsing map is a transitive
set. -/
theorem isTransitive_zfsetRange_collapse [Small.{u} X] :
    (ZFSet.range (collapse.{u} r)).IsTransitive := by
  rw [← ZFClass.isTransitive_coe, ZFSet.coe_range]
  exact isTransitive_range_collapse r

/-! ### Elements with the same collapse -/

variable (r) in
/-- Having the same collapse is the largest **bisimulation** of `r`: the largest relation `B` such
that, when `B x y` holds, every predecessor of `x` is related by `B` to a predecessor of `y`, and
every predecessor of `y` is related by `B` to one of `x`. -/
theorem isGreatest_collapse_eq_collapse :
    IsGreatest {B : X → X → Prop | ∀ x y, B x y →
        (∀ a, r a x → ∃ b, r b y ∧ B a b) ∧ ∀ b, r b y → ∃ a, r a x ∧ B a b}
      fun x y ↦ collapse.{u} r x = collapse.{u} r y := by
  refine ⟨fun x y h ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, fun B hB x ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := mem_collapse.1 (h ▸ collapse_mem_collapse ha)
    exact ⟨b, hb, hab.symm⟩
  · exact mem_collapse.1 (h ▸ collapse_mem_collapse hb)
  · induction x using hwf.induction with
    | _ x ih =>
      intro y hxy
      ext z
      simp only [mem_collapse]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨b, hb, hab⟩ := (hB x y hxy).1 a ha
        exact ⟨b, hb, (ih a ha b hab).symm⟩
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨a, ha, hab⟩ := (hB x y hxy).2 b hb
        exact ⟨a, ha, ih a ha b hab⟩

/-- Two elements have the same collapse exactly when some bisimulation of `r` relates them. -/
theorem collapse_eq_collapse_iff :
    collapse.{u} r x = collapse.{u} r y ↔ ∃ B : X → X → Prop, (∀ x y, B x y →
        (∀ a, r a x → ∃ b, r b y ∧ B a b) ∧ ∀ b, r b y → ∃ a, r a x ∧ B a b) ∧ B x y :=
  ⟨fun h ↦ ⟨_, (isGreatest_collapse_eq_collapse r).1, h⟩,
    fun ⟨_, hB, h⟩ ↦ (isGreatest_collapse_eq_collapse r).2 hB x y h⟩

/-! ### Extensional relations -/

/-- The collapse is injective exactly when the relation is extensional, that is, when elements with
the same predecessors are equal. -/
theorem collapse_injective_iff :
    Function.Injective (collapse.{u} r) ↔ ∀ x y, (∀ z, r z x ↔ r z y) → x = y := by
  refine ⟨fun h x y hxy ↦ h ?_, fun hext x ↦ ?_⟩
  · ext z
    simp [hxy]
  · induction x using hwf.induction with
    | _ x ih =>
      refine fun y hxy ↦ hext x y fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨b, hb, hbz⟩ := mem_collapse.1 (hxy ▸ collapse_mem_collapse hz)
        rwa [ih z hz hbz.symm]
      · obtain ⟨a, ha, haz⟩ := mem_collapse.1 (hxy ▸ collapse_mem_collapse hz)
        rwa [← ih a ha haz]

/-- For an extensional relation, the collapse of `y` is a member of the collapse of `x` exactly when
`y` is a predecessor of `x`. -/
theorem collapse_mem_collapse_iff (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) :
    collapse.{u} r y ∈ collapse.{u} r x ↔ r y x := by
  simp [(collapse_injective_iff.2 hext).eq_iff]

/-- **Mostowski's collapsing theorem**: the collapse of an extensional relation `r`, as an
isomorphism from `r` onto membership on the range of the collapsing map, which is a transitive class
by `WellFounded.isTransitive_range_collapse`. -/
noncomputable def collapseRelIso (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) :
    r ≃r fun a b : Set.range (collapse.{u} r) ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u}) where
  toEquiv := .ofInjective _ (collapse_injective_iff.2 hext)
  map_rel_iff' := collapse_mem_collapse_iff hext

/-- The isomorphism `WellFounded.collapseRelIso` is the collapsing map. -/
@[simp]
theorem coe_collapseRelIso_apply (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) (x : X) :
    (collapseRelIso.{u} hext x : ZFSet.{u}) = collapse r x :=
  (rfl)

/-- The inverse of the isomorphism `WellFounded.collapseRelIso` sends the collapse of `x`
to `x`. -/
@[simp]
theorem collapseRelIso_symm_apply_collapse (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) (x : X) :
    (collapseRelIso.{u} hext).symm ⟨collapse r x, Set.mem_range_self x⟩ = x :=
  Equiv.ofInjective_symm_apply (collapse_injective_iff.2 hext) x

/-- A map to sets that carries `r` exactly to membership and whose range is a transitive class is
the collapsing map. -/
theorem eq_collapse_of_isTransitive_range {g : X → ZFSet.{u}}
    (hg : ZFClass.IsTransitive (Set.range g)) (h : ∀ y x, r y x ↔ g y ∈ g x) :
    g = collapse r := by
  refine eq_collapse fun x z ↦ ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hg.mem_trans hz (Set.mem_range_self x)
    exact ⟨y, (h y x).2 hz, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (h y x).1 hy

/-! ### Ranks -/

/-- The collapse preserves ranks: the rank of the set `collapse r x` is the rank of `x` in the
well-founded relation `r`. -/
theorem lift_rank_collapse (x : X) :
    Ordinal.lift.{v} (collapse.{u} r x).rank = Ordinal.lift.{u} (rank r x) := by
  induction x using hwf.induction with
  | _ x ih =>
    refine le_antisymm (le_of_forall_lt fun c hc ↦ ?_) (le_of_forall_lt fun c hc ↦ ?_)
    · obtain ⟨o, ho, rfl⟩ := Ordinal.lt_lift_iff.1 hc
      obtain ⟨z, hz, hoz⟩ := ZFSet.lt_rank_iff.1 ho
      obtain ⟨y, hy, rfl⟩ := mem_collapse.1 hz
      exact (Ordinal.lift_le.2 hoz).trans_lt (ih y hy ▸ Ordinal.lift_lt.2 (rank_lt_of_rel hy))
    · obtain ⟨o, ho, rfl⟩ := Ordinal.lt_lift_iff.1 hc
      rw [rank_eq, Ordinal.lt_iSup_iff] at ho
      obtain ⟨⟨y, hy⟩, hoy⟩ := ho
      exact (Ordinal.lift_le.2 (Order.lt_succ_iff.1 hoy)).trans_lt
        (ih y hy ▸ Ordinal.lift_lt.2 (ZFSet.rank_lt_of_mem (collapse_mem_collapse hy)))

end Collapse

/-! ### Membership and the order of the ordinals -/

/-- The collapse of membership on the universe of sets is the identity. -/
@[simp]
theorem collapse_mem_eq_id : collapse.{u} (fun x y : ZFSet.{u} ↦ x ∈ y) = id :=
  (eq_collapse fun x z ↦ by simp).symm

/-- The collapse of the order of the ordinals sends each ordinal to the corresponding von Neumann
ordinal. Its range is the class of all ordinals, which is not a set. -/
@[simp]
theorem collapse_lt_eq_toZFSet :
    collapse.{u} (fun a b : Ordinal.{u} ↦ a < b) = Ordinal.toZFSet :=
  (eq_collapse fun _ _ ↦ Ordinal.mem_toZFSet_iff).symm

end WellFounded

/-! ### Isomorphisms onto transitive classes -/

namespace RelIso

variable {X : Type v} {r : X → X → Prop} [WellFounded r] [∀ x, Small.{u} {y // r y x}]
  {C : ZFClass.{u}}

/-- **Uniqueness of the collapsing isomorphism**: an isomorphism from `r` onto membership on a
transitive class is the collapsing map. -/
theorem coe_apply_eq_collapse (e : r ≃r fun a b : C ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u}))
    (hC : C.IsTransitive) (x : X) : (e x : ZFSet.{u}) = WellFounded.collapse r x := by
  have h : Set.range (fun x ↦ (e x : ZFSet.{u})) = C :=
    (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  exact congrFun (WellFounded.eq_collapse_of_isTransitive_range (g := fun x ↦ (e x : ZFSet.{u}))
    (h.symm ▸ hC) fun y x ↦ e.map_rel_iff.symm) x

/-- A transitive class on which membership is isomorphic to `r` is the range of the collapsing
map. -/
theorem range_collapse_eq (e : r ≃r fun a b : C ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u}))
    (hC : C.IsTransitive) : Set.range (WellFounded.collapse.{u} r) = C := by
  rw [← funext (e.coe_apply_eq_collapse hC)]
  exact (e.surjective.range_comp Subtype.val).trans Subtype.range_coe

end RelIso

namespace ZFClass

variable {C D : ZFClass.{u}}

/-- Membership between the elements of a class of sets is well-founded. -/
instance wellFounded_mem (C : ZFClass.{u}) :
    WellFounded fun a b : C ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u}) :=
  ZFSet.mem_wf.onFun

/-- Membership between the elements of a class of sets is set-like: the elements of the class that
belong to a given set form a small type. -/
instance small_mem (C : ZFClass.{u}) (x : C) :
    Small.{u} {y : C // (y : ZFSet.{u}) ∈ (x : ZFSet.{u})} :=
  small_of_injective (β := (x : ZFSet.{u})) (f := fun y ↦ ⟨y, y.property⟩) fun a b h ↦ by
    simpa [Subtype.ext_iff] using h

/-- **Transitive classes are rigid**: an isomorphism between two transitive classes with their
membership is the identity. By `ZFClass.IsTransitive.eq_of_relIso` the classes are then equal. -/
theorem IsTransitive.coe_relIso_apply (hC : C.IsTransitive) (hD : D.IsTransitive)
    (e : (fun a b : C ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u})) ≃r
      fun a b : D ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u})) (x : C) :
    (e x : ZFSet.{u}) = x :=
  (e.coe_apply_eq_collapse hD x).trans ((RelIso.refl _).coe_apply_eq_collapse hC x).symm

/-- Two transitive classes that are isomorphic with their membership are equal. -/
theorem IsTransitive.eq_of_relIso (hC : C.IsTransitive) (hD : D.IsTransitive)
    (e : (fun a b : C ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u})) ≃r
      fun a b : D ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u})) : C = D := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have h := (e ⟨x, hx⟩).property
    rwa [hC.coe_relIso_apply hD e] at h
  · have h := (e.symm ⟨x, hx⟩).property
    rwa [hD.coe_relIso_apply hC e.symm] at h

end ZFClass
