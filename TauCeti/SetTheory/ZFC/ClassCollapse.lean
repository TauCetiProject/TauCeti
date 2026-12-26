/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.RelIso.Set
public import Mathlib.SetTheory.Ordinal.Rank
public import Mathlib.SetTheory.ZFC.Rank
public import TauCeti.SetTheory.ZFC.Class.Transitive

/-!
# The Mostowski transitive collapse for relations and classes of sets

Let `r` be a well-founded relation on a type `X : Type v` that is *set-like* for a universe `u`,
meaning that the predecessor type `{y // r y x}` is `Small.{u}` for every `x : X`. By
well-founded recursion, the Mostowski collapsing map `ZFSet.collapse r hwf hsmall : X → ZFSet.{u}`
satisfies `z ∈ collapse r x ↔ ∃ y, r y x ∧ collapse r y = z`. Its range is a transitive class
(and a transitive ZFC set `ZFSet.range (collapse r ...)` whenever `X` is `Small.{u}`), it is the
unique map satisfying that recursive membership equation, its kernel is the largest bisimulation
for `r`, and it preserves rank up to universe lifting (`WellFounded.rank`). When `r` is
extensional—distinct elements have distinct predecessor sets—`ZFSet.collapse` is injective and
gives a relation isomorphism `ZFSet.collapseRelIso` from `(X, r)` onto its transitive range.

Specializing to the inherited membership relation `Subrel (· ∈ ·) (· ∈ X)` on a class
`X : ZFClass.{u}`—which is always well-founded and set-like—yields the class collapse
`ZFClass.classCollapse X : X → ZFSet.{u}`. Every transitive subclass `T ⊆ X` is fixed pointwise
(`ZFClass.classCollapse_eq_self_of_isTransitive_subset`), so a transitive class collapses by the
identity (`ZFClass.classCollapse_eq_id_of_isTransitive`). When `X` is extensional
(`ZFClass.IsExtensional`), `classCollapse X` is a relation isomorphism onto a transitive class,
and uniqueness of the collapse yields **rigidity of transitive classes**: any membership-preserving
surjection (in particular any `RelIso`) between transitive classes is the identity and forces the
two classes to coincide (`ZFClass.eq_of_surjective_mem_iff`, `ZFClass.eq_of_relIso`).

## Main declarations

* `ZFSet.collapse`: the Mostowski collapsing map of a set-like well-founded relation.
* `ZFSet.mem_collapse`, `ZFSet.isTransitiveClass_range_collapse`,
  `ZFSet.isTransitive_range_collapse`, `ZFSet.eq_collapse`: defining membership equation,
  transitivity of the range, and uniqueness.
* `ZFSet.IsRelBisimulation`, `ZFSet.collapse_eq_collapse_iff_exists_isRelBisimulation`: kernel of
  the collapse as the largest bisimulation.
* `ZFSet.collapse_injective`, `ZFSet.collapse_mem_collapse_iff`, `ZFSet.collapseRelIso`:
  Mostowski collapsing theorem for extensional set-like well-founded relations.
* `ZFSet.eq_range_collapse_and_eq_collapse_of_surjective`,
  `ZFSet.eq_range_collapse_and_eq_collapse_of_relIso`: uniqueness of a membership-preserving
  surjection or isomorphism onto a transitive class.
* `ZFSet.lift_rank_collapse`, `ZFSet.rank_collapse`: rank preservation against `WellFounded.rank`.
* `ZFSet.collapse_lt_ordinal`, `ZFSet.collapse_mem_self`: canonical collapses of `Ordinal` and
  `ZFSet`.
* `ZFClass.IsExtensional`, `ZFClass.classCollapse`: extensional classes and the Mostowski collapse
  of an arbitrary class of sets.
* `ZFClass.classCollapse_eq_self_of_isTransitive_subset`,
  `ZFClass.classCollapse_eq_self_of_isTransitive_mem`,
  `ZFClass.classCollapse_eq_id_of_isTransitive`, `ZFClass.classCollapse_eq_range_of_coe_subset`:
  action of the class collapse on transitive subclasses, transitive elements, and closed elements.
* `ZFClass.IsExtensional.classCollapseRelIso`: isomorphism of an extensional class onto its
  transitive collapse.
* `ZFClass.eq_of_surjective_mem_iff`, `ZFClass.eq_of_relIso`: rigidity of transitive classes.
* `ZFClass.rank_classCollapse_le`, `ZFClass.lift_rank_classCollapse`: rank bounds and identity.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 6,
  Theorem 6.15 (the Mostowski collapsing theorem).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter I,
  Section I.9 and Chapter III, Section III.5.
-/

public section

universe u v

namespace ZFSet

section Collapse

variable {X : Type v} (r : X → X → Prop)

/-- The **Mostowski collapsing map** of a well-founded relation `r` whose predecessor sets
`{y // r y x}` are `Small.{u}`. It is defined by well-founded recursion via
`collapse r x = {collapse r y | r y x}`. -/
noncomputable def collapse (hwf : WellFounded r) (hsmall : ∀ x, Small.{u} {y // r y x}) :
    X → ZFSet.{u} :=
  hwf.fix fun x ih ↦
    have := hsmall x
    ZFSet.range fun y : {y // r y x} ↦ ih y.val y.property

variable {r}

/-- The recursive equation for `ZFSet.collapse` as a `ZFSet.range`. -/
theorem collapse_eq_range (hwf : WellFounded r) (hsmall : ∀ x, Small.{u} {y // r y x}) (x : X) :
    collapse r hwf hsmall x =
      have := hsmall x
      ZFSet.range fun y : {y // r y x} ↦ collapse r hwf hsmall y.val :=
  hwf.fix_eq _ x

/-- An element `z` belongs to `collapse r hwf hsmall x` exactly when it is the collapse of an
`r`-predecessor of `x`. -/
theorem mem_collapse (hwf : WellFounded r) (hsmall : ∀ x, Small.{u} {y // r y x})
    {x : X} {z : ZFSet.{u}} :
    z ∈ collapse r hwf hsmall x ↔ ∃ y, r y x ∧ collapse r hwf hsmall y = z := by
  have := hsmall x
  rw [collapse_eq_range hwf hsmall x, mem_range]
  exact ⟨fun ⟨⟨y, hy⟩, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy⟩, h⟩⟩

/-- The collapsing map sends `r`-related pairs to membership pairs. -/
theorem collapse_mem_collapse (hwf : WellFounded r) (hsmall : ∀ x, Small.{u} {y // r y x})
    {x y : X} (h : r y x) :
    collapse r hwf hsmall y ∈ collapse r hwf hsmall x :=
  (mem_collapse hwf hsmall).2 ⟨y, h, rfl⟩

/-- The range of the Mostowski collapsing map is a transitive class. -/
theorem isTransitiveClass_range_collapse (hwf : WellFounded r)
    (hsmall : ∀ x, Small.{u} {y // r y x}) :
    ZFClass.IsTransitive (Set.range (collapse r hwf hsmall)) := by
  refine ZFClass.isTransitive_iff_coe_subset.2 ?_
  rintro _ ⟨x, rfl⟩ z hz
  obtain ⟨y, _, rfl⟩ := (mem_collapse hwf hsmall).1 hz
  exact ⟨y, rfl⟩

/-- When the domain `X` is `Small.{u}`, the range of `collapse` as a `ZFSet` is a transitive set. -/
theorem isTransitive_range_collapse [Small.{u} X] (hwf : WellFounded r)
    (hsmall : ∀ x, Small.{u} {y // r y x}) :
    (ZFSet.range (collapse r hwf hsmall)).IsTransitive := by
  rw [← ZFClass.isTransitive_coe, coe_range]
  exact isTransitiveClass_range_collapse hwf hsmall

/-- **Uniqueness of the Mostowski collapsing map.** Any map `g : X → ZFSet.{u}` satisfying
`z ∈ g x ↔ ∃ y, r y x ∧ g y = z` equals `collapse r hwf hsmall`. -/
theorem eq_collapse (hwf : WellFounded r) (hsmall : ∀ x, Small.{u} {y // r y x})
    (g : X → ZFSet.{u}) (hg : ∀ x z, z ∈ g x ↔ ∃ y, r y x ∧ g y = z) :
    g = collapse r hwf hsmall := by
  funext x
  induction x using hwf.induction with
  | h x ih =>
    ext z
    rw [hg, mem_collapse]
    exact exists_congr fun y ↦ and_congr_right fun hy ↦ by rw [ih y hy]

/-- A relation `B` on `X` is a *bisimulation* for `r` when `B x x'` implies that every
`r`-predecessor of `x` is `B`-related to an `r`-predecessor of `x'`, and vice versa. -/
def IsRelBisimulation (r B : X → X → Prop) : Prop :=
  ∀ ⦃x x'⦄, B x x' →
    (∀ y, r y x → ∃ y', r y' x' ∧ B y y') ∧
    (∀ y', r y' x' → ∃ y, r y x ∧ B y y')

/-- Forward simulation property of an `r`-bisimulation. -/
theorem IsRelBisimulation.forth {B : X → X → Prop} (hB : IsRelBisimulation r B)
    {x x' y : X} (hxx' : B x x') (hy : r y x) :
    ∃ y', r y' x' ∧ B y y' :=
  (hB hxx').1 y hy

/-- Backward simulation property of an `r`-bisimulation. -/
theorem IsRelBisimulation.back {B : X → X → Prop} (hB : IsRelBisimulation r B)
    {x x' y' : X} (hxx' : B x x') (hy' : r y' x') :
    ∃ y, r y x ∧ B y y' :=
  (hB hxx').2 y' hy'

/-- Equality under `ZFSet.collapse` is a bisimulation for `r`. -/
theorem isRelBisimulation_collapse_eq (hwf : WellFounded r)
    (hsmall : ∀ x, Small.{u} {y // r y x}) :
    IsRelBisimulation r fun x x' ↦ collapse r hwf hsmall x = collapse r hwf hsmall x' := by
  intro x x' hxx'
  refine ⟨fun y hy ↦ ?_, fun y' hy' ↦ ?_⟩
  · have hmem : collapse r hwf hsmall y ∈ collapse r hwf hsmall x' :=
      hxx' ▸ collapse_mem_collapse hwf hsmall hy
    obtain ⟨y', hy', heq⟩ := (mem_collapse hwf hsmall).1 hmem
    exact ⟨y', hy', heq.symm⟩
  · have hmem : collapse r hwf hsmall y' ∈ collapse r hwf hsmall x :=
      hxx'.symm ▸ collapse_mem_collapse hwf hsmall hy'
    obtain ⟨y, hy, heq⟩ := (mem_collapse hwf hsmall).1 hmem
    exact ⟨y, hy, heq⟩

/-- Any two elements related by an `r`-bisimulation have the same Mostowski collapse. -/
theorem collapse_eq_of_isRelBisimulation (hwf : WellFounded r)
    (hsmall : ∀ x, Small.{u} {y // r y x}) {B : X → X → Prop} (hB : IsRelBisimulation r B)
    {x x' : X} (hxx' : B x x') :
    collapse r hwf hsmall x = collapse r hwf hsmall x' := by
  induction x using hwf.induction generalizing x' with
  | h x ih =>
    ext z
    rw [mem_collapse, mem_collapse]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨y', hy', hBy⟩ := hB.forth hxx' hy
      exact ⟨y', hy', (ih y hy hBy).symm⟩
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨y, hy, hBy⟩ := hB.back hxx' hy'
      exact ⟨y, hy, ih y hy hBy⟩

/-- Two elements have the same Mostowski collapse exactly when they are related by some
`r`-bisimulation (equivalently, by the largest `r`-bisimulation). -/
theorem collapse_eq_collapse_iff_exists_isRelBisimulation (hwf : WellFounded r)
    (hsmall : ∀ x, Small.{u} {y // r y x}) {x x' : X} :
    collapse r hwf hsmall x = collapse r hwf hsmall x' ↔
      ∃ B, IsRelBisimulation r B ∧ B x x' :=
  ⟨fun h ↦ ⟨_, isRelBisimulation_collapse_eq hwf hsmall, h⟩,
    fun ⟨_, hB, h⟩ ↦ collapse_eq_of_isRelBisimulation hwf hsmall hB h⟩

/-- **Injectivity of the Mostowski collapse.** If `r` is extensional, then `collapse r` is
injective. -/
theorem collapse_injective (hwf : WellFounded r) (hsmall : ∀ x, Small.{u} {y // r y x})
    (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) :
    Function.Injective (collapse r hwf hsmall) := by
  intro x
  induction x using hwf.induction with
  | h x ih =>
    intro y hxy
    refine hext x y fun z ↦ ⟨fun hzx ↦ ?_, fun hzy ↦ ?_⟩
    · have hmem : collapse r hwf hsmall z ∈ collapse r hwf hsmall y :=
        hxy ▸ collapse_mem_collapse hwf hsmall hzx
      obtain ⟨w, hwy, hwz⟩ := (mem_collapse hwf hsmall).1 hmem
      rwa [ih z hzx hwz.symm]
    · have hmem : collapse r hwf hsmall z ∈ collapse r hwf hsmall x :=
        hxy.symm ▸ collapse_mem_collapse hwf hsmall hzy
      obtain ⟨w, hwx, hwz⟩ := (mem_collapse hwf hsmall).1 hmem
      rwa [← ih w hwx hwz]

/-- **Mostowski collapsing theorem (membership equivalence).** For an extensional set-like
well-founded relation `r`, `collapse r` carries `r` faithfully to `∈`. -/
theorem collapse_mem_collapse_iff (hwf : WellFounded r) (hsmall : ∀ x, Small.{u} {y // r y x})
    (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) {x y : X} :
    collapse r hwf hsmall y ∈ collapse r hwf hsmall x ↔ r y x := by
  refine ⟨fun h ↦ ?_, collapse_mem_collapse hwf hsmall⟩
  obtain ⟨z, hzx, hzy⟩ := (mem_collapse hwf hsmall).1 h
  rwa [← collapse_injective hwf hsmall hext hzy]

/-- For an extensional set-like well-founded relation `r`, the Mostowski collapse gives a relation
isomorphism from `(X, r)` onto its transitive range with inherited membership. -/
noncomputable def collapseRelIso (hwf : WellFounded r) (hsmall : ∀ x, Small.{u} {y // r y x})
    (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) :
    r ≃r Subrel (· ∈ ·) (· ∈ Set.range (collapse r hwf hsmall)) where
  toEquiv := Equiv.ofBijective
    (Set.rangeFactorization (collapse r hwf hsmall))
    ⟨fun _ _ h ↦ collapse_injective hwf hsmall hext (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  map_rel_iff' := collapse_mem_collapse_iff hwf hsmall hext

/-- The underlying set of `collapseRelIso hwf hsmall hext x` is `collapse r hwf hsmall x`. -/
@[simp]
theorem coe_collapseRelIso_apply (hwf : WellFounded r) (hsmall : ∀ x, Small.{u} {y // r y x})
    (hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) (x : X) :
    ((collapseRelIso hwf hsmall hext x : Set.range (collapse r hwf hsmall)) : ZFSet.{u}) =
      collapse r hwf hsmall x := by
  rfl

/-- **Uniqueness of the transitive collapse.** Any surjection `e : X → C` onto a transitive class
`C` satisfying `r y x ↔ (e y : ZFSet) ∈ (e x : ZFSet)` coincides with `collapse r`, and `C`
coincides with the range of `collapse r`. Extensionality of `r` and injectivity of `e` are not
needed. -/
theorem eq_range_collapse_and_eq_collapse_of_surjective (hwf : WellFounded r)
    (hsmall : ∀ x, Small.{u} {y // r y x}) {C : ZFClass.{u}} (hC : C.IsTransitive)
    (e : X → C) (hsurj : Function.Surjective e)
    (hrel : ∀ x y, r y x ↔ (e y : ZFSet.{u}) ∈ (e x : ZFSet.{u})) :
    C = Set.range (collapse r hwf hsmall) ∧ ∀ x, (e x : ZFSet.{u}) = collapse r hwf hsmall x := by
  have heq : (fun x ↦ (e x : ZFSet.{u})) = collapse r hwf hsmall := by
    refine eq_collapse hwf hsmall (fun x ↦ (e x : ZFSet.{u})) fun x z ↦ ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := hsurj ⟨z, hC.mem_trans hz (e x).property⟩
      have hyz : (e y : ZFSet.{u}) = z := congrArg Subtype.val hy
      exact ⟨y, (hrel x y).2 (hyz.symm ▸ hz), hyz⟩
    · rintro ⟨y, hyx, rfl⟩
      exact (hrel x y).1 hyx
  refine ⟨?_, fun x ↦ congrFun heq x⟩
  ext z
  rw [← heq]
  exact ⟨fun hz ↦ let ⟨x, hx⟩ := hsurj ⟨z, hz⟩; ⟨x, congrArg Subtype.val hx⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ (e x).property⟩

/-- **Uniqueness of the collapsing isomorphism.** If `C` is a transitive class and `e` is a
relation isomorphism from `(X, r)` onto `(C, ∈)`, then `C` is the range of `collapse r` and `e`
agrees pointwise with `collapse r`. -/
theorem eq_range_collapse_and_eq_collapse_of_relIso (hwf : WellFounded r)
    (hsmall : ∀ x, Small.{u} {y // r y x}) {C : ZFClass.{u}} (hC : C.IsTransitive)
    (e : r ≃r Subrel (· ∈ ·) (· ∈ C)) :
    C = Set.range (collapse r hwf hsmall) ∧ ∀ x, (e x : ZFSet.{u}) = collapse r hwf hsmall x :=
  eq_range_collapse_and_eq_collapse_of_surjective hwf hsmall hC e e.surjective
    fun _ _ ↦ e.map_rel_iff.symm

/-- **Rank of the Mostowski collapse.** Up to universe lifting, the von Neumann rank of
`collapse r x` equals the `WellFounded.rank` of `x` in `(X, r)`. -/
theorem lift_rank_collapse (hwf : WellFounded r) (hsmall : ∀ x, Small.{u} {y // r y x}) (x : X) :
    Ordinal.lift.{v, u} (rank (collapse r hwf hsmall x)) =
      Ordinal.lift.{u, v} (@WellFounded.rank X r hwf x) := by
  have := hwf
  induction x using hwf.induction with
  | h x ih =>
    refine le_antisymm (le_of_forall_lt fun a ha ↦ ?_) (le_of_forall_lt fun a ha ↦ ?_)
    · obtain ⟨o, ho, rfl⟩ := Ordinal.lt_lift_iff.1 ha
      obtain ⟨z, hz, hoz⟩ := lt_rank_iff.1 ho
      obtain ⟨y, hyx, rfl⟩ := (mem_collapse hwf hsmall).1 hz
      calc Ordinal.lift.{v, u} o
          ≤ Ordinal.lift.{v, u} (rank (collapse r hwf hsmall y)) := Ordinal.lift_le.2 hoz
        _ = Ordinal.lift.{u, v} (@WellFounded.rank X r hwf y) := ih y hyx
        _ < Ordinal.lift.{u, v} (@WellFounded.rank X r hwf x) :=
          Ordinal.lift_lt.2 (WellFounded.rank_lt_of_rel hyx)
    · obtain ⟨o, ho, rfl⟩ := Ordinal.lt_lift_iff.1 ha
      rw [WellFounded.rank_eq, Ordinal.lt_iSup_iff] at ho
      obtain ⟨⟨y, hyx⟩, hoy⟩ := ho
      rw [Order.lt_succ_iff] at hoy
      calc Ordinal.lift.{u, v} o
          ≤ Ordinal.lift.{u, v} (@WellFounded.rank X r hwf y) := Ordinal.lift_le.2 hoy
        _ = Ordinal.lift.{v, u} (rank (collapse r hwf hsmall y)) := (ih y hyx).symm
        _ < Ordinal.lift.{v, u} (rank (collapse r hwf hsmall x)) :=
          Ordinal.lift_lt.2 (rank_lt_of_mem (collapse_mem_collapse hwf hsmall hyx))

/-- When `X : Type u` lives in the same universe as `ZFSet.{u}`, the von Neumann rank of
`collapse r x` equals `WellFounded.rank r x`. -/
theorem rank_collapse {X : Type u} {r : X → X → Prop} (hwf : WellFounded r)
    (hsmall : ∀ x, Small.{u} {y // r y x}) (x : X) :
    rank (collapse r hwf hsmall x) = @WellFounded.rank X r hwf x := by
  simpa using lift_rank_collapse hwf hsmall x

end Collapse

section CanonicalExamples

/-- The initial segment `{β : Ordinal.{u} // β < α}` is `Small.{u}`. -/
theorem small_lt_ordinal (α : Ordinal.{u}) : Small.{u} {β : Ordinal.{u} // β < α} := by
  refine small_of_injective (α := {β : Ordinal.{u} // β < α}) (β := α.toZFSet)
    (f := fun β ↦ ⟨β.val.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 β.property⟩) ?_
  intro a b h
  exact Subtype.ext (Ordinal.toZFSet_injective (congrArg Subtype.val h))

/-- The Mostowski collapse of `(Ordinal.{u}, <)` is `Ordinal.toZFSet`. -/
theorem collapse_lt_ordinal
    (hsmall : ∀ α : Ordinal.{u}, Small.{u} {β : Ordinal.{u} // β < α} := small_lt_ordinal) :
    collapse (· < ·) wellFounded_lt hsmall = Ordinal.toZFSet.{u} :=
  (eq_collapse wellFounded_lt hsmall Ordinal.toZFSet.{u} fun _ _ ↦ Ordinal.mem_toZFSet_iff).symm

/-- The range of the Mostowski collapse of `(Ordinal.{u}, <)` is the class of all von Neumann
ordinals. -/
theorem range_collapse_lt_ordinal
    (hsmall : ∀ α : Ordinal.{u}, Small.{u} {β : Ordinal.{u} // β < α} := small_lt_ordinal) :
    Set.range (collapse (· < ·) wellFounded_lt hsmall) = {x : ZFSet.{u} | x.IsOrdinal} := by
  rw [collapse_lt_ordinal hsmall]
  ext x
  exact isOrdinal_iff_mem_range_toZFSet.symm

/-- The Mostowski collapse of `(ZFSet.{u}, ∈)` is the identity. -/
theorem collapse_mem_self
    (hsmall : ∀ x : ZFSet.{u}, Small.{u} {y : ZFSet.{u} // y ∈ x} := fun x ↦ x.small_coe) :
    collapse (· ∈ ·) mem_wf hsmall = id := by
  refine (eq_collapse mem_wf hsmall id fun x z ↦ ?_).symm
  exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩

end CanonicalExamples

end ZFSet

namespace ZFClass

variable {C D T X : ZFClass.{u}}

/-- A class `X` of sets is *extensional* when distinct elements of `X` have distinct sets of
members in `X`. -/
def IsExtensional (X : ZFClass.{u}) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (∀ z ∈ X, z ∈ x ↔ z ∈ y) → x = y

/-- Characterization of extensionality of a class. -/
theorem isExtensional_iff :
    X.IsExtensional ↔ ∀ x ∈ X, ∀ y ∈ X, (∀ z ∈ X, z ∈ x ↔ z ∈ y) → x = y :=
  Iff.rfl

/-- Two members of an extensional class that share the same members in the class are equal. -/
theorem IsExtensional.eq_of_forall_mem_iff (hX : X.IsExtensional) {x y : ZFSet.{u}}
    (hx : x ∈ X) (hy : y ∈ X) (h : ∀ z ∈ X, z ∈ x ↔ z ∈ y) : x = y :=
  hX x hx y hy h

/-- Every transitive class is extensional: all members of its elements belong to the class. -/
theorem IsTransitive.isExtensional (hC : C.IsTransitive) : C.IsExtensional :=
  fun _ hx _ hy h ↦ ZFSet.ext fun z ↦
    ⟨fun hzx ↦ (h z (hC.mem_trans hzx hx)).1 hzx, fun hzy ↦ (h z (hC.mem_trans hzy hy)).2 hzy⟩

/-- Membership restricted to any class of sets is well-founded. -/
theorem wellFounded_subrel_mem (X : ZFClass.{u}) : WellFounded (Subrel (· ∈ ·) (· ∈ X)) :=
  (Subrel.relEmbedding (· ∈ ·) (· ∈ X)).wellFounded ZFSet.mem_wf

/-- Membership restricted to any class of sets is set-like: the members of `x` lying in `X` form a
`Small.{u}` type. -/
theorem small_subrel_mem (X : ZFClass.{u}) (x : X) :
    Small.{u} {y : X // Subrel (· ∈ ·) (· ∈ X) y x} := by
  refine small_of_injective (β := (x.val : ZFSet.{u}))
    (f := fun y : {y : X // Subrel (· ∈ ·) (· ∈ X) y x} ↦ ⟨y.val.val, y.property⟩) ?_
  rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h
  have hab : a = b := congrArg Subtype.val h
  subst hab
  rfl

/-- The **Mostowski collapse of a class of sets** `X : ZFClass.{u}` along its inherited
membership relation `Subrel (· ∈ ·) (· ∈ X)`. -/
noncomputable def classCollapse (X : ZFClass.{u}) : X → ZFSet.{u} :=
  ZFSet.collapse (Subrel (· ∈ ·) (· ∈ X)) (wellFounded_subrel_mem X) (small_subrel_mem X)

/-- An element `z` belongs to `classCollapse X x` exactly when it is the collapse of a member of
`x` lying in `X`. -/
theorem mem_classCollapse {x : X} {z : ZFSet.{u}} :
    z ∈ classCollapse X x ↔ ∃ y : X, (y : ZFSet.{u}) ∈ (x : ZFSet.{u}) ∧ classCollapse X y = z :=
  ZFSet.mem_collapse (wellFounded_subrel_mem X) (small_subrel_mem X)

/-- The class collapse maps membership in `X` to membership in `ZFSet`. -/
theorem classCollapse_mem_classCollapse {x y : X} (h : (y : ZFSet.{u}) ∈ (x : ZFSet.{u})) :
    classCollapse X y ∈ classCollapse X x :=
  ZFSet.collapse_mem_collapse (wellFounded_subrel_mem X) (small_subrel_mem X) h

/-- The range of `classCollapse X` is a transitive class. -/
theorem isTransitive_range_classCollapse (X : ZFClass.{u}) :
    IsTransitive (Set.range (classCollapse X)) :=
  ZFSet.isTransitiveClass_range_collapse (wellFounded_subrel_mem X) (small_subrel_mem X)

/-- When `X` is `Small.{u}`, the range of `classCollapse X` as a `ZFSet` is a transitive set. -/
theorem isTransitive_zfRange_classCollapse (X : ZFClass.{u}) [Small.{u} X] :
    (ZFSet.range (classCollapse X)).IsTransitive :=
  ZFSet.isTransitive_range_collapse (wellFounded_subrel_mem X) (small_subrel_mem X)

/-- **Uniqueness of the class collapse.** Any map `g : X → ZFSet.{u}` satisfying
`z ∈ g x ↔ ∃ y : X, (y : ZFSet) ∈ (x : ZFSet) ∧ g y = z` equals `classCollapse X`. -/
theorem eq_classCollapse (g : X → ZFSet.{u})
    (hg : ∀ x z, z ∈ g x ↔ ∃ y : X, (y : ZFSet.{u}) ∈ (x : ZFSet.{u}) ∧ g y = z) :
    g = classCollapse X :=
  ZFSet.eq_collapse (wellFounded_subrel_mem X) (small_subrel_mem X) g hg

/-- Every element of a transitive subclass `T ⊆ X` is fixed by the class collapse of `X`. -/
theorem classCollapse_eq_self_of_isTransitive_subset (hT : T.IsTransitive) (hTX : T ⊆ X)
    {x : X} (hx : (x : ZFSet.{u}) ∈ T) : classCollapse X x = x := by
  rcases x with ⟨a, ha⟩
  induction a using ZFSet.inductionOn with
  | h a ih =>
    ext z
    rw [mem_classCollapse]
    constructor
    · rintro ⟨⟨b, hbX⟩, hba, rfl⟩
      rwa [ih b hba hbX (hT.mem_trans hba hx)]
    · intro hza
      have hzT : z ∈ T := hT.mem_trans hza hx
      exact ⟨⟨z, hTX hzT⟩, hza, ih z hza (hTX hzT) hzT⟩

/-- If `x ∈ X` is itself a transitive set with all its members in `X`, then `classCollapse X` fixes
`x`. -/
theorem classCollapse_eq_self_of_isTransitive_mem {x : X}
    (hxt : (x : ZFSet.{u}).IsTransitive) (hsub : ((x : ZFSet.{u}) : Set ZFSet.{u}) ⊆ X) :
    classCollapse X x = x := by
  have hT : IsTransitive (insert (x : ZFSet.{u}) ((x : ZFSet.{u}) : Set ZFSet.{u})) := by
    refine isTransitive_iff_coe_subset.2 ?_
    rintro a (rfl | ha) b hb
    · exact Or.inr hb
    · exact Or.inr (hxt.mem_trans hb ha)
  exact classCollapse_eq_self_of_isTransitive_subset hT (Set.insert_subset x.property hsub)
    (Set.mem_insert _ _)

/-- **Identity on transitive classes.** For a transitive class `X`, `classCollapse X` is the
identity on elements of `X`. -/
theorem classCollapse_eq_id_of_isTransitive (hX : X.IsTransitive) (x : X) :
    classCollapse X x = x :=
  classCollapse_eq_self_of_isTransitive_subset hX (Set.Subset.refl X) x.property

/-- The range of `classCollapse X` on a transitive class `X` is `X` itself. -/
theorem range_classCollapse_of_isTransitive (hX : X.IsTransitive) :
    Set.range (classCollapse X) = X := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨⟨z, hz⟩, classCollapse_eq_id_of_isTransitive hX ⟨z, hz⟩⟩⟩
  rintro ⟨x, rfl⟩
  rw [classCollapse_eq_id_of_isTransitive hX x]
  exact x.property

/-- If `x ∈ X` has all its members in `X`, then `classCollapse X x` is the set of collapses of
the members of `x`. -/
theorem classCollapse_eq_range_of_coe_subset {x : X}
    (hx : ((x : ZFSet.{u}) : Set ZFSet.{u}) ⊆ X) :
    classCollapse X x =
      ZFSet.range fun y : (x : ZFSet.{u}) ↦ classCollapse X ⟨y.val, hx y.property⟩ := by
  ext z
  rw [mem_classCollapse, ZFSet.mem_range]
  exact ⟨fun ⟨⟨y, _⟩, hyx, hyz⟩ ↦ ⟨⟨y, hyx⟩, hyz⟩,
    fun ⟨⟨y, hyx⟩, hyz⟩ ↦ ⟨⟨y, hx hyx⟩, hyx, hyz⟩⟩

private theorem IsExtensional.subrel_ext (hX : X.IsExtensional) :
    ∀ x y : X, (∀ z : X, Subrel (· ∈ ·) (· ∈ X) z x ↔ Subrel (· ∈ ·) (· ∈ X) z y) → x = y :=
  fun x y h ↦ Subtype.ext <| hX.eq_of_forall_mem_iff x.property y.property fun z hz ↦ h ⟨z, hz⟩

/-- For an extensional class `X`, the class collapse `classCollapse X` is injective. -/
theorem IsExtensional.classCollapse_injective (hX : X.IsExtensional) :
    Function.Injective (classCollapse X) :=
  ZFSet.collapse_injective (wellFounded_subrel_mem X) (small_subrel_mem X) hX.subrel_ext

/-- For an extensional class `X`, `classCollapse X` preserves and reflects membership. -/
theorem IsExtensional.classCollapse_mem_classCollapse_iff (hX : X.IsExtensional) {x y : X} :
    classCollapse X y ∈ classCollapse X x ↔ (y : ZFSet.{u}) ∈ (x : ZFSet.{u}) :=
  ZFSet.collapse_mem_collapse_iff (wellFounded_subrel_mem X) (small_subrel_mem X) hX.subrel_ext

/-- **Mostowski collapse of an extensional class.** For an extensional class `X`, `classCollapse X`
gives a relation isomorphism from `(X, ∈)` onto its transitive range with inherited membership. -/
noncomputable def IsExtensional.classCollapseRelIso (hX : X.IsExtensional) :
    Subrel (· ∈ ·) (· ∈ X) ≃r Subrel (· ∈ ·) (· ∈ Set.range (classCollapse X)) :=
  ZFSet.collapseRelIso (wellFounded_subrel_mem X) (small_subrel_mem X) hX.subrel_ext

/-- The underlying set of `hX.classCollapseRelIso x` is `classCollapse X x`. -/
@[simp]
theorem IsExtensional.coe_classCollapseRelIso_apply (hX : X.IsExtensional) (x : X) :
    ((hX.classCollapseRelIso x : Set.range (classCollapse X)) : ZFSet.{u}) =
      classCollapse X x := by
  rfl

/-- **Uniqueness of the transitive collapse for classes.** Any membership-preserving surjection
from `X` onto a transitive class `C` agrees with `classCollapse X` and forces `C` to be its
range. -/
theorem eq_range_classCollapse_and_eq_classCollapse_of_surjective (hC : C.IsTransitive)
    (e : X → C) (hsurj : Function.Surjective e)
    (hmem : ∀ x y : X, (y : ZFSet.{u}) ∈ (x : ZFSet.{u}) ↔
      (e y : ZFSet.{u}) ∈ (e x : ZFSet.{u})) :
    C = Set.range (classCollapse X) ∧ ∀ x, (e x : ZFSet.{u}) = classCollapse X x :=
  ZFSet.eq_range_collapse_and_eq_collapse_of_surjective
    (wellFounded_subrel_mem X) (small_subrel_mem X) hC e hsurj hmem

/-- **Uniqueness of the collapsing isomorphism for classes.** Any relation isomorphism from
`(X, ∈)` onto a transitive class `(C, ∈)` agrees with `classCollapse X` and forces `C` to be its
range. -/
theorem eq_range_classCollapse_and_eq_classCollapse_of_relIso (hC : C.IsTransitive)
    (e : Subrel (· ∈ ·) (· ∈ X) ≃r Subrel (· ∈ ·) (· ∈ C)) :
    C = Set.range (classCollapse X) ∧ ∀ x, (e x : ZFSet.{u}) = classCollapse X x :=
  ZFSet.eq_range_collapse_and_eq_collapse_of_relIso
    (wellFounded_subrel_mem X) (small_subrel_mem X) hC e

/-- **Rigidity of transitive classes (surjective form).** Any membership-preserving surjection
between two transitive classes is the identity, and the two classes are equal. -/
theorem eq_of_surjective_mem_iff (hC : C.IsTransitive) (hD : D.IsTransitive)
    (e : C → D) (hsurj : Function.Surjective e)
    (hmem : ∀ x y : C, (y : ZFSet.{u}) ∈ (x : ZFSet.{u}) ↔
      (e y : ZFSet.{u}) ∈ (e x : ZFSet.{u})) :
    C = D ∧ ∀ x : C, (e x : ZFSet.{u}) = x := by
  obtain ⟨hD_eq, he_eq⟩ :=
    eq_range_classCollapse_and_eq_classCollapse_of_surjective hD e hsurj hmem
  rw [range_classCollapse_of_isTransitive hC] at hD_eq
  exact ⟨hD_eq.symm, fun x ↦ (he_eq x).trans (classCollapse_eq_id_of_isTransitive hC x)⟩

/-- **Rigidity of transitive classes.** Any relation isomorphism between two transitive classes
under inherited membership is the identity, and the two classes are equal. -/
theorem eq_of_relIso (hC : C.IsTransitive) (hD : D.IsTransitive)
    (e : Subrel (· ∈ ·) (· ∈ C) ≃r Subrel (· ∈ ·) (· ∈ D)) :
    C = D ∧ ∀ x : C, (e x : ZFSet.{u}) = x :=
  eq_of_surjective_mem_iff hC hD e e.surjective fun _ _ ↦ e.map_rel_iff.symm

/-- Collapsing a class never increases the von Neumann rank of an element. -/
theorem rank_classCollapse_le (X : ZFClass.{u}) (x : X) :
    ZFSet.rank (classCollapse X x) ≤ ZFSet.rank (x : ZFSet.{u}) := by
  rcases x with ⟨a, ha⟩
  induction a using ZFSet.inductionOn with
  | h a ih =>
    refine ZFSet.rank_le_iff.2 fun z hz ↦ ?_
    obtain ⟨⟨b, hbX⟩, hba, rfl⟩ := mem_classCollapse.1 hz
    exact (ih b hba hbX).trans_lt (ZFSet.rank_lt_of_mem hba)

/-- Up to universe lifting, the von Neumann rank of `classCollapse X x` equals the
`WellFounded.rank` of `x` under membership restricted to `X`. -/
theorem lift_rank_classCollapse (X : ZFClass.{u}) (x : X) :
    Ordinal.lift.{u + 1, u} (ZFSet.rank (classCollapse X x)) =
      @WellFounded.rank X (Subrel (· ∈ ·) (· ∈ X)) (wellFounded_subrel_mem X) x :=
  (ZFSet.lift_rank_collapse (wellFounded_subrel_mem X) (small_subrel_mem X) x).trans
    (Ordinal.lift_id'.{u, u + 1} _)

end ZFClass

/-! ### Sharpness examples -/

section SharpnessExamples

/-- The empty relation on `ℕ` is well-founded and set-like, yet not extensional; its Mostowski
collapse is constantly `∅`, so injectivity requires extensionality. -/
example :
    ∃ (hwf : WellFounded (fun _ _ : ℕ ↦ False))
      (hsmall : ∀ _ : ℕ, Small.{u} (Subtype fun _ : ℕ ↦ False)),
      (∀ n : ℕ, ZFSet.collapse (fun _ _ : ℕ ↦ False) hwf hsmall n = ∅) ∧
      ¬ Function.Injective (ZFSet.collapse (fun _ _ : ℕ ↦ False) hwf hsmall) := by
  have hwf : WellFounded (fun _ _ : ℕ ↦ False) := ⟨fun n ↦ ⟨n, fun _ h ↦ h.elim⟩⟩
  have hsmall : ∀ _ : ℕ, Small.{u} (Subtype fun _ : ℕ ↦ False) := fun _ ↦ inferInstance
  have hconst : ∀ n : ℕ, ZFSet.collapse (fun _ _ : ℕ ↦ False) hwf hsmall n = ∅ := fun n ↦ by
    ext z
    simp [ZFSet.mem_collapse]
  refine ⟨hwf, hsmall, hconst, fun hinj ↦ ?_⟩
  have h01 : (0 : ℕ) = 1 := hinj ((hconst 0).trans (hconst 1).symm)
  exact Nat.zero_ne_one h01

/-- On `Fin 3` with the single edge `0 < 2`, `r` is well-founded and set-like, yet not
extensional (`0` and `1` have the same empty predecessor set). Here `collapse 1 ∈ collapse 2`
even though `¬ r 1 2`, showing extensionality is necessary for `collapse_mem_collapse_iff`. -/
example :
    let r : Fin 3 → Fin 3 → Prop := fun a b ↦ a = 0 ∧ b = 2
    ∃ (hwf : WellFounded r) (hsmall : ∀ x : Fin 3, Small.{u} {y : Fin 3 // r y x}),
      ZFSet.collapse r hwf hsmall 1 ∈ ZFSet.collapse r hwf hsmall 2 ∧ ¬ r 1 2 := by
  intro r
  have hwf : WellFounded r := ⟨fun a ↦ ⟨a, fun b ⟨hb, _⟩ ↦ ⟨b, fun _ ⟨_, hc⟩ ↦ by
    rw [hb] at hc; exact absurd hc (by decide)⟩⟩⟩
  have hsmall : ∀ x : Fin 3, Small.{u} {y : Fin 3 // r y x} := fun _ ↦ inferInstance
  have h0 : ZFSet.collapse r hwf hsmall 0 = ∅ := by
    ext z; simp [ZFSet.mem_collapse, r]
  have h1 : ZFSet.collapse r hwf hsmall 1 = ∅ := by
    ext z; simp [ZFSet.mem_collapse, r]
  refine ⟨hwf, hsmall, ?_, by decide⟩
  rw [h1, ← h0]
  exact ZFSet.collapse_mem_collapse hwf hsmall ⟨rfl, rfl⟩

/-- The successor relation `r y x ↔ y = x + 1` on `ℕ` is extensional and set-like, yet not
well-founded; no map `g : ℕ → ZFSet.{u}` satisfies `z ∈ g x ↔ ∃ y, y = x + 1 ∧ g y = z`. -/
example :
    ¬ ∃ g : ℕ → ZFSet.{u}, ∀ x z, z ∈ g x ↔ ∃ y, y = x + 1 ∧ g y = z := by
  rintro ⟨g, hg⟩
  have hmem : ∀ n : ℕ, g (n + 1) ∈ g n := fun n ↦ (hg n (g (n + 1))).2 ⟨n + 1, rfl, rfl⟩
  have hne : (Set.range g).Nonempty := ⟨g 0, 0, rfl⟩
  obtain ⟨m, ⟨n, rfl⟩, hmin⟩ := ZFSet.mem_wf.has_min (Set.range g) hne
  exact hmin (g (n + 1)) ⟨n + 1, rfl⟩ (hmem n)

/-- Adjoining a top element `none` above all of `ZFSet.{u}` yields a well-founded, extensional
relation on `Option ZFSet.{u}` that is not set-like for `u`. No map `g : Option ZFSet.{u} →
ZFSet.{u}` satisfies the collapsing equation, showing that set-likeness (`hsmall`) is necessary. -/
example :
    let r : Option ZFSet.{u} → Option ZFSet.{u} → Prop := fun a b ↦
      match a, b with
      | some x, some y => x ∈ y
      | some _, none => True
      | none, _ => False
    WellFounded r ∧ (∀ x y, (∀ z, r z x ↔ r z y) → x = y) ∧
      ¬ ∃ g : Option ZFSet.{u} → ZFSet.{u}, ∀ x z, z ∈ g x ↔ ∃ y, r y x ∧ g y = z := by
  intro r
  have hacc : ∀ a : ZFSet.{u}, Acc r (some a) := fun a ↦ by
    induction a using ZFSet.inductionOn with
    | h a ih =>
      refine ⟨some a, ?_⟩
      rintro (_ | b) h
      · exact h.elim
      · exact ih b h
  have hwf : WellFounded r := ⟨fun x ↦ match x with
    | some a => hacc a
    | none => ⟨none, fun y hy ↦ match y with | some a => hacc a | none => hy.elim⟩⟩
  have hext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact (ZFSet.mem_irrefl b ((h (some b)).1 trivial)).elim
    · exact (ZFSet.mem_irrefl a ((h (some a)).2 trivial)).elim
    · exact congrArg some (ZFSet.ext fun z ↦ h (some z))
  refine ⟨hwf, hext, ?_⟩
  rintro ⟨g, hg⟩
  have hsome : ∀ a : ZFSet.{u}, g (some a) = a := fun a ↦ by
    induction a using ZFSet.inductionOn with
    | h a ih =>
      ext z
      rw [hg]
      refine ⟨?_, fun hz ↦ ⟨some z, hz, ih z hz⟩⟩
      rintro ⟨_ | b, hb, rfl⟩
      · exact hb.elim
      · rwa [ih b hb]
  exact ZFSet.mem_irrefl (g none) ((hg none (g none)).2 ⟨some (g none), trivial, hsome (g none)⟩)

/-- The class `X = {∅, {{∅}}}` is not extensional (neither element has a member in `X`), and its
class collapse is constantly `∅`. -/
example :
    let X : ZFClass.{u} := {∅, ({{∅}} : ZFSet.{u})}
    ¬ X.IsExtensional ∧ ∀ x : X, ZFClass.classCollapse X x = ∅ := by
  intro X
  have hne : (∅ : ZFSet.{u}) ≠ {{∅}} := fun h ↦ by
    have hmem : ({∅} : ZFSet.{u}) ∈ ({{∅}} : ZFSet.{u}) := ZFSet.mem_singleton.2 rfl
    rw [← h] at hmem
    exact ZFSet.notMem_empty _ hmem
  have hno : ∀ x : X, ∀ y : X, (y : ZFSet.{u}) ∉ (x : ZFSet.{u}) := by
    rintro ⟨x, rfl | rfl⟩ ⟨y, rfl | rfl⟩ hy
    · exact ZFSet.notMem_empty _ hy
    · exact ZFSet.notMem_empty _ hy
    · have h0 : (∅ : ZFSet.{u}) = {∅} := ZFSet.mem_singleton.1 hy
      have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.2 rfl
      rw [← h0] at hmem
      exact ZFSet.notMem_empty _ hmem
    · exact ZFSet.mem_irrefl _ (ZFSet.mem_singleton.1 hy ▸ hy)
  refine ⟨fun hX ↦ hne (hX.eq_of_forall_mem_iff (.inl rfl) (.inr rfl) fun z hz ↦ ?_), fun x ↦ ?_⟩
  · exact iff_of_false (hno ⟨∅, .inl rfl⟩ ⟨z, hz⟩) (hno ⟨{{∅}}, .inr rfl⟩ ⟨z, hz⟩)
  · ext z
    simp only [ZFClass.mem_classCollapse, ZFSet.notMem_empty, iff_false, not_exists, not_and]
    exact fun y hy _ ↦ hno x y hy

/-- The class `X = {∅, {∅, {∅}}}` is extensional and not transitive; its class collapse sends
`{∅, {∅}}` to `{∅}`, and its range is `{∅, {∅}}`, the von Neumann ordinal `2`. This shows
transitivity is necessary in `ZFClass.classCollapse_eq_id_of_isTransitive`. -/
example :
    let a : ZFSet.{u} := {∅, {∅}}
    let X : ZFClass.{u} := {∅, a}
    X.IsExtensional ∧
      ZFClass.classCollapse X ⟨a, Or.inr rfl⟩ = {∅} ∧
      Set.range (ZFClass.classCollapse X) = ((2 : Ordinal.{u}).toZFSet : Set ZFSet.{u}) := by
  intro a X
  have h0a : (∅ : ZFSet.{u}) ∈ a := ZFSet.mem_pair.2 (.inl rfl)
  have haa : a ∉ a := ZFSet.mem_irrefl a
  have h00 : (∅ : ZFSet.{u}) ∉ (∅ : ZFSet.{u}) := ZFSet.notMem_empty ∅
  have hext : X.IsExtensional := by
    rintro x (rfl | rfl) y (rfl | rfl) h
    · rfl
    · exact (h00 ((h ∅ (.inl rfl)).2 h0a)).elim
    · exact (h00 ((h ∅ (.inl rfl)).1 h0a)).elim
    · rfl
  have hc0 : ZFClass.classCollapse X ⟨∅, .inl rfl⟩ = ∅ := by
    ext z; simp [ZFClass.mem_classCollapse]
  have hca : ZFClass.classCollapse X ⟨a, .inr rfl⟩ = {∅} := by
    ext z
    rw [ZFClass.mem_classCollapse, ZFSet.mem_singleton]
    constructor
    · rintro ⟨⟨y, rfl | rfl⟩, hy, rfl⟩
      · exact hc0
      · exact (haa hy).elim
    · rintro rfl
      exact ⟨⟨∅, .inl rfl⟩, h0a, hc0⟩
  have h2 : ((2 : Ordinal.{u}).toZFSet : Set ZFSet.{u}) = {∅, ({∅} : ZFSet.{u})} := by
    have htwo : (2 : Ordinal.{u}) = (0 + 1) + 1 := by rw [zero_add, one_add_one_eq_two]
    rw [htwo, Ordinal.toZFSet_add_one, Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero,
      ZFSet.coe_insert, ZFSet.coe_insert, ZFSet.coe_empty, Set.pair_comm]
    simp only [insert_empty_eq]
  refine ⟨hext, hca, ?_⟩
  rw [h2]
  ext z
  simp only [Set.mem_range, Subtype.exists, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨y, rfl | rfl, rfl⟩; exacts [.inl hc0, .inr hca],
    by rintro (rfl | rfl); exacts [⟨∅, .inl rfl, hc0⟩, ⟨a, .inr rfl, hca⟩]⟩

/-- Rigidity fails when one class is not transitive: the transitive class `{∅}` and the
nontransitive class `{{∅}}` are relation-isomorphic under inherited membership via `∅ ↦ {∅}`,
yet the two classes are unequal and the isomorphism is not the identity. -/
example :
    let C : ZFClass.{u} := {∅}
    let D : ZFClass.{u} := {{∅}}
    C.IsTransitive ∧ ¬ D.IsTransitive ∧ C ≠ D ∧
      Nonempty (Subrel (· ∈ ·) (· ∈ C) ≃r Subrel (· ∈ ·) (· ∈ D)) := by
  intro C D
  have hC : C.IsTransitive := ZFClass.isTransitive_iff_coe_subset.2 fun x hx y hy ↦ by
    rw [Set.mem_singleton_iff.1 hx] at hy
    exact (ZFSet.notMem_empty y hy).elim
  have h0mem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.2 rfl
  have hne : (∅ : ZFSet.{u}) ≠ {∅} := fun h ↦ by
    rw [← h] at h0mem
    exact ZFSet.notMem_empty ∅ h0mem
  have h1mem : ({∅} : ZFSet.{u}) ∈ D := Set.mem_singleton _
  have hD : ¬ D.IsTransitive := fun h ↦
    hne (Set.mem_singleton_iff.1 (h.mem_trans h0mem h1mem))
  have hCD : C ≠ D := fun h ↦ hD (h ▸ hC)
  refine ⟨hC, hD, hCD, ⟨⟨⟨fun _ ↦ ⟨{∅}, Set.mem_singleton {∅}⟩,
    fun _ ↦ ⟨∅, Set.mem_singleton ∅⟩, ?_, ?_⟩, ?_⟩⟩⟩
  · intro ⟨x, hx⟩; exact Subtype.ext (Set.mem_singleton_iff.1 hx).symm
  · intro ⟨y, hy⟩; exact Subtype.ext (Set.mem_singleton_iff.1 hy).symm
  · intro ⟨x, hx⟩ ⟨y, hy⟩
    change ({∅} : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) ↔ x ∈ y
    rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]
    exact iff_of_false (ZFSet.mem_irrefl {∅}) (ZFSet.notMem_empty ∅)

end SharpnessExamples
