/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
public import TauCeti.Topology.Covering.Quotient.Lift
public import TauCeti.Topology.Sheaves.LocallyConstant.Group
import TauCeti.Topology.SeparatedMap

/-!
# The torsor of sections of a quotient covering

`IsQuotientCoveringMap.sectionTorsor` is the torsor of continuous sections under the
sheaf of locally constant functions with values in the acting group. The action is
simply transitive by `IsQuotientCoveringMap.existsUnique_locallyConstant_smul`.

* `mk_sectionTorsor_eq_one_iff` characterizes triviality by existence of a continuous section.
* `mk_sectionTorsor_ne_one` gives nontriviality for connected total space and nontrivial group.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat
open scoped Topology

universe u

namespace IsQuotientCoveringMap

variable {E X G : Type u} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G)

-- Specify Opens X here and in sectionTorsor_smul_apply so simp indexes the rules
-- by X directly, without a projection from TopCat.of X.
/-- The sheaf of continuous sections of a quotient covering, with its pointwise action by
locally constant translations. -/
noncomputable def sectionTorsor :
    Sheaf.Torsor (C := Opens X) (locallyConstantGrpSheaf (.of X) G) where
  sheaf := subsheafToTypes ((continuousLocal (.of X) E).and (isSection p))
  mulAction U := by
    have := hp.toContinuousConstSMul
    refine
      { smul := fun (g : LocallyConstant U.unop G) s ↦
          ⟨fun x ↦ g x • s.val x, ?_, funext fun x ↦
            (hp.map_smul _).trans (congrFun s.property.2 x)⟩
        one_smul := fun s ↦ Subtype.ext (funext fun x ↦ one_smul G (s.val x))
        mul_smul := fun (g k : LocallyConstant U.unop G) s ↦
          Subtype.ext (funext fun x ↦ mul_smul (g x) (k x) (s.val x)) }
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hs : Continuous s.val := s.property.1
    apply (hs.const_smul (g x)).continuousAt.congr
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp g.isLocallyConstant x] with y hy
    exact congrArg (· • s.val y) hy.symm
  map_smul _ _ _ _ _ := rfl
  coversTop := by
    rw [Opens.coversTop_iff]
    refine top_unique fun x _ ↦ Opens.mem_iSup.mpr ?_
    obtain ⟨e, rfl⟩ := hp.surjective x
    let i := hp.isLocalHomeomorph.localInverseAt e
    let U : Opens X := ⟨i.source, i.open_source⟩
    refine ⟨⟨U, ⟨⟨fun y ↦ i y, i.continuousOn.domRestrict, ?_⟩⟩⟩,
      hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩
    exact funext fun y ↦ hp.isLocalHomeomorph.apply_localInverseAt_of_mem y.property
  bijective U := by
    refine (Function.bijective_iff_existsUnique _).mpr ?_
    rintro ⟨t, s⟩
    obtain ⟨g, hg, hu⟩ := hp.existsUnique_locallyConstant_smul
      (s := s.val) (t := t.val) s.property.1 t.property.1
      (s.property.2.trans t.property.2.symm)
    refine ⟨(g, s), Prod.ext (Subtype.ext (funext hg)) rfl, ?_⟩
    rintro ⟨k, u⟩ h
    obtain ⟨he, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (hu k (congrFun (congrArg Subtype.val he))) rfl

/-- Sections over an open set are precisely continuous right inverses there. -/
noncomputable def sectionTorsorObjEquiv (U : Opens X) :
    hp.sectionTorsor.sheaf.obj.obj (op U) ≃
      {s : U → E // Continuous s ∧ p ∘ s = Subtype.val} :=
  Equiv.refl _

/-- Sections agree if their underlying functions agree pointwise. -/
theorem sectionTorsor_ext {U : Opens X} {s t : hp.sectionTorsor.sheaf.obj.obj (op U)}
    (h : ∀ x, (hp.sectionTorsorObjEquiv U s).val x = (hp.sectionTorsorObjEquiv U t).val x) :
    s = t :=
  (hp.sectionTorsorObjEquiv U).injective (Subtype.ext (funext h))

/-- Restriction of a section is precomposition with the inclusion. -/
@[simp]
theorem sectionTorsor_map_apply {U V : Opens X} (i : V ⟶ U)
    (s : hp.sectionTorsor.sheaf.obj.obj (op U)) (x : V) :
    (hp.sectionTorsorObjEquiv V (hp.sectionTorsor.sheaf.obj.map i.op s)).val x =
      (hp.sectionTorsorObjEquiv U s).val (Set.inclusion i.le x) :=
  (rfl)

-- Keep the sheaf-object type of `g` so Lean can infer the action in `g • s`.
-- The `show` unfolds its carrier to `LocallyConstant U G` so we can evaluate `g` at `x`.
/-- Translation of a section is pointwise. -/
@[simp]
theorem sectionTorsor_smul_apply {U : Opens X}
    (g : Functor.obj (C := (Opens X)ᵒᵖ) (D := GrpCat.{u})
      (locallyConstantGrpSheaf (.of X) G).obj (op U))
    (s : hp.sectionTorsor.sheaf.obj.obj (op U)) (x : U) :
    (hp.sectionTorsorObjEquiv U (g • s)).val x =
      (show LocallyConstant U G from g) x • (hp.sectionTorsorObjEquiv U s).val x :=
  (rfl)

open Limits Sheaf

/-- The torsor class vanishes exactly when the covering admits a continuous section. -/
theorem mk_sectionTorsor_eq_one_iff :
    NonabelianH1.mk hp.sectionTorsor = 1 ↔ ∃ s : C(X, E), Function.RightInverse s p := by
  rw [NonabelianH1.mk_eq_one_iff]
  constructor
  · rintro ⟨s, -⟩
    let t := hp.sectionTorsorObjEquiv ⊤ (s (op ⊤))
    have ht : Continuous t.val := t.property.1
    exact ⟨⟨fun x ↦ t.val ⟨x, trivial⟩, ht.comp (continuous_id.subtype_mk _)⟩,
      fun x ↦ congrFun t.property.2 ⟨x, trivial⟩⟩
  · rintro ⟨s, hs⟩
    exact hp.sectionTorsor.sheaf.obj.nonempty_sections_of_isInitial
      (initialOpOfTerminal isTerminalTop)
      ((hp.sectionTorsorObjEquiv ⊤).symm
        ⟨fun x ↦ s x, s.continuous.comp continuous_subtypeVal, funext fun x ↦ hs x⟩)

/-- A connected quotient covering with a nontrivial group gives a nontrivial torsor. -/
@[simp]
theorem mk_sectionTorsor_ne_one [ConnectedSpace E] [Nontrivial G] :
    NonabelianH1.mk hp.sectionTorsor ≠ 1 := by
  intro h
  obtain ⟨s, hs⟩ := hp.mk_sectionTorsor_eq_one_iff.mp h
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  have hinj := (hp.isCoveringMap.isSeparatedMap.leftInverse_of_rightInverse
    hp.isLocalHomeomorph.isLocallyInjective hp.continuous s.continuous hs).injective
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have := hp.isCancelSMul
  exact hg (IsCancelSMul.right_cancel _ _ e ((hinj (hp.map_smul g)).trans (one_smul G e).symm))

end IsQuotientCoveringMap
