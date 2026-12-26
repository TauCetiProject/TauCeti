/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
public import TauCeti.Topology.Sheaves.LocallyConstant.Group

/-!
# The torsor of sections of a quotient covering

A quotient covering with group `G` gives a torsor under the sheaf of locally constant
`G`-valued functions. Two sections differ pointwise by a unique group element. Local
injectivity makes that element locally constant, even on a space without a basis of
connected opens.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat
open scoped Topology

universe u

namespace IsQuotientCoveringMap

section Lifts

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G)

include hp in
/-- Two continuous lifts of the same map differ by a unique locally constant translation. -/
theorem existsUnique_locallyConstant_smul {Y : Type*} [TopologicalSpace Y] {s t : Y → E}
    (hs : Continuous s) (ht : Continuous t) (h : p ∘ s = p ∘ t) :
    ∃! g : LocallyConstant Y G, ∀ y, g y • s y = t y := by
  have := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  choose g hg using fun y ↦ hp.apply_eq_iff_mem_orbit.mp (congrFun h.symm y)
  have hloc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).mpr fun y ↦ ?_
    have ho := hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus
      (hs.const_smul (g y)) ht (funext fun z ↦ (hp.map_smul _).trans (congrFun h z))
    filter_upwards [ho.mem_nhds (hg y)] with z hz
    exact IsCancelSMul.right_cancel _ _ (s z) ((hg z).trans (Eq.symm hz))
  exact ⟨⟨g, hloc⟩, hg, fun k hk ↦ LocallyConstant.ext fun y ↦
    IsCancelSMul.right_cancel _ _ (s y) ((hk y).trans (hg y).symm)⟩

end Lifts

variable {E X G : Type u} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G)

/-- The sheaf of continuous sections of a quotient covering, with its pointwise action by
locally constant translations. -/
@[expose] noncomputable def sectionTorsor :
    Sheaf.Torsor (locallyConstantGrpSheaf (.of X) G) where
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
@[simp]
theorem sectionTorsor_obj (U : Opens X) :
    hp.sectionTorsor.sheaf.obj.obj (op U) =
      {s : U → E // Continuous s ∧ p ∘ s = Subtype.val} :=
  (rfl)

/-- Restriction of a section is precomposition with the inclusion. -/
@[simp]
theorem sectionTorsor_map_apply {U V : Opens X} (i : V ⟶ U)
    (s : hp.sectionTorsor.sheaf.obj.obj (op U)) (x : V) :
    (hp.sectionTorsor.sheaf.obj.map i.op s).val x = s.val (Set.inclusion i.le x) :=
  (rfl)

/-- Translation of a section is pointwise. -/
@[simp]
theorem sectionTorsor_smul_apply {U : Opens X} (g : LocallyConstant U G)
    (s : hp.sectionTorsor.sheaf.obj.obj (op U)) (x : U) :
    ((hp.sectionTorsor.mulAction (op U)).smul g s).val x = g x • s.val x :=
  (rfl)

open Limits Sheaf

/-- The torsor class vanishes exactly when the covering admits a continuous section. -/
theorem mk_sectionTorsor_eq_one_iff :
    NonabelianH1.mk hp.sectionTorsor = 1 ↔ ∃ s : C(X, E), Function.RightInverse s p := by
  rw [NonabelianH1.mk_eq_one_iff]
  constructor
  · rintro ⟨s, -⟩
    let t := s (op ⊤)
    have ht : Continuous t.val := t.property.1
    exact ⟨⟨fun x ↦ t.val ⟨x, trivial⟩, ht.comp (continuous_id.subtype_mk _)⟩,
      fun x ↦ congrFun t.property.2 ⟨x, trivial⟩⟩
  · rintro ⟨s, hs⟩
    exact hp.sectionTorsor.sheaf.obj.nonempty_sections_of_isInitial
      (initialOpOfTerminal isTerminalTop)
      ⟨fun x ↦ s x, s.continuous.comp continuous_subtypeVal, funext fun x ↦ hs x⟩

/-- A connected quotient covering with a nontrivial group gives a nontrivial torsor. -/
theorem mk_sectionTorsor_ne_one [ConnectedSpace E] [Nontrivial G] :
    NonabelianH1.mk hp.sectionTorsor ≠ 1 := by
  intro h
  obtain ⟨s, hs⟩ := hp.mk_sectionTorsor_eq_one_iff.mp h
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  have he := hp.isCoveringMap.eq_of_comp_eq (s.continuous.comp hp.continuous)
    continuous_id (funext fun z ↦ hs (p z)) (s (p e)) (congrArg s (hs (p e)))
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have := hp.isCancelSMul
  apply hg
  apply IsCancelSMul.right_cancel _ _ e
  rw [one_smul]
  exact (congrFun he (g • e)).symm.trans
    ((congrArg s (hp.map_smul g)).trans (congrFun he e))

end IsQuotientCoveringMap
