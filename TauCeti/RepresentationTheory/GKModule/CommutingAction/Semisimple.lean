/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Multiplicity
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple joint actions

Let `A` be the joint action of `𝔤`, `K` and `G` on a `(𝔤, K)`-module with a commuting action of `G`.
It is semisimple if every submodule stable under the three actions has a stable complement. The
space of cusp forms with a given unitary central character has this property, while the space of all
automorphic forms does not. An automorphic representation is defined as a subquotient, and
semisimplicity is what turns a subquotient into a submodule.

## Main definitions

* `TauCeti.GKModule.CommutingAction.IsSemisimple`: every stable submodule has a stable complement.

## Main statements

* `TauCeti.GKModule.CommutingAction.IsSemisimple.exists_comp_eq_id`: a surjection from a semisimple
  joint action has a section.
* `TauCeti.GKModule.CommutingAction.IsSemisimple.of_isSubquotientOf`: semisimplicity passes to
  subquotients.
* `TauCeti.GKModule.CommutingAction.IsSemisimple.exists_injective`: every subquotient of a
  semisimple joint action embeds in it.
* `TauCeti.GKModule.CommutingAction.IsSemisimple.multiplicity_ne_zero_iff`: an irreducible joint
  action is a subquotient of a semisimple one exactly when its multiplicity is not zero.
* `TauCeti.GKModule.CommutingAction.IsSemisimple.sSup_isIrreducible_eq_top`: a semisimple joint
  action is the sum of its irreducible stable submodules.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979), §4.6,
  p. 196.
-/

public section

namespace TauCeti.GKModule.CommutingAction

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [Representation.IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {M : GKModule Ad V} {N : GKModule Ad W} {G : Type*} [Monoid G]
  {A : CommutingAction M G} {B : CommutingAction N G}

/-- A joint action is **semisimple** if every submodule stable under `𝔤`, `K` and `G` has a
complement that is stable under them. -/
def IsSemisimple (A : CommutingAction M G) : Prop :=
  ∀ U : GKSubmodule M, A.IsStable U → ∃ U' : GKSubmodule M, A.IsStable U' ∧ IsCompl U U'

theorem isSemisimple_iff :
    A.IsSemisimple ↔
      ∀ U : GKSubmodule M, A.IsStable U → ∃ U' : GKSubmodule M, A.IsStable U' ∧ IsCompl U U' :=
  Iff.rfl

/-- An irreducible joint action is semisimple. -/
theorem IsIrreducible.isSemisimple (hA : A.IsIrreducible) : A.IsSemisimple := fun U hU ↦ by
  obtain rfl | h := eq_or_ne U ⊥
  · exact ⟨⊤, A.isStable_top, isCompl_bot_top⟩
  · exact ⟨⊥, A.isStable_bot, hA.eq_top U hU h ▸ isCompl_top_bot⟩

/-- A joint action that embeds in a semisimple one is semisimple. -/
theorem IsSemisimple.of_injective (hA : A.IsSemisimple) (q : N.Hom M)
    (hq : B.ρ.IsIntertwiningMap A.ρ q.toLieModuleHom.toLinearMap) (hi : Function.Injective q) :
    B.IsSemisimple := fun U hU ↦ by
  obtain ⟨T, hT, hc⟩ := hA (q.comp U.incl).range
    (hq.comp_gkModuleHom (B.isIntertwiningMap_incl U hU)).isStable_range
  refine ⟨T.comap q, hq.isStable_comap hT, disjoint_iff.2 (GKSubmodule.ext fun w ↦ ?_),
    codisjoint_iff.2 (GKSubmodule.ext fun w ↦ ?_)⟩
  · rw [GKSubmodule.mem_inf, GKSubmodule.mem_comap, GKSubmodule.mem_bot]
    refine ⟨fun ⟨hw, hw'⟩ ↦ hi ?_, ?_⟩
    swap
    · rintro rfl
      exact ⟨U.toLieSubmodule.zero_mem, (map_zero q).symm ▸ T.toLieSubmodule.zero_mem⟩
    rw [map_zero, ← GKSubmodule.mem_bot (M := M), ← hc.inf_eq_bot]
    exact GKSubmodule.mem_inf.2 ⟨Hom.mem_range.2 ⟨⟨w, hw⟩, by simp⟩, hw'⟩
  · obtain ⟨t, ht, t', ht', h⟩ := GKSubmodule.mem_sup.1 (hc.sup_eq_top ▸ GKSubmodule.mem_top (q w))
    obtain ⟨u, rfl⟩ := Hom.mem_range.1 ht
    simp only [GKSubmodule.mem_top, iff_true]
    refine GKSubmodule.mem_sup.2 ⟨u, u.property, w - u, ?_, by simp⟩
    rw [GKSubmodule.mem_comap, map_sub, ← h]
    simpa using ht'

/-- A stable submodule of a semisimple joint action is semisimple. -/
theorem IsSemisimple.submodule (hA : A.IsSemisimple) (U : GKSubmodule M) (hU : A.IsStable U) :
    (A.submodule U hU).IsSemisimple :=
  hA.of_injective U.incl (A.isIntertwiningMap_incl U hU) U.incl_injective

/-- A surjective joint intertwiner from a semisimple joint action has a section. -/
theorem IsSemisimple.exists_comp_eq_id (hA : A.IsSemisimple) (f : M.Hom N)
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) (hs : Function.Surjective f) :
    ∃ q : N.Hom M, B.ρ.IsIntertwiningMap A.ρ q.toLieModuleHom.toLinearMap ∧
      f.comp q = Hom.id N := by
  obtain ⟨C, hC, hc⟩ := hA f.ker hf.isStable_ker
  have hi := A.isIntertwiningMap_incl C hC
  have hb : Function.Bijective (f.comp C.incl) := by
    refine ⟨Hom.ker_eq_bot_iff.1 (GKSubmodule.ext fun c ↦ ?_), fun w ↦ ?_⟩
    · rw [Hom.mem_ker, Hom.comp_apply, ← Hom.mem_ker, GKSubmodule.mem_bot, ← Subtype.coe_inj,
        GKSubmodule.coe_incl]
      exact ⟨fun h ↦ GKSubmodule.mem_bot.1 (hc.inf_eq_bot ▸ GKSubmodule.mem_inf.2 ⟨h, c.property⟩),
        fun h ↦ h ▸ f.ker.toLieSubmodule.zero_mem⟩
    · obtain ⟨v, rfl⟩ := hs w
      obtain ⟨t, ht, c, hc', rfl⟩ := GKSubmodule.mem_sup.1 (hc.sup_eq_top ▸ GKSubmodule.mem_top v)
      exact ⟨⟨c, hc'⟩, by simp [Hom.mem_ker.1 ht]⟩
  refine ⟨C.incl.comp ((f.comp C.incl).inverse hb),
    hi.comp_gkModuleHom (isIntertwiningMap_inverse _ (hf.comp_gkModuleHom hi) hb),
    Hom.ext fun w ↦ ?_⟩
  rw [← Hom.comp_assoc, Hom.comp_apply, Hom.apply_inverse_apply, Hom.id_apply]

/-- **Every subquotient of a semisimple joint action embeds in it.** -/
theorem IsSemisimple.exists_injective (hA : A.IsSemisimple) (h : B.IsSubquotientOf A) :
    ∃ q : N.Hom M, B.ρ.IsIntertwiningMap A.ρ q.toLieModuleHom.toLinearMap ∧
      Function.Injective q := by
  obtain ⟨U, hU, f, hf, hs⟩ := (isSubquotientOf_iff _ _).1 h
  obtain ⟨q, hq, hfq⟩ := (hA.submodule U hU).exists_comp_eq_id f hf hs
  have hi : Function.LeftInverse f q := fun w ↦ by rw [← Hom.comp_apply, hfq, Hom.id_apply]
  refine ⟨U.incl.comp q, (A.isIntertwiningMap_incl U hU).comp_gkModuleHom hq, ?_⟩
  rw [Hom.coe_comp]
  exact U.incl_injective.comp hi.injective

/-- A subquotient of a semisimple joint action is semisimple. -/
theorem IsSemisimple.of_isSubquotientOf (hA : A.IsSemisimple) (h : B.IsSubquotientOf A) :
    B.IsSemisimple :=
  have ⟨q, hq, hi⟩ := hA.exists_injective h
  hA.of_injective q hq hi

/-- An irreducible joint action has nonzero multiplicity in a semisimple one exactly when it is a
subquotient of it. -/
theorem IsSemisimple.multiplicity_ne_zero_iff (hA : A.IsSemisimple) (hB : B.IsIrreducible) :
    A.multiplicity B ≠ 0 ↔ B.IsSubquotientOf A :=
  ⟨hB.isSubquotientOf_of_multiplicity_ne_zero, fun h ↦
    hB.multiplicity_ne_zero_iff.2 (hA.exists_injective h)⟩

/-- **A semisimple joint action is the sum of its irreducible stable submodules.** -/
theorem IsSemisimple.sSup_isIrreducible_eq_top (hA : A.IsSemisimple) :
    sSup {U : GKSubmodule M | ∃ hU : A.IsStable U, (A.submodule U hU).IsIrreducible} = ⊤ := by
  -- The stable submodules are the submodules over the free algebra on the operators of the action.
  let R := FreeAlgebra k (𝔤 ⊕ K ⊕ G)
  let : Module R V := Module.compHom V (FreeAlgebra.lift k A.operator).toRingHom
  have hr (r : R) (v : V) : r • v = FreeAlgebra.lift k A.operator r v := by
    rw [MulAction.compHom_smul_def (FreeAlgebra.lift k A.operator : R →* Module.End k V),
      Module.End.smul_def, MonoidHom.coe_ofClass]
  have hsmul (i) (v : V) : FreeAlgebra.ι k i • v = A.operator i v := by
    rw [hr, FreeAlgebra.lift_ι_apply]
  have hc (c : k) (v : V) : algebraMap k R c • v = c • v := by
    rw [hr, AlgHom.commutes, Module.algebraMap_end_apply]
  let e (X : Submodule R V) : GKSubmodule M := A.gkSubmoduleOfOperatorMem
    { X with smul_mem' := fun c v hv ↦ hc c v ▸ X.smul_mem _ hv } fun i v hv ↦
      hsmul i v ▸ X.smul_mem _ hv
  have he {X : Submodule R V} {v : V} : v ∈ e X ↔ v ∈ X :=
    mem_gkSubmoduleOfOperatorMem
  have hstab (X : Submodule R V) : A.IsStable (e X) := A.isStable_gkSubmoduleOfOperatorMem _ _
  -- Conversely, the operators preserve a stable submodule, and hence so does the free algebra.
  have hex (U : GKSubmodule M) (hU : A.IsStable U) : ∃ X : Submodule R V, e X = U := by
    refine ⟨{ U.toLieSubmodule.toSubmodule with smul_mem' := fun r v hv ↦ ?_ },
      GKSubmodule.ext fun _ ↦ he⟩
    induction r using FreeAlgebra.induction generalizing v with
    | grade0 c => exact hc c v ▸ U.toLieSubmodule.smul_mem c hv
    | grade1 i => exact hsmul i v ▸ hU.operator_mem i hv
    | mul r r' h h' => exact mul_smul r r' v ▸ h _ (h' _ hv)
    | add r r' h h' => exact add_smul r r' v ▸ U.toLieSubmodule.add_mem (h _ hv) (h' _ hv)
  have hle {X Y : Submodule R V} : e X ≤ e Y ↔ X ≤ Y :=
    forall_congr' fun _ ↦ imp_congr he he
  have hbot {X : Submodule R V} : e X = ⊥ ↔ X = ⊥ := by
    simp only [GKSubmodule.eq_bot_iff, he, Submodule.eq_bot_iff]
  have : ComplementedLattice (Submodule R V) := ⟨fun X ↦ by
    obtain ⟨U', hU', hc'⟩ := hA (e X) (hstab X)
    obtain ⟨X', rfl⟩ := hex U' hU'
    refine ⟨X', Submodule.disjoint_def.2 fun v hv hv' ↦ GKSubmodule.mem_bot.1 <|
      hc'.inf_eq_bot ▸ GKSubmodule.mem_inf.2 ⟨he.2 hv, he.2 hv'⟩,
      Submodule.codisjoint_iff_exists_add_eq.2 fun v ↦ ?_⟩
    obtain ⟨x, hx, x', hx', h⟩ := GKSubmodule.mem_sup.1 (hc'.sup_eq_top ▸ GKSubmodule.mem_top v)
    exact ⟨x, x', he.1 hx, he.1 hx', h⟩⟩
  have : IsSemisimpleModule R V := (isSemisimpleModule_iff R V).2 this
  obtain ⟨Y, hY⟩ := hex
    (sSup {U : GKSubmodule M | ∃ hU : A.IsStable U, (A.submodule U hU).IsIrreducible})
    (isStable_sSup fun _ h ↦ h.1)
  have hYt : ⊤ ≤ Y := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top R V]
    refine sSup_le fun X hX ↦ hle.1 (hY ▸ le_sSup ⟨hstab X, ?_⟩)
    have hX' := isSimpleModule_iff_isAtom.1 hX
    refine (isIrreducible_submodule_iff _).2 ⟨hbot.not.2 hX'.1, fun T hT hTX hT0 ↦ ?_⟩
    obtain ⟨T, rfl⟩ := hex T hT
    rw [(hX'.le_iff.1 (hle.1 hTX)).resolve_left (hbot.not.1 hT0)]
  rw [← hY]
  exact GKSubmodule.ext fun v ↦ iff_of_true (he.2 (hYt Submodule.mem_top)) (GKSubmodule.mem_top v)

end TauCeti.GKModule.CommutingAction
