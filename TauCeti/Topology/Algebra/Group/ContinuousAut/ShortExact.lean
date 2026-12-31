/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Congr
public import TauCeti.Topology.Algebra.Group.ContinuousAut.OuterAction
public import TauCeti.Topology.Algebra.Group.Extension
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-!
# Short exact sequences of topological groups and their outer actions

Let `1 → A → B → C → 1` be a short exact sequence of topological groups, given by `φ : A →* B` and
`ψ : B →* C` with `TopologicalGroup.IsSES φ ψ`. Conjugation in `B` preserves the image of `A`, so it
gives a homomorphism `B →* ContinuousAut A`. An element of `A` acts by an inner automorphism, so
this descends to the **outer action** `C →* ContinuousOut A`. It needs no section of `ψ`; if `ψ` has
a section `s`, the outer action of `c` is the class of conjugation by `s c`.

`TauCeti.outerAction` is the case of a normal subgroup `N` of `B` and the quotient `B ⧸ N`. This
file transports it along the isomorphisms `A ≃ₜ* ψ.ker` and `B ⧸ ψ.ker ≃ₜ* C`.

## Main definitions

* `TopologicalGroup.IsSES.conjAct`: the action of `B` on `A` by conjugation.
* `TopologicalGroup.IsSES.outerAction`: the outer action of `C` on `A`.

## Main results

* `TopologicalGroup.IsSES.outerAction_eq_mk_conjAct`: if `ψ b = c`, then `c` acts by the class of
  conjugation by `b`.
* `TopologicalGroup.IsSES.outerAction_comp_continuousMulEquiv`: the outer action is compatible with
  replacing `C` by an isomorphic group.
* `TopologicalGroup.IsSES.continuous_conjAct`, `TopologicalGroup.IsSES.continuous_outerAction`: both
  actions are continuous when `A` is compact.
-/

public section

open TauCeti

namespace TopologicalGroup.IsSES

variable {A B C : Type*} [Group A] [Group B] [Group C] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C]

variable {φ : A →* B} {ψ : B →* C}

section Conjugation

variable [SeparatelyContinuousMul B]

/-- The action by conjugation of the middle term of a short exact sequence on the first term. -/
noncomputable def conjAct (h : IsSES φ ψ) : B →* ContinuousAut A :=
  (ContinuousAut.congr h.kerEquiv.symm).toMulEquiv.toMonoidHom.comp ContinuousAut.conjNormal

/-- The action of `b` on `A` is conjugation by `b` in `B`. -/
@[simp]
theorem map_conjAct_apply (h : IsSES φ ψ) (b : B) (a : A) :
    φ (h.conjAct b a) = b * φ a * b⁻¹ := by
  have hb : h.conjAct b a = h.kerEquiv.symm (ContinuousAut.conjNormal b (h.kerEquiv a)) := by
    simp [conjAct]
  rw [hb, map_kerEquiv_symm, ContinuousAut.conjNormal_apply, coe_kerEquiv]

/-- An automorphism of `A` which is conjugation by `b` in `B` is the action of `b`. -/
theorem eq_conjAct (h : IsSES φ ψ) {b : B} {α : ContinuousAut A}
    (hα : ∀ a, φ (α a) = b * φ a * b⁻¹) : α = h.conjAct b :=
  ContinuousMulEquiv.ext fun a ↦ h.isClosedEmbedding.injective <| by rw [hα, map_conjAct_apply]

/-- An element of `A` acts on `A` by the inner automorphism which it defines. -/
@[simp]
theorem conjAct_map [SeparatelyContinuousMul A] (h : IsSES φ ψ) (a : A) :
    h.conjAct (φ a) = ContinuousAut.conj a :=
  (h.eq_conjAct fun a' ↦ by simp).symm

/-- The action by conjugation does not change when the last term is replaced by an isomorphic
group. -/
theorem conjAct_comp_continuousMulEquiv {D : Type*} [Group D] [TopologicalSpace D] (h : IsSES φ ψ)
    (e : C ≃ₜ* D) : (h.comp_continuousMulEquiv e).conjAct = h.conjAct :=
  MonoidHom.ext fun b ↦ h.eq_conjAct ((h.comp_continuousMulEquiv e).map_conjAct_apply b)

variable [SeparatelyContinuousMul A]

/-- The **outer action** of the last term of a short exact sequence `1 → A → B → C → 1` on the first
term: `ψ b` acts by the class of conjugation by `b` (`outerAction_apply_map`). -/
noncomputable def outerAction (h : IsSES φ ψ) : C →* ContinuousOut A :=
  ((ContinuousOut.congr h.kerEquiv.symm).toMulEquiv.toMonoidHom.comp
    (TauCeti.outerAction ψ.ker)).comp
      (ContinuousMulEquiv.quotientKerEquivOfSurjective ψ
        h.isOpenQuotientMap.isQuotientMap.isStrictMap
        h.isOpenQuotientMap.surjective).symm.toMulEquiv.toMonoidHom

/-- The outer action of `ψ b` is the class of conjugation by `b`. -/
@[simp]
theorem outerAction_apply_map (h : IsSES φ ψ) (b : B) :
    h.outerAction (ψ b) = (h.conjAct b : ContinuousOut A) := by
  simp [outerAction, conjAct]

/-- The outer action of `c` is the class of conjugation by any element of `B` over `c`, for instance
by the value at `c` of a section of `ψ`. -/
theorem outerAction_eq_mk_conjAct (h : IsSES φ ψ) {b : B} {c : C} (hb : ψ b = c) :
    h.outerAction c = (h.conjAct b : ContinuousOut A) :=
  hb ▸ h.outerAction_apply_map b

/-- When the last term is replaced by an isomorphic group along `e`, the element `e c` has the outer
action of `c`. -/
theorem outerAction_comp_continuousMulEquiv {D : Type*} [Group D] [TopologicalSpace D]
    (h : IsSES φ ψ) (e : C ≃ₜ* D) (c : C) :
    (h.comp_continuousMulEquiv e).outerAction (e c) = h.outerAction c := by
  obtain ⟨b, rfl⟩ := h.isOpenQuotientMap.surjective c
  rw [h.outerAction_apply_map, ← h.conjAct_comp_continuousMulEquiv e]
  exact (h.comp_continuousMulEquiv e).outerAction_eq_mk_conjAct (by simp)

end Conjugation

section Continuity

variable [IsTopologicalGroup B] [CompactSpace A]

/-- For compact `A`, the action of `B` on `A` by conjugation is continuous for the congruence
topology on `ContinuousAut A`. -/
theorem continuous_conjAct (h : IsSES φ ψ) : Continuous h.conjAct := by
  have := h.kerEquiv.toHomeomorph.compactSpace
  rw [conjAct, MonoidHom.coe_comp]
  exact (ContinuousAut.congr h.kerEquiv.symm).continuous.comp ContinuousAut.continuous_conjNormal

/-- For compact `A`, the outer action of `C` on `A` is continuous for the quotient of the congruence
topology. -/
theorem continuous_outerAction [SeparatelyContinuousMul A] (h : IsSES φ ψ) :
    Continuous h.outerAction :=
  h.isOpenQuotientMap.isQuotientMap.continuous_iff.2 <|
    (QuotientGroup.continuous_mk.comp h.continuous_conjAct).congr fun b ↦
      (h.outerAction_apply_map b).symm

end Continuity

end TopologicalGroup.IsSES
