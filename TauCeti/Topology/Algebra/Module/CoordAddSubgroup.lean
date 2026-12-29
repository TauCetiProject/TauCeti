/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.LinearAlgebra.Basis.CoordAddSubgroup
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Circle.AddCircle

/-!
# The topology of subgroups with free, integral and vanishing coordinates

For a finite basis `v` of a Hausdorff real topological vector space `E` and sets `s`, `t` of
indices, the subgroup `v.coordAddSubgroup s t` of the vectors with arbitrary coordinates on `s \ t`,
integer coordinates on `t` and zero coordinates outside `s ∪ t` is closed, and the quotient of `E`
by it is isomorphic to `(↥(s ∪ t)ᶜ → ℝ) × (t → ℝ/ℤ)`. For disjoint `s` and `t`, the subgroup is
isomorphic to `(s → ℝ) × (t → ℤ)`.

## Main definitions

* `Module.Basis.coordAddSubgroupEquiv`: the subgroup with free coordinates on `s` and integer
  coordinates on `t` is `(s → ℝ) × (t → ℤ)`.
* `Module.Basis.quotientCoordAddSubgroupEquiv`: the quotient by it is
  `(↥(s ∪ t)ᶜ → ℝ) × (t → ℝ/ℤ)`.

## Main results

* `Module.Basis.isOpenQuotientMap_repr_prodMk_coe`: taking some coordinates, and others modulo `p`,
  is an open quotient map.
* `Module.Basis.isClosed_coordAddSubgroup`: the subgroup is closed.

## References

* N. Bourbaki, *General Topology*, Chapter VII, § 1, no. 2, Theorem 2 (closed subgroups of `ℝⁿ`),
  and no. 5 (quotient groups of `ℝⁿ`).
-/

public section

open Submodule

namespace Module.Basis

section Coordinates

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] (v : Basis ι ℝ E) {s t : Set ι}

/-- On `v.coordAddSubgroup s t`, rounding a coordinate with index in `t` does not change it. -/
private theorem intCast_round_repr (x : v.coordAddSubgroup s t) (i : t) :
    (round (v.repr x i) : ℝ) = v.repr x i := by
  obtain ⟨n, hn⟩ := (mem_coordAddSubgroup.1 x.property).1 i i.property
  rw [hn, round_intCast]

open scoped Classical in
/-- The vector of coordinates with the given values on `s` and `t`, and zero elsewhere. -/
private noncomputable def extendCoord (p : (s → ℝ) × (t → ℤ)) (i : ι) : ℝ :=
  if hs : i ∈ s then p.1 ⟨i, hs⟩ else if ht : i ∈ t then p.2 ⟨i, ht⟩ else 0

private theorem extendCoord_left (p : (s → ℝ) × (t → ℤ)) (i : s) : extendCoord p i = p.1 i := by
  simp [extendCoord]

private theorem extendCoord_right (hst : Disjoint s t) (p : (s → ℝ) × (t → ℤ)) (i : t) :
    extendCoord p i = p.2 i := by
  simp [extendCoord, hst.notMem_of_mem_right i.property]

private theorem extendCoord_of_notMem (p : (s → ℝ) × (t → ℤ)) {i : ι} (hi : i ∉ s ∪ t) :
    extendCoord p i = 0 := by
  rw [Set.mem_union, not_or] at hi
  simp [extendCoord, hi.1, hi.2]

private theorem continuous_extendCoord :
    Continuous (extendCoord : (s → ℝ) × (t → ℤ) → ι → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  unfold extendCoord
  split_ifs <;> fun_prop

private theorem symm_extendCoord_mem [Finite ι] (hst : Disjoint s t) (p : (s → ℝ) × (t → ℤ)) :
    v.equivFun.symm (extendCoord p) ∈ v.coordAddSubgroup s t := by
  simp only [mem_coordAddSubgroup, ← v.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact ⟨fun i hi ↦ ⟨p.2 ⟨i, hi⟩, extendCoord_right hst p ⟨i, hi⟩⟩,
    fun i hi ↦ extendCoord_of_notMem p hi⟩

variable (s t) in
/-- The coordinates outside `s ∪ t`, and the coordinates on `t` modulo `1`. -/
private noncomputable def coordQuotientMap :
    E →+ (↥(s ∪ t)ᶜ → ℝ) × (t → UnitAddCircle) where
  toFun x := (fun i ↦ v.repr x i, fun i ↦ (v.repr x i : UnitAddCircle))
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

variable (s t) in
private theorem ker_coordQuotientMap : (v.coordQuotientMap s t).ker = v.coordAddSubgroup s t := by
  ext x
  simp only [coordQuotientMap, AddMonoidHom.mem_ker, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.mk_eq_zero, funext_iff, Pi.zero_apply, UnitAddCircle.coe_eq_zero_iff,
    mem_coordAddSubgroup, Subtype.forall, Set.mem_compl_iff, and_comm]

end Coordinates

variable {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] (v : Basis ι ℝ E)

/-- Taking some coordinates, and others modulo `p`, is an open quotient map: here `σ` lists the
indices of the coordinates kept in `ℝ`, `τ` those of the coordinates reduced modulo `p`, and all
these indices are distinct. -/
theorem isOpenQuotientMap_repr_prodMk_coe (p : ℝ) {κ μ : Type*} {σ : κ → ι} {τ : μ → ι}
    (h : Function.Injective (Sum.elim σ τ)) :
    IsOpenQuotientMap fun x : E ↦
      ((fun k ↦ v.repr x (σ k)), fun l ↦ (v.repr x (τ l) : AddCircle p)) := by
  have := v.finiteDimensional_of_finite
  have := _root_.Finite.of_injective (Sum.elim σ τ) h
  have := Finite.sum_left μ (α := κ)
  have := Finite.sum_right κ (β := μ)
  -- The listed coordinates form an open surjection, and reduction modulo `p` is one too.
  let f : E →ₗ[ℝ] (κ → ℝ) × (μ → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow κ μ ℝ ℝ).toLinearMap ∘ₗ
      LinearMap.funLeft ℝ ℝ (Sum.elim σ τ) ∘ₗ v.equivFun.toLinearMap
  have hf : Function.Surjective f :=
    (LinearEquiv.sumArrowLequivProdArrow κ μ ℝ ℝ).surjective.comp
      ((LinearMap.funLeft_surjective_of_injective ℝ ℝ _ h).comp v.equivFun.surjective)
  have hfo : IsOpenQuotientMap f :=
    ⟨hf, f.continuous_of_finiteDimensional, f.isOpenMap_of_finiteDimensional hf⟩
  have hcomp : (fun x : E ↦
        ((fun k ↦ v.repr x (σ k)), fun l ↦ (v.repr x (τ l) : AddCircle p))) =
      Prod.map id (Pi.map fun _ ↦ ((↑) : ℝ → AddCircle p)) ∘ f := by
    ext x i <;> simp [f, LinearMap.funLeft_apply, LinearEquiv.sumArrowLequivProdArrow]
  rw [hcomp]
  exact (IsOpenQuotientMap.id.prodMap (.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk)).comp
    hfo

variable {s t : Set ι}

/-- For disjoint `s` and `t`, the subgroup with free coordinates on `s`, integer coordinates on `t`
and zero coordinates elsewhere is isomorphic to `(s → ℝ) × (t → ℤ)`, through the coordinates. -/
noncomputable def coordAddSubgroupEquiv (hst : Disjoint s t) :
    v.coordAddSubgroup s t ≃ₜ+ (s → ℝ) × (t → ℤ) where
  toFun x := (fun i ↦ v.repr x i, fun i ↦ round (v.repr x i))
  invFun p := ⟨v.equivFun.symm (extendCoord p), v.symm_extendCoord_mem hst p⟩
  left_inv x := by
    refine Subtype.ext (v.equivFun.symm_apply_eq.2 (funext fun i ↦ ?_))
    rw [v.equivFun_apply]
    by_cases hi : i ∈ s ∪ t
    · obtain hs | ht := hi
      · exact extendCoord_left _ ⟨i, hs⟩
      · exact (extendCoord_right hst _ ⟨i, ht⟩).trans (v.intCast_round_repr x ⟨i, ht⟩)
    · exact (extendCoord_of_notMem _ hi).trans ((mem_coordAddSubgroup.1 x.property).2 i hi).symm
  right_inv p := by
    ext i <;> simp only [← v.equivFun_apply, LinearEquiv.apply_symm_apply]
    · exact extendCoord_left p i
    · rw [extendCoord_right hst, round_intCast]
  map_add' x y := by
    ext i
    · simp
    · obtain ⟨m, hm⟩ := (mem_coordAddSubgroup.1 x.property).1 i i.property
      obtain ⟨n, hn⟩ := (mem_coordAddSubgroup.1 y.property).1 i i.property
      simp [hm, hn, ← Int.cast_add]
  continuous_toFun := by
    refine .prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
    · exact (continuous_pi_iff.1 v.continuous_coe_repr i).comp continuous_subtypeVal
    · refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
      exact ((continuous_pi_iff.1 v.continuous_coe_repr i).comp continuous_subtypeVal).congr
        fun x ↦ (v.intCast_round_repr x i).symm
  continuous_invFun :=
    (v.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp
      continuous_extendCoord).subtype_mk _

/-- The real component of `v.coordAddSubgroupEquiv hst x` consists of the coordinates on `s`. -/
@[simp]
theorem coordAddSubgroupEquiv_apply_fst (hst : Disjoint s t) (x : v.coordAddSubgroup s t)
    (i : s) : (v.coordAddSubgroupEquiv hst x).1 i = v.repr x i :=
  (rfl)

/-- The integer component of `v.coordAddSubgroupEquiv hst x` consists of the coordinates on `t`. -/
@[simp]
theorem intCast_coordAddSubgroupEquiv_apply_snd (hst : Disjoint s t) (x : v.coordAddSubgroup s t)
    (i : t) : ((v.coordAddSubgroupEquiv hst x).2 i : ℝ) = v.repr x i :=
  v.intCast_round_repr x i

/-- The coordinates on `s` of the vector with components `p` are the real component of `p`. -/
@[simp]
theorem repr_coordAddSubgroupEquiv_symm_left (hst : Disjoint s t) (p : (s → ℝ) × (t → ℤ)) (i : s) :
    v.repr ((v.coordAddSubgroupEquiv hst).symm p) i = p.1 i := by
  rw [← coordAddSubgroupEquiv_apply_fst v hst, ContinuousAddEquiv.apply_symm_apply]

/-- The coordinates on `t` of the vector with components `p` are the integer component of `p`. -/
@[simp]
theorem repr_coordAddSubgroupEquiv_symm_right (hst : Disjoint s t) (p : (s → ℝ) × (t → ℤ))
    (i : t) : v.repr ((v.coordAddSubgroupEquiv hst).symm p) i = p.2 i := by
  rw [← intCast_coordAddSubgroupEquiv_apply_snd v hst, ContinuousAddEquiv.apply_symm_apply]

/-- The coordinates outside `s ∪ t` of the vector with components `p` vanish. -/
@[simp]
theorem repr_coordAddSubgroupEquiv_symm_of_notMem (hst : Disjoint s t) (p : (s → ℝ) × (t → ℤ))
    {i : ι} (hi : i ∉ s ∪ t) : v.repr ((v.coordAddSubgroupEquiv hst).symm p) i = 0 :=
  (mem_coordAddSubgroup.1 ((v.coordAddSubgroupEquiv hst).symm p).property).2 i hi

variable (s t) in
private theorem isOpenQuotientMap_coordQuotientMap :
    IsOpenQuotientMap (v.coordQuotientMap s t) := by
  have h : Function.Injective (Sum.elim ((↑) : ↥(s ∪ t)ᶜ → ι) ((↑) : t → ι)) :=
    Subtype.val_injective.sumElim Subtype.val_injective fun a b hab ↦
      a.property (hab ▸ .inr b.property)
  simpa only [coordQuotientMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
    v.isOpenQuotientMap_repr_prodMk_coe 1 h

variable (s t) in
/-- The subgroup with free coordinates on `s \ t`, integer coordinates on `t` and zero coordinates
outside `s ∪ t` is closed. -/
theorem isClosed_coordAddSubgroup : IsClosed (v.coordAddSubgroup s t : Set E) := by
  rw [← v.ker_coordQuotientMap s t, AddMonoidHom.coe_ker]
  exact isClosed_singleton.preimage (v.isOpenQuotientMap_coordQuotientMap s t).continuous

variable (s t) in
/-- The quotient by the subgroup with free coordinates on `s \ t`, integer coordinates on `t` and
zero coordinates outside `s ∪ t` is isomorphic to `(↥(s ∪ t)ᶜ → ℝ) × (t → ℝ/ℤ)`, through the
coordinates outside `s ∪ t` and the coordinates on `t` modulo `1`. -/
noncomputable def quotientCoordAddSubgroupEquiv :
    E ⧸ v.coordAddSubgroup s t ≃ₜ+ (↥(s ∪ t)ᶜ → ℝ) × (t → UnitAddCircle) :=
  (AddSubgroup.quotientContinuousAddEquivOfEq (v.ker_coordQuotientMap s t).symm).trans
    (ContinuousAddEquiv.quotientKerEquivOfSurjective _
      ((v.isOpenQuotientMap_coordQuotientMap s t).isOpenMap.isStrictMap
        (v.isOpenQuotientMap_coordQuotientMap s t).continuous)
      (v.isOpenQuotientMap_coordQuotientMap s t).surjective)

/-- The class of `x` corresponds to the coordinates of `x` outside `s ∪ t` and to its coordinates
on `t` modulo `1`. -/
@[simp]
theorem quotientCoordAddSubgroupEquiv_mk (x : E) :
    v.quotientCoordAddSubgroupEquiv s t (x : E ⧸ v.coordAddSubgroup s t) =
      (fun i : ↥(s ∪ t)ᶜ ↦ v.repr x i, fun i : t ↦ (v.repr x i : UnitAddCircle)) := by
  rw [quotientCoordAddSubgroupEquiv, ContinuousAddEquiv.trans_apply,
    AddSubgroup.quotientContinuousAddEquivOfEq_mk,
    ContinuousAddEquiv.quotientKerEquivOfSurjective_apply_mk]
  simp [coordQuotientMap]

end Module.Basis
