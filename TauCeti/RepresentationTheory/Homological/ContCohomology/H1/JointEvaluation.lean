/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.RelationValue

/-!
# Joint evaluation in first continuous cohomology

The values of a continuous cocycle at two elements of the acting monoid give an invariant of
its class in `H¹` after quotienting pairs of values by pairs of coboundary values. Both entries
of a coboundary pair come from the same coefficient. This keeps track of which values at the
second element are possible when the value at the first one is prescribed.

## Main definitions

* `TauCeti.ContCohomology.H1.jointEval`: joint evaluation at two elements, modulo the image
  of the corresponding pair of coboundary evaluations.

## Main results

* `TauCeti.ContCohomology.H1.jointEval_mk`: a cocycle gives the class of its pair of values.
* `TauCeti.ContCohomology.H1.jointEval_eq_mk_iff`: a pair represents the joint value exactly
  when some cocycle in the class takes those two values.
* `TauCeti.ContCohomology.H1.jointEval_mk_eq_mk_iff_of_injective`: if `m ↦ γ • m - m` is
  injective, fixing the first coordinate of the joint value determines the second.
* `TauCeti.ContCohomology.H1.jointEval_eq_mk_zero_iff`: if the first element `γ` acts on the
  coefficients by a scalar `ζ` with `ζ - 1` a unit, the joint value has exactly one
  representative of the form `(0, w)`, with `w` the normalised value at the second element.
-/

public section

namespace TauCeti.ContCohomology

section JointEvaluation

variable {G M : Type*} [Monoid G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

local notation "ev" => Pi.evalAddMonoidHom (fun _ : G ↦ M)

/-- Evaluate a first cohomology class at `g` and `h` in the quotient of `M × M` by the image of
`m ↦ (g • m - m, h • m - m)`. -/
def H1.jointEval (g h : G) : H1 G M →+ (M × M) ⧸ (((ev g).prod (ev h)).comp (d0 G M)).range :=
  QuotientAddGroup.map _ _ (((ev g).prod (ev h)).comp (Z1 G M).subtype) <| by
    intro z hz
    rw [AddSubgroup.mem_addSubgroupOf, ← range_d0] at hz
    obtain ⟨m, hm⟩ := hz
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
    exact ⟨m, congrArg ((ev g).prod (ev h)) hm⟩

/-- The joint value of a continuous cocycle class is represented by the two cocycle values. -/
@[simp]
theorem H1.jointEval_mk (g h : G) (z : Z1 G M) :
    H1.jointEval g h (z : H1 G M) = QuotientAddGroup.mk ((z : G → M) g, (z : G → M) h) := by
  simp [H1.jointEval]

/-- A pair represents the joint value of `x` if and only if a cocycle in `x` takes those values. -/
theorem H1.jointEval_eq_mk_iff (g h : G) (x : H1 G M) (a b : M) :
    H1.jointEval g h x = QuotientAddGroup.mk (a, b) ↔
      ∃ z : Z1 G M, (z : H1 G M) = x ∧ (z : G → M) g = a ∧ (z : G → M) h = b := by
  constructor
  · intro hx
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      rw [H1.jointEval_mk, QuotientAddGroup.eq_iff_sub_mem, AddMonoidHom.mem_range] at hx
      obtain ⟨m, hm⟩ := hx
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, Pi.evalAddMonoidHom_apply,
        Prod.mk_sub_mk] at hm
      let d : Z1 G M := ⟨d0 G M m, B1_le_Z1 G M (d0_mem_B1 m)⟩
      have hd : (d : H1 G M) = 0 := H1pi_eq_zero_iff.mpr (d0_mem_B1 m)
      refine ⟨z - d, ?_, ?_, ?_⟩
      · rw [QuotientAddGroup.mk_sub, hd, sub_zero]
      · have hg : d0 G M m g = (z : G → M) g - a := congrArg Prod.fst hm
        simp only [AddSubgroup.coe_sub, Pi.sub_apply, d, hg, sub_sub_cancel]
      · have hh : d0 G M m h = (z : G → M) h - b := congrArg Prod.snd hm
        simp only [AddSubgroup.coe_sub, Pi.sub_apply, d, hh, sub_sub_cancel]
  · rintro ⟨z, hz, hg, hh⟩
    rw [← hz, H1.jointEval_mk, hg, hh]

/-- If `m ↦ γ • m - m` is injective, a representative of the joint value with the same first
coordinate as a cocycle `z` also has the same second coordinate as `z`. -/
theorem H1.jointEval_mk_eq_mk_iff_of_injective {γ : G}
    (hγ : Function.Injective fun m : M ↦ γ • m - m) (g : G) (z : Z1 G M) (w : M) :
    H1.jointEval γ g (z : H1 G M) = QuotientAddGroup.mk ((z : G → M) γ, w) ↔
      w = (z : G → M) g := by
  rw [H1.jointEval_mk]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.mp (QuotientAddGroup.eq_iff_sub_mem.mp h)
    have hmZero : m = 0 := hγ <| by
      simpa only [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, Pi.evalAddMonoidHom_apply,
        d0_apply, Prod.fst_sub, sub_self, smul_zero, sub_zero] using congrArg Prod.fst hm
    have hsub : (z : G → M) g - w = 0 := by
      simpa [hmZero, d0_apply] using (congrArg Prod.snd hm).symm
    exact (sub_eq_zero.mp hsub).symm
  · rintro rfl
    rfl

end JointEvaluation

section Normalized

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {O : Type*} [CommRing O] [Module O M] [SMulCommClass G O M] [ContinuousConstSMul O M]
  {γ : G} {ζ : O}

/-- If `γ` acts by the scalar `ζ` and `ζ - 1` is a unit, the representative of the joint value
with first coordinate zero has second coordinate `H1.normalizedValue hζ g x`. -/
theorem H1.jointEval_eq_mk_zero_iff (hζ : ∀ m : M, γ • m = ζ • m) (hu : IsUnit (ζ - 1))
    (g : G) (x : H1 G M) (w : M) :
    H1.jointEval γ g x = QuotientAddGroup.mk (0, w) ↔ w = H1.normalizedValue hζ g x := by
  have hbij := bijective_smul_sub_of_smul_eq hζ hu
  obtain ⟨z, ⟨hzClass, hzZero⟩, _⟩ := H1.existsUnique_apply_eq_zero hbij x
  rw [← hzClass, H1.normalizedValue_mk hζ hu hzZero]
  simpa only [hzZero] using H1.jointEval_mk_eq_mk_iff_of_injective hbij.injective g z w

end Normalized

end TauCeti.ContCohomology
