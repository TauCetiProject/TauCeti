/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.ScalarAction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.JointEvaluation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.CommutatorSpan
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.TieDefect

/-!
# Values of relations on classes, tie defects and normalised values

Let a topological monoid `G` act continuously on a topological abelian group `M`. A *relation* is
a finitely supported `f : G →₀ A`, for a semiring `A` acting on `M`, and its value on a map
`z : G → M` is `∑_g f(g) • z(g)`, Mathlib's `Finsupp.linearCombination A z f`, as in
`TauCeti.cocycleSelmerModule`. If the relation vanishes on every coboundary `g ↦ g • m - m`, its
value on a continuous cocycle depends only on the class, and `x ↦ ∑_g f(g) • z(g)`, for any
cocycle `z` of `x`, is a linear map `H¹(G, M) → M`. Two cases:

* the relation `δ_γ` at an element `γ` acting trivially on `M`: the value `x(γ)` of a class;
* the tie relation `δ_γ - s δ_φ` (`TauCeti.cocycleTieRelation`), which vanishes on coboundaries
  exactly when `γ - 1 = s (φ - 1)` on `M`; its value `x ↦ z(γ) - s • z(φ)` is the *tie defect*
  and its kernel the *tie condition*. If `s` acts as `0`, the hypothesis says that `γ` acts
  trivially, and the tie condition is `{x | x(γ) = 0}`.

If `γ` acts on `M` by a scalar `ζ` with `ζ - 1` a unit, every class `x` has exactly one continuous
cocycle `z` vanishing at `γ`; every commutator `⁅g, γ⁆` acts trivially, and
`z(g) = (1 - ζ)⁻¹ • x(⁅g, γ⁆)`, the *normalised value* `x_*(g)` of `x` at `g`.

## Main definitions

* `TauCeti.ContCohomology.H1.relationValue`: the value of a relation that vanishes on
  coboundaries, as a linear map `H¹(G, M) → M`.
* `TauCeti.ContCohomology.H1.valueAt`: the value `x(γ)` at an element `γ` acting trivially.
* `TauCeti.ContCohomology.H1.tieDefect`: `x ↦ z(γ) - s • z(φ)`, when `γ - 1 = s (φ - 1)` on `M`.
* `TauCeti.ContCohomology.H1.normalizedValue`: `x ↦ (1 - ζ)⁻¹ • x(⁅g, γ⁆)`.

## Main results

* `TauCeti.ContCohomology.H1.relationValue_mk`, `H1.valueAt_mk`, `H1.tieDefect_mk`: the values
  on the class of a cocycle.
* `TauCeti.ContCohomology.forall_linearCombination_d0_cocycleTieRelation_eq_zero_iff`: the tie
  relation vanishes on every coboundary if and only if `γ - 1 = s (φ - 1)` on `M`.
* `TauCeti.ContCohomology.H1.tieDefect_eq_valueAt` and
  `TauCeti.ContCohomology.H1.ker_tieDefect_of_smul_eq_zero`: if `s` acts as `0`, then `γ` acts
  trivially (`TauCeti.forall_smul_sub_eq_smul_iff_of_smul_eq_zero`), the tie defect is
  `x ↦ x(γ)` and the tie condition is its kernel.
* `TauCeti.ContCohomology.H1.existsUnique_apply_eq_zero`: if `m ↦ γ • m - m` is bijective, every
  class has exactly one continuous cocycle vanishing at `γ`.
* `TauCeti.ContCohomology.H1.normalizedValue_apply`: `x_*(g) = (1 - ζ)⁻¹ • x(⁅g, γ⁆)`.
* `TauCeti.ContCohomology.H1.normalizedValue_mk`: if `γ` acts by `ζ` with `ζ - 1` a unit, a
  cocycle vanishing at `γ` has the value `(1 - ζ)⁻¹ • x(⁅g, γ⁆)` at `g`.
* `TauCeti.ContCohomology.H1.jointEval_eq_mk_zero_iff`: when `γ` acts by `ζ` with `ζ - 1` a
  unit, the joint evaluation has a unique representative with first coordinate zero. Its
  second coordinate is the normalised value at the second element.

## References

* C.-H. Sah, *Automorphisms of finite groups*, J. Algebra 10 (1968), 47–68: classes on whose
  coefficients an element acts by a scalar `ζ` with `ζ - 1` a unit are determined by their
  values at the commutators with that element.
* Tie defects, tie conditions and normalised values occur in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (`New.Selmer.tieRelations`, `New.Selmer.SelmerDatum.cocycle_commutator_γ`), on cocycles.
-/

public section

open scoped commutatorElement

namespace TauCeti.ContCohomology

section RelationValue

variable {G : Type*} [Monoid G] [TopologicalSpace G] {R A M : Type*} [Semiring R] [Semiring A]
  [AddCommGroup M] [Module R M] [Module A M] [SMulCommClass A R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M] [SMulCommClass G R M]
  [ContinuousConstSMul R M]

/-- **The value of a relation on classes.** Let `f : G →₀ A` be a relation that vanishes on every
coboundary, `∑_g f(g) • (g • m - m) = 0` for all `m : M`. Then `x ↦ ∑_g f(g) • z(g)`, for any
continuous cocycle `z` of the class `x`, is a well-defined `R`-linear map `H¹(G, M) → M`. -/
noncomputable def H1.relationValue (f : G →₀ A)
    (hf : ∀ m : M, Finsupp.linearCombination A (d0 G M m) f = 0) : H1 G M →ₗ[R] M where
  toFun := QuotientAddGroup.lift ((B1 G M).addSubgroupOf (Z1 G M))
    (AddMonoidHom.comp
      { toFun c := f.sum fun g a ↦ a • c g
        map_zero' := by simp
        map_add' c c' := by simp only [Pi.add_apply, smul_add, Finsupp.sum_add] }
      (Z1 G M).subtype)
    (fun z hz ↦ by
      rw [AddSubgroup.mem_addSubgroupOf, ← range_d0] at hz
      obtain ⟨m, hm⟩ := hz
      simpa [Finsupp.linearCombination_apply, hm] using hf m)
  map_add' := map_add (QuotientAddGroup.lift _ _ _)
  map_smul' r x := by
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      rw [H1.smul_mk]
      simp [Finsupp.smul_sum, smul_comm _ r]

variable {f : G →₀ A} {hf : ∀ m : M, Finsupp.linearCombination A (d0 G M m) f = 0}

/-- The value of a relation on the class of a cocycle `z` is `∑_g f(g) • z(g)`. -/
@[simp]
theorem H1.relationValue_mk (z : Z1 G M) :
    H1.relationValue (R := R) f hf (z : H1 G M) = Finsupp.linearCombination A (z : G → M) f := by
  simp only [H1.relationValue, LinearMap.coe_mk, AddHom.coe_mk, QuotientAddGroup.lift_mk,
    AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Finsupp.linearCombination_apply]

/-- **The value of a class at an element acting trivially.** If `γ` acts trivially on `M`, all
cocycles of a class `x` have the same value at `γ`; this value `x(γ)` is the value of the
relation `δ_γ`. -/
noncomputable def H1.valueAt (γ : G) (hγ : ∀ m : M, γ • m = m) : H1 G M →ₗ[R] M :=
  H1.relationValue (Finsupp.single γ (1 : ℕ)) (by simp [hγ])

/-- The value at `γ` of the class of a cocycle `z` is `z γ`. -/
@[simp]
theorem H1.valueAt_mk {γ : G} {hγ : ∀ m : M, γ • m = m} (z : Z1 G M) :
    H1.valueAt (R := R) γ hγ (z : H1 G M) = (z : G → M) γ := by
  simp [H1.valueAt]

/-- When `γ` acts trivially on `M`, `H1.evalCoinvariants γ x = 0` iff `H1.valueAt γ hγ x = 0`. -/
theorem H1.evalCoinvariants_eq_zero_iff_valueAt_eq_zero {γ : G} (hγ : ∀ m : M, γ • m = m)
    (x : H1 G M) :
    H1.evalCoinvariants γ x = 0 ↔ H1.valueAt (R := R) γ hγ x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [H1.evalCoinvariants_mk_eq_zero_iff, H1.valueAt_mk]
    simp [hγ, eq_comm]

end RelationValue

section TieRelation

variable {G O M : Type*} [CommRing O] [AddCommGroup M] [Module O M] [DistribSMul G M]
  {γ φ : G} {s : O}

/-- The tie relation `δ_γ - s δ_φ` vanishes on every coboundary if and only if
`γ • m - m = s • (φ • m - m)` for every `m : M`, that is `γ - 1 = s (φ - 1)` on `M`. -/
theorem forall_linearCombination_d0_cocycleTieRelation_eq_zero_iff :
    (∀ m : M, Finsupp.linearCombination O (d0 G M m) (cocycleTieRelation O γ φ s) = 0) ↔
      ∀ m : M, γ • m - m = s • (φ • m - m) := by
  simp only [linearCombination_cocycleTieRelation, d0_apply, sub_eq_zero]

end TieRelation

section Tie

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O M : Type*} [CommRing O] [AddCommGroup M]
  [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  [ContinuousSMul G M] [SMulCommClass G O M] [ContinuousConstSMul O M] {γ φ : G} {s : O}

/-- **The tie defect.** If `γ - 1 = s (φ - 1)` on `M`, then `x ↦ z(γ) - s • z(φ)`, for any
continuous cocycle `z` of `x`, is a well-defined `O`-linear map `H¹(G, M) → M`: the value of the
tie relation `TauCeti.cocycleTieRelation O γ φ s`. Its kernel is the *tie condition*. -/
noncomputable def H1.tieDefect (γ φ : G) (s : O) (h : ∀ m : M, γ • m - m = s • (φ • m - m)) :
    H1 G M →ₗ[O] M :=
  H1.relationValue (cocycleTieRelation O γ φ s)
    (forall_linearCombination_d0_cocycleTieRelation_eq_zero_iff.2 h)

variable {h : ∀ m : M, γ • m - m = s • (φ • m - m)}

/-- The tie defect of the class of a cocycle `z` is `z γ - s • z φ`. -/
@[simp]
theorem H1.tieDefect_mk (z : Z1 G M) :
    H1.tieDefect γ φ s h (z : H1 G M) = (z : G → M) γ - s • (z : G → M) φ := by
  simp [H1.tieDefect]

/-- The class of a cocycle `z` satisfies the tie condition exactly when `z γ = s • z φ`. -/
theorem H1.mk_mem_ker_tieDefect_iff (z : Z1 G M) :
    (z : H1 G M) ∈ LinearMap.ker (H1.tieDefect γ φ s h) ↔ (z : G → M) γ = s • (z : G → M) φ := by
  rw [LinearMap.mem_ker, H1.tieDefect_mk, sub_eq_zero]

/-- If `s` acts as `0` on `M`, the tie defect is the value `x ↦ x(γ)` at `γ`, which acts
trivially. -/
theorem H1.tieDefect_eq_valueAt (hs : ∀ m : M, s • m = 0) :
    H1.tieDefect γ φ s h = H1.valueAt γ ((forall_smul_sub_eq_smul_iff_of_smul_eq_zero hs).1 h) := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H z => simp [hs]

/-- If `s` acts as `0` on `M`, the tie condition is `{x | x(γ) = 0}`. -/
theorem H1.ker_tieDefect_of_smul_eq_zero (hs : ∀ m : M, s • m = 0) :
    LinearMap.ker (H1.tieDefect γ φ s h) =
      LinearMap.ker (H1.valueAt γ ((forall_smul_sub_eq_smul_iff_of_smul_eq_zero hs).1 h)) := by
  rw [H1.tieDefect_eq_valueAt hs]

end Tie

section Normalized

variable {G : Type*} [Monoid G] [TopologicalSpace G] {M : Type*} [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M]
  {γ : G}

/-- **The cocycle of a class vanishing at `γ`.** If `m ↦ γ • m - m` is bijective, every class
of `H¹(G, M)` has exactly one continuous cocycle vanishing at `γ`. -/
theorem H1.existsUnique_apply_eq_zero (hγ : Function.Bijective fun m : M ↦ γ • m - m)
    (x : H1 G M) : ∃! z : Z1 G M, (z : H1 G M) = x ∧ (z : G → M) γ = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨m, hm⟩ := hγ.2 ((z : G → M) γ)
    let d : Z1 G M := ⟨d0 G M m, B1_le_Z1 G M (d0_mem_B1 m)⟩
    refine ⟨z - d, ⟨?_, ?_⟩, fun w ⟨hw, hw₀⟩ ↦ ?_⟩
    · rw [H1pi_eq_iff]
      simpa [d] using neg_mem (d0_mem_B1 (G := G) m)
    · simpa [d, sub_eq_zero] using hm.symm
    · rw [← sub_eq_zero]
      have hd : (w : H1 G M) = ((z - d : Z1 G M) : H1 G M) := by
        rw [hw, H1pi_eq_iff]
        simpa [d] using d0_mem_B1 (G := G) m
      have hB := H1pi_eq_iff.1 hd
      rw [← range_d0] at hB
      obtain ⟨n, hn⟩ := hB
      have hn₀ : n = 0 := hγ.1 <| by simpa [d, hw₀, hm] using congrFun hn γ
      ext g
      simpa [hn₀] using (congrFun hn g).symm

end Normalized

section NormalizedGroup

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M]
  {O : Type*} [CommRing O] [Module O M] [SMulCommClass G O M] [ContinuousConstSMul O M]
  {γ : G} {ζ : O}

/-- **The normalised value.** If `γ` acts on `M` by a scalar `ζ`, the normalised value of a
class `x` at `g` is `x_*(g) = (1 - ζ)⁻¹ • x(⁅g, γ⁆)`, where `⁅g, γ⁆` acts trivially and
`(1 - ζ)⁻¹` is `Ring.inverse (1 - ζ)`. When `ζ - 1` is a unit it is the value at `g` of the
cocycle of `x` vanishing at `γ` (`TauCeti.ContCohomology.H1.normalizedValue_mk`). -/
noncomputable def H1.normalizedValue (hζ : ∀ m : M, γ • m = ζ • m) (g : G) : H1 G M →ₗ[O] M :=
  Ring.inverse (1 - ζ) • H1.valueAt ⁅g, γ⁆
    (TauCeti.commutatorElement_smul_eq_self (TauCeti.smul_comm_of_smul_eq hζ g))

/-- The normalised value of a class `x` at `g` is `(1 - ζ)⁻¹ • x(⁅g, γ⁆)`. -/
theorem H1.normalizedValue_apply (hζ : ∀ m : M, γ • m = ζ • m) (g : G) (x : H1 G M) :
    H1.normalizedValue hζ g x = Ring.inverse (1 - ζ) • H1.valueAt (R := O) ⁅g, γ⁆
      (TauCeti.commutatorElement_smul_eq_self (TauCeti.smul_comm_of_smul_eq hζ g)) x := by
  rw [H1.normalizedValue, LinearMap.smul_apply]

/-- **The normalised value of a cocycle vanishing at `γ`.** If `γ` acts on `M` by a scalar `ζ`
with `ζ - 1` a unit and the continuous cocycle `z` vanishes at `γ`, then
`z g = (1 - ζ)⁻¹ • x(⁅g, γ⁆)` for the class `x` of `z`. -/
theorem H1.normalizedValue_mk (hζ : ∀ m : M, γ • m = ζ • m) (hu : IsUnit (ζ - 1))
    {z : Z1 G M} (hz : (z : G → M) γ = 0) (g : G) :
    H1.normalizedValue hζ g (z : H1 G M) = (z : G → M) g := by
  have hu' : IsUnit (1 - ζ) := by simpa using hu.neg
  simp [H1.normalizedValue, (mem_Z1_iff.1 z.property).2.apply_commutatorElement_eq_smul hζ hz,
    smul_smul, Ring.inverse_mul_cancel _ hu']

/-- If `γ` acts by the scalar `ζ` and `ζ - 1` is a unit, the representative of the joint value
with first coordinate zero has second coordinate `H1.normalizedValue hζ g x`. -/
theorem H1.jointEval_eq_mk_zero_iff (hζ : ∀ m : M, γ • m = ζ • m) (hu : IsUnit (ζ - 1))
    (g : G) (x : H1 G M) (w : M) :
    H1.jointEval γ g x = QuotientAddGroup.mk (0, w) ↔ w = H1.normalizedValue hζ g x := by
  have hbij := bijective_smul_sub_of_smul_eq hζ hu
  obtain ⟨z, ⟨hzClass, hzZero⟩, _⟩ := H1.existsUnique_apply_eq_zero hbij x
  rw [← hzClass, H1.normalizedValue_mk hζ hu hzZero]
  simpa only [hzZero] using H1.jointEval_mk_eq_mk_iff_of_injective hbij.injective g z w

end NormalizedGroup

end TauCeti.ContCohomology
