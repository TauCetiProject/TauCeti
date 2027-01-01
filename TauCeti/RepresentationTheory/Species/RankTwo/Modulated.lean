/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.AlternatingSequence
public import TauCeti.RepresentationTheory.Species.RankTwo.Period
import Mathlib.Tactic.IntervalCases
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Finite type of a modulated arrow

Let `M` be an `(E, D)`-bimodule over division rings. In a modulated quiver in the sense of Dlab and
Ringel the two duals `Hom_E(M, E)` and `Hom_D(M, D)` are isomorphic. Then `M` is isomorphic to its
second right dual, so that only the two dimensions `a = dim_E M` and `b = dim M_D` occur along the
dual orbit. This file proves the theorem of Gabriel, Dlab and Ringel for such an arrow: there are
finitely many indecomposable representations exactly when `a * b ≤ 3`, that is, when the valued
graph with two vertices and the valuation `(a, b)` is `A₁ ⊔ A₁`, `A₂`, `B₂` or `G₂`. Their number
is then the Coxeter exponent `2`, `3`, `4` or `6`.

The results only use a semilinear isomorphism between `M` and its second right dual, which may
change the two division rings by automorphisms. For a general bimodule no such isomorphism exists,
and the condition on `a * b` must be replaced by a condition on all the iterated duals
(`TauCeti.Species.Arrow.finite_indecomposable_iff_exists_isRankTwoCertificate_op`).

## Main results

* `TauCeti.Species.Arrow.rightDualPeriodTwo`: an isomorphism between the two duals of `M` gives an
  isomorphism between `M` and its second right dual.
* `TauCeti.Species.Arrow.isRankTwoCertificate_op_iff_of_iso`: the only possible certificate is the
  alternating list `a, b, a, b, …`.
* `TauCeti.Species.Arrow.finite_indecomposable_iff_mul_le_three`: the criterion `a * b ≤ 3`.
* `TauCeti.Species.Arrow.card_indecomposable_eq_coxeterOrder`: the number of indecomposables.
* `TauCeti.Species.Arrow.indecomposableVectors_eq_branchSystem_map_range`: their dimension vectors.

## References

* V. Dlab and C. M. Ringel, *Indecomposable representations of graphs and algebras*, Memoirs of the
  AMS 173 (1976), Theorem (a) of the Introduction, pp. 2–3.
* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §1, Proposition 1, p. 233, for the criterion used here.
-/

public section

open CategoryTheory TauCeti.DimensionSequence

universe u

namespace TauCeti.Species.Arrow

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {M : Arrow.{u}}

/-- If the left and the right dual of a left-finite arrow are isomorphic, as in a modulated quiver,
then the arrow is isomorphic to its second right dual. -/
noncomputable def rightDualPeriodTwo (h : M.FiniteLeft) (e : M.leftDual.Iso M.rightDual) :
    M.rightDual.rightDual.Iso M :=
  e.symm.rightDual.trans (M.leftRightIso h).symm

/-- On the left ring the isomorphism inverts the right endpoint map of the given one. -/
@[simp]
theorem rightDualPeriodTwo_left (h : M.FiniteLeft) (e : M.leftDual.Iso M.rightDual) :
    (rightDualPeriodTwo h e).left = e.right.symm := by
  ext a
  simp [rightDualPeriodTwo]

/-- On the right ring the isomorphism inverts the left endpoint map of the given one. -/
@[simp]
theorem rightDualPeriodTwo_right (h : M.FiniteLeft) (e : M.leftDual.Iso M.rightDual) :
    (rightDualPeriodTwo h e).right = e.left.symm := by
  ext a
  simp [rightDualPeriodTwo]

/-- The even right duals are isomorphic to the arrow if the second one is. -/
theorem nonempty_rightDual_iterate_two_mul_iso (e : M.rightDual.rightDual.Iso M) (k : ℕ) :
    Nonempty ((rightDual^[2 * k] M).Iso M) := by
  induction k with
  | zero => exact ⟨Iso.refl M⟩
  | succ k ih =>
    obtain ⟨f⟩ := ih
    rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨f.rightDual.rightDual.trans e⟩

-- Along the right dual orbit the finiteness conditions and the left dimensions alternate between
-- those of the two sides of the arrow.
private theorem finiteLeft_rightDual_iterate_and_finrank (e : M.rightDual.rightDual.Iso M)
    (hl : M.FiniteLeft) (hr : M.FiniteRight) (i : ℕ) :
    (rightDual^[i] M).FiniteLeft ∧
      Module.finrank (rightDual^[i] M).left (rightDual^[i] M).carrier =
        if Even i then Module.finrank M.left M.carrier
        else Module.finrank M.rightᵐᵒᵖ M.carrier := by
  obtain ⟨k, rfl | rfl⟩ := i.even_or_odd'
  · obtain ⟨f⟩ := nonempty_rightDual_iterate_two_mul_iso e k
    exact ⟨f.finiteLeft_iff.mpr hl, by simpa using f.toLeft.finrank_eqₛₗ⟩
  · obtain ⟨f⟩ := nonempty_rightDual_iterate_two_mul_iso e k
    rw [Function.iterate_succ_apply']
    refine ⟨f.rightDual.finiteLeft_iff.mpr (M.finiteLeft_rightDual_iff.mpr hr), ?_⟩
    rw [f.rightDual.toLeft.finrank_eqₛₗ, finrank_rightDual]
    simp

/-- The rank-two certificates of an arrow isomorphic to its second right dual. If `a` and `b` are
its two dimensions, the only candidate is the list `a, b, a, b, …` whose length is the Coxeter
exponent of `a * b`, and it is a certificate exactly when `a * b ≤ 3`. -/
theorem isRankTwoCertificate_op_iff_of_iso (e : M.rightDual.rightDual.Iso M) (l : List ℕ) :
    M.op.IsRankTwoCertificate l ↔
      (M.FiniteLeft ∧ M.FiniteRight) ∧
        Module.finrank M.left M.carrier * Module.finrank M.rightᵐᵒᵖ M.carrier ≤ 3 ∧
        l = (List.range (coxeterOrder
              (Module.finrank M.left M.carrier * Module.finrank M.rightᵐᵒᵖ M.carrier : ℕ))).map
            fun i ↦ if Even i then Module.finrank M.left M.carrier
              else Module.finrank M.rightᵐᵒᵖ M.carrier := by
  constructor
  · intro c
    have hl : M.FiniteLeft := c.finiteLeft_of_op
    have hr : M.FiniteRight := finiteRight_of_finite_indecomposable _ c.finite_indecomposable
    obtain ⟨hd, -, h⟩ := (isRankTwoCertificate_op_iff M l).mp c
    have hl' : l = (List.range l.length).map fun i ↦ if Even i then Module.finrank M.left M.carrier
        else Module.finrank M.rightᵐᵒᵖ M.carrier :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        rw [(h i hi).2, (finiteLeft_rightDual_iterate_and_finrank e hl hr i).2]
        simp
    rw [hl', isDimensionSequence_map_range_ite_even_iff] at hd
    exact ⟨⟨hl, hr⟩, hd.1, hd.2.2 ▸ hl'⟩
  · rintro ⟨⟨hl, hr⟩, hab, rfl⟩
    have := M.finiteLeft_def.mp hl
    have := M.finiteRight_def.mp hr
    have h0 : Module.finrank M.left M.carrier = 0 ↔ Module.finrank M.rightᵐᵒᵖ M.carrier = 0 := by
      rw [Module.finrank_eq_zero_iff_of_free, Module.finrank_eq_zero_iff_of_free]
    have hd := isDimensionSequence_map_range_ite_even_iff.mpr ⟨hab, h0, rfl⟩
    by_cases h1 : Module.finrank M.left M.carrier * Module.finrank M.rightᵐᵒᵖ M.carrier = 1
    · obtain ⟨ha, hb⟩ := mul_eq_one.mp h1
      obtain ⟨f⟩ := M.op.nonempty_iso_regular (by simpa using hb) (M.finrank_right_op.trans ha)
      have hs : List.range 3 = [0, 1, 2] := rfl
      simpa [ha, hb, hs] using (isRankTwoCertificate_regular _).of_iso f.symm
    · refine (isRankTwoCertificate_op_iff M _).mpr ⟨hd, ?_, fun i hi ↦ ?_⟩
      · have he : Even (coxeterOrder
            (Module.finrank M.left M.carrier * Module.finrank M.rightᵐᵒᵖ M.carrier : ℕ)) := by
          generalize Module.finrank M.left M.carrier * Module.finrank M.rightᵐᵒᵖ M.carrier = c
            at hab h1
          interval_cases c <;> first | exact absurd rfl h1 | norm_num [Nat.even_iff]
        obtain ⟨k, hk⟩ := he.two_dvd
        rw [List.length_map, List.length_range, hk]
        exact nonempty_rightDual_iterate_two_mul_iso e k
      · rw [(finiteLeft_rightDual_iterate_and_finrank e hl hr i).2]
        exact ⟨(finiteLeft_rightDual_iterate_and_finrank e hl hr i).1, by simp⟩

/-- **Finite type of a modulated arrow** (Dlab and Ringel). An arrow isomorphic to its second right
dual has finitely many indecomposable representations exactly when it is finite on the right and the
product of its two dimensions is at most three. -/
theorem finite_indecomposable_iff_mul_le_three (h : M.FiniteLeft)
    (e : M.rightDual.rightDual.Iso M) :
    Finite (M.IndecomposableClasses h) ↔ M.FiniteRight ∧
      Module.finrank M.left M.carrier * Module.finrank M.rightᵐᵒᵖ M.carrier ≤ 3 := by
  simp [finite_indecomposable_iff_exists_isRankTwoCertificate_op,
    isRankTwoCertificate_op_iff_of_iso e, h]

/-- In finite type the number of indecomposable representations of an arrow isomorphic to its second
right dual is the Coxeter exponent `2`, `3`, `4` or `6` of the product `0`, `1`, `2` or `3` of its
two dimensions. -/
theorem card_indecomposable_eq_coxeterOrder (h : M.FiniteLeft)
    (e : M.rightDual.rightDual.Iso M) (hf : Finite (M.IndecomposableClasses h)) :
    Nat.card (M.IndecomposableClasses h) = coxeterOrder
      (Module.finrank M.left M.carrier * Module.finrank M.rightᵐᵒᵖ M.carrier : ℕ) := by
  obtain ⟨l, c⟩ := (finite_indecomposable_iff_exists_isRankTwoCertificate_op h).mp hf
  rw [c.card_indecomposable, ((isRankTwoCertificate_op_iff_of_iso e l).mp c).2.2]
  simp

/-- In finite type the dimension vectors of the indecomposable representations of an arrow
isomorphic to its second right dual are the branches of the sequence `a, b, a, b, …` formed by its
two dimensions. -/
theorem indecomposableVectors_eq_branchSystem_map_range (h : M.FiniteLeft)
    (e : M.rightDual.rightDual.Iso M) (hf : Finite (M.IndecomposableClasses h)) :
    indecomposableVectors (M.tensorFunctor h) = branchSystem ((List.range (coxeterOrder
        (Module.finrank M.left M.carrier * Module.finrank M.rightᵐᵒᵖ M.carrier : ℕ))).map
      fun i ↦ if Even i then Module.finrank M.left M.carrier
        else Module.finrank M.rightᵐᵒᵖ M.carrier) := by
  obtain ⟨l, c⟩ := (finite_indecomposable_iff_exists_isRankTwoCertificate_op h).mp hf
  rw [← ((isRankTwoCertificate_op_iff_of_iso e l).mp c).2.2]
  exact c.isReflectionSequence.indecomposableVectors_eq_branchSystem c.isDimensionSequence

end TauCeti.Species.Arrow
