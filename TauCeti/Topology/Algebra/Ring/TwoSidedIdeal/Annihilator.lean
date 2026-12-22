/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Annihilator
public import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal.Basic

/-!
# Closedness of annihilators of two-sided ideals

Closedness of left and right annihilators (and `Module.annihilator`) in `T₁` rings, and
preservation of annihilators under `topologicalClosure`.

Each closedness statement needs continuity of multiplication in one variable only: the left
annihilator `{a | ∀ x ∈ I, a * x = 0}` is closed when the right multiplications `· * x` are
continuous (`ContinuousConstSMul Aᵐᵒᵖ A`), and the right annihilator when the left multiplications
`x * ·` are (`ContinuousConstSMul A A`). Both hold in a ring with separately continuous
multiplication.
-/

public section

namespace TwoSidedIdeal

variable {A : Type*} [NonUnitalRing A] [TopologicalSpace A]

/-- The annihilator of a two-sided ideal of a `T₁` ring whose right multiplications `· * x` are
continuous is closed. -/
instance isClosed_annihilator [ContinuousConstSMul Aᵐᵒᵖ A] [T1Space A] (I : TwoSidedIdeal A) :
    IsClosed (I.annihilator : Set A) := by
  have hset : (I.annihilator : Set A) = ⋂ x ∈ I, (MulOpposite.op x • ·) ⁻¹' {0} := by
    ext a
    simp
  rw [hset]
  exact isClosed_biInter fun x _ ↦
    isClosed_singleton.preimage (continuous_const_smul (MulOpposite.op x))

/-- The right annihilator of a two-sided ideal of a `T₁` ring whose left multiplications `x * ·`
are continuous is closed. -/
instance isClosed_rightAnnihilator [ContinuousConstSMul A A] [T1Space A] (I : TwoSidedIdeal A) :
    IsClosed (I.rightAnnihilator : Set A) := by
  have hset : (I.rightAnnihilator : Set A) = ⋂ x ∈ (I : Set A), (x • ·) ⁻¹' {0} := by
    ext a
    simp [mem_rightAnnihilator]
  rw [hset]
  exact isClosed_biInter fun x _ => isClosed_singleton.preimage (continuous_const_smul x)

/-- Taking topological closure does not change the left annihilator of a two-sided ideal. -/
@[simp]
theorem annihilator_topologicalClosure [IsTopologicalAddGroup A] [SeparatelyContinuousMul A]
    [T1Space A] (I : TwoSidedIdeal A) :
    I.topologicalClosure.annihilator = I.annihilator :=
  le_antisymm (annihilator_le_annihilator I.le_topologicalClosure) fun a ha =>
    mem_annihilator.mpr fun _ hx =>
      closure_minimal (fun _ hy => mul_eq_zero_of_mem_annihilator ha hy)
        (isClosed_singleton.preimage (continuous_const_mul a))
        (I.mem_topologicalClosure.mp hx)

/-- Taking topological closure does not change the right annihilator of a two-sided ideal. -/
@[simp]
theorem rightAnnihilator_topologicalClosure [IsTopologicalAddGroup A] [SeparatelyContinuousMul A]
    [T1Space A] (I : TwoSidedIdeal A) :
    I.topologicalClosure.rightAnnihilator = I.rightAnnihilator :=
  le_antisymm (rightAnnihilator_anti I.le_topologicalClosure) fun a ha =>
    mem_rightAnnihilator.mpr fun _ hx =>
      closure_minimal (fun _ hy => mul_eq_zero_of_mem_rightAnnihilator hy ha)
        (isClosed_singleton.preimage (continuous_mul_const a))
        (I.mem_topologicalClosure.mp hx)

/-- In a `T₁` unital ring whose right multiplications `· * x` are continuous,
`Module.annihilator R I` is closed for any two-sided ideal `I`. -/
instance isClosed_moduleAnnihilator {R : Type*} [Ring R] [TopologicalSpace R]
    [ContinuousConstSMul Rᵐᵒᵖ R] [T1Space R] (I : TwoSidedIdeal R) :
    IsClosed (Module.annihilator R I : Set R) := by
  simpa only [← coe_asIdeal, asIdeal_annihilator] using I.isClosed_annihilator

/-- In a `T₁` proper star ring with topological addition and separately continuous multiplication,
the topological closure of any two-sided ideal `I` is contained in its double annihilator. -/
theorem topologicalClosure_le_annihilator_annihilator [IsTopologicalAddGroup A]
    [SeparatelyContinuousMul A] [T1Space A] [StarRing A] [IsProperStar A]
    (I : TwoSidedIdeal A) :
    I.topologicalClosure ≤ I.annihilator.annihilator :=
  (I.topologicalClosure_le_iff _ I.annihilator.isClosed_annihilator).mpr
    I.le_annihilator_annihilator

end TwoSidedIdeal
