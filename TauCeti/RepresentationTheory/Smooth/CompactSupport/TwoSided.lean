/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport
import Mathlib.GroupTheory.NoncommCoprod

/-!
# The two-sided regular representation on test functions

`TauCeti.compactlySupportedTwoSidedRep R G M` is the representation of `G × G` on the locally
constant functions of compact support `G → M` given by
`((b, a) • f)(x) = f(a⁻¹ x b)`: the first factor acts by right translation and the second by left
translation. The order of the factors is that of `Representation.externalLinHom`, so that
`f ↦ ∫ f(g) ρ(g) dμ(g)` is equivariant for a bi-invariant Haar measure `μ`.
-/

public section

open LocallyConstant Representation

namespace TauCeti

variable (R G M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The **two-sided regular representation** of `G × G` on test functions,
`((b, a) • f)(x) = f(a⁻¹ x b)`. -/
noncomputable def compactlySupportedTwoSidedRep :
    Representation R (G × G) (compactlySupported R G M) :=
  MonoidHom.noncommCoprod (compactlySupportedRightRep R G M) (compactlySupportedRep R G G M)
    fun g h ↦ (commute_iff_eq _ _).2 <| LinearMap.ext fun f ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, compactlySupportedRightRep_compactlySupportedRep]

variable {R G M}

/-- The pair `(b, a)` acts by left translation by `a` followed by right translation by `b`. -/
theorem compactlySupportedTwoSidedRep_apply (p : G × G) (f : compactlySupported R G M) :
    compactlySupportedTwoSidedRep R G M p f =
      compactlySupportedRightRep R G M p.1 (compactlySupportedRep R G G M p.2 f) := by
  rw [compactlySupportedTwoSidedRep, MonoidHom.noncommCoprod_apply, mul_apply_eq_comp]

@[simp]
theorem compactlySupportedTwoSidedRep_apply_coe (p : G × G) (f : compactlySupported R G M)
    (x : G) : (compactlySupportedTwoSidedRep R G M p f : LocallyConstant G M) x =
      f.val (p.2⁻¹ * x * p.1) := by
  simp [compactlySupportedTwoSidedRep_apply, mul_assoc]

/-- The two-sided regular representation on test functions is smooth. -/
instance isSmooth_compactlySupportedTwoSidedRep [IsTopologicalGroup G] :
    (compactlySupportedTwoSidedRep R G M).IsSmooth where
  isOpen_stabilizer f := by
    refine Subgroup.isOpen_mono (H₁ := ((compactlySupportedRightRep R G M).stabilizer f).prod
      ((compactlySupportedRep R G G M).stabilizer f)) (fun p hp ↦ ?_)
      ((IsSmooth.isOpen_stabilizer f).prod (IsSmooth.isOpen_stabilizer f))
    rw [mem_stabilizer, compactlySupportedTwoSidedRep_apply, mem_stabilizer.1 hp.2,
      mem_stabilizer.1 hp.1]

end TauCeti
