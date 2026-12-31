/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.Algebra.Ring.SquareZero
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import Mathlib.Topology.Algebra.Constructions

/-!
# Nilpotent elements of topological algebras

In a finite free algebra over a reduced ring, the rank bounds the nilpotence
index. The nilpotent elements thus form the zero set of a single power map.
The topology need only make multiplication continuous and singletons closed
(`Algebra.isClosed_setOfPred_isNilpotent`).

For an element `n` of square zero in a topological algebra, the unit `1 + t n` depends continuously
on `t` (`Units.continuous_oneAddSMul`).
-/

public section

/-- Nilpotent elements form a closed set in a finite free algebra over a reduced ring
if multiplication is continuous and singletons are closed. -/
theorem Algebra.isClosed_setOfPred_isNilpotent (R A : Type*) [CommRing R] [IsReduced R]
    [Ring A] [Algebra R A] [Module.Free R A] [Module.Finite R A]
    [TopologicalSpace A] [ContinuousMul A] [T1Space A] :
    IsClosed {a : A | IsNilpotent a} := by
  have he : {a : A | IsNilpotent a} = {a | a ^ Module.finrank R A = 0} :=
    Set.ext fun _ ↦ ⟨fun ha ↦ IsNilpotent.pow_finrank_eq_zero R ha, fun h ↦ ⟨_, h⟩⟩
  rw [he]
  exact isClosed_singleton.preimage (continuous_id.pow _)

/-- For an element `n` of square zero, the homomorphism `t ↦ 1 + t n` to the units is
continuous. -/
theorem Units.continuous_oneAddSMul {R A : Type*} [Semiring R] [TopologicalSpace R] [Ring A]
    [TopologicalSpace A] [ContinuousAdd A] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] [ContinuousSMul R A] {n : A} (hn : n * n = 0) :
    Continuous (oneAddSMul R hn) := by
  have h (m : A) : Continuous fun t : Multiplicative R ↦ 1 + t.toAdd • m :=
    (continuous_toAdd.smul continuous_const).const_add 1
  refine Units.continuous_iff.2 ⟨by simpa [Function.comp_def] using h n, ?_⟩
  -- the inverse of `1 + t n` is `1 + t (-n)`
  simpa [Function.comp_def, sub_eq_add_neg] using h (-n)
