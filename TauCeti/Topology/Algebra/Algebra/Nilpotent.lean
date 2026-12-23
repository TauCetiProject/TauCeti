/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.RingTheory.Polynomial.Nilpotent

/-!
# Closedness of the nilpotent locus

In a finite free algebra over a reduced ring, the rank bounds the nilpotence
index. The nilpotent elements thus form the zero set of a single power map.
The topology need only make multiplication continuous and singletons closed.
-/

public section

/-- Nilpotent elements form a closed set in a finite free algebra over a reduced ring
if multiplication is continuous and singletons are closed. -/
theorem Algebra.isClosed_setOfPred_isNilpotent (R A : Type*) [CommRing R] [IsReduced R]
    [Ring A] [Algebra R A] [Module.Free R A] [Module.Finite R A]
    [TopologicalSpace A] [ContinuousMul A] [T1Space A] :
    IsClosed {a : A | IsNilpotent a} := by
  classical
  let b := Module.Free.chooseBasis R A
  have he : {a : A | IsNilpotent a} =
      {a | a ^ Fintype.card (Module.Free.ChooseBasisIndex R A) = 0} := by
    refine Set.ext fun a ↦ ⟨fun ha ↦ ?_, fun h ↦ ⟨_, h⟩⟩
    have hn := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
      (IsNilpotent.map ha (Algebra.leftMulMatrix b))
    simpa only [Set.mem_ofPred_eq, sub_eq_zero.mp hn.eq_zero, map_pow, Polynomial.aeval_X]
      using Algebra.aeval_charpoly_leftMulMatrix b a
  rw [he]
  exact isClosed_singleton.preimage (continuous_id.pow _)
