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
import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# Closedness of the nilpotent locus

In a finite free algebra over a reduced ring, the rank bounds the nilpotence
index. The nilpotent elements thus form the zero set of a single power map.
The topology need only make multiplication continuous and singletons closed.
-/

public section

/-- In a finite free algebra over a reduced ring, the rank bounds the nilpotence index. -/
theorem IsNilpotent.pow_finrank_eq_zero (R : Type*) [CommRing R] [IsReduced R]
    {A : Type*} [Ring A] [Algebra R A] [Module.Free R A] [Module.Finite R A]
    {a : A} (ha : IsNilpotent a) : a ^ Module.finrank R A = 0 := by
  let f := Algebra.lmul R A a
  have hn : IsNilpotent f := IsNilpotent.map ha (Algebra.lmul R A)
  have hp := f.aeval_self_charpoly
  rw [LinearMap.charpoly_eq_X_pow_finrank_of_isNilpotent hn, map_pow, Polynomial.aeval_X] at hp
  apply Algebra.lmul_injective (R := R)
  rw [map_pow, map_zero]
  exact hp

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
