/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Single
public import TauCeti.RepresentationTheory.Species.TitsForm
public import TauCeti.Algebra.TrivSqZeroExt.SymmetricBimodule
import Mathlib.Tactic.FinCases

/-!
# The one-arrow species of a division algebra

For a finite-dimensional division algebra `D` over `k`, use the regular left `D`-module
with its central right `k`-action as the arrow from `k` to `D`. Its two ranks are
`dimₖ D` and one. Over the reals this gives the species of real subspaces of complex
or quaternionic vector spaces.

## Reference

V. Dlab and C. M. Ringel, *Real subspaces of a quaternion vector space*, §1.
-/

public noncomputable section

open Module

namespace TauCeti.FieldSpecies

universe u

variable (k D : Type u) [Field k] [DivisionRing D] [Algebra k D] [Module.Finite k D]

/-- The arrow from the base field at `false` to the division algebra at `true`.
The vertex rings and arrow modules compute so their vectors have the original scalars. -/
@[expose, implicit_reducible]
def ofDivisionAlgebra : FieldSpecies k Bool := by
  letI := TrivSqZeroExt.moduleMulOpposite k D
  letI := TrivSqZeroExt.isCentralScalar_moduleMulOpposite k D
  let A : Species.Arrow := { left := D, right := k, carrier := D }
  let h := A.finiteLeft_def.mpr (inferInstanceAs (Module.Finite D D))
  let hr := A.finiteRight_def.mpr (Module.Finite.of_restrictScalars_finite k kᵐᵒᵖ D)
  refine @FieldSpecies.mk k _ Bool (A.singleSpecies h hr) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro i
    cases i <;> try (intro j; cases j)
    all_goals dsimp only [Species.Arrow.singleSpecies, A]; infer_instance

/-- The vertex weights are one at the source and `dimₖ D` at the target. -/
@[simp]
theorem finrank_D_ofDivisionAlgebra (i : Bool) :
    finrank k ((ofDivisionAlgebra k D).D i) = bif i then finrank k D else 1 := by
  cases i <;> simp [ofDivisionAlgebra, Species.Arrow.singleSpecies]

/-- Only the arrow from the base field to the division algebra has nonzero ranks. -/
@[simp]
theorem valuation_ofDivisionAlgebra (i j : Bool) :
    (ofDivisionAlgebra k D).valuation i j =
      if (i, j) = (false, true) then (finrank k D, 1) else 0 := by
  have h := (ofDivisionAlgebra k D).finrank_mul_finrank_right false true
  apply Prod.ext <;> cases i <;> cases j <;>
    simp [ofDivisionAlgebra, Species.Arrow.singleSpecies, finrank_eq_zero_of_subsingleton]
  simpa [ofDivisionAlgebra, Species.Arrow.singleSpecies] using h

/-- On the left the arrow is the regular module, of dimension one. -/
@[simp]
theorem finrank_left_ofDivisionAlgebra :
    finrank ((ofDivisionAlgebra k D).D true) ((ofDivisionAlgebra k D).M false true) = 1 := by
  rw [← Species.valuation_snd, valuation_ofDivisionAlgebra]
  rfl

/-- On the right the arrow has the dimension of the algebra over the base field. -/
@[simp]
theorem finrank_right_ofDivisionAlgebra :
    finrank ((ofDivisionAlgebra k D).D false)ᵐᵒᵖ ((ofDivisionAlgebra k D).M false true) =
      finrank k D := by
  rw [← Species.valuation_fst, valuation_ofDivisionAlgebra]
  rfl

/-- The Cartan matrix in source–target order. -/
theorem cartanMatrix_ofDivisionAlgebra :
    (ofDivisionAlgebra k D).cartanMatrix.submatrix finTwoEquiv finTwoEquiv =
      !![(2 : ℤ), -(finrank k D : ℤ); -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [finTwoEquiv, Species.cartanMatrix_apply]

/-- The Tits form counts the ground-field dimension of the arrow once. -/
theorem titsForm_ofDivisionAlgebra {R : Type*} [CommRing R] (x : Bool → R) :
    (ofDivisionAlgebra k D).titsForm x =
      x false ^ 2 + (finrank k D : R) * x true ^ 2 -
        (finrank k D : R) * x false * x true := by
  rw [titsForm_apply]
  simp [ofDivisionAlgebra, Species.Arrow.singleSpecies, finrank_eq_zero_of_subsingleton, add_comm]

end TauCeti.FieldSpecies
