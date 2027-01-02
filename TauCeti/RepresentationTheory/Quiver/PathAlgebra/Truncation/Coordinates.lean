/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation

/-!
# Vertex and arrow classes in truncated path algebras

In every truncation the vertex idempotents pick out the endpoints of each
path. Left multiplication projects onto paths with the specified target.
We use the later-factor-first convention for multiplication.

For path bases of bound quivers see Assem, Simson and Skowroński, *Elements
of the Representation Theory of Associative Algebras I*, Chapter II.
Adapted from the unpublished draft `BoundThreeVertexCoordinates` by the Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

variable (Q) in
/-- The path algebra modulo the paths of length at least `n`. -/
abbrev algebra (n : ℕ) := pathAlgebra k Q ⧸ arrowIdeal k Q ^ n

variable (n : ℕ)

local notation "π" => Ideal.Quotient.mk (arrowIdeal k Q ^ n)
local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k Q n)

/-- The idempotent at vertex `i` in the quotient. -/
abbrev vertexClass (i : Q) : algebra k Q n := π (vertexIdempotent k i)

/-- The residue class of an arrow in the quotient. -/
abbrev arrowClass {i j : Q} (a : i ⟶ j) : algebra k Q n := π (ofArrow a)

/-- The projection onto a right vertex ideal keeps the paths ending at that vertex. -/
@[simp] theorem repr_vertexClass_mul [DecidableEq Q] (i : Q) (z : algebra k Q n)
    (p : ShortPath Q n) :
    C (vertexClass k n i * z) p = if p.val.2.1 = i then C z p else 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [vertexClass, ← map_mul]
  simp only [arrowIdealQuotientBasis_repr_mk, pathCoords_apply, Finsupp.subtypeDomain_apply,
    pathAlgebraBasis_repr_vertexIdempotent_mul]

/-- The class of a vertex idempotent is idempotent in the quotient. -/
theorem isIdempotentElem_vertexClass (i : Q) : IsIdempotentElem (vertexClass k n i) :=
  (isIdempotentElem_iff.mpr (vertexIdempotent_mul_self (k := k) i)).map π

/-- The target idempotent acts on the left as the identity on the arrow. -/
@[simp] theorem vertexClass_mul_arrowClass {i j : Q} (a : i ⟶ j) :
    vertexClass k n j * arrowClass k n a = arrowClass k n a :=
  (map_mul π _ _).symm.trans (congrArg π (vertexIdempotent_mul_ofArrow_self a))

/-- The source idempotent acts on the right as the identity on the arrow. -/
@[simp] theorem arrowClass_mul_vertexClass {i j : Q} (a : i ⟶ j) :
    arrowClass k n a * vertexClass k n i = arrowClass k n a :=
  (map_mul π _ _).symm.trans (congrArg π (ofArrow_mul_vertexIdempotent_self a))

/-- Each vertex class squares to itself. -/
@[simp] theorem vertexClass_mul_self (i : Q) :
    vertexClass k n i * vertexClass k n i = vertexClass k n i :=
  (isIdempotentElem_vertexClass k n i).eq

/-- Distinct vertex classes are orthogonal. -/
@[simp] theorem vertexClass_mul_vertexClass_of_ne {i j : Q} (h : i ≠ j) :
    vertexClass k n i * vertexClass k n j = 0 := by
  rw [vertexClass, vertexClass, ← map_mul, vertexIdempotent_mul_vertexIdempotent_of_ne h,
    map_zero]

/-- A vertex other than the target annihilates an arrow on the left. -/
@[simp] theorem vertexClass_mul_arrowClass_of_ne {i j l : Q} (a : i ⟶ j) (h : l ≠ j) :
    vertexClass k n l * arrowClass k n a = 0 := by
  rw [← vertexClass_mul_arrowClass k n a, ← mul_assoc, vertexClass_mul_vertexClass_of_ne k n h,
    zero_mul]

/-- A vertex other than the source annihilates an arrow on the right. -/
@[simp] theorem arrowClass_mul_vertexClass_of_ne {i j l : Q} (a : i ⟶ j) (h : l ≠ i) :
    arrowClass k n a * vertexClass k n l = 0 := by
  rw [← arrowClass_mul_vertexClass k n a, mul_assoc, vertexClass_mul_vertexClass_of_ne k n h.symm,
    mul_zero]

end TauCeti.PathAlgebra.Truncation
