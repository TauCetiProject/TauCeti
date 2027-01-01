/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation

/-!
# Coordinates modulo the square of the arrow ideal

For a quiver with finitely many vertices, the surviving paths are stationary
paths and arrows. In the basis `TauCeti.arrowIdealQuotientBasis`, the right
ideal at a vertex is spanned by the surviving paths ending there. Multiplication
uses the convention that the later arrow occurs on the left.

For path bases of bound quivers see Assem, Simson and Skowroński, *Elements
of the Representation Theory of Associative Algebras I*, Chapter II.
Adapted from the unpublished drafts `BoundThreeVertexCoordinates`,
`BoundThreeVertexCorners` and `BoundThreeVertexProjectives` by the Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation.Two

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q]

/-- The stationary path indexing a vertex coefficient. -/
abbrev vertexIndex (i : Q) : ShortPath Q 2 := shortPathTwoEquiv (.inl i)

/-- The path indexing the coefficient of an arrow. -/
abbrev arrowIndex {i j : Q} (a : i ⟶ j) : ShortPath Q 2 :=
  shortPathTwoEquiv (.inr ⟨i, j, a⟩)

variable [Finite Q]

variable (Q) in
/-- The path algebra in which all products of two arrows vanish. -/
abbrev algebra := pathAlgebra k Q ⧸ arrowIdeal k Q ^ 2

local notation "π" => Ideal.Quotient.mk (arrowIdeal k Q ^ 2)
local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k Q 2)

/-- The idempotent at vertex `i` in the quotient. -/
abbrev vertexClass (i : Q) : algebra k Q := π (vertexIdempotent k i)

/-- The residue class of an arrow in the quotient. -/
abbrev arrowClass {i j : Q} (a : i ⟶ j) : algebra k Q := π (ofArrow a)

-- Give both basis-vector formulas priority over `arrowIdealQuotientBasis_repr_mk`.
/-- The stationary path at a vertex gives the corresponding basis vector. -/
@[simp high] theorem repr_vertexClass (i : Q) :
    C (vertexClass k i) = Finsupp.single (vertexIndex i) 1 := by
  have h : arrowIdealQuotientBasis k Q 2 (vertexIndex i) = vertexClass k i := by
    rw [arrowIdealQuotientBasis_apply, vertexIndex, coe_shortPathTwoEquiv_inl,
      vertexClass, vertexIdempotent_eq_ofPath]
  rw [← h, Module.Basis.repr_self]

/-- Each arrow gives its own basis vector. -/
@[simp high] theorem repr_arrowClass {i j : Q} (a : i ⟶ j) :
    C (arrowClass k a) = Finsupp.single (arrowIndex a) 1 := by
  have h : arrowIdealQuotientBasis k Q 2 (arrowIndex a) = arrowClass k a := by
    rw [arrowIdealQuotientBasis_apply, arrowIndex, coe_shortPathTwoEquiv_inr,
      arrowClass, ofArrow_eq_ofPath]
  rw [← h, Module.Basis.repr_self]

/-- The projection onto a right vertex ideal keeps the paths ending at that vertex. -/
@[simp] theorem repr_vertexClass_mul [DecidableEq Q] (i : Q) (z : algebra k Q)
    (p : ShortPath Q 2) :
    C (vertexClass k i * z) p = if p.val.2.1 = i then C z p else 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [vertexClass, ← map_mul]
  simp only [arrowIdealQuotientBasis_repr_mk, pathCoords_apply, Finsupp.subtypeDomain_apply,
    pathAlgebraBasis_repr_vertexIdempotent_mul]

/-- The class of a vertex idempotent is idempotent in the quotient. -/
theorem vertexClass_idempotent (i : Q) : IsIdempotentElem (vertexClass k i) :=
  (isIdempotentElem_iff.mpr (vertexIdempotent_mul_self (k := k) i)).map π

/-- The target idempotent acts on the left as the identity on the arrow. -/
@[simp] theorem vertexClass_mul_arrowClass {i j : Q} (a : i ⟶ j) :
    vertexClass k j * arrowClass k a = arrowClass k a :=
  (map_mul π _ _).symm.trans (congrArg π (vertexIdempotent_mul_ofArrow_self a))

/-- The source idempotent acts on the right as the identity on the arrow. -/
@[simp] theorem arrowClass_mul_vertexClass {i j : Q} (a : i ⟶ j) :
    arrowClass k a * vertexClass k i = arrowClass k a :=
  (map_mul π _ _).symm.trans (congrArg π (ofArrow_mul_vertexIdempotent_self a))

/-- All products of two arrow classes vanish in the square-zero quotient. -/
@[simp] theorem arrowClass_mul_arrowClass {i j s t : Q} (b : s ⟶ t) (a : i ⟶ j) :
    arrowClass k b * arrowClass k a = 0 := by
  unfold arrowClass
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_succ, Submodule.pow_one]
  exact Submodule.mul_mem_mul (ofArrow_mem_arrowIdeal b) (ofArrow_mem_arrowIdeal a)

/-- A scalar annihilating the class of an arrow vanishes, even over a ring with zero divisors. -/
theorem eq_zero_of_smul_arrowClass_eq_zero {i j : Q} (arr : i ⟶ j) (c : k)
    (hc : c • arrowClass k arr = 0) : c = 0 := by
  have hC := congrArg (fun z => C z (arrowIndex arr)) hc
  simpa only [map_smul, smul_apply, repr_arrowClass, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero, zero_apply] using hC

end TauCeti.PathAlgebra.Truncation.Two
