/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Combinatorics.Quiver.Line
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basic

/-!
# The oriented three-vertex line with its length-two path killed

Write the arrows as `a : 1 → 2` and `b : 2 → 3`. With later factors on the left,
the relation is `ba = 0`. By `TauCeti.PathAlgebra.arrowIdeal_pow_eq_span_ofPath`
its two-sided ideal is the square of the arrow ideal.
Thus `TauCeti.arrowIdealQuotientBasis` gives coordinates in the quotient. Reading
the paths ending at vertices one and two describes the right ideals needed for
the first two differentials of the graded resolution at vertex three.

For the path-basis description of bound quivers see I. Assem, D. Simson and
A. Skowroński, *Elements of the Representation Theory of Associative Algebras I*,
Chapter II.

The calculation adapts the unpublished drafts `BoundThreeVertexCoordinates` and
`BoundThreeVertexCorners` by the Tau Ceti contributors.
-/

public noncomputable section

open TauCeti.DoubledQuiver

namespace TauCeti.PathAlgebra.BoundLine

local notation "V" => LineQuiver 3
local notation "v" => OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 3)
  (Orientation.ofLinearOrder _)

/-- The source of the line. -/
abbrev first : V := v 0

/-- The vertex common to the two arrows. -/
abbrev middle : V := v 1

/-- The sink of the line. -/
abbrev last : V := v 2

/-- The unique arrow from the source to the middle vertex. -/
def firstArrow : first ⟶ middle :=
  Classical.choice ((LineQuiver.nonempty_hom_iff first middle).2 (by simp [first, middle]))

/-- The unique arrow from the middle vertex to the sink. -/
def lastArrow : middle ⟶ last :=
  Classical.choice ((LineQuiver.nonempty_hom_iff middle last).2 (by simp [middle, last]))

/-- The only path of length at least two is the composite of the two arrows. -/
theorem eq_longPath {p : Quiver.TotalPath V} (hp : 2 ≤ p.2.2.length) :
    p = ⟨first, last, firstArrow.toPath.cons lastArrow⟩ := by
  obtain ⟨i, j, p⟩ := p
  dsimp only at hp
  have length_eq {s t : V} (q : _root_.Quiver.Path s t) :
      ((v).symm s).val + q.length = ((v).symm t).val := by
    induction q with
    | nil => simp
    | cons q e ih =>
      rw [Quiver.Path.length_cons, ← add_assoc, ih]
      exact LineQuiver.index_add_one_eq e
  have h := length_eq p
  have hi : i = first := by
    apply (v).symm.injective
    rw [first, Equiv.symm_apply_apply]
    apply Fin.ext
    omega
  have hj : j = last := by
    apply (v).symm.injective
    rw [last, Equiv.symm_apply_apply]
    apply Fin.ext
    omega
  subst i j
  rw [Subsingleton.elim p (firstArrow.toPath.cons lastArrow)]

variable (k : Type*) [CommRing k]

/-- The defining relation of the bound line, in the later-factor-first convention. -/
abbrev relations : Set (pathAlgebra k V) := {ofArrow lastArrow * ofArrow firstArrow}

/-- The product `ba` generates the whole square of the arrow ideal. -/
theorem relationIdeal_eq :
    (TwoSidedIdeal.span (relations k)).asIdeal = arrowIdeal k V ^ 2 := by
  have he : {p : Quiver.TotalPath V | p.2.2.length = 2} =
      {⟨first, last, firstArrow.toPath.cons lastArrow⟩} := by
    ext p
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hp => eq_longPath hp.ge, by rintro rfl; simp⟩
  rw [arrowIdeal_pow_eq_span_ofPath, he, Set.image_singleton, relations, ofArrow_mul_ofArrow]

/-- The path algebra modulo `ba`, using the square of the arrow ideal for its presentation. -/
abbrev algebra := pathAlgebra k V ⧸ arrowIdeal k V ^ 2

local notation "π" => Ideal.Quotient.mk (arrowIdeal k V ^ 2)
local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k V 2)

/-- The idempotent at vertex `i` in the quotient. -/
abbrev vertexClass (i : V) : algebra k := π (vertexIdempotent k i)

/-- The residue class of an arrow in the quotient. -/
abbrev arrowClass {i j : V} (a : i ⟶ j) : algebra k := π (ofArrow a)

/-- The stationary path indexing a vertex coefficient. -/
abbrev vertexIndex (i : V) : ShortPath V 2 := shortPathTwoEquiv (.inl i)

/-- The path indexing the coefficient of an arrow. -/
abbrev arrowIndex {i j : V} (a : i ⟶ j) : ShortPath V 2 :=
  shortPathTwoEquiv (.inr ⟨i, j, a⟩)

/-- The stationary path at a vertex gives the corresponding basis vector. -/
theorem repr_vertexClass (i : V) :
    C (vertexClass k i) = Finsupp.single (vertexIndex i) 1 := by
  have h : arrowIdealQuotientBasis k V 2 (vertexIndex i) = vertexClass k i := by
    rw [arrowIdealQuotientBasis_apply, vertexIndex, coe_shortPathTwoEquiv_inl,
      vertexClass, vertexIdempotent_eq_ofPath]
  rw [← h, Module.Basis.repr_self]

/-- Each arrow gives its own basis vector. -/
theorem repr_arrowClass {i j : V} (a : i ⟶ j) :
    C (arrowClass k a) = Finsupp.single (arrowIndex a) 1 := by
  have h : arrowIdealQuotientBasis k V 2 (arrowIndex a) = arrowClass k a := by
    rw [arrowIdealQuotientBasis_apply, arrowIndex, coe_shortPathTwoEquiv_inr,
      arrowClass, ofArrow_eq_ofPath]
  rw [← h, Module.Basis.repr_self]

/-- The projection onto a right vertex ideal keeps the paths ending at that vertex. -/
theorem repr_vertexClass_mul (i : V) (z : algebra k) (p : ShortPath V 2) :
    C (vertexClass k i * z) p = if p.val.2.1 = i then C z p else 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [vertexClass, ← map_mul]
  simp only [arrowIdealQuotientBasis_repr_mk, pathCoords_apply, Finsupp.subtypeDomain_apply,
    pathAlgebraBasis_repr_vertexIdempotent_mul]

private theorem endpoint_inl (i : V) :
    (shortPathTwoEquiv (.inl i) : ShortPath V 2).val.2.1 = i :=
  congrArg (fun p : Quiver.TotalPath V => p.2.1) (coe_shortPathTwoEquiv_inl i)

private theorem endpoint_inr (i j : V) (arr : i ⟶ j) :
    (shortPathTwoEquiv (.inr ⟨i, j, arr⟩) : ShortPath V 2).val.2.1 = j :=
  congrArg (fun p : Quiver.TotalPath V => p.2.1) (coe_shortPathTwoEquiv_inr ⟨i, j, arr⟩)

/-- The middle right ideal has basis the middle idempotent and the first arrow. -/
theorem middle_mul (z : algebra k) :
    vertexClass k middle * z =
      C z (vertexIndex middle) • vertexClass k middle +
        C z (arrowIndex firstArrow) • arrowClass k firstArrow := by
  classical
  apply (C).injective
  ext p
  rw [repr_vertexClass_mul, map_add, map_smul, map_smul, repr_vertexClass, repr_arrowClass]
  obtain ⟨p, rfl⟩ := shortPathTwoEquiv.surjective p
  rcases p with i | ⟨i, j, e⟩
  · rw [endpoint_inl]
    by_cases hi : i = middle <;>
      simp [vertexIndex, arrowIndex, hi, -OrientedQuiver.vertexEquiv_apply]
  · rw [endpoint_inr]
    by_cases hj : j = middle
    · subst j
      have h := LineQuiver.index_add_one_eq e
      rw [middle, Equiv.symm_apply_apply] at h
      have hi : i = first := by
        apply (v).symm.injective
        rw [first, Equiv.symm_apply_apply]
        apply Fin.ext
        omega
      subst i
      rw [Subsingleton.elim e firstArrow]
      simp [vertexIndex, arrowIndex]
    · have hne : shortPathTwoEquiv (.inr ⟨i, j, e⟩) ≠ arrowIndex firstArrow := by
        intro he
        apply hj
        simpa only [arrowIndex, endpoint_inr] using
          congrArg (fun p : ShortPath V 2 => p.val.2.1) he
      rw [ite_eq_right hj]
      simp [vertexIndex, Finsupp.single_eq_of_ne hne]

/-- The first right ideal has just the source idempotent as basis. -/
theorem first_mul (z : algebra k) :
    vertexClass k first * z = C z (vertexIndex first) • vertexClass k first := by
  classical
  apply (C).injective
  ext p
  rw [repr_vertexClass_mul, map_smul, repr_vertexClass]
  obtain ⟨p, rfl⟩ := shortPathTwoEquiv.surjective p
  rcases p with i | ⟨i, j, e⟩
  · rw [endpoint_inl]
    by_cases hi : i = first <;> simp [vertexIndex, hi, -OrientedQuiver.vertexEquiv_apply]
  · have hj : j ≠ first := by
      rintro rfl
      have h := LineQuiver.index_add_one_eq e
      rw [first, Equiv.symm_apply_apply] at h
      omega
    rw [endpoint_inr, ite_eq_right hj]
    simp [vertexIndex]

end TauCeti.PathAlgebra.BoundLine
