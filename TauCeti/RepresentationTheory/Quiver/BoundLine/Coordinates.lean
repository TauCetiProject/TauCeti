/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Line
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basic
import TauCeti.Combinatorics.Quiver.CyclicLabeling

/-!
# The oriented three-vertex line with its length-two path killed

Write the arrows as `a : 1 → 2` and `b : 2 → 3`. With later factors on the left,
the relation is `ba = 0`. By `TauCeti.PathAlgebra.arrowIdeal_pow_eq_span_ofPath`
its two-sided ideal is the square of the arrow ideal.
This identifies the bound-line quotient with the square-zero truncation of the
path algebra.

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

/-- There is no arrow into the first vertex. -/
instance : IsEmpty ((i : V) × (i ⟶ first)) := by
  refine ⟨fun ⟨i, e⟩ => ?_⟩
  have h := LineQuiver.index_add_one_eq e
  rw [first, Equiv.symm_apply_apply] at h
  omega

/-- The only path of length at least two is the composite of the two arrows. -/
theorem eq_cons_lastArrow_of_two_le_length {p : Quiver.TotalPath V} (hp : 2 ≤ p.2.2.length) :
    p = ⟨first, last, firstArrow.toPath.cons lastArrow⟩ := by
  obtain ⟨i, j, p⟩ := p
  dsimp only at hp
  have h := (p.eq_add_length_of_forall_arrow (c := fun i => ((v).symm i).val)
    fun _ _ e => (LineQuiver.index_add_one_eq e).symm).symm
  rw [Nat.cast_id] at h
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

/-- The defining relation of the bound line, in the later-factor-first convention. -/
abbrev relations (k : Type*) [Semiring k] : Set (pathAlgebra k V) :=
  {ofArrow lastArrow * ofArrow firstArrow}

variable (k : Type*) [CommRing k]

/-- The product `ba` generates the whole square of the arrow ideal. -/
theorem asIdeal_span_relations_eq_arrowIdeal_pow_two :
    (TwoSidedIdeal.span (relations k)).asIdeal = arrowIdeal k V ^ 2 := by
  have he : {p : Quiver.TotalPath V | p.2.2.length = 2} =
      {⟨first, last, firstArrow.toPath.cons lastArrow⟩} := by
    ext p
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hp => eq_cons_lastArrow_of_two_le_length hp.ge, by rintro rfl; simp⟩
  rw [arrowIdeal_pow_eq_span_ofPath, he, Set.image_singleton, relations, ofArrow_mul_ofArrow]

end TauCeti.PathAlgebra.BoundLine
