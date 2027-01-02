/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.GraphMap

/-!
# Multiplication of finite string graph maps

For the graph maps of Crawley-Boevey (1989) in the overlap description of
Krause (1991), composition is relational composition on the supporting pairs.
The composite vanishes if there is no middle witness. Otherwise the resulting
component determines the composite, and the diagonal gives the identity.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver
open _root_.Quiver.Path (Position)

universe u v t

variable {Q : Type u} [Quiver.{v} Q] {a b c d f g : Symmetrify Q}
variable {w : Path a b} {w' : Path c d} {w'' : Path f g}

namespace StringModule

variable {k : Type t} [CommRing k] [Finite Q] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
variable (hm : IsMonomialIdeal I) (hle : I ≤ arrowIdeal k Q)
variable (hw : IsString I w) (hw' : IsString I w') (hw'' : IsString I w'')

/-- Whenever the two middle intervals meet, the product is the graph map of
the component through any common position. -/
theorem graphMapBasis_comp_eq_composite (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'') {p : Position w × Position w''}
    (h : Position.Through C D p) :
    (graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C) =
      graphMapBasis hm hle hw hw'' (Position.composite C D h) := by
  classical
  apply ext_on_positions hm hle hw
  intro x
  apply (basis hm hle hw'').ext_elem_iff.mpr
  intro z
  rw [repr_graphMapBasis_comp, repr_graphMapBasis]
  simp only [Position.quot_mk_eq_composite_iff C D hw.reduced hw''.reduced h (x, z)]

/-- Graph maps are closed under composition up to zero. -/
theorem graphMapBasis_comp_eq_zero_or_exists (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'') :
    (graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C) = 0 ∨
      ∃ E : Position.AdmissibleComponent w w'',
        (graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C) =
          graphMapBasis hm hle hw hw'' E := by
  by_cases h : ∃ p, Position.Through C D p
  · obtain ⟨p, hp⟩ := h
    exact Or.inr ⟨Position.composite C D hp,
      graphMapBasis_comp_eq_composite hm hle hw hw' hw'' C D hp⟩
  · exact Or.inl (graphMapBasis_comp_eq_zero_of_not_exists_through hm hle hw hw' hw'' C D h)

/-- The diagonal basis element is the identity endomorphism. -/
@[simp]
theorem graphMapBasis_diagonal :
    graphMapBasis hm hle hw hw (Position.diagonal hw.reduced) = LinearMap.id := by
  apply ext_on_positions hm hle hw
  intro x
  rw [LinearMap.id_apply]
  exact graphMapBasis_apply_of_quot_mk_eq hm hle hw hw _ x x
    ((Position.quot_mk_eq_diagonal_iff hw.reduced x x).mpr rfl)

end StringModule

end TauCeti.PathAlgebra
