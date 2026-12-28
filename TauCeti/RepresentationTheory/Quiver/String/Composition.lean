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
theorem exists_graphMapBasis_comp_eq_of_through (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'') {p : Position w × Position w''}
    (h : Position.Through C D p) :
    ∃ E : Position.AdmissibleComponent w w'', Quot.mk Position.MatchingStep p = E.val ∧
      (graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C) =
        graphMapBasis hm hle hw hw'' E := by
  obtain ⟨E, he⟩ := Position.exists_composite C D hw.reduced hw''.reduced h
  exact ⟨E, (he p).mpr h, graphMapBasis_comp_eq_of_forall_iff_through hm hle hw hw' hw'' C D E
    (fun x z => he (x, z))⟩

/-- Graph maps are closed under composition up to zero. -/
theorem graphMapBasis_comp_eq_zero_or_exists (C : Position.AdmissibleComponent w w')
    (D : Position.AdmissibleComponent w' w'') :
    (graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C) = 0 ∨
      ∃ E : Position.AdmissibleComponent w w'',
        (graphMapBasis hm hle hw' hw'' D).comp (graphMapBasis hm hle hw hw' C) =
          graphMapBasis hm hle hw hw'' E := by
  by_cases h : ∃ p, Position.Through C D p
  · obtain ⟨p, hp⟩ := h
    obtain ⟨E, -, he⟩ := exists_graphMapBasis_comp_eq_of_through hm hle hw hw' hw'' C D hp
    exact Or.inr ⟨E, he⟩
  · exact Or.inl (graphMapBasis_comp_eq_zero_of_not_exists_through hm hle hw hw' hw'' C D h)

/-- The diagonal basis element is the identity endomorphism. -/
theorem exists_graphMapBasis_eq_id :
    ∃ E : Position.AdmissibleComponent w w, (∀ x y,
      Quot.mk Position.MatchingStep (x, y) = E.val ↔ x = y) ∧
      graphMapBasis hm hle hw hw E = LinearMap.id := by
  obtain ⟨E, he⟩ := Position.exists_diagonal hw.reduced
  exact ⟨E, he, graphMapBasis_eq_id_of_forall_iff hm hle hw E he⟩

end StringModule

end TauCeti.PathAlgebra
