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
The boundary conditions propagate a middle witness across each outer edge.
Synchronizing paths shows that all resulting pairs lie in one component.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver
open _root_.Quiver.Path (Position)

universe u v t

variable {Q : Type u} [Quiver.{v} Q] {a b c d f g : Symmetrify Q}
variable {w : Path a b} {w' : Path c d} {w'' : Path f g}

namespace Position

variable (C : AdmissibleComponent w w') (D : AdmissibleComponent w' w'')

private theorem through_step {p q : Position w × Position w''} (h : MatchingStep p q) :
    Through C D p ↔ Through C D q := by
  rw [through_iff, through_iff]
  obtain ⟨i, j, e, hx, hz⟩ := matchingStep_iff.mp h
  constructor
  · rintro ⟨y, hy, ht⟩
    obtain ⟨t, he⟩ := ((isAdmissible_iff.mp D.property) (y, p.2) ht).2.2 hz
    have hc : MatchingStep (p.1, y) (q.1, t) := matchingStep_iff.mpr ⟨i, j, e, hx, he⟩
    have hd : MatchingStep (y, p.2) (t, q.2) := matchingStep_iff.mpr ⟨i, j, e, he, hz⟩
    exact ⟨t, (Quot.sound hc).symm.trans hy, (Quot.sound hd).symm.trans ht⟩
  · rintro ⟨t, ht, hu⟩
    obtain ⟨y, he⟩ := ((isAdmissible_iff.mp C.property) (q.1, t) ht).2.1 hx
    have hc : MatchingStep (p.1, y) (q.1, t) := matchingStep_iff.mpr ⟨i, j, e, hx, he⟩
    have hd : MatchingStep (y, p.2) (t, q.2) := matchingStep_iff.mpr ⟨i, j, e, he, hz⟩
    exact ⟨y, (Quot.sound hc).trans ht, (Quot.sound hd).trans hu⟩

/-- Existence of a middle witness is constant on outer components. -/
theorem through_congr {p q : Position w × Position w''}
    (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q) :
    Through C D p ↔ Through C D q :=
  iff_of_eq (congrArg (Quot.lift (Through C D)
    (fun _ _ he => propext (through_step C D he))) h)

/-- Outer cuts matched through a common middle cut form a pair in an admissible component. -/
theorem isAdmissible_of_through {p : Position w × Position w''} (h : Through C D p) :
    IsAdmissible (Quot.mk MatchingStep p) := by
  apply isAdmissible_iff.mpr
  intro q hq
  obtain ⟨y, hy, ht⟩ := (through_iff C D).mp ((through_congr C D hq).mpr h)
  obtain ⟨hv, hi, ho⟩ := (isAdmissible_iff.mp C.property) (q.1, y) hy
  obtain ⟨hv', hi', ho'⟩ := (isAdmissible_iff.mp D.property) (y, q.2) ht
  refine ⟨hv.trans hv', ?_, ?_⟩
  · intro i j e x hx
    obtain ⟨t, he⟩ := hi hx
    exact hi' he
  · intro i j e z hz
    obtain ⟨t, he⟩ := ho' hz
    exact ho he

/-- For reduced outer words, a nonempty composite is one admissible component. -/
theorem exists_composite (hw : w.IsReduced) (hw'' : w''.IsReduced)
    {p : Position w × Position w''} (h : Through C D p) :
    ∃ E : AdmissibleComponent w w'', ∀ q, Quot.mk MatchingStep q = E.val ↔ Through C D q := by
  refine ⟨⟨Quot.mk MatchingStep p, isAdmissible_of_through C D h⟩, ?_⟩
  intro q
  refine ⟨fun he => (through_congr C D he).mpr h, ?_⟩
  obtain ⟨y, hy, hz⟩ := (through_iff C D).mp h
  rw [through_iff]
  rintro ⟨t, ht, hu⟩
  exact quot_mk_eq_of_middle hw hw'' (ht.trans hy.symm) (hu.trans hz.symm)

/-- On a reduced word, the diagonal forms an admissible component. -/
theorem exists_diagonal (hw : w.IsReduced) :
    ∃ E : AdmissibleComponent w w, ∀ x y, Quot.mk MatchingStep (x, y) = E.val ↔ x = y := by
  let x₀ : Position w := ⟨a, Path.nil, w, Path.nil_comp w⟩
  let T := Quot.mk MatchingStep (x₀, x₀)
  have diag (x y : Position w) : Quot.mk MatchingStep (x, y) = T ↔ x = y := by
    refine ⟨fun he => ?_, fun h => by subst y; exact diagonal_eq x x₀⟩
    have hxy := he.trans (diagonal_eq x₀ x)
    exact (congrArg Prod.snd (eq_of_quot_eq_of_fst_eq hw hxy rfl)).symm
  have ha : IsAdmissible T := by
    apply isAdmissible_iff.mpr
    rintro ⟨x, y⟩ h
    obtain rfl := (diag x y).mp h
    refine ⟨rfl, ?_, ?_⟩ <;> intro i j e t he <;> exact ⟨t, he⟩
  exact ⟨⟨T, ha⟩, diag⟩

end Position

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
