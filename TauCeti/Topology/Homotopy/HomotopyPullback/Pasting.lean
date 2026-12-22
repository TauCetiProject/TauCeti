/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian

/-!
# Pasting homotopy-cartesian squares

Consider two homotopy-commutative squares side by side, with top maps `E'' → E' → E`, bottom maps
`B'' → B' → B` and vertical maps `p''`, `p'` and `p`. The rectangle commutes up to the concatenated
homotopy `ContinuousMap.Homotopy.pasteHoriz`. If the right-hand square is homotopy-cartesian, then
the rectangle is homotopy-cartesian if and only if the left-hand square is
(`ContinuousMap.Homotopy.IsHomotopyCartesian.paste_horiz_iff`). In particular, two
homotopy-cartesian squares paste to a homotopy-cartesian rectangle. The same holds for squares on
top of each other, where it is the lower square that has to be homotopy-cartesian
(`ContinuousMap.Homotopy.IsHomotopyCartesian.paste_vert_iff`).

The hypothesis on the right-hand square cannot be exchanged for one on the left-hand square: if
`E''` and `B''` are empty, the left-hand square and the rectangle are homotopy-cartesian whatever
the right-hand square is.

The theorems are stated for homotopy-commutative squares, for strictly commutative squares of
continuous maps, and for commutative squares in `TopCat`. The spaces may lie in different universes
in the first two forms. As an application, homotopy pullback along a composite is iterated homotopy
pullback (`TauCeti.HomotopyPullback.isWeakHomotopyEquivalence_lift_pasteHoriz_homotopy`).

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics 341, Springer, 1973, §1.
* M. Mather, *Pull-backs in homotopy theory*, Canad. J. Math. **28** (1976), 225–263.
-/

public section

open CategoryTheory

universe u

/-! ### Homotopy-commutative squares -/

namespace ContinuousMap.Homotopy.IsHomotopyCartesian

section Horiz

variable {E E' E'' B B' B'' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace E''] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {α' : C(E'', E')} {α : C(E', E)} {p'' : C(E'', B'')} {p' : C(E', B')} {p : C(E, B)}
  {h' : C(B'', B')} {h : C(B', B)}

/-- **Pasting law for homotopy-cartesian squares, side by side.** If the right-hand square `R` is
homotopy-cartesian, the pasted rectangle is homotopy-cartesian if and only if the left-hand square
`L` is. -/
theorem paste_horiz_iff {R : (p.comp α).Homotopy (h.comp p')} (hR : R.IsHomotopyCartesian)
    (L : (p'.comp α').Homotopy (h'.comp p'')) :
    (L.pasteHoriz R).IsHomotopyCartesian ↔ L.IsHomotopyCartesian := by
  rw [isHomotopyCartesian_iff_forall_mappingPathFiber] at hR
  simp only [isHomotopyCartesian_iff_forall_mappingPathFiber]
  refine forall_congr' fun b ↦ ?_
  have hcomp : ((L.pasteHoriz R).mappingPathFiberSqMap b).Homotopic
      ((R.mappingPathFiberSqMap (h' b)).comp (L.mappingPathFiberSqMap b)) :=
    (mappingPathFiberSqMap_pasteHoriz_homotopicWith L R b).map HomotopyWith.toHomotopy
  rw [← (hR (h' b)).postcomp_iff]
  exact ⟨fun hf ↦ hf.of_homotopic hcomp, fun hf ↦ hf.of_homotopic hcomp.symm⟩

/-- Two homotopy-cartesian squares side by side paste to a homotopy-cartesian rectangle. -/
theorem paste_horiz {L : (p'.comp α').Homotopy (h'.comp p'')} (hL : L.IsHomotopyCartesian)
    {R : (p.comp α).Homotopy (h.comp p')} (hR : R.IsHomotopyCartesian) :
    (L.pasteHoriz R).IsHomotopyCartesian :=
  (hR.paste_horiz_iff L).2 hL

end Horiz

section Vert

variable {E E' B B' C C' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace C] [TopologicalSpace C']
  {α : C(E', E)} {p' : C(E', B')} {p : C(E, B)} {h : C(B', B)} {q' : C(B', C')} {q : C(B, C)}
  {k : C(C', C)}

/-- **Pasting law for homotopy-cartesian squares, on top of each other.** If the lower square `S` is
homotopy-cartesian, the pasted rectangle is homotopy-cartesian if and only if the upper square `T`
is. -/
theorem paste_vert_iff {S : (q.comp h).Homotopy (k.comp q')} (hS : S.IsHomotopyCartesian)
    (T : (p.comp α).Homotopy (h.comp p')) :
    (T.pasteVert S).IsHomotopyCartesian ↔ T.IsHomotopyCartesian := by
  rw [← isHomotopyCartesian_symm_iff, symm_pasteVert, hS.symm.paste_horiz_iff,
    isHomotopyCartesian_symm_iff]

/-- Two homotopy-cartesian squares on top of each other paste to a homotopy-cartesian rectangle. -/
theorem paste_vert {T : (p.comp α).Homotopy (h.comp p')} (hT : T.IsHomotopyCartesian)
    {S : (q.comp h).Homotopy (k.comp q')} (hS : S.IsHomotopyCartesian) :
    (T.pasteVert S).IsHomotopyCartesian :=
  (hS.paste_vert_iff T).2 hT

end Vert

end ContinuousMap.Homotopy.IsHomotopyCartesian

/-! ### Iterated homotopy pullbacks -/

namespace TauCeti.HomotopyPullback

/-- **Homotopy pullback along a composite is iterated homotopy pullback.** The comparison map from
the homotopy pullback of `snd p h` along `h'` to the homotopy pullback of `p` along `h ∘ h'` is a
weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_lift_pasteHoriz_homotopy {E B B' B'' : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
    (p : C(E, B)) (h : C(B', B)) (h' : C(B'', B')) :
    (lift ((fst p h).comp (fst (snd p h) h')) (snd (snd p h) h')
      ((homotopy (snd p h) h').pasteHoriz (homotopy p h))).IsWeakHomotopyEquivalence :=
  (ContinuousMap.Homotopy.isHomotopyCartesian_iff _).1 <|
    (ContinuousMap.Homotopy.isHomotopyCartesian_homotopy _ _).paste_horiz
      (ContinuousMap.Homotopy.isHomotopyCartesian_homotopy _ _)

end TauCeti.HomotopyPullback

/-! ### Strictly commutative squares -/

namespace TauCeti.IsHomotopyCartesian

section Horiz

variable {E E' E'' B B' B'' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace E''] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {α' : C(E'', E')} {α : C(E', E)} {p'' : C(E'', B'')} {p' : C(E', B')} {p : C(E, B)}
  {h' : C(B'', B')} {h : C(B', B)}

/-- **Pasting law for strictly commutative squares, side by side.** If the right-hand square is
homotopy-cartesian, the rectangle is homotopy-cartesian if and only if the left-hand square is. -/
theorem paste_horiz_iff {hR : p.comp α = h.comp p'} (hcart : IsHomotopyCartesian hR)
    (hL : p'.comp α' = h'.comp p'') :
    IsHomotopyCartesian (ContinuousMap.comp_eq_comp_horiz hL hR) ↔
      IsHomotopyCartesian hL := by
  rw [isHomotopyCartesian_iff_homotopy] at hcart
  rw [isHomotopyCartesian_iff_homotopy, isHomotopyCartesian_iff_homotopy,
    ← hcart.paste_horiz_iff, ContinuousMap.Homotopy.refl_cast_pasteHoriz_refl_cast]

/-- Two strictly commutative homotopy-cartesian squares side by side paste to a homotopy-cartesian
rectangle. -/
theorem paste_horiz {hL : p'.comp α' = h'.comp p''} (hcartL : IsHomotopyCartesian hL)
    {hR : p.comp α = h.comp p'} (hcartR : IsHomotopyCartesian hR) :
    IsHomotopyCartesian (ContinuousMap.comp_eq_comp_horiz hL hR) :=
  (hcartR.paste_horiz_iff hL).2 hcartL

end Horiz

section Vert

variable {E E' B B' C C' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace C] [TopologicalSpace C']
  {α : C(E', E)} {p' : C(E', B')} {p : C(E, B)} {h : C(B', B)} {q' : C(B', C')} {q : C(B, C)}
  {k : C(C', C)}

/-- **Pasting law for strictly commutative squares, on top of each other.** If the lower square is
homotopy-cartesian, the rectangle is homotopy-cartesian if and only if the upper square is. -/
theorem paste_vert_iff {hS : q.comp h = k.comp q'} (hcart : IsHomotopyCartesian hS)
    (hT : p.comp α = h.comp p') :
    IsHomotopyCartesian (ContinuousMap.comp_eq_comp_vert hT hS) ↔
      IsHomotopyCartesian hT := by
  rw [isHomotopyCartesian_iff_homotopy] at hcart
  rw [isHomotopyCartesian_iff_homotopy, isHomotopyCartesian_iff_homotopy,
    ← hcart.paste_vert_iff, ContinuousMap.Homotopy.refl_cast_pasteVert_refl_cast]

/-- Two strictly commutative homotopy-cartesian squares on top of each other paste to a
homotopy-cartesian rectangle. -/
theorem paste_vert {hT : p.comp α = h.comp p'} (hcartT : IsHomotopyCartesian hT)
    {hS : q.comp h = k.comp q'} (hcartS : IsHomotopyCartesian hS) :
    IsHomotopyCartesian (ContinuousMap.comp_eq_comp_vert hT hS) :=
  (hcartS.paste_vert_iff hT).2 hcartT

end Vert

end TauCeti.IsHomotopyCartesian

/-! ### Commutative squares in `TopCat` -/

namespace CategoryTheory.CommSq.IsHomotopyCartesian

section Horiz

variable {E E' E'' B B' B'' : TopCat.{u}} {α' : E'' ⟶ E'} {α : E' ⟶ E} {p'' : E'' ⟶ B''}
  {p' : E' ⟶ B'} {p : E ⟶ B} {h' : B'' ⟶ B'} {h : B' ⟶ B}

/-- **Pasting law in `TopCat`, side by side.** If the right-hand square is homotopy-cartesian, the
rectangle is homotopy-cartesian if and only if the left-hand square is. -/
theorem paste_horiz_iff {R : CommSq α p' p h} (hR : R.IsHomotopyCartesian)
    (L : CommSq α' p'' p' h') :
    (L.horiz_comp R).IsHomotopyCartesian ↔ L.IsHomotopyCartesian := by
  simp only [isHomotopyCartesian_iff] at hR ⊢
  exact hR.paste_horiz_iff L.hom_comp_eq

/-- Two homotopy-cartesian squares in `TopCat` side by side paste to a homotopy-cartesian
rectangle. -/
theorem paste_horiz {L : CommSq α' p'' p' h'} (hL : L.IsHomotopyCartesian)
    {R : CommSq α p' p h} (hR : R.IsHomotopyCartesian) :
    (L.horiz_comp R).IsHomotopyCartesian :=
  (hR.paste_horiz_iff L).2 hL

end Horiz

section Vert

variable {E E' B B' C C' : TopCat.{u}} {α : E' ⟶ E} {p' : E' ⟶ B'} {p : E ⟶ B} {h : B' ⟶ B}
  {q' : B' ⟶ C'} {q : B ⟶ C} {k : C' ⟶ C}

/-- **Pasting law in `TopCat`, on top of each other.** If the lower square is homotopy-cartesian,
the rectangle is homotopy-cartesian if and only if the upper square is. -/
theorem paste_vert_iff {S : CommSq h q' q k} (hS : S.IsHomotopyCartesian)
    (T : CommSq α p' p h) :
    (T.vert_comp S).IsHomotopyCartesian ↔ T.IsHomotopyCartesian := by
  simp only [isHomotopyCartesian_iff] at hS ⊢
  exact hS.paste_vert_iff T.hom_comp_eq

/-- Two homotopy-cartesian squares in `TopCat` on top of each other paste to a homotopy-cartesian
rectangle. -/
theorem paste_vert {T : CommSq α p' p h} (hT : T.IsHomotopyCartesian)
    {S : CommSq h q' q k} (hS : S.IsHomotopyCartesian) :
    (T.vert_comp S).IsHomotopyCartesian :=
  (hS.paste_vert_iff T).2 hT

end Vert

end CategoryTheory.CommSq.IsHomotopyCartesian
