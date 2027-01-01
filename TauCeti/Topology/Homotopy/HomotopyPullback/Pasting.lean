/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CodRestrict
public import TauCeti.Topology.ContinuousMap.RestrictPreimage
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence.Prod
import TauCeti.Topology.UnitInterval.Contractible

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
the right-hand square is. It can be exchanged if `h'` meets every path component of `B'`, because
homotopy-cartesian squares are detected on homotopy fibres
(`TauCeti.isHomotopyCartesian_of_forall_exists_paste_horiz`). This is the case if both horizontal
maps of the left-hand square are weak homotopy equivalences
(`TauCeti.isHomotopyCartesian_paste_horiz_iff_of_isWeakHomotopyEquivalence`). For squares on top of
each other, the upper square can be cancelled in the same way
(`TauCeti.isHomotopyCartesian_of_forall_exists_paste_vert`,
`TauCeti.isHomotopyCartesian_paste_vert_iff_of_isWeakHomotopyEquivalence`). It follows that being
homotopy-cartesian is invariant under homotopies of commutative squares
(`TauCeti.isHomotopyCartesian_iff_of_homotopy`). In particular, the square of the restrictions of a
map to the preimages of two subsets of the target may be replaced by a square of weakly equivalent
spaces, provided that the latter commutes up to compatible homotopies with the inclusions
(`TauCeti.isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_homotopy`). Strict pullbacks
along Hurewicz fibrations are invariant under weak homotopy equivalences of the cospans
(`TauCeti.IsHurewiczFibration.isWeakHomotopyEquivalence_mapPullback`).

The pasting laws are stated for homotopy-commutative squares, for strictly commutative squares of
continuous maps, and for commutative squares in `TopCat`, and the results on cancelling the
left-hand or upper square for the first two kinds. Homotopy invariance and the results on
restrictions are stated for strictly commutative squares. The spaces may lie in different universes
except in the statements for `TopCat`. As an application, homotopy pullback along a composite is
iterated homotopy pullback
(`TauCeti.HomotopyPullback.isWeakHomotopyEquivalence_lift_pasteHoriz_homotopy`).

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics 341, Springer, 1973, §1.
* M. Mather, *Pull-backs in homotopy theory*, Canad. J. Math. **28** (1976), 225–263.
-/

public section

open CategoryTheory

universe u v w w'

/-! ### Homotopy-commutative squares -/

namespace ContinuousMap.Homotopy

/-- A pasted rectangle induces a weak homotopy equivalence on homotopy fibres over `b : B''` if and
only if the composite of the maps induced by the left-hand square over `b` and by the right-hand
square over `h' b` is one. -/
theorem isWeakHomotopyEquivalence_mappingPathFiberSqMap_pasteHoriz_iff_comp
    {E E' E'' B B' B'' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace E''] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
    {α' : C(E'', E')} {α : C(E', E)} {p'' : C(E'', B'')} {p' : C(E', B')} {p : C(E, B)}
    {h' : C(B'', B')} {h : C(B', B)}
    (L : (p'.comp α').Homotopy (h'.comp p'')) (R : (p.comp α).Homotopy (h.comp p')) (b : B'') :
    ((L.pasteHoriz R).mappingPathFiberSqMap b).IsWeakHomotopyEquivalence ↔
      ((R.mappingPathFiberSqMap (h' b)).comp
        (L.mappingPathFiberSqMap b)).IsWeakHomotopyEquivalence := by
  have hcomp : ((L.pasteHoriz R).mappingPathFiberSqMap b).Homotopic
      ((R.mappingPathFiberSqMap (h' b)).comp (L.mappingPathFiberSqMap b)) :=
    (mappingPathFiberSqMap_pasteHoriz_homotopicWith L R b).map HomotopyWith.toHomotopy
  exact ⟨fun hf ↦ hf.of_homotopic hcomp, fun hf ↦ hf.of_homotopic hcomp.symm⟩

end ContinuousMap.Homotopy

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
  rw [isWeakHomotopyEquivalence_mappingPathFiberSqMap_pasteHoriz_iff_comp, (hR (h' b)).postcomp_iff]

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

/-! ### Cancelling the left-hand or upper square -/

namespace ContinuousMap.Homotopy.IsHomotopyCartesian

/-- If the left-hand square `L` is homotopy-cartesian, the rectangle induces a weak homotopy
equivalence on homotopy fibres over `b : B''` if and only if the right-hand square `R` induces one
over `h' b`. -/
theorem isWeakHomotopyEquivalence_mappingPathFiberSqMap_pasteHoriz_iff
    {E E' E'' B B' B'' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace E''] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
    {α' : C(E'', E')} {α : C(E', E)} {p'' : C(E'', B'')} {p' : C(E', B')} {p : C(E, B)}
    {h' : C(B'', B')} {h : C(B', B)}
    {L : (p'.comp α').Homotopy (h'.comp p'')} (hL : L.IsHomotopyCartesian)
    (R : (p.comp α).Homotopy (h.comp p')) (b : B'') :
    ((L.pasteHoriz R).mappingPathFiberSqMap b).IsWeakHomotopyEquivalence ↔
      (R.mappingPathFiberSqMap (h' b)).IsWeakHomotopyEquivalence := by
  rw [isWeakHomotopyEquivalence_mappingPathFiberSqMap_pasteHoriz_iff_comp,
    ((isHomotopyCartesian_iff_forall_mappingPathFiber L).1 hL b).precomp_iff]

end ContinuousMap.Homotopy.IsHomotopyCartesian

namespace ContinuousMap.Homotopy

variable {E E' B B' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace B] [TopologicalSpace B'] {α : C(E', E)} {p' : C(E', B')} {p : C(E, B)}
  {h : C(B', B)}

/-- **Local recognition of homotopy-cartesian squares.** Suppose that every point `b'` of `B'` is
joined by a path to a point in the image of a map `h' : B'' → B'` which is the bottom of a
homotopy-cartesian square `L` over `p'`, and that the rectangle obtained by pasting `L` to the
square `R` is homotopy-cartesian. Then `R` is homotopy-cartesian. -/
theorem isHomotopyCartesian_of_forall_exists_pasteHoriz (R : (p.comp α).Homotopy (h.comp p'))
    (H : ∀ b' : B', ∃ (E'' : Type v) (B'' : Type w) (_ : TopologicalSpace E'')
      (_ : TopologicalSpace B'') (α' : C(E'', E')) (p'' : C(E'', B'')) (h' : C(B'', B'))
      (L : (p'.comp α').Homotopy (h'.comp p'')),
      L.IsHomotopyCartesian ∧ (L.pasteHoriz R).IsHomotopyCartesian ∧
        ∃ b'', Joined (h' b'') b') : R.IsHomotopyCartesian := by
  rw [isHomotopyCartesian_iff_forall_mappingPathFiber]
  intro b'
  obtain ⟨E'', B'', _, _, α', p'', h', L, hL, hLR, b'', hb⟩ := H b'
  exact (isWeakHomotopyEquivalence_mappingPathFiberSqMap_iff_of_joined R hb).1
    ((hL.isWeakHomotopyEquivalence_mappingPathFiberSqMap_pasteHoriz_iff R b'').1
      ((isHomotopyCartesian_iff_forall_mappingPathFiber _).1 hLR b''))

/-- If the horizontal maps `α'` and `h'` of the left-hand square `L` are weak homotopy equivalences,
the pasted rectangle is homotopy-cartesian if and only if the right-hand square `R` is. -/
theorem isHomotopyCartesian_pasteHoriz_iff_of_isWeakHomotopyEquivalence
    {E'' : Type v} {B'' : Type w} [TopologicalSpace E''] [TopologicalSpace B'']
    {α' : C(E'', E')} {p'' : C(E'', B'')} {h' : C(B'', B')}
    (L : (p'.comp α').Homotopy (h'.comp p'')) (R : (p.comp α).Homotopy (h.comp p'))
    (hα' : α'.IsWeakHomotopyEquivalence) (hh' : h'.IsWeakHomotopyEquivalence) :
    (L.pasteHoriz R).IsHomotopyCartesian ↔ R.IsHomotopyCartesian := by
  have hL := L.isHomotopyCartesian_of_horiz hα' hh'
  exact ⟨fun H ↦ R.isHomotopyCartesian_of_forall_exists_pasteHoriz fun b' ↦
    ⟨E'', B'', _, _, α', p'', h', L, hL, H, hh'.exists_joined b'⟩, hL.paste_horiz⟩

/-- **Local recognition of homotopy-cartesian squares, on top of each other.** Suppose that every
point `e` of `E` is joined by a path to a point in the image of a map `r : F → E` which is the
right-hand side of a homotopy-cartesian square `T` over `α`, and that the rectangle obtained by
pasting `T` on top of the square `S` is homotopy-cartesian. Then `S` is homotopy-cartesian. -/
theorem isHomotopyCartesian_of_forall_exists_pasteVert (S : (p.comp α).Homotopy (h.comp p'))
    (H : ∀ e : E, ∃ (F' : Type v) (F : Type w) (_ : TopologicalSpace F')
      (_ : TopologicalSpace F) (β : C(F', F)) (r' : C(F', E')) (r : C(F, E))
      (T : (r.comp β).Homotopy (α.comp r')),
      T.IsHomotopyCartesian ∧ (T.pasteVert S).IsHomotopyCartesian ∧
        ∃ x, Joined (r x) e) : S.IsHomotopyCartesian := by
  rw [← isHomotopyCartesian_symm_iff]
  refine isHomotopyCartesian_of_forall_exists_pasteHoriz _ fun e ↦ ?_
  obtain ⟨F', F, _, _, β, r', r, T, hT, hTS, hx⟩ := H e
  rw [← isHomotopyCartesian_symm_iff, symm_pasteVert] at hTS
  exact ⟨F', F, _, _, r', β, r, T.symm, hT.symm, hTS, hx⟩

/-- If the vertical maps `r'` and `r` of the upper square `T` are weak homotopy equivalences, the
pasted rectangle is homotopy-cartesian if and only if the lower square `S` is. -/
theorem isHomotopyCartesian_pasteVert_iff_of_isWeakHomotopyEquivalence
    {F' : Type v} {F : Type w} [TopologicalSpace F'] [TopologicalSpace F]
    {β : C(F', F)} {r' : C(F', E')} {r : C(F, E)}
    (T : (r.comp β).Homotopy (α.comp r')) (S : (p.comp α).Homotopy (h.comp p'))
    (hr' : r'.IsWeakHomotopyEquivalence) (hr : r.IsWeakHomotopyEquivalence) :
    (T.pasteVert S).IsHomotopyCartesian ↔ S.IsHomotopyCartesian := by
  rw [← isHomotopyCartesian_symm_iff, symm_pasteVert,
    isHomotopyCartesian_pasteHoriz_iff_of_isWeakHomotopyEquivalence _ _ hr' hr,
    isHomotopyCartesian_symm_iff]

end ContinuousMap.Homotopy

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
    (isHomotopyCartesian_homotopy _ _).paste_horiz (isHomotopyCartesian_homotopy _ _)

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

namespace TauCeti

variable {E E' B B' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace B] [TopologicalSpace B'] {α : C(E', E)} {p' : C(E', B')} {p : C(E, B)}
  {h : C(B', B)}

/-- **Local recognition of homotopy-cartesian squares.** Suppose that every point `b'` of `B'` is
joined by a path to a point in the image of a map `h' : B'' → B'` which is the bottom of a
homotopy-cartesian square over `p'`, and that the rectangle obtained by pasting this square to the
given one is homotopy-cartesian. Then the given square is homotopy-cartesian. -/
theorem isHomotopyCartesian_of_forall_exists_paste_horiz (hR : p.comp α = h.comp p')
    (H : ∀ b' : B', ∃ (E'' : Type v) (B'' : Type w) (_ : TopologicalSpace E'')
      (_ : TopologicalSpace B'') (α' : C(E'', E')) (p'' : C(E'', B'')) (h' : C(B'', B'))
      (hL : p'.comp α' = h'.comp p''),
      IsHomotopyCartesian hL ∧ IsHomotopyCartesian (ContinuousMap.comp_eq_comp_horiz hL hR) ∧
        ∃ b'', Joined (h' b'') b') : IsHomotopyCartesian hR := by
  rw [isHomotopyCartesian_iff_homotopy]
  refine ContinuousMap.Homotopy.isHomotopyCartesian_of_forall_exists_pasteHoriz _ fun b' ↦ ?_
  obtain ⟨E'', B'', _, _, α', p'', h', hL, hcartL, hcart, hb⟩ := H b'
  rw [isHomotopyCartesian_iff_homotopy] at hcartL hcart
  rw [← ContinuousMap.Homotopy.refl_cast_pasteHoriz_refl_cast hL hR] at hcart
  exact ⟨E'', B'', _, _, α', p'', h', _, hcartL, hcart, hb⟩

/-- If the horizontal maps `α'` and `h'` of the left-hand square are weak homotopy equivalences, the
rectangle is homotopy-cartesian if and only if the right-hand square is. -/
theorem isHomotopyCartesian_paste_horiz_iff_of_isWeakHomotopyEquivalence
    {E'' : Type v} {B'' : Type w} [TopologicalSpace E''] [TopologicalSpace B'']
    {α' : C(E'', E')} {p'' : C(E'', B'')} {h' : C(B'', B')} (hL : p'.comp α' = h'.comp p'')
    (hR : p.comp α = h.comp p') (hα' : α'.IsWeakHomotopyEquivalence)
    (hh' : h'.IsWeakHomotopyEquivalence) :
    IsHomotopyCartesian (ContinuousMap.comp_eq_comp_horiz hL hR) ↔ IsHomotopyCartesian hR := by
  rw [isHomotopyCartesian_iff_homotopy, isHomotopyCartesian_iff_homotopy,
    ← ContinuousMap.Homotopy.refl_cast_pasteHoriz_refl_cast hL hR]
  exact ContinuousMap.Homotopy.isHomotopyCartesian_pasteHoriz_iff_of_isWeakHomotopyEquivalence
    _ _ hα' hh'

/-- **Local recognition of homotopy-cartesian squares, on top of each other.** Suppose that every
point `e` of `E` is joined by a path to a point in the image of a map `r : F → E` which is the
right-hand side of a homotopy-cartesian square over `α`, and that the rectangle obtained by pasting
this square on top of the given one is homotopy-cartesian. Then the given square is
homotopy-cartesian. -/
theorem isHomotopyCartesian_of_forall_exists_paste_vert (hS : p.comp α = h.comp p')
    (H : ∀ e : E, ∃ (F' : Type v) (F : Type w) (_ : TopologicalSpace F')
      (_ : TopologicalSpace F) (β : C(F', F)) (r' : C(F', E')) (r : C(F, E))
      (hT : r.comp β = α.comp r'),
      IsHomotopyCartesian hT ∧ IsHomotopyCartesian (ContinuousMap.comp_eq_comp_vert hT hS) ∧
        ∃ x, Joined (r x) e) : IsHomotopyCartesian hS := by
  rw [isHomotopyCartesian_iff_homotopy]
  refine ContinuousMap.Homotopy.isHomotopyCartesian_of_forall_exists_pasteVert _ fun e ↦ ?_
  obtain ⟨F', F, _, _, β, r', r, hT, hcartT, hcart, hx⟩ := H e
  rw [isHomotopyCartesian_iff_homotopy] at hcartT hcart
  rw [← ContinuousMap.Homotopy.refl_cast_pasteVert_refl_cast hT hS] at hcart
  exact ⟨F', F, _, _, β, r', r, _, hcartT, hcart, hx⟩

/-- If the vertical maps `r'` and `r` of the upper square are weak homotopy equivalences, the
rectangle is homotopy-cartesian if and only if the lower square is. -/
theorem isHomotopyCartesian_paste_vert_iff_of_isWeakHomotopyEquivalence
    {F' : Type v} {F : Type w} [TopologicalSpace F'] [TopologicalSpace F]
    {β : C(F', F)} {r' : C(F', E')} {r : C(F, E)} (hT : r.comp β = α.comp r')
    (hS : p.comp α = h.comp p') (hr' : r'.IsWeakHomotopyEquivalence)
    (hr : r.IsWeakHomotopyEquivalence) :
    IsHomotopyCartesian (ContinuousMap.comp_eq_comp_vert hT hS) ↔ IsHomotopyCartesian hS := by
  rw [isHomotopyCartesian_iff_homotopy, isHomotopyCartesian_iff_homotopy,
    ← ContinuousMap.Homotopy.refl_cast_pasteVert_refl_cast hT hS]
  exact ContinuousMap.Homotopy.isHomotopyCartesian_pasteVert_iff_of_isWeakHomotopyEquivalence
    _ _ hr' hr

/-- **Homotopy invariance of homotopy-cartesian squares.** Let `F` and `G` be homotopies of the top
and of the bottom map of a commutative square which are compatible with the vertical maps. The
square at time `0` is homotopy-cartesian if and only if the square at time `1` is. -/
theorem isHomotopyCartesian_iff_of_homotopy {α₀ α₁ : C(E', E)} {h₀ h₁ : C(B', B)}
    (F : α₀.Homotopy α₁) (G : h₀.Homotopy h₁) (hFG : ∀ x, p (F x) = G (x.1, p' x.2))
    (hR₀ : p.comp α₀ = h₀.comp p') (hR₁ : p.comp α₁ = h₁.comp p') :
    IsHomotopyCartesian hR₀ ↔ IsHomotopyCartesian hR₁ := by
  -- Both squares are restrictions of the square of `F` and `G`.
  have hR : p.comp F.toContinuousMap =
      G.toContinuousMap.comp ((ContinuousMap.id unitInterval).prodMap p') :=
    ContinuousMap.ext hFG
  have key (t : unitInterval) {α : C(E', E)} {h : C(B', B)} (hα : ∀ x, F (t, x) = α x)
      (hh : ∀ b, G (t, b) = h b) (hcomm : p.comp α = h.comp p') :
      IsHomotopyCartesian hcomm ↔ IsHomotopyCartesian hR := by
    obtain rfl : F.toContinuousMap.comp ((ContinuousMap.const E' t).prodMk (.id E')) = α :=
      ContinuousMap.ext hα
    obtain rfl : G.toContinuousMap.comp ((ContinuousMap.const B' t).prodMk (.id B')) = h :=
      ContinuousMap.ext hh
    exact isHomotopyCartesian_paste_horiz_iff_of_isWeakHomotopyEquivalence
      (p' := (ContinuousMap.id unitInterval).prodMap p') (p'' := p') rfl hR
      (ContinuousMap.isWeakHomotopyEquivalence_const_prodMk_id t)
      (ContinuousMap.isWeakHomotopyEquivalence_const_prodMk_id t)
  exact (key 0 F.apply_zero G.apply_zero hR₀).trans (key 1 F.apply_one G.apply_one hR₁).symm

/-! ### Homotopy invariance of strict pullbacks along Hurewicz fibrations -/

/-- **Strict pullbacks along Hurewicz fibrations are invariant under weak homotopy equivalences.**
Let `q : X → B` and `q' : X' → B'` be Hurewicz fibrations, and `φ : D → D'`, `g : B → B'` and
`F : X → X'` weak homotopy equivalences with `f' ∘ φ = g ∘ f` and `q' ∘ F = g ∘ q`. Then the map
`(d, x) ↦ (φ d, F x)` of strict pullbacks is a weak homotopy equivalence: both pullback squares are
homotopy cartesian, and so is the square of `F` over `g`. -/
theorem IsHurewiczFibration.isWeakHomotopyEquivalence_mapPullback {X X' D D' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace D] [TopologicalSpace D']
    {q : C(X, B)} {q' : C(X', B')} {f : C(D, B)} {f' : C(D', B')} (hq : IsHurewiczFibration.{w} q)
    (hq' : IsHurewiczFibration.{w'} q') {φ : C(D, D')} {g : C(B, B')} {F : C(X, X')}
    (hφ : φ.IsWeakHomotopyEquivalence) (hg : g.IsWeakHomotopyEquivalence)
    (hF : F.IsWeakHomotopyEquivalence) (hf : ⇑f' ∘ ⇑φ = ⇑g ∘ ⇑f) (hqF : ⇑q' ∘ ⇑F = ⇑g ∘ ⇑q) :
    (ContinuousMap.mapPullback φ g F hf hqF).IsWeakHomotopyEquivalence := by
  -- The two pullback squares are homotopy cartesian, and so is the square of `F` over `g`, since
  -- its horizontal maps are weak homotopy equivalences. So the outer rectangle of the first
  -- pullback square and the square of `F` is homotopy cartesian. It is also the rectangle of the
  -- square of the induced map over `φ` and the second pullback square.
  have hB : IsHomotopyCartesian (ContinuousMap.ext (congrFun hqF) : q'.comp F = g.comp q) :=
    (isHomotopyCartesian_iff_top_of_bot _ hg).2 hF
  have hL := ContinuousMap.pullbackFst_comp_mapPullback φ g F hf hqF
  exact (isHomotopyCartesian_iff_top_of_bot hL hφ).1
    (((hq'.isHomotopyCartesian_pullback f').paste_horiz_iff hL).1
      (((hq.isHomotopyCartesian_pullback f).paste_horiz hB).congr_horiz
        (ContinuousMap.pullbackSnd_comp_mapPullback φ g F hf hqF).symm
        (ContinuousMap.ext (congrFun hf)).symm _))

/-! ### Restrictions to subsets of the base -/

section RestrictPreimage

open Set Topology

variable {D D' C C' M M' : Type*} [TopologicalSpace D] [TopologicalSpace D']
  [TopologicalSpace C] [TopologicalSpace C'] [TopologicalSpace M] [TopologicalSpace M']
  {q : C(D, D')} {φ : C(M, M')} {ψ : C(C, C')} {f : C(C, M)} {f' : C(C', M')}
  {ι : C(M, D)} {ι' : C(M', D')} {c : C(C, D)} {c' : C(C', D')}

/-- If `ι' : M' → W` and `ι : M → q⁻¹(W)` are weak homotopy equivalences, the square which they form
over the restriction of `q` to `W` is homotopy-cartesian. -/
private theorem exists_isHomotopyCartesian_codRestrict (hι : q.comp ι = ι'.comp φ) {W : Set D'}
    (hιW : ∀ m, ι m ∈ q ⁻¹' W) (hιW' : ∀ m, ι' m ∈ W)
    (wι : (ι.codRestrict _ hιW).IsWeakHomotopyEquivalence)
    (wι' : (ι'.codRestrict _ hιW').IsWeakHomotopyEquivalence) :
    ∃ h : (q.restrictPreimage W).comp (ι.codRestrict _ hιW) = (ι'.codRestrict _ hιW').comp φ,
      IsHomotopyCartesian h :=
  ⟨ContinuousMap.ext fun x ↦ Subtype.ext (by simpa using DFunLike.congr_fun hι x),
    (isHomotopyCartesian_iff_top_of_bot _ wι').2 wι⟩

/-- **Restrictions to subsets of the base, up to weak equivalence.** Let `T ⊆ W` be subsets of the
target of `q : D → D'`. Suppose that `c' : C' → T` and `c : C → q⁻¹(T)`, as well as `ι' : M' → W`
and `ι : M → q⁻¹(W)`, are weak homotopy equivalences. The square from `q⁻¹(T) → q⁻¹(W)` to `T → W`
is homotopy-cartesian if and only if a square from `f : C → M` to `f' : C' → M'` is. Here `ι ∘ f`
and `c` need only agree up to a homotopy `F` which lies over a homotopy `F'` in `W` from `ι' ∘ f'`
to `c'`. -/
theorem isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_homotopy
    (hsq : φ.comp f = f'.comp ψ) (hι : q.comp ι = ι'.comp φ)
    {T W : Set D'} (hTW : T ⊆ W) {hιW : ∀ m, ι m ∈ q ⁻¹' W} {hιW' : ∀ m, ι' m ∈ W}
    {hcT : ∀ x, c x ∈ q ⁻¹' T} {hcT' : ∀ x, c' x ∈ T}
    (wι : (ι.codRestrict _ hιW).IsWeakHomotopyEquivalence)
    (wι' : (ι'.codRestrict _ hιW').IsWeakHomotopyEquivalence)
    (wc : (c.codRestrict _ hcT).IsWeakHomotopyEquivalence)
    (wc' : (c'.codRestrict _ hcT').IsWeakHomotopyEquivalence)
    (F : (ι.comp f).Homotopy c) (F' : (ι'.comp f').Homotopy c')
    (hF : ∀ x, q (F x) = F' (x.1, ψ x.2)) (hF' : ∀ x, F' x ∈ W) :
    IsHomotopyCartesian (q.restrictPreimage_comp_inclusion hTW) ↔ IsHomotopyCartesian hsq := by
  -- At time `1` the compatibility of the homotopies says that `c` lies over `c'`.
  have hc : q.comp c = c'.comp ψ := ContinuousMap.ext fun x ↦ by simpa using hF (1, x)
  obtain ⟨h₁, -⟩ := exists_isHomotopyCartesian_codRestrict hc hcT hcT' wc wc'
  obtain ⟨h₂, hcart₂⟩ := exists_isHomotopyCartesian_codRestrict hι hιW hιW' wι wι'
  have hFW (x) : F x ∈ q ⁻¹' W := by rw [mem_preimage, hF]; exact hF' _
  rw [← isHomotopyCartesian_paste_horiz_iff_of_isWeakHomotopyEquivalence h₁ _ wc wc',
    ← hcart₂.paste_horiz_iff hsq]
  exact (isHomotopyCartesian_iff_of_homotopy
    ⟨F.toContinuousMap.codRestrict _ hFW, fun x ↦ Subtype.ext (by simp),
      fun x ↦ Subtype.ext (by simp)⟩
    ⟨F'.toContinuousMap.codRestrict _ hF', fun x ↦ Subtype.ext (by simp),
      fun x ↦ Subtype.ext (by simp)⟩
    (fun x ↦ Subtype.ext <|
      (congrArg q (ContinuousMap.coe_codRestrict_apply _ _ hFW x)).trans <|
        (hF x).trans (ContinuousMap.coe_codRestrict_apply _ _ hF' _).symm)
    (ContinuousMap.comp_eq_comp_horiz hsq h₂) _).symm

/-- Let `A` be a subset of the target of `q : D → D'`, and suppose that `ι' : M' → A` and
`ι : M → q⁻¹(A)` are weak homotopy equivalences. The square from `q⁻¹(A) → D` to `A → D'` is
homotopy-cartesian if and only if the square from `ι` to `ι'` is. Here `D'` is written as a subset
`W = univ` of itself. -/
theorem isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_eq_univ
    (hι : q.comp ι = ι'.comp φ) {A W : Set D'} (hAW : A ⊆ W) (hW : W = univ)
    {hιA : ∀ m, ι m ∈ q ⁻¹' A} {hιA' : ∀ m, ι' m ∈ A}
    (wι : (ι.codRestrict _ hιA).IsWeakHomotopyEquivalence)
    (wι' : (ι'.codRestrict _ hιA').IsWeakHomotopyEquivalence) :
    IsHomotopyCartesian (q.restrictPreimage_comp_inclusion hAW) ↔ IsHomotopyCartesian hι := by
  subst hW
  exact isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_homotopy
    (ι := .id D) (ι' := .id D') hι (by simp) _
    (IsEmbedding.id.isWeakHomotopyEquivalence_codRestrict range_id mem_univ)
    (IsEmbedding.id.isWeakHomotopyEquivalence_codRestrict range_id mem_univ) wι wι'
    (.refl _) (.refl _) (fun x ↦ DFunLike.congr_fun hι x.2) fun _ ↦ mem_univ _

end RestrictPreimage

end TauCeti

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
