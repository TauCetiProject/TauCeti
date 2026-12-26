/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Topology.ContinuousMap.Basic

/-!
# Pasting homotopy-commutative squares

A homotopy `H : (p.comp α).Homotopy (h.comp p')` makes the square with top `α`, bottom `h`, left
side `p'` and right side `p` commute up to homotopy. Two such squares with a common side paste to
a rectangle, and the rectangle commutes up to the concatenation of the two homotopies, each
composed with the remaining outer map (`ContinuousMap.Homotopy.pasteHoriz_def`,
`ContinuousMap.Homotopy.pasteVert_def`):

* `ContinuousMap.Homotopy.pasteHoriz` for two squares side by side,
* `ContinuousMap.Homotopy.pasteVert` for one square above another.

At each point the pasted homotopy is the concatenation of a track of one homotopy and the image of
a track of the other (`ContinuousMap.Homotopy.evalAt_pasteHoriz`,
`ContinuousMap.Homotopy.evalAt_pasteVert`). Reversing all homotopies transposes the squares and
exchanges the two operations (`ContinuousMap.Homotopy.symm_pasteHoriz`,
`ContinuousMap.Homotopy.symm_pasteVert`). Pasting constant homotopies gives a constant homotopy
(`ContinuousMap.Homotopy.refl_cast_pasteHoriz_refl_cast`,
`ContinuousMap.Homotopy.refl_cast_pasteVert_refl_cast`), so for strictly commutative squares
these are the usual pastings (`ContinuousMap.comp_eq_comp_horiz`,
`ContinuousMap.comp_eq_comp_vert`).

## References

* M. Mather, *Pull-backs in homotopy theory*, Canad. J. Math. **28** (1976), 225–263.
-/

public section

open unitInterval

namespace ContinuousMap

/-! ### Squares side by side -/

section Horiz

variable {E E' E'' B B' B'' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace E''] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {α' : C(E'', E')} {α : C(E', E)} {p'' : C(E'', B'')} {p' : C(E', B')} {p : C(E, B)}
  {h' : C(B'', B')} {h : C(B', B)}

namespace Homotopy

/-- Paste a homotopy-commutative square `L` to the left of a homotopy-commutative square `R`. The
rectangle commutes up to the homotopy `p ∘ α ∘ α' ⇝ h ∘ p' ∘ α' ⇝ h ∘ h' ∘ p''`. -/
noncomputable def pasteHoriz (L : (p'.comp α').Homotopy (h'.comp p''))
    (R : (p.comp α).Homotopy (h.comp p')) :
    (p.comp (α.comp α')).Homotopy ((h.comp h').comp p'') :=
  ((R.compContinuousMap α').cast (comp_assoc _ _ _) (comp_assoc _ _ _)).trans
    (((Homotopy.refl h).comp L).cast rfl (comp_assoc _ _ _).symm)

/-- A horizontal pasting is the right-hand homotopy precomposed with `α'`, followed by the left-hand
homotopy postcomposed with `h`. -/
theorem pasteHoriz_def (L : (p'.comp α').Homotopy (h'.comp p''))
    (R : (p.comp α).Homotopy (h.comp p')) :
    L.pasteHoriz R =
      ((R.compContinuousMap α').cast (comp_assoc _ _ _) (comp_assoc _ _ _)).trans
        (((Homotopy.refl h).comp L).cast rfl (comp_assoc _ _ _).symm) :=
  (rfl)

/-- The track of a pasted homotopy at `x` is the track of the right-hand homotopy at `α' x`
followed by the image under `h` of the track of the left-hand homotopy at `x`. -/
@[simp]
theorem evalAt_pasteHoriz (L : (p'.comp α').Homotopy (h'.comp p''))
    (R : (p.comp α).Homotopy (h.comp p')) (x : E'') :
    (L.pasteHoriz R).evalAt x = (R.evalAt (α' x)).trans ((L.evalAt x).map h.continuous) := by
  ext t
  simp [pasteHoriz, trans_apply, Path.trans_apply]

/-- Pasting two strictly commutative squares side by side, each with its constant homotopy, gives
the constant homotopy of the rectangle. -/
@[simp]
theorem refl_cast_pasteHoriz_refl_cast (hL : p'.comp α' = h'.comp p'')
    (hR : p.comp α = h.comp p') :
    ((Homotopy.refl (p'.comp α')).cast rfl hL).pasteHoriz
        ((Homotopy.refl (p.comp α)).cast rfl hR) =
      (Homotopy.refl (p.comp (α.comp α'))).cast rfl (comp_eq_comp_horiz hL hR) := by
  ext ⟨t, x⟩
  have hx : p (α (α' x)) = h (p' (α' x)) := DFunLike.congr_fun hR (α' x)
  simp [pasteHoriz, trans_apply, hx]

end Homotopy

end Horiz

/-! ### Squares on top of each other -/

section Vert

variable {E E' B B' C C' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace C] [TopologicalSpace C']
  {α : C(E', E)} {p' : C(E', B')} {p : C(E, B)} {h : C(B', B)} {q' : C(B', C')} {q : C(B, C)}
  {k : C(C', C)}

namespace Homotopy

/-- Paste a homotopy-commutative square `T` on top of a homotopy-commutative square `S`. The
rectangle commutes up to the homotopy `q ∘ p ∘ α ⇝ q ∘ h ∘ p' ⇝ k ∘ q' ∘ p'`. -/
noncomputable def pasteVert (T : (p.comp α).Homotopy (h.comp p'))
    (S : (q.comp h).Homotopy (k.comp q')) :
    ((q.comp p).comp α).Homotopy (k.comp (q'.comp p')) :=
  (((Homotopy.refl q).comp T).cast (comp_assoc _ _ _).symm (comp_assoc _ _ _).symm).trans
    ((S.compContinuousMap p').cast rfl (comp_assoc _ _ _))

/-- A vertical pasting is the upper homotopy postcomposed with `q`, followed by the lower homotopy
precomposed with `p'`. -/
theorem pasteVert_def (T : (p.comp α).Homotopy (h.comp p'))
    (S : (q.comp h).Homotopy (k.comp q')) :
    T.pasteVert S =
      (((Homotopy.refl q).comp T).cast (comp_assoc _ _ _).symm (comp_assoc _ _ _).symm).trans
        ((S.compContinuousMap p').cast rfl (comp_assoc _ _ _)) :=
  (rfl)

/-- The track of a pasted homotopy at `x` is the image under `q` of the track of the upper homotopy
at `x` followed by the track of the lower homotopy at `p' x`. -/
@[simp]
theorem evalAt_pasteVert (T : (p.comp α).Homotopy (h.comp p'))
    (S : (q.comp h).Homotopy (k.comp q')) (x : E') :
    (T.pasteVert S).evalAt x = ((T.evalAt x).map q.continuous).trans (S.evalAt (p' x)) := by
  ext t
  simp [pasteVert, trans_apply, Path.trans_apply]

/-- Transposing a vertical pasting gives the horizontal pasting of the transposed squares. -/
@[simp]
theorem symm_pasteVert (T : (p.comp α).Homotopy (h.comp p'))
    (S : (q.comp h).Homotopy (k.comp q')) :
    (T.pasteVert S).symm = T.symm.pasteHoriz S.symm := by
  rw [pasteVert, pasteHoriz, symm_trans]
  ext
  simp [trans_apply]

/-- Transposing a horizontal pasting gives the vertical pasting of the transposed squares. -/
@[simp]
theorem symm_pasteHoriz (T : (h.comp p').Homotopy (p.comp α))
    (S : (k.comp q').Homotopy (q.comp h)) :
    (T.pasteHoriz S).symm = T.symm.pasteVert S.symm := by
  rw [← symm_symm (T.symm.pasteVert S.symm), symm_pasteVert, symm_symm, symm_symm]

/-- Pasting two strictly commutative squares on top of each other, each with its constant
homotopy, gives the constant homotopy of the rectangle. -/
@[simp]
theorem refl_cast_pasteVert_refl_cast (hT : p.comp α = h.comp p') (hS : q.comp h = k.comp q') :
    ((Homotopy.refl (p.comp α)).cast rfl hT).pasteVert
        ((Homotopy.refl (q.comp h)).cast rfl hS) =
      (Homotopy.refl ((q.comp p).comp α)).cast rfl (comp_eq_comp_vert hT hS) := by
  ext ⟨t, x⟩
  have hx : p (α x) = h (p' x) := DFunLike.congr_fun hT x
  simp [pasteVert, trans_apply, hx]

end Homotopy

end Vert

end ContinuousMap
