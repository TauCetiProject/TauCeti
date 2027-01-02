/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Basic
public import TauCeti.RepresentationTheory.Quiver.Symmetrify
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.VertexIdeal

/-!
# Directed strings

For a left ideal a directed word is a string precisely when each nonempty factor survives
(`isString_mapPath_iff_forall_isInfix`). The one-letter criteria `isString_toPos_iff` and
`isString_toNeg_iff` test the original arrow. For a two-sided ideal, `isString_mapPath_iff`
reduces the test to the whole nonempty path. The factor and weight lemmas used here come
from `TauCeti.RepresentationTheory.Quiver.Symmetrify`.

See M. C. R. Butler and C. M. Ringel, *Auslander–Reiten sequences with few middle terms
and applications to string algebras* (1987), §3.
-/

public section

open _root_.Quiver
open _root_.Quiver.Path (IsInfix isInfix_def
  addWeight_reverseArrowWeight_reverse_mapPath)
open _root_.Quiver.Symmetrify (isInfix_of_mapPath_iff)

universe u v w

variable {Q : Type u} [Quiver.{v} Q] {a b i j : Q}

namespace TauCeti.PathAlgebra

variable {k : Type w} [Semiring k] [Finite Q]

/-- Without two-sidedness, test each nontrivial directed factor individually. -/
theorem isString_mapPath_iff_forall_isInfix (I : Ideal (pathAlgebra k Q)) (p : Path a b) :
    IsString I (Symmetrify.of.mapPath p) ↔
      ∀ {i j : Q} (q : Path i j), q.length ≠ 0 → IsInfix q p →
        (ofPath ⟨i, j, q⟩ : pathAlgebra k Q) ∉ I := by
  constructor
  · intro h i j q hn hq
    exact h.direct q hn ((isInfix_of_mapPath_iff q p).mpr hq)
  intro h
  constructor
  · intro x y e he
    have hw := he.addWeight_reverseArrowWeight_eq_zero
    cases e <;> simp [Path.addWeight_cons] at hw
  · intro x y q hn hq
    exact h q hn ((isInfix_of_mapPath_iff q p).mp hq)
  · intro x y q hq he
    have hw := he.addWeight_reverseArrowWeight_eq_zero
    exact (hq ((addWeight_reverseArrowWeight_reverse_mapPath q).symm.trans hw)).elim

/-- Single-letter strings are precisely the arrows surviving the relations. -/
@[simp]
theorem isString_toPos_iff (I : Ideal (pathAlgebra k Q)) (u : a ⟶ b) :
    IsString I u.toPos.toPath ↔ (ofArrow u : pathAlgebra k Q) ∉ I := by
  have hm : Symmetrify.of.mapPath u.toPath = u.toPos.toPath :=
    Prefunctor.mapPath_toPath _ _
  rw [← hm, ofArrow_eq_ofPath]
  refine (isString_mapPath_iff_forall_isInfix I u.toPath).trans ?_
  constructor
  · exact fun h => h u.toPath (by simp) (.refl _)
  intro h i j q hn hq
  have hl := hq.length_le
  have he := hq.eq_totalPath_of_length_eq (by simp at hl ⊢; omega)
  rw [he]
  exact h

/-- An inverse letter is a string exactly when the original arrow survives. -/
@[simp]
theorem isString_toNeg_iff (I : Ideal (pathAlgebra k Q)) (u : a ⟶ b) :
    IsString I u.toNeg.toPath ↔ (ofArrow u : pathAlgebra k Q) ∉ I := by
  rw [← Hom.reverse_toPos_toPath]
  exact IsString.reverse_iff.trans (isString_toPos_iff I u)

/-- The vertex idempotents of either orientation of a letter survive in the quotient. -/
theorem IsString.vertexIdempotent_notMem_of_letter {I : Ideal (pathAlgebra k Q)}
    [I.IsTwoSided] {x y c d : Symmetrify Q} {w : Path x y} (hw : IsString I w)
    (e : c ⟶ d) (he : e.toPath.IsInfix w) :
    (vertexIdempotent k c : pathAlgebra k Q) ∉ I ∧
    (vertexIdempotent k d : pathAlgebra k Q) ∉ I := by
  have aux {i j : Q} (f : i ⟶ j) (h : (ofArrow f : pathAlgebra k Q) ∉ I) :
      (vertexIdempotent k i : pathAlgebra k Q) ∉ I ∧
      (vertexIdempotent k j : pathAlgebra k Q) ∉ I := by
    rw [ofArrow_eq_ofPath] at h
    exact Ideal.vertexIdempotent_notMem_of_ofPath_notMem h
  have hs := hw.infix he
  -- In Symmetrify the two summands of the hom type are the positive and negative letters.
  rcases e with f | f
  · exact aux (i := c) (j := d) f ((isString_toPos_iff I _).mp hs)
  · exact (aux (i := d) (j := c) f ((isString_toNeg_iff I _).mp hs)).symm

/-- Over the zero semiring no letter survives, so every string is trivial. -/
theorem IsString.length_eq_zero_of_subsingleton [Subsingleton k] {I : Ideal (pathAlgebra k Q)}
    {x y : Symmetrify Q} {w : Path x y} (hw : IsString I w) : w.length = 0 := by
  have hmem (z : pathAlgebra k Q) : z ∈ I := by
    rw [(Module.subsingleton k (pathAlgebra k Q)).elim z 0]
    exact I.zero_mem
  cases w with
  | nil => rfl
  | cons p e =>
    -- The final letter is a suffix since composing with a one-letter path appends it.
    have hs : IsString I e.toPath := IsString.suffix (p := p) hw
    cases e with
    | inl e => exact ((isString_toPos_iff I e).mp hs (hmem _)).elim
    | inr e => exact ((isString_toNeg_iff I e).mp hs (hmem _)).elim

/-- Every nonempty directed word is a string exactly when the corresponding path survives.
Two-sidedness propagates vanishing of a factor to the whole path. -/
theorem isString_mapPath_iff (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]
    (p : Path a b) (hp : p.length ≠ 0) :
    IsString I (Symmetrify.of.mapPath p) ↔ (ofPath ⟨a, b, p⟩ : pathAlgebra k Q) ∉ I := by
  constructor
  · exact fun h => h.direct p hp (.refl _)
  rw [isString_mapPath_iff_forall_isInfix]
  intro h x y q _ hq hmem
  obtain ⟨l, r, rfl⟩ := isInfix_def.mp hq
  apply h
  rw [← ofPath_mul_ofPath_of_comp, ← ofPath_mul_ofPath_of_comp]
  exact I.mul_mem_left _ (I.mul_mem_right _ hmem)

end TauCeti.PathAlgebra
