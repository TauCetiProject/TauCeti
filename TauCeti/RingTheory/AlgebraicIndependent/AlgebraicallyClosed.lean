/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Algebraically closed extension fields with algebraically independent families

Every field `F` has algebraically closed extension fields which contain algebraically independent
families over `F` of any size, for instance an algebraic closure of a field of rational functions.
So generic points of affine spaces, and generic matrices with a given support, exist over
algebraically closed fields.

## Main results

* `TauCeti.exists_isAlgClosed_algebraicIndependent`: an algebraically closed extension field with an
  algebraically independent family for a given index type.
* `TauCeti.exists_isAlgClosed_matrix_algebraicIndependent`: a matrix over an algebraically closed
  extension field with prescribed support and algebraically independent nonzero entries.
-/

public section

namespace TauCeti

universe u v w

/-- Every field `F` has an algebraically closed extension field which contains an algebraically
independent family over `F` with a given index type. -/
theorem exists_isAlgClosed_algebraicIndependent (F : Type u) [Field F] (ι : Type v) :
    ∃ (E : Type (max u v)) (_ : Field E) (_ : IsAlgClosed E) (_ : Algebra F E) (x : ι → E),
      AlgebraicIndependent F x := by
  let P := MvPolynomial ι F
  let E := AlgebraicClosure (FractionRing P)
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun i ↦ algebraMap P E (.X i),
    (MvPolynomial.algebraicIndependent_X ι F).map' (f := IsScalarTower.toAlgHom F P E) ?_⟩
  rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq P (FractionRing P) E]
  exact (algebraMap (FractionRing P) E).injective.comp (IsFractionRing.injective P _)

/-- **Generic matrices with prescribed support.** For every field `F` and every set `T` of positions
there is a matrix over an algebraically closed extension field of `F` whose entries at the positions
in `T` are algebraically independent over `F`, and whose other entries are zero. -/
theorem exists_isAlgClosed_matrix_algebraicIndependent (F : Type u) [Field F] {m : Type v}
    {n : Type w} (T : Set (m × n)) :
    ∃ (E : Type (max u v w)) (_ : Field E) (_ : IsAlgClosed E) (_ : Algebra F E)
      (D : Matrix m n E), AlgebraicIndependent F (fun q : T ↦ D q.val.1 q.val.2) ∧
        ∀ i j, D i j ≠ 0 ↔ (i, j) ∈ T := by
  classical
  obtain ⟨E, _, _, _, x, hx⟩ := exists_isAlgClosed_algebraicIndependent F T
  refine ⟨E, inferInstance, inferInstance, inferInstance,
    .of fun i j ↦ if h : (i, j) ∈ T then x ⟨(i, j), h⟩ else 0, ?_, fun i j ↦ ?_⟩
  · convert hx with q
    simp
  · by_cases h : (i, j) ∈ T
    · simpa [h] using hx.ne_zero ⟨(i, j), h⟩
    · simp [h]

end TauCeti
