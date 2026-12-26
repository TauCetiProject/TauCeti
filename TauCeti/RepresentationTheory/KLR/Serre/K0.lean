/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Serre.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Induction

/-!
# The Serre relation on graded projective classes

For `a_ij = -1`, the three Serre idempotents give the integral relation
`q^(dᵢ) ([R E₀] + [R E₂]) = [R E₁]` in the Laurent Grothendieck group of
finite graded projectives. Thus the normalized divided-power projectives satisfy
`[P(j i⁽²⁾)] + [P(i⁽²⁾ j)] = [P(iji)]`.

The relation also holds after any graded algebra map, with each idempotent replaced by
its image. In particular it passes to cyclotomic quotients. Extension of scalars preserves
finite projectives and split exact sequences without a flatness assumption, so no field,
domain or nonzero-ring hypothesis is needed. This supplies the corresponding quantum Serre
relation for maps sending divided powers to projective classes.

The proof uses the graded splitting `serreGradedIso` and the characteristic formula
`GradedAlgHom.gradedFiniteProjectiveModulesK0Extend_gradedIdempotentProjective`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.13 and §3.1.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups II*,
  Proposition 6.
* R. Rouquier, *2-Kac–Moody algebras*, Lemma 3.13.
-/

public section

noncomputable section

open CategoryTheory LaurentPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

universe u v

variable {I : Type u} {k : Type v} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) [Fact P.IsHomogeneous] {i j : I}

/-- The integral divided-power Serre relation on projective classes for `a_ij = -1`.
The factor `q^(dᵢ)` normalizes the two divided-power idempotent ideals. -/
theorem laurentK0_serreIdempotent (ha : A.cartan i j = -1) :
    (T (A.symmetrizer i : ℤ) : LaurentPolynomial ℤ) •
      (LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure (gradedPiece P 3))
        (gradedIdempotentProjective (isIdempotentElem_serreIdempotent i j 0)
          (serreIdempotent_mem_gradedPiece i j 0)) +
      LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure (gradedPiece P 3))
        (gradedIdempotentProjective (isIdempotentElem_serreIdempotent i j 2)
          (serreIdempotent_mem_gradedPiece i j 2))) =
      LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure (gradedPiece P 3))
        (gradedIdempotentProjective (isIdempotentElem_serreIdempotent i j 1)
          (serreIdempotent_mem_gradedPiece i j 1)) := by
  let Q (r : Fin 3) := gradedIdempotentProjective
    (isIdempotentElem_serreIdempotent (P := P) i j r)
    (serreIdempotent_mem_gradedPiece i j r)
  have hQ (r : Fin 3) : gradedFiniteProjectiveModules (gradedPiece P 3)
      (serreProjective P i j r) :=
    gradedFiniteProjectiveModules_shiftObj (Q r).property _
  have hs (r : Fin 3) : LaurentK0.of.{max u v}
      (gradedFiniteProjectiveModulesExactStructure (gradedPiece P 3)) ⟨_, hQ r⟩ =
      (T (if r = 1 then 0 else (A.symmetrizer i : ℤ)) : LaurentPolynomial ℤ) •
        LaurentK0.of.{max u v}
          (gradedFiniteProjectiveModulesExactStructure (gradedPiece P 3)) (Q r) :=
    laurentK0_projective_of_shiftObj (Q r) _
  have h := LaurentK0.of_congr.{max u v}
    (gradedFiniteProjectiveModulesExactStructure (gradedPiece P 3))
    (ObjectProperty.isoMk (gradedFiniteProjectiveModules (gradedPiece P 3))
      (serreGradedIso P ha) :
      ⟨_, gradedFiniteProjectiveModules_directSumObj _ (fun r : Fin 2 =>
        by fin_cases r <;> exact hQ _)⟩ ≅ ⟨_, hQ 1⟩)
  rw [laurentK0_projective_of_directSumObj _ (fun r : Fin 2 =>
    by fin_cases r <;> exact hQ _)] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [hs 0, hs 2, hs 1] at h
  simpa only [Fin.isValue, Fin.reduceEq, ite_false, ite_true, T_zero, one_smul,
    smul_add] using h

/-- The integral projective Serre relation survives every graded algebra map.
This includes cyclotomic specialization and requires no flatness of the target algebra. -/
theorem laurentK0_map_serreIdempotent {B : Type (max u v)} [Ring B] [Algebra k B]
    {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ] (f : gradedPiece P 3 →ₐᵍ[k] ℬ)
    (ha : A.cartan i j = -1) :
    (T (A.symmetrizer i : ℤ) : LaurentPolynomial ℤ) •
      (LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure ℬ)
        (gradedIdempotentProjective ((isIdempotentElem_serreIdempotent i j 0).map f)
          (f.map_mem (serreIdempotent_mem_gradedPiece i j 0))) +
      LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure ℬ)
        (gradedIdempotentProjective ((isIdempotentElem_serreIdempotent i j 2).map f)
          (f.map_mem (serreIdempotent_mem_gradedPiece i j 2)))) =
      LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure ℬ)
        (gradedIdempotentProjective ((isIdempotentElem_serreIdempotent i j 1).map f)
          (f.map_mem (serreIdempotent_mem_gradedPiece i j 1))) := by
  simpa only [map_smul, map_add,
    GradedAlgHom.gradedFiniteProjectiveModulesK0Extend_gradedIdempotentProjective] using
    congrArg f.gradedFiniteProjectiveModulesK0Extend (laurentK0_serreIdempotent P ha)

end TauCeti.KLR.QuiverHeckeAlgebra
