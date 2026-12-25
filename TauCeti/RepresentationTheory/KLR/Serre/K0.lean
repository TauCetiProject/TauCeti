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

Let `i ≠ j` be colours with `a_ij = 1 - m`. The Serre idempotents `E_l = e(i^(l) j i^(m-l))` on
`m + 1` strands give the integral relation

`∑_(l ≤ m) (-1)^l q^(c_l) [R E_l] = 0`, `c_l = dᵢ(l choose 2 + (m-l) choose 2)`,

in the Laurent Grothendieck group of finite graded projective modules
(`TauCeti.KLR.QuiverHeckeAlgebra.sum_neg_one_pow_laurentK0_serreIdempotent`). The classes
`q^(c_l) [R E_l]` are those of the normalized divided-power projectives, so this is the quantum
Serre relation `∑ (-1)^l θᵢ^(l) θⱼ θᵢ^(m-l) = 0`.

The relation also holds after any graded algebra map, with each idempotent replaced by its image
(`TauCeti.KLR.QuiverHeckeAlgebra.sum_neg_one_pow_laurentK0_map_serreIdempotent`). In particular
it passes to cyclotomic quotients. Extension of scalars preserves finite projectives and split
exact sequences without a flatness assumption, so no field, domain or nonzero-ring hypothesis is
needed. This supplies the corresponding quantum Serre relation for maps sending divided powers to
projective classes.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §3.1.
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
  {A : SymmetrizableDatum I} (P : Parameters A k) [Fact P.IsHomogeneous] {m : ℕ} {i j : I}

/-- An alternating sum over `0, …, m` is the difference of the sums over the even and the odd
positions. -/
private theorem sum_neg_one_pow_mul_smul_eq_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (c : ℕ → R) (x : ℕ → M) :
    ∑ l ∈ Finset.range (m + 1), ((-1) ^ l * c l) • x l =
      ∑ a : {a : Fin (m + 1) // Even (a : ℕ)}, c a • x a -
        ∑ b : {b : Fin (m + 1) // Odd (b : ℕ)}, c b • x b := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => ((-1) ^ l * c l) • x l),
    ← Finset.sum_filter_add_sum_filter_not _ fun l : Fin (m + 1) => Even (l : ℕ),
    Finset.sum_subtype (p := fun l : Fin (m + 1) => Even (l : ℕ)) _ (by simp),
    Finset.sum_subtype (p := fun l : Fin (m + 1) => Odd (l : ℕ)) _ (by simp),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun a _ => by rw [a.property.neg_one_pow, one_mul])
    (Finset.sum_congr rfl fun b _ => by rw [b.property.neg_one_pow, neg_one_mul, neg_smul])

/-- The classes of the normalized Serre projectives in even positions have the same sum as those in
odd positions. -/
private theorem sum_even_eq_sum_odd (ha : A.cartan i j = 1 - m) :
    ∑ a : {a : Fin (m + 1) // Even (a : ℕ)},
        (T (serreShift A m i a) : LaurentPolynomial ℤ) •
          LaurentK0.of.{max u v}
            (gradedFiniteProjectiveModulesExactStructure (gradedPiece P (m + 1)))
            (gradedIdempotentProjective (isIdempotentElem_serreIdempotent (P := P) (m := m) i j a)
              (serreIdempotent_mem_gradedPiece i j a)) =
      ∑ b : {b : Fin (m + 1) // Odd (b : ℕ)},
        (T (serreShift A m i b) : LaurentPolynomial ℤ) •
          LaurentK0.of.{max u v}
            (gradedFiniteProjectiveModulesExactStructure (gradedPiece P (m + 1)))
            (gradedIdempotentProjective (isIdempotentElem_serreIdempotent (P := P) (m := m) i j b)
              (serreIdempotent_mem_gradedPiece i j b)) := by
  let Q (l : ℕ) := gradedIdempotentProjective
    (isIdempotentElem_serreIdempotent (P := P) (m := m) i j l)
    (serreIdempotent_mem_gradedPiece i j l)
  have hQ (l : ℕ) : gradedFiniteProjectiveModules (gradedPiece P (m + 1))
      (serreProjective P m i j l) :=
    gradedFiniteProjectiveModules_shiftObj (Q l).property _
  have hs (l : ℕ) : LaurentK0.of.{max u v}
      (gradedFiniteProjectiveModulesExactStructure (gradedPiece P (m + 1))) ⟨_, hQ l⟩ =
      (T (serreShift A m i l) : LaurentPolynomial ℤ) •
        LaurentK0.of.{max u v}
          (gradedFiniteProjectiveModulesExactStructure (gradedPiece P (m + 1))) (Q l) :=
    laurentK0_projective_of_shiftObj (Q l) _
  have h := LaurentK0.of_congr.{max u v}
    (gradedFiniteProjectiveModulesExactStructure (gradedPiece P (m + 1)))
    (ObjectProperty.isoMk (gradedFiniteProjectiveModules (gradedPiece P (m + 1)))
      (serreGradedIso P m ha) :
      ⟨_, gradedFiniteProjectiveModules_directSumObj _
          fun a : {a : Fin (m + 1) // Even (a : ℕ)} => hQ a⟩ ≅
        ⟨_, gradedFiniteProjectiveModules_directSumObj _
          fun b : {b : Fin (m + 1) // Odd (b : ℕ)} => hQ b⟩)
  rw [laurentK0_projective_of_directSumObj _ fun a : {a : Fin (m + 1) // Even (a : ℕ)} => hQ a,
    laurentK0_projective_of_directSumObj _ fun b : {b : Fin (m + 1) // Odd (b : ℕ)} => hQ b] at h
  simpa only [hs] using h

/-- **The quantum Serre relation on graded projective classes.** For `a_ij = 1 - m`,
`∑_(l ≤ m) (-1)^l q^(c_l) [R E_l] = 0`, where `E_l = e(i^(l) j i^(m-l))` and
`c_l = dᵢ(l choose 2 + (m-l) choose 2)` normalizes the divided powers. -/
theorem sum_neg_one_pow_laurentK0_serreIdempotent (ha : A.cartan i j = 1 - m) :
    ∑ l ∈ Finset.range (m + 1), ((-1) ^ l * T (serreShift A m i l) : LaurentPolynomial ℤ) •
      LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure (gradedPiece P (m + 1)))
        (gradedIdempotentProjective (isIdempotentElem_serreIdempotent (P := P) (m := m) i j l)
          (serreIdempotent_mem_gradedPiece i j l)) = 0 := by
  rw [sum_neg_one_pow_mul_smul_eq_sub (fun l => T (serreShift A m i l)) fun l =>
    LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure (gradedPiece P (m + 1)))
      (gradedIdempotentProjective (isIdempotentElem_serreIdempotent (P := P) (m := m) i j l)
        (serreIdempotent_mem_gradedPiece i j l)), sum_even_eq_sum_odd P ha, sub_self]

/-- The Serre relation on graded projective classes survives every graded algebra map. This
includes cyclotomic specialization and requires no flatness of the target algebra. -/
theorem sum_neg_one_pow_laurentK0_map_serreIdempotent {B : Type (max u v)} [Ring B] [Algebra k B]
    {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ] (f : gradedPiece P (m + 1) →ₐᵍ[k] ℬ)
    (ha : A.cartan i j = 1 - m) :
    ∑ l ∈ Finset.range (m + 1), ((-1) ^ l * T (serreShift A m i l) : LaurentPolynomial ℤ) •
      LaurentK0.of.{max u v} (gradedFiniteProjectiveModulesExactStructure ℬ)
        (gradedIdempotentProjective
          ((isIdempotentElem_serreIdempotent (P := P) (m := m) i j l).map f)
          (f.map_mem (serreIdempotent_mem_gradedPiece i j l))) = 0 := by
  simpa only [map_sum, map_smul, map_zero,
    GradedAlgHom.gradedFiniteProjectiveModulesK0Extend_gradedIdempotentProjective] using
    congrArg f.gradedFiniteProjectiveModulesK0Extend
      (sum_neg_one_pow_laurentK0_serreIdempotent P ha)

end TauCeti.KLR.QuiverHeckeAlgebra
