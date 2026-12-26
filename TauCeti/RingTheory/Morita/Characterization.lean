/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Generator
public import TauCeti.RingTheory.Morita.Bimodule
public import TauCeti.RingTheory.Morita.FiniteProjective.Basic
public import TauCeti.RingTheory.Morita.ModCat
public import TauCeti.RingTheory.Morita.Progenerator

/-!
# Characterizations of Morita equivalence of algebras

Two algebras `A` and `B` over a commutative ring `R` are Morita equivalent (Mathlib's
`IsMoritaEquivalent`, an `R`-linear equivalence of their module categories) exactly when any of the
following holds:

* their categories of finitely generated projective modules are `R`-linearly equivalent;
* `B ≃ₐ[R] (End_A P)ᵐᵒᵖ` for a finitely generated projective separator `P` of `ModuleCat A`;
* `B ≃ₐ[R] e Matₙ₊₁(A) e` for a full idempotent `e` of a matrix algebra over `A`;
* there are invertible `R`-central bimodules between `A` and `B`.

This collects, as one list of equivalent conditions, the descriptions of Morita equivalence proved
separately: through finitely generated projective modules
(`TauCeti.exists_linear_finiteProjectiveModules_equivalence_iff_isMoritaEquivalent`) and through
invertible bimodules (`TauCeti.isMoritaEquivalent_iff_exists_invertible_bimodule`) and through
full matrix corners (`TauCeti.isMoritaEquivalent_iff_exists_matrix_corner`), all deduced from the
Morita theorem for preadditive categories, and through progenerators
(`TauCeti.isMoritaEquivalent_iff_exists_progenerator`). The separators of `ModuleCat A` are its
generators in the sense of modules (`ModuleCat.isSeparator_iff_isGenerator`).

## Main results

* `TauCeti.isMoritaEquivalent_tfae`: the characterizations of Morita equivalence of algebras.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §18: Proposition (18.33), p. 491 (progenerators and full matrix corners), and (18.24) Morita I,
  p. 488, (18.26) Morita II, p. 489, and (18.28) Morita III, p. 490 (invertible bimodules). Lam
  uses right modules and states these for rings, the case `R = ℤ` here.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open scoped ModuleCat.Algebra in
/-- **Characterizations of Morita equivalence.** For algebras `A` and `B` over a commutative ring
`R`, the following are equivalent:
1. `A` and `B` are Morita equivalent;
2. the categories of finitely generated projective `A`-modules and `B`-modules are `R`-linearly
   equivalent;
3. `B ≃ₐ[R] (End_A P)ᵐᵒᵖ` for a finitely generated projective separator `P` of `ModuleCat A`;
4. `B ≃ₐ[R] e Matₙ₊₁(A) e` for a full idempotent `e` of `Matₙ₊₁(A)`;
5. there are an `R`-central `(B, A)`-bimodule `P` and an `R`-central `(A, B)`-bimodule `Q` with
   bimodule isomorphisms `Q ⊗_B P ≅ A` and `P ⊗_A Q ≅ B`. -/
theorem isMoritaEquivalent_tfae (R : Type*) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
    (B : Type u) [Ring B] [Algebra R B] :
    List.TFAE
      [IsMoritaEquivalent R A B,
        ∃ e : (finiteProjectiveModules A).FullSubcategory ≌
            (finiteProjectiveModules B).FullSubcategory, e.functor.Linear R,
        ∃ P : ModuleCat.{u} A, Module.Finite A P ∧ Module.Projective A P ∧ IsSeparator P ∧
          Nonempty (B ≃ₐ[R] (Module.End A P)ᵐᵒᵖ),
        ∃ (n : ℕ) (e : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (he : IsIdempotentElem e),
          TwoSidedIdeal.span {e} = ⊤ ∧ Nonempty (B ≃ₐ[R] he.Corner),
        ∃ (P Q : Type u) (_ : AddCommGroup P) (_ : Module R P) (_ : Module B P)
            (_ : Module Aᵐᵒᵖ P) (_ : IsScalarTower R B P) (_ : IsScalarTower R Aᵐᵒᵖ P)
            (_ : SMulCommClass B Aᵐᵒᵖ P) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q)
            (_ : Module Bᵐᵒᵖ Q) (_ : IsScalarTower R A Q) (_ : IsScalarTower R Bᵐᵒᵖ Q)
            (_ : SMulCommClass A Bᵐᵒᵖ Q),
          (letI := BalancedTensorProduct.leftModule (k := ℤ) (A := B) (M := Q) (N := P) A
           letI := BalancedTensorProduct.rightModule (k := ℤ) (A := B) (M := Q) (N := P) Aᵐᵒᵖ
           ∃ e₁ : BalancedTensorProduct ℤ B Q P ≃ₗ[A] A, ∀ (a : Aᵐᵒᵖ) z, e₁ (a • z) = a • e₁ z) ∧
          (letI := BalancedTensorProduct.leftModule (k := ℤ) (A := A) (M := P) (N := Q) B
           letI := BalancedTensorProduct.rightModule (k := ℤ) (A := A) (M := P) (N := Q) Bᵐᵒᵖ
           ∃ e₂ : BalancedTensorProduct ℤ A P Q ≃ₗ[B] B,
             ∀ (b : Bᵐᵒᵖ) z, e₂ (b • z) = b • e₂ z)] := by
  tfae_have 1 ↔ 2 :=
    (exists_linear_finiteProjectiveModules_equivalence_iff_isMoritaEquivalent A R B).symm
  tfae_have 1 ↔ 3 := by
    rw [isMoritaEquivalent_iff_exists_progenerator R A B]
    refine ⟨fun ⟨P, _, _, _, _, _, _, _, hf⟩ ↦ ?_, fun ⟨P, _, _, hP, hf⟩ ↦ ?_⟩
    · -- The `R`-action on the progenerator is the one `ModuleCat A` induces from `A`.
      obtain rfl : ‹Module R P› = Module.compHom P (algebraMap R A) :=
        Module.ext' _ _ fun r x ↦ (algebraMap_smul A r x).symm
      exact ⟨.of A P, ‹_›, ‹_›, ModuleCat.isSeparator_of_isGenerator _, hf⟩
    · exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, ‹_›, ‹_›,
        ModuleCat.isGenerator_of_isSeparator hP, hf⟩
  tfae_have 4 ↔ 1 := by
    rw [isMoritaEquivalent_iff_exists_matrix_corner]
    refine ⟨fun ⟨n, h⟩ ↦ ⟨n + 1, n.succ_pos, h⟩, fun ⟨n, hn, h⟩ ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
    exact ⟨n, h⟩
  tfae_have 1 ↔ 5 := isMoritaEquivalent_iff_exists_invertible_bimodule R A B
  tfae_finish

end TauCeti
