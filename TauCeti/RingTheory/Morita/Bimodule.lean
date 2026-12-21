/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.SingleObj.Central
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.SingleObj.Tensor
public import TauCeti.CategoryTheory.Preadditive.ModCat.Morita
public import TauCeti.RingTheory.Morita.FiniteProjective.Basic

/-!
# Morita equivalence of algebras through invertible bimodules

Two algebras `A` and `B` over a commutative ring `R` are Morita equivalent (Mathlib's
`IsMoritaEquivalent`) exactly when there are an `R`-central `(B, A)`-bimodule `P` and an
`R`-central `(A, B)`-bimodule `Q` with bimodule isomorphisms `Q ⊗_B P ≅ A` and `P ⊗_A Q ≅ B`.
This is the bimodule clause of the characterization of Morita equivalence of rings.

The statement is deduced from its preadditive version
`TauCeti.ModCat.exists_linear_equivalence_iff_exists_invertible_linearBimod` for the one-object
categories `SingleObj Aᵐᵒᵖ` and `SingleObj Bᵐᵒᵖ`: their module categories are the module
categories of `A` and `B` (`TauCeti.isMoritaEquivalent_iff_exists_linear_modCatEquivalence`), their
`R`-central bimodules are the `R`-central bimodules over the rings
(`TauCeti.ModCat.Bimod.exists_singleObjOf_iso_of_isCentral` and
`TauCeti.ModCat.Bimod.isCentral_singleObjOf`), and their tensor product of bimodules is the
balanced tensor product (`TauCeti.ModCat.Bimod.tensorSingleObjOfIso`).

## Main results

* `TauCeti.isMoritaEquivalent_iff_exists_invertible_bimodule`: `A` and `B` are Morita equivalent
  exactly when there are invertible `R`-central bimodules between them.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §18D: (18.24) Morita I, p. 488, (18.26) Morita II, p. 489, and (18.28) Morita III, p. 490.
  Lam states these theorems for rings, the case `R = ℤ` here. Morita I builds inverse
  equivalences from a progenerator and its dual, bimodules whose two tensor products are the two
  rings, and Morita II shows that every equivalence of module categories is given by tensoring
  with such bimodules.
-/

public section

open CategoryTheory MulOpposite TauCeti.ModCat TauCeti.ModCat.Bimod

namespace TauCeti

universe u

open BalancedTensorProduct in
/-- For an `(A, B)`-bimodule `Q` and a `(B, A)`-bimodule `P`, the tensor product of the bimodules
`singleObjOf A B Q` and `singleObjOf B A P` is the regular bimodule of `SingleObj Aᵐᵒᵖ` exactly when
`Q ⊗_B P` is isomorphic to `A` as an `(A, A)`-bimodule. -/
private theorem nonempty_tensor_singleObjOf_iso_regularBimod_iff (A B : Type u) [Ring A] [Ring B]
    (Q P : Type u) [AddCommGroup Q] [Module A Q] [Module Bᵐᵒᵖ Q] [SMulCommClass A Bᵐᵒᵖ Q]
    [AddCommGroup P] [Module B P] [Module Aᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ P] :
    Nonempty ((Bimod.tensor.obj (singleObjOf A B Q)).obj (singleObjOf B A P) ≅
        regularBimod (SingleObj Aᵐᵒᵖ)) ↔
      letI := leftModule (k := ℤ) (A := B) (M := Q) (N := P) A
      letI := rightModule (k := ℤ) (A := B) (M := Q) (N := P) Aᵐᵒᵖ
      ∃ e : BalancedTensorProduct ℤ B Q P ≃ₗ[A] A, ∀ (a : Aᵐᵒᵖ) z, e (a • z) = a • e z := by
  let _ := leftModule (k := ℤ) (A := B) (M := Q) (N := P) A
  let _ := rightModule (k := ℤ) (A := B) (M := Q) (N := P) Aᵐᵒᵖ
  have _ := outerSMulCommClass (k := ℤ) (A := B) (M := Q) (N := P) A Aᵐᵒᵖ
  rw [← nonempty_singleObjOf_iso_iff]
  exact ⟨fun ⟨φ⟩ ↦ ⟨(tensorSingleObjOfIso A B A Q P).symm ≪≫ φ ≪≫ regularBimodIsoSingleObjOf A⟩,
    fun ⟨ψ⟩ ↦ ⟨tensorSingleObjOfIso A B A Q P ≪≫ ψ ≪≫ (regularBimodIsoSingleObjOf A).symm⟩⟩

variable (R : Type*) [CommRing R] (A B : Type u) [Ring A] [Ring B] [Algebra R A] [Algebra R B]

open BalancedTensorProduct in
/-- **Morita equivalence through invertible bimodules.** Two algebras `A` and `B` over a commutative
ring `R` are Morita equivalent exactly when there are an `R`-central `(B, A)`-bimodule `P` and an
`R`-central `(A, B)`-bimodule `Q` with bimodule isomorphisms `Q ⊗_B P ≅ A` and `P ⊗_A Q ≅ B`. -/
theorem isMoritaEquivalent_iff_exists_invertible_bimodule :
    IsMoritaEquivalent R A B ↔
      ∃ (P Q : Type u) (_ : AddCommGroup P) (_ : Module R P) (_ : Module B P)
          (_ : Module Aᵐᵒᵖ P) (_ : IsScalarTower R B P) (_ : IsScalarTower R Aᵐᵒᵖ P)
          (_ : SMulCommClass B Aᵐᵒᵖ P) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q)
          (_ : Module Bᵐᵒᵖ Q) (_ : IsScalarTower R A Q) (_ : IsScalarTower R Bᵐᵒᵖ Q)
          (_ : SMulCommClass A Bᵐᵒᵖ Q),
        (letI := leftModule (k := ℤ) (A := B) (M := Q) (N := P) A
         letI := rightModule (k := ℤ) (A := B) (M := Q) (N := P) Aᵐᵒᵖ
         ∃ e₁ : BalancedTensorProduct ℤ B Q P ≃ₗ[A] A, ∀ (a : Aᵐᵒᵖ) z, e₁ (a • z) = a • e₁ z) ∧
        (letI := leftModule (k := ℤ) (A := A) (M := P) (N := Q) B
         letI := rightModule (k := ℤ) (A := A) (M := P) (N := Q) Bᵐᵒᵖ
         ∃ e₂ : BalancedTensorProduct ℤ A P Q ≃ₗ[B] B, ∀ (b : Bᵐᵒᵖ) z, e₂ (b • z) = b • e₂ z) := by
  rw [isMoritaEquivalent_iff_exists_linear_modCatEquivalence,
    ModCat.exists_linear_equivalence_iff_exists_invertible_linearBimod R]
  constructor
  · rintro ⟨P', Q', ⟨eQP⟩, ⟨ePQ⟩⟩
    obtain ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, ⟨φP⟩⟩ :=
      exists_singleObjOf_iso_of_isCentral R (isCentral_toBimod P')
    obtain ⟨Q, j₁, j₂, j₃, j₄, j₅, j₆, j₇, ⟨φQ⟩⟩ :=
      exists_singleObjOf_iso_of_isCentral R (isCentral_toBimod Q')
    exact ⟨P, Q, i₁, i₂, i₃, i₄, i₅, i₆, i₇, j₁, j₂, j₃, j₄, j₅, j₆, j₇,
      (nonempty_tensor_singleObjOf_iso_regularBimod_iff A B Q P).1
        ⟨(Bimod.tensor.mapIso φQ).app _ ≪≫ (Bimod.tensor.obj _).mapIso φP ≪≫ eQP⟩,
      (nonempty_tensor_singleObjOf_iso_regularBimod_iff B A P Q).1
        ⟨(Bimod.tensor.mapIso φP).app _ ≪≫ (Bimod.tensor.obj _).mapIso φQ ≪≫ ePQ⟩⟩
  · rintro ⟨P, Q, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂⟩
    have hP := isCentral_singleObjOf R (A := B) (B := A) P
    have hQ := isCentral_singleObjOf R (A := A) (B := B) Q
    obtain ⟨φ₁⟩ := (nonempty_tensor_singleObjOf_iso_regularBimod_iff A B Q P).2 h₁
    obtain ⟨φ₂⟩ := (nonempty_tensor_singleObjOf_iso_regularBimod_iff B A P Q).2 h₂
    exact ⟨hP.lift, hQ.lift,
      ⟨(Bimod.tensor.mapIso hQ.toBimodLiftIso).app _ ≪≫
        (Bimod.tensor.obj _).mapIso hP.toBimodLiftIso ≪≫ φ₁⟩,
      ⟨(Bimod.tensor.mapIso hP.toBimodLiftIso).app _ ≪≫
        (Bimod.tensor.obj _).mapIso hQ.toBimodLiftIso ≪≫ φ₂⟩⟩

end TauCeti
