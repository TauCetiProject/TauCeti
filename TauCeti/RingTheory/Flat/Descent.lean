/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RingTheory.Localization.Pi

/-!
# Descent of flatness and faithful flatness

Faithful flatness of a module descends along a faithfully flat extension of the base,
complementing Mathlib's descent of flatness (`Module.Flat.of_flat_tensorProduct`). Thus both
can be established after extending scalars to a faithfully flat algebra. The
ring-homomorphism formulations supply the descent properties used to descend flat morphisms of
schemes along fpqc covers, and finite faithfully flat morphisms such as isogenies of affine
group schemes. For an algebra homomorphism, `RingHom.FaithfullyFlat.of_lTensor` descends faithful
flatness along a faithfully flat extension of the common scalar ring, with no restriction on the
universes of the rings involved.

Flatness also descends along a finite family of algebras `A → Bᵢ` whose product `A → ∏ Bᵢ` is
faithfully flat, the algebraic form of an fpqc covering family
(`Module.Flat.of_flat_tensorProduct_of_faithfullyFlat_pi`). This reduces to a single faithfully
flat map because a module over a finite product `∏ Bᵢ` is flat once each of its base changes to
the factors is (`Module.Flat.of_flat_tensorProduct_pi`): the factor `Bᵢ` is the localization of
`∏ Bⱼ` away from the idempotent `Pi.single i 1` (`Pi.isLocalization_away_single`), and these
idempotents generate the unit ideal.
-/

public section

open TensorProduct

/-- Faithful flatness of a module descends along faithfully flat scalar extension. -/
theorem Module.FaithfullyFlat.of_faithfullyFlat_tensorProduct
    (R M S : Type*) [CommRing R] [AddCommGroup M] [Module R M] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [Module.FaithfullyFlat S (S ⊗[R] M)] :
    Module.FaithfullyFlat R M := by
  refine (iff_flat_and_rTensor_reflects_triviality R M).2
    ⟨Module.Flat.of_flat_tensorProduct R M S, fun N _ _ _ ↦ ?_⟩
  simpa using (AlgebraTensorModule.distribBaseChange R S N M).symm.subsingleton

/-- Faithfully flat ring maps descend along faithfully flat base change. -/
theorem RingHom.FaithfullyFlat.codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong RingHom.FaithfullyFlat RingHom.FaithfullyFlat := by
  refine .mk _ RingHom.FaithfullyFlat.respectsIso fun R S T _ _ _ _ _ h h' ↦ ?_
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h h' ⊢
  exact Module.FaithfullyFlat.of_faithfullyFlat_tensorProduct R T S

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Faithful flatness of an algebra homomorphism descends along a faithfully flat extension of
the common scalar ring: the converse of `RingHom.FaithfullyFlat.lTensor`. The rings may lie in
different universes, unlike in `RingHom.FaithfullyFlat.codescendsAlong_faithfullyFlat`. -/
theorem RingHom.FaithfullyFlat.of_lTensor {R S : Type*} (A : Type*) {B D : Type*} [CommRing R]
    [CommSemiring S] [Algebra R S] [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    [CommRing B] [Algebra R B] [CommRing D] [Algebra R D] [Module.FaithfullyFlat R A]
    {f : B →ₐ[R] D} (hf : (Algebra.TensorProduct.lTensor (S := S) A f).FaithfullyFlat) :
    f.FaithfullyFlat := by
  algebraize [f.toRingHom, (Algebra.TensorProduct.lTensor (S := S) A f).toRingHom]
  -- `A ⊗[R] D` is the base change of `D` along `B → A ⊗[R] B`, as in `RingHom.Flat.lTensor`.
  let e : A ⊗[R] D ≃ₐ[A ⊗[R] B] (A ⊗[R] B) ⊗[B] D :=
    .ofCommutes (Algebra.IsPushout.cancelBaseChangeAlg _ _ _ _ _).symm.toRingEquiv
      fun x ↦ congr($(Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor R B D A) x)
  have : Module.FaithfullyFlat (A ⊗[R] B) ((A ⊗[R] B) ⊗[B] D) :=
    .of_linearEquiv _ _ e.symm.toLinearEquiv
  have : Module.FaithfullyFlat B (A ⊗[R] B) :=
    .of_linearEquiv B _ (Algebra.TensorProduct.commRight R B A).symm.toLinearEquiv
  exact Module.FaithfullyFlat.of_faithfullyFlat_tensorProduct B D (A ⊗[R] B)

/-- Flat ring maps descend along faithfully flat base change. -/
theorem RingHom.Flat.codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong RingHom.Flat RingHom.FaithfullyFlat := by
  refine .mk _ RingHom.Flat.respectsIso fun R S T _ _ _ _ _ h h' ↦ ?_
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h
  rw [RingHom.flat_algebraMap_iff] at h' ⊢
  exact Module.Flat.of_flat_tensorProduct R T S

section Pi

variable {ι : Type*} [Finite ι] {B : ι → Type*} [∀ i, CommRing (B i)]

/-- **Flatness over a finite product of rings is checked on the factors.** A module over `∏ Bᵢ`
is flat if each of its base changes `Bᵢ ⊗ X` to the factors is. -/
theorem Module.Flat.of_flat_tensorProduct_pi {X : Type*} [AddCommGroup X] [Module (∀ i, B i) X]
    (h : letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
      ∀ i, Module.Flat (B i) (B i ⊗[∀ j, B j] X)) :
    Module.Flat (∀ i, B i) X := by
  classical
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  refine Module.flat_of_localized_span (∀ j, B j) _ _ (Ideal.span_single_eq_top B) ?_
  rintro ⟨_, i, rfl⟩
  -- The factor `Bᵢ` is a localization of the product, hence flat over it, and `Bᵢ ⊗ X` is the
  -- corresponding localization of `X`.
  have := Pi.isLocalization_away_single (B := B) i
  have : IsLocalizedModule.Away (Pi.single i 1 : ∀ j, B j)
      (TensorProduct.mk (∀ j, B j) (B i) X 1) :=
    (isLocalizedModule_iff_isBaseChange _ (B i) _).mpr (TensorProduct.isBaseChange _ _ _)
  have : Module.Flat (∀ j, B j) (B i) :=
    IsLocalization.flat _ (Submonoid.powers (Pi.single i 1 : ∀ j, B j))
  have := h i
  have : Module.Flat (∀ j, B j) (B i ⊗[∀ j, B j] X) := .trans _ (B i) _
  exact .of_linearEquiv (IsLocalizedModule.linearEquiv (Submonoid.powers (Pi.single i 1))
    (LocalizedModule.mkLinearMap _ X) (TensorProduct.mk (∀ j, B j) (B i) X 1))

end Pi

section FaithfullyFlatPi

variable {A : Type*} [CommRing A] {ι : Type*} [Finite ι] {B : ι → Type*} [∀ i, CommRing (B i)]
  [∀ i, Algebra A (B i)] [Module.FaithfullyFlat A (∀ i, B i)]
  {M : Type*} [AddCommGroup M] [Module A M]

/-- **Flatness descends along an fpqc covering family.** If `A → ∏ Bᵢ` is faithfully flat for a
finite family of `A`-algebras `Bᵢ`, and each base change `Bᵢ ⊗ M` is a flat `Bᵢ`-module, then `M`
is a flat `A`-module. -/
theorem Module.Flat.of_flat_tensorProduct_of_faithfullyFlat_pi
    (h : ∀ i, Module.Flat (B i) (B i ⊗[A] M)) : Module.Flat A M := by
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have (i : ι) : IsScalarTower A (∀ j, B j) (B i) := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Flat (∀ i, B i) ((∀ i, B i) ⊗[A] M) := .of_flat_tensorProduct_pi fun i ↦
    have := h i
    .of_linearEquiv (AlgebraTensorModule.cancelBaseChange A (∀ j, B j) (B i) (B i) M)
  exact .of_flat_tensorProduct A M (∀ i, B i)

end FaithfullyFlatPi
