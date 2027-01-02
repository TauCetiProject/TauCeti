/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.RingTheory.Finiteness.Descent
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
idempotents generate the unit ideal. Since finite presentation descends too, so does being finitely
generated and projective (`Module.finite_and_projective_of_tensorProduct_of_faithfullyFlat_pi`).

Without any finiteness, flatness can be tested at one maximal ideal `m` of `A` at a time, after
extending scalars to a flat algebra depending on `m` with a prime over `m`
(`Module.Flat.of_forall_isMaximal_exists_flat_tensorProduct`).

Bijectivity of a linear map descends along the same families, and more generally along every finite
family of `A`-modules whose product is faithfully flat
(`LinearMap.bijective_of_lTensor_of_faithfullyFlat_pi`).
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
theorem Module.Flat.of_flat_tensorProduct_pi {X : Type*} [AddCommMonoid X] [Module (∀ i, B i) X]
    (h : letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
      ∀ i, Module.Flat (B i) (B i ⊗[∀ j, B j] X)) :
    Module.Flat (∀ i, B i) X := by
  classical
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have := Pi.isLocalization_away_singleIndex (B := B)
  -- The factor `Bᵢ` is a localization of the product, hence flat over it.
  have (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :
      Module.Flat (∀ j, B j) (B (Pi.singleIndex g)) :=
    IsLocalization.flat _ (Submonoid.powers g.val)
  exact Module.flat_of_isLocalized_span _ _ _ (Ideal.span_single_eq_top B) _
    (fun g ↦ TensorProduct.mk _ (B (Pi.singleIndex g)) X 1)
    fun g ↦ have := h (Pi.singleIndex g); .trans _ (B (Pi.singleIndex g)) _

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

/-- **Finite projectivity descends along an fpqc covering family.** If `A → ∏ Bᵢ` is faithfully
flat for a finite family of `A`-algebras `Bᵢ`, and each base change `Bᵢ ⊗ M` is a finitely
generated projective `Bᵢ`-module, then `M` is a finitely generated projective `A`-module. -/
theorem Module.finite_and_projective_of_tensorProduct_of_faithfullyFlat_pi
    [∀ i, Module.Finite (B i) (B i ⊗[A] M)] [∀ i, Module.Projective (B i) (B i ⊗[A] M)] :
    Module.Finite A M ∧ Module.Projective A M := by
  have : Module.FinitePresentation A M :=
    .of_finitePresentation_tensorProduct_of_faithfullyFlat_pi (B := B) fun i ↦
      Module.finitePresentation_of_projective (B i) (B i ⊗[A] M)
  have : Module.Flat A M := .of_flat_tensorProduct_of_faithfullyFlat_pi (B := B) inferInstance
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

end FaithfullyFlatPi

/-- **Bijectivity is detected by a finite family of modules with faithfully flat product.** If
`∏ Pᵢ` is a faithfully flat `A`-module for a finite family of `A`-modules `Pᵢ`, a linear map `f` of
`A`-modules is bijective if each `Pᵢ ⊗ f` is. When the `Pᵢ` are `A`-algebras, this is descent of
bijectivity along an fpqc covering family. -/
theorem LinearMap.bijective_of_lTensor_of_faithfullyFlat_pi {A : Type*} [CommRing A] {ι : Type*}
    [Finite ι] {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
    [Module.FaithfullyFlat A (∀ i, P i)] {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N)
    (h : ∀ i, Function.Bijective (f.lTensor (P i))) : Function.Bijective f := by
  classical
  have := Fintype.ofFinite ι
  have hpi : Function.Bijective (LinearMap.piMap fun i ↦ f.rTensor (P i)) :=
    Function.Bijective.piMap fun i ↦ (f.lTensor_bij_iff_rTensor_bij _).mp (h i)
  -- Tensoring with the product is the product of the maps obtained by tensoring with the factors.
  have hr : Function.Bijective (f.rTensor (∀ i, P i)) := by
    refine ((TensorProduct.piRight A A N P).bijective.of_comp_iff' _).mp ?_
    have hN : ⇑(TensorProduct.piRight A A N P) = TensorProduct.piRightHom A A N P :=
      funext (TensorProduct.piRight_apply A A N P)
    have hM : ⇑(TensorProduct.piRight A A M P) = TensorProduct.piRightHom A A M P :=
      funext (TensorProduct.piRight_apply A A M P)
    rw [hN, ← LinearMap.coe_comp, TensorProduct.piRightHom_comp_rTensor, LinearMap.coe_comp, ← hM]
    exact hpi.comp (TensorProduct.piRight A A M P).bijective
  rw [← Module.FaithfullyFlat.lTensor_bijective_iff_bijective A (∀ i, P i)]
  exact (f.lTensor_bij_iff_rTensor_bij _).mpr hr

section Prime

universe w

/-- **Flatness can be tested at each maximal ideal after a flat extension.** An `A`-module `M` is
flat if for every maximal ideal `m` of `A` there is a flat `A`-algebra `B`, with a prime over `m`,
such that `B ⊗ M` is flat over `B`. The algebra `B` depends on `m`, and no finiteness is assumed. -/
theorem Module.Flat.of_forall_isMaximal_exists_flat_tensorProduct {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M]
    (h : ∀ m : Ideal A, m.IsMaximal → ∃ (B : Type w) (_ : CommRing B) (_ : Algebra A B)
      (p : PrimeSpectrum B), p.asIdeal.comap (algebraMap A B) = m ∧ Module.Flat A B ∧
        Module.Flat B (B ⊗[A] M)) :
    Module.Flat A M := by
  refine Module.flat_of_localized_maximal M fun m hm ↦ ?_
  obtain ⟨B, _, _, ⟨p, hp⟩, hpm, hB, hBM⟩ := h m hm
  have : p.LiesOver m := ⟨hpm.symm⟩
  let Am := Localization.AtPrime m
  let Bp := Localization.AtPrime p
  let : Algebra Am Bp := Localization.AtPrime.algebraOfLiesOver m p
  have : Module.FaithfullyFlat Am Bp := inferInstance
  have e : Bp ⊗[Am] LocalizedModule m.primeCompl M ≃ₗ[Bp] Bp ⊗[B] (B ⊗[A] M) :=
    (AlgebraTensorModule.congr (.refl Bp Bp)
      (LocalizedModule.equivTensorProduct m.primeCompl M)).trans
      ((AlgebraTensorModule.cancelBaseChange A Am Bp Bp M).trans
        (AlgebraTensorModule.cancelBaseChange A B Bp Bp M).symm)
  have : Module.Flat Bp (Bp ⊗[Am] LocalizedModule m.primeCompl M) := .of_linearEquiv e
  have : Module.Flat Am (LocalizedModule m.primeCompl M) := .of_flat_tensorProduct Am _ Bp
  have : Module.Flat A Am := IsLocalization.flat Am m.primeCompl
  exact .trans A Am _

end Prime
