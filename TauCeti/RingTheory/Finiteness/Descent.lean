/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.RingTheory.Localization.Pi
import TauCeti.Algebra.Module.PseudoCoherent.Descent

/-!
# Faithfully flat descent of module finiteness

A module is finitely presented if its scalar extension along a faithfully flat algebra is
finitely presented. This is degree-one pseudocoherence descent, and supplies the module input
to descent of finite locally free sheaves.

Finite generation, finite presentation and flatness also descend along a finite family of
algebras `A → Bᵢ` whose product `A → ∏ Bᵢ` is faithfully flat, the algebraic form of an fpqc
covering family. This reduces to the case of
a single faithfully flat map because a module over a finite product `∏ Bᵢ` is finite (finitely
presented, flat) once each of its base changes to the factors is: the factor `Bᵢ` is the
localization of `∏ Bⱼ` away from the idempotent `Pi.single i 1` (`Pi.isLocalization_away_single`),
and these idempotents generate the unit ideal.

## Main declarations

* `Module.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat`: descent of
  finite presentation along one faithfully flat algebra.
* `Module.Finite.of_finite_tensorProduct_pi`,
  `Module.FinitePresentation.of_finitePresentation_tensorProduct_pi`,
  `Module.Flat.of_flat_tensorProduct_pi`: a module over a finite product of rings is finite
  (finitely presented, flat) if its base changes to the factors are.
* `Module.Finite.of_finite_tensorProduct_of_faithfullyFlat_pi`,
  `Module.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat_pi`,
  `Module.Flat.of_flat_tensorProduct_of_faithfullyFlat_pi`: descent along a finite family of
  algebras with faithfully flat product.
-/

public section

open TensorProduct

/-- Finite presentation of modules descends along faithfully flat maps. -/
lemma Module.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (B : Type*) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    [Module.FinitePresentation B (B ⊗[A] M)] : Module.FinitePresentation A M := by
  exact TauCeti.Huber.IsPseudoCoherentOver.one_iff.mp
    (TauCeti.Huber.IsPseudoCoherentOver.of_baseChange B
      (TauCeti.Huber.IsPseudoCoherentOver.one_iff.mpr inferInstance))

section Pi

variable {ι : Type*} [Finite ι] {B : ι → Type*} [∀ i, CommRing (B i)] {X : Type*}

omit [Finite ι] in
/-- An index `i` with `Pi.single i 1 = g`, for `g` in the set of idempotents `Pi.single i 1`
spanning the unit ideal of `∏ Bⱼ`. -/
private noncomputable def piSingleIndex [DecidableEq ι]
    (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) : ι :=
  g.property.choose

omit [Finite ι] in
/-- The factor `Bᵢ` at `i = piSingleIndex g` is the localization of `∏ Bⱼ` away from `g`, and
`Bᵢ ⊗ X` is the corresponding localization of a module `X`: the input of
`Module.Finite.of_localizationSpan'` and `Module.FinitePresentation.of_localizationSpan'`. -/
private theorem isLocalizedModule_away_piSingleIndex [DecidableEq ι] [AddCommMonoid X]
    [Module (∀ i, B i) X] (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :
    letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
    IsLocalization.Away g.val (B (piSingleIndex g)) ∧
      IsLocalizedModule.Away g.val (TensorProduct.mk (∀ j, B j) (B (piSingleIndex g)) X 1) := by
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have : IsLocalization.Away g.val (B (piSingleIndex g)) :=
    g.property.choose_spec ▸ Pi.isLocalization_away_single _
  exact ⟨this,
    (isLocalizedModule_iff_isBaseChange _ (B (piSingleIndex g)) _).mpr
      (TensorProduct.isBaseChange _ _ _)⟩

/-- **Finite generation over a finite product of rings is checked on the factors.** A module
over `∏ Bᵢ` is finitely generated if each of its base changes `Bᵢ ⊗ X` to the factors is. -/
theorem Module.Finite.of_finite_tensorProduct_pi [AddCommMonoid X] [Module (∀ i, B i) X]
    (h : letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
      ∀ i, Module.Finite (B i) (B i ⊗[∀ j, B j] X)) :
    Module.Finite (∀ i, B i) X := by
  classical
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :=
    (isLocalizedModule_away_piSingleIndex (X := X) g).1
  have (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :=
    (isLocalizedModule_away_piSingleIndex (X := X) g).2
  exact Module.Finite.of_localizationSpan' _ (Ideal.span_single_eq_top B)
    (Rₚ := fun g ↦ B (piSingleIndex g)) (fun g ↦ TensorProduct.mk _ (B (piSingleIndex g)) X 1)
    fun g ↦ h (piSingleIndex g)

/-- **Finite presentation over a finite product of rings is checked on the factors.** A module
over `∏ Bᵢ` is finitely presented if each of its base changes `Bᵢ ⊗ X` to the factors is. -/
theorem Module.FinitePresentation.of_finitePresentation_tensorProduct_pi [AddCommGroup X]
    [Module (∀ i, B i) X]
    (h : letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
      ∀ i, Module.FinitePresentation (B i) (B i ⊗[∀ j, B j] X)) :
    Module.FinitePresentation (∀ i, B i) X := by
  classical
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :=
    (isLocalizedModule_away_piSingleIndex (X := X) g).1
  have (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :=
    (isLocalizedModule_away_piSingleIndex (X := X) g).2
  exact Module.FinitePresentation.of_localizationSpan' _ (Ideal.span_single_eq_top B)
    (Rₚ := fun g ↦ B (piSingleIndex g)) (fun g ↦ TensorProduct.mk _ (B (piSingleIndex g)) X 1)
    fun g ↦ h (piSingleIndex g)

/-- **Flatness over a finite product of rings is checked on the factors.** A module over `∏ Bᵢ`
is flat if each of its base changes `Bᵢ ⊗ X` to the factors is. -/
theorem Module.Flat.of_flat_tensorProduct_pi [AddCommGroup X] [Module (∀ i, B i) X]
    (h : letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
      ∀ i, Module.Flat (B i) (B i ⊗[∀ j, B j] X)) :
    Module.Flat (∀ i, B i) X := by
  classical
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :=
    (isLocalizedModule_away_piSingleIndex (X := X) g).1
  have (g : Set.range fun i : ι ↦ (Pi.single i 1 : ∀ j, B j)) :=
    (isLocalizedModule_away_piSingleIndex (X := X) g).2
  refine Module.flat_of_isLocalized_span _ _ _ (Ideal.span_single_eq_top B)
    (fun g ↦ B (piSingleIndex g) ⊗[∀ j, B j] X)
    (fun g ↦ TensorProduct.mk _ (B (piSingleIndex g)) X 1) fun g ↦ ?_
  -- Each factor is a localization of the product, hence flat over it.
  have : Module.Flat (∀ j, B j) (B (piSingleIndex g)) :=
    IsLocalization.flat _ (Submonoid.powers g.val)
  have := h (piSingleIndex g)
  exact .trans _ (B (piSingleIndex g)) _

end Pi

section FaithfullyFlatPi

variable {A : Type*} [CommRing A] {ι : Type*} [Finite ι] {B : ι → Type*} [∀ i, CommRing (B i)]
  [∀ i, Algebra A (B i)] [Module.FaithfullyFlat A (∀ i, B i)]
  {M : Type*} [AddCommGroup M] [Module A M]

/-- **Finite generation descends along an fpqc covering family.** If `A → ∏ Bᵢ` is faithfully
flat for a finite family of `A`-algebras `Bᵢ`, and each base change `Bᵢ ⊗ M` is a finitely
generated `Bᵢ`-module, then `M` is a finitely generated `A`-module. -/
theorem Module.Finite.of_finite_tensorProduct_of_faithfullyFlat_pi
    (h : ∀ i, Module.Finite (B i) (B i ⊗[A] M)) : Module.Finite A M := by
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have (i : ι) : IsScalarTower A (∀ j, B j) (B i) := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (∀ i, B i) ((∀ i, B i) ⊗[A] M) := .of_finite_tensorProduct_pi fun i ↦
    have := h i
    .equiv (AlgebraTensorModule.cancelBaseChange A (∀ j, B j) (B i) (B i) M).symm
  exact .of_finite_tensorProduct_of_faithfullyFlat (∀ i, B i)

/-- **Finite presentation descends along an fpqc covering family.** If `A → ∏ Bᵢ` is faithfully
flat for a finite family of `A`-algebras `Bᵢ`, and each base change `Bᵢ ⊗ M` is a finitely
presented `Bᵢ`-module, then `M` is a finitely presented `A`-module. -/
theorem Module.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat_pi
    (h : ∀ i, Module.FinitePresentation (B i) (B i ⊗[A] M)) : Module.FinitePresentation A M := by
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have (i : ι) : IsScalarTower A (∀ j, B j) (B i) := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.FinitePresentation (∀ i, B i) ((∀ i, B i) ⊗[A] M) :=
    .of_finitePresentation_tensorProduct_pi fun i ↦
      have := h i
      .of_equiv (AlgebraTensorModule.cancelBaseChange A (∀ j, B j) (B i) (B i) M).symm
  exact .of_finitePresentation_tensorProduct_of_faithfullyFlat (∀ i, B i)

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
