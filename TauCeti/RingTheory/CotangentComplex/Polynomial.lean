/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.RingTheory.CotangentComplex.Basic
import TauCeti.CategoryTheory.Monad.SimplicialResolution.SplitCounit
import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.RingTheory.CotangentComplex.ExtraDegeneracy

/-!
# The cotangent complex of a polynomial algebra

If `B` is a polynomial algebra over `A`, then the cotangent complex `L_(B/A)` is the module of
Kähler differentials `Ω_(B/A)` in degree zero: the morphism `Algebra.CotangentComplex.toKaehler` is
an isomorphism. In particular `L_(A[t]/A)` is the free module `A[t] · dt` in degree zero, and
`L_(A/A) = 0`.

The same holds if `B` is a retract of a polynomial algebra over `A`, and this is the generality of
the proof. In that case the evaluation `A[B] → B` has a section which is a homomorphism of
`A`-algebras. Inserting it as the innermost layer of the standard polynomial resolution contracts
the resolution through homomorphisms of `A`-algebras, and the contraction passes to differentials.

## Main results

* `Algebra.CotangentComplex.isIso_toKaehler_of_retract`: `L_(B/A) ≅ Ω_(B/A)[0]` if `B` is a retract
  of a polynomial algebra.
* `Algebra.CotangentComplex.mvPolynomialIso`, `Algebra.CotangentComplex.polynomialIso`: the
  cotangent complexes of `A[σ]` and `A[t]` are free in degree zero, on the differentials of the
  variables.
* `Algebra.CotangentComplex.isZero_of_bijective`, `Algebra.CotangentComplex.isZero_self`:
  `L_(B/A) = 0` if `A → B` is an isomorphism, and `L_(A/A) = 0`.

## References

* The Stacks Project, Section 92.3 (Tag 08PL) and Lemmas 92.4.5–92.4.7 (Tags 08QF–08QH).
-/

public section

noncomputable section

open CategoryTheory

universe w v u

namespace Algebra.CotangentComplex

variable (A : Type u) [CommRing A]

section Retract

variable {A} {B : Type u} [CommRing B] [Algebra A B] {σ : Type v}
  (i : B →ₐ[A] MvPolynomial σ A) (r : MvPolynomial σ A →ₐ[A] B) (h : r.comp i = .id A B)

include h in
/-- If `B` is a retract of a polynomial algebra over `A`, then the evaluation `A[B] → B` has a
section: it lifts each variable `X_j` to the variable indexed by its image in `B`. -/
private lemma exists_section_aeval :
    ∃ s : B →ₐ[A] MvPolynomial B A, (MvPolynomial.aeval (_root_.id : B → B)).comp s = .id A B := by
  refine ⟨(MvPolynomial.aeval fun j ↦ MvPolynomial.X (r (.X j))).comp i, ?_⟩
  have hr : (MvPolynomial.aeval (_root_.id : B → B)).comp
      (MvPolynomial.aeval fun j ↦ (MvPolynomial.X (r (.X j)) : MvPolynomial B A)) = r := by
    ext j
    simp
  rw [← AlgHom.comp_assoc, hr, h]

include h in
/-- If `B` is a retract of a polynomial algebra over `A`, then the differential model of `L_(B/A)`
is a resolution of `Ω_(B/A)`. -/
theorem quasiIso_modelToKaehler_of_retract : QuasiIso (modelToKaehler A B) := by
  obtain ⟨s, hs⟩ := exists_section_aeval i r h
  rw [modelToKaehler_def]
  exact SimplicialObject.Augmented.quasiIso_toKaehler_of_extraDegeneracy
    (Comonad.opResolutionExtraDegeneracy (G := CommAlgCat.polynomialComonad.{u, u} A)
      (X := .of A B) ⟨CommAlgCat.ofHom s, CommAlgCat.hom_ext <|
        (congrArg (AlgHom.comp · s) (CommAlgCat.polynomialComonad_ε_app_hom A (.of A B))).trans
          hs⟩)

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]

include h in
/-- **The cotangent complex of a retract of a polynomial algebra** is the module of Kähler
differentials in degree zero. -/
theorem isIso_toKaehler_of_retract : IsIso (toKaehler A B) := by
  have := quasiIso_modelToKaehler_of_retract i r h
  rw [toKaehler_def]
  exact IsIso.comp_isIso' (inferInstance : IsIso (DerivedCategory.Q.map (modelToKaehler A B)))
    inferInstance

end Retract

section Polynomial

/-- The cotangent complex of a polynomial algebra is the module of Kähler differentials in degree
zero. -/
instance isIso_toKaehler_mvPolynomial (σ : Type u)
    [HasDerivedCategory.{w} (ModuleCat.{u} (MvPolynomial σ A))] :
    IsIso (toKaehler A (MvPolynomial σ A)) :=
  isIso_toKaehler_of_retract (.id A _) (.id A _) rfl

open Polynomial in
/-- The cotangent complex of `A[t]` is the module of Kähler differentials in degree zero. -/
instance isIso_toKaehler_polynomial [HasDerivedCategory.{w} (ModuleCat.{u} A[X])] :
    IsIso (toKaehler A A[X]) :=
  isIso_toKaehler_of_retract (MvPolynomial.uniqueAlgEquiv A Unit).symm.toAlgHom
    (MvPolynomial.uniqueAlgEquiv A Unit).toAlgHom (AlgEquiv.comp_symm _)

/-- **The cotangent complex of a polynomial algebra**: `L_(A[σ]/A)` is the free `A[σ]`-module on
the differentials of the variables, in degree zero. -/
def mvPolynomialIso (σ : Type u) [HasDerivedCategory.{w} (ModuleCat.{u} (MvPolynomial σ A))] :
    CotangentComplex A (MvPolynomial σ A) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (MvPolynomial σ A) (σ →₀ MvPolynomial σ A)) :=
  asIso (toKaehler A (MvPolynomial σ A)) ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
    (KaehlerDifferential.mvPolynomialEquiv A σ).toModuleIso

/-- The isomorphism `mvPolynomialIso` is the morphism to Kähler differentials, followed by the
isomorphism sending `dX_j` to the basis vector at `j`. -/
lemma mvPolynomialIso_hom (σ : Type u)
    [HasDerivedCategory.{w} (ModuleCat.{u} (MvPolynomial σ A))] :
    (mvPolynomialIso A σ).hom = toKaehler A (MvPolynomial σ A) ≫
      (DerivedCategory.singleFunctor _ 0).map
        (KaehlerDifferential.mvPolynomialEquiv A σ).toModuleIso.hom := (rfl)

open Polynomial in
/-- **The cotangent complex of `A[t]`** is the free `A[t]`-module `A[t] · dt` in degree zero. -/
def polynomialIso [HasDerivedCategory.{w} (ModuleCat.{u} A[X])] :
    CotangentComplex A A[X] ≅
      (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A[X] A[X]) :=
  asIso (toKaehler A A[X]) ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
    (KaehlerDifferential.polynomialEquiv A).toModuleIso

open Polynomial in
/-- The isomorphism `polynomialIso` is the morphism to Kähler differentials, followed by the
isomorphism sending `dP` to the derivative of `P`, and so `dt` to `1`. -/
lemma polynomialIso_hom [HasDerivedCategory.{w} (ModuleCat.{u} A[X])] :
    (polynomialIso A).hom = toKaehler A A[X] ≫
      (DerivedCategory.singleFunctor _ 0).map
        (KaehlerDifferential.polynomialEquiv A).toModuleIso.hom := (rfl)

end Polynomial

section Bijective

/-- **The cotangent complex of an isomorphism of rings vanishes.** -/
theorem isZero_of_bijective {B : Type u} [CommRing B] [Algebra A B]
    [HasDerivedCategory.{w} (ModuleCat.{u} B)] (h : Function.Bijective (algebraMap A B)) :
    Limits.IsZero (CotangentComplex A B) := by
  let e := AlgEquiv.ofBijective (Algebra.ofId A B) h
  -- `B` is a retract of the polynomial algebra on the empty set of variables.
  have : IsIso (toKaehler A B) := isIso_toKaehler_of_retract
    ((Algebra.ofId A (MvPolynomial PEmpty.{1} A)).comp e.symm.toAlgHom)
    (MvPolynomial.aeval PEmpty.elim) (by
      ext b
      obtain ⟨a, rfl⟩ := h.2 b
      simp)
  have : Subsingleton Ω[B⁄A] := KaehlerDifferential.subsingleton_of_surjective A B h.2
  exact ((DerivedCategory.singleFunctor _ 0).map_isZero
    (ModuleCat.isZero_of_subsingleton _)).of_iso (asIso (toKaehler A B))

/-- **The cotangent complex of the identity vanishes**: `L_(A/A) = 0`. -/
theorem isZero_self [HasDerivedCategory.{w} (ModuleCat.{u} A)] :
    Limits.IsZero (CotangentComplex A A) :=
  isZero_of_bijective A Function.bijective_id

end Bijective

end Algebra.CotangentComplex
