/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.RepresentationTheory.BaseChange
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.Finiteness

/-!
# Representations that are isomorphic locally on the base

Let `R` be a commutative ring. Two `R`-linear representations `ρ` and `σ` of a monoid are *locally
isomorphic* if every point of `Spec R` has a basic open neighbourhood `D(f)` over which they become
isomorphic. This is the notion used to prescribe the local type of a module with extra
endomorphisms, such as a module over `O ⊗ R` for an order `O`: one asks that it be locally
isomorphic to a given standard module.

## Main definitions

* `Representation.IsLocallyIsomorphic ρ σ`: locally on `Spec R`, `ρ` and `σ` are isomorphic.

## Main results

* `Representation.IsLocallyIsomorphic.refl`, `.symm`, `.trans`: this is an equivalence relation.
* `Representation.IsLocallyIsomorphic.baseChange`: it is stable under every change of the base
  ring.
* `Representation.IsLocallyIsomorphic.finite`,
  `Representation.IsLocallyIsomorphic.finitePresentation`,
  `Representation.IsLocallyIsomorphic.projective`: a representation locally isomorphic to one on a
  finite, finitely presented, or finite projective module lives on such a module.
-/

public section

open TensorProduct

namespace Representation

variable {R G V W U : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- Two representations of a monoid over a commutative ring `R` are locally isomorphic if every
prime of `R` has a basic open neighbourhood `D(f)` such that they become isomorphic over
`R[1/f]`. -/
def IsLocallyIsomorphic (ρ : Representation R G V) (σ : Representation R G W) : Prop :=
  ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal,
    Nonempty ((ρ.baseChange (Localization.Away f)).Equiv (σ.baseChange (Localization.Away f)))

variable {ρ : Representation R G V} {σ : Representation R G W} {τ : Representation R G U}

/-- Two representations are locally isomorphic exactly when every prime of `R` has a basic open
neighbourhood `D(f)` such that they become isomorphic over `R[1/f]`. -/
theorem isLocallyIsomorphic_iff : ρ.IsLocallyIsomorphic σ ↔ ∀ p : PrimeSpectrum R,
    ∃ f ∉ p.asIdeal, Nonempty
      ((ρ.baseChange (Localization.Away f)).Equiv (σ.baseChange (Localization.Away f))) :=
  Iff.rfl

/-- If two representations are isomorphic over `R[1/f]`, they are isomorphic over every
`R`-algebra in which `f` is invertible. -/
theorem nonempty_equiv_baseChange_of_isUnit {f : R}
    (h : Nonempty
      ((ρ.baseChange (Localization.Away f)).Equiv (σ.baseChange (Localization.Away f))))
    (A : Type*) [CommRing A] [Algebra R A] (hf : IsUnit (algebraMap R A f)) :
    Nonempty ((ρ.baseChange A).Equiv (σ.baseChange A)) := by
  obtain ⟨e⟩ := h
  algebraize [IsLocalization.Away.lift (S := Localization.Away f) f hf]
  have : IsScalarTower R (Localization.Away f) A :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq f hf x).symm
  exact ⟨(baseChangeTowerEquiv ρ).symm.trans
    ((e.baseChange A).trans (baseChangeTowerEquiv σ))⟩

namespace IsLocallyIsomorphic

/-- Isomorphic representations are locally isomorphic. -/
theorem of_equiv (e : ρ.Equiv σ) : ρ.IsLocallyIsomorphic σ := fun p ↦
  ⟨1, p.asIdeal.one_notMem, ⟨e.baseChange _⟩⟩

/-- Every representation is locally isomorphic to itself. -/
@[refl]
protected theorem refl (ρ : Representation R G V) : ρ.IsLocallyIsomorphic ρ :=
  of_equiv (.refl ρ)

/-- Being locally isomorphic is symmetric. -/
@[symm]
protected theorem symm (h : ρ.IsLocallyIsomorphic σ) : σ.IsLocallyIsomorphic ρ := fun p ↦
  let ⟨f, hf, ⟨e⟩⟩ := h p
  ⟨f, hf, ⟨e.symm⟩⟩

/-- Being locally isomorphic is transitive. -/
@[trans]
protected theorem trans (h : ρ.IsLocallyIsomorphic σ) (h' : σ.IsLocallyIsomorphic τ) :
    ρ.IsLocallyIsomorphic τ := fun p ↦ by
  obtain ⟨f, hf, e⟩ := h p
  obtain ⟨g, hg, e'⟩ := h' p
  have hu : IsUnit (algebraMap R (Localization.Away (f * g)) f * algebraMap R _ g) := by
    simpa only [map_mul] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f * g)) (f * g)
  obtain ⟨e⟩ := nonempty_equiv_baseChange_of_isUnit e _ (isUnit_of_mul_isUnit_left hu)
  obtain ⟨e'⟩ := nonempty_equiv_baseChange_of_isUnit e' _ (isUnit_of_mul_isUnit_right hu)
  exact ⟨f * g, p.isPrime.mul_notMem hf hg, ⟨e.trans e'⟩⟩

/-- Extension of scalars along any map of base rings preserves locally isomorphic
representations. -/
theorem baseChange (h : ρ.IsLocallyIsomorphic σ) (S : Type*) [CommRing S] [Algebra R S] :
    (ρ.baseChange S).IsLocallyIsomorphic (σ.baseChange S) := fun p ↦ by
  obtain ⟨f, hf, e⟩ := h (p.comap (algebraMap R S))
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (algebraMap R S f))
    (algebraMap R S f)
  rw [← IsScalarTower.algebraMap_apply] at hu
  obtain ⟨e⟩ := nonempty_equiv_baseChange_of_isUnit e _ hu
  refine ⟨algebraMap R S f, hf, ?_⟩
  exact ⟨(baseChangeTowerEquiv ρ).trans (e.trans (baseChangeTowerEquiv σ).symm)⟩

/-- If `ρ` and `σ` are locally isomorphic, the elements `f` of `R` such that they become isomorphic
over `R[1/f]` generate the unit ideal. -/
theorem span_eq_top (h : ρ.IsLocallyIsomorphic σ) :
    Ideal.span {f : R | Nonempty
      ((ρ.baseChange (Localization.Away f)).Equiv (σ.baseChange (Localization.Away f)))} = ⊤ := by
  by_contra hne
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨f, hf, e⟩ := h ⟨I, hI.isPrime⟩
  exact hf (hle (Ideal.subset_span e))

/-- A representation locally isomorphic to one on a finite module lives on a finite module. -/
theorem finite [Module.Finite R W] (h : ρ.IsLocallyIsomorphic σ) : Module.Finite R V :=
  .of_localizationSpan' (Rₚ := fun f ↦ Localization.Away f.val) _ h.span_eq_top
    (fun f ↦ TensorProduct.mk R (Localization.Away f.val) V 1)
    fun ⟨_, ⟨e⟩⟩ ↦ .equiv e.toLinearEquiv.symm

/-- A representation locally isomorphic to one on a finitely presented module lives on a finitely
presented module. -/
theorem finitePresentation [Module.FinitePresentation R W] (h : ρ.IsLocallyIsomorphic σ) :
    Module.FinitePresentation R V :=
  .of_localizationSpan' (Rₚ := fun f ↦ Localization.Away f.val) _ h.span_eq_top
    (fun f ↦ TensorProduct.mk R (Localization.Away f.val) V 1)
    fun ⟨_, ⟨e⟩⟩ ↦ .of_equiv e.toLinearEquiv.symm

/-- A representation locally isomorphic to one on a finite projective module lives on a projective
module. -/
theorem projective [Module.Finite R W] [Module.Projective R W] (h : ρ.IsLocallyIsomorphic σ) :
    Module.Projective R V := by
  have := Module.finitePresentation_of_projective R W
  have := h.finitePresentation
  refine Module.projective_of_localization_maximal' (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Localization.AtPrime P ⊗[R] V)
    (fun P _ ↦ TensorProduct.mk R (Localization.AtPrime P) V 1) fun P hP ↦ ?_
  obtain ⟨f, hf, e⟩ := h ⟨P, hP.isPrime⟩
  obtain ⟨e⟩ := nonempty_equiv_baseChange_of_isUnit e (Localization.AtPrime P)
    (IsLocalization.map_units _ (⟨f, hf⟩ : P.primeCompl))
  exact .of_equiv e.toLinearEquiv.symm

end IsLocallyIsomorphic

end Representation
