/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.Free

/-!
# Simultaneous freeness of projective modules after localization

A single principal open neighborhood of a prime trivializes any finite family
of finite projective modules.
-/

public section

open scoped TensorProduct

namespace Module

variable {R : Type*} [CommRing R]

/-- Freeness after inverting an element persists after inverting a multiple of it. -/
theorem free_tensor_away_of_dvd (M : Type*) [AddCommGroup M] [Module R M]
    {r s : R} (h : r ∣ s)
    [Module.Free (Localization.Away r) (LocalizedModule.Away r M)] :
    Module.Free (Localization.Away s) (Localization.Away s ⊗[R] M) := by
  let A := Localization.Away r
  let B := Localization.Away s
  have hu : IsUnit (algebraMap R B r) := IsLocalization.Away.isUnit_of_dvd s h
  let f : A →+* B := IsLocalization.Away.lift r hu
  let : Algebra A B := f.toAlgebra
  let : IsScalarTower R A B := .of_algebraMap_eq' (IsLocalization.Away.lift_comp r hu).symm
  have : Module.Free A (A ⊗[R] M) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers r) M)
  exact Module.Free.of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M)

/-- At a prime, finitely many finite projective modules become free after inverting
a single element outside the prime. -/
theorem exists_free_tensor_away {ι : Type*} (s : Finset ι) (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i ∈ s, Module.Finite R (M i) ∧ Module.Projective R (M i))
    (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, ∀ i ∈ s, Module.Free (Localization.Away f)
      (Localization.Away f ⊗[R] M i) := by
  classical
  have hlocal (i : s) : ∃ r ∈ p.asIdeal.primeCompl,
      Module.Free (Localization.Away r) (LocalizedModule.Away r (M i)) := by
    have : Module.Finite R (M i) := (hM i i.property).1
    have : Module.Projective R (M i) := (hM i i.property).2
    have : Module.FinitePresentation R (M i) := Module.finitePresentation_of_projective _ _
    have : Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl (M i)) := Module.free_of_flat_of_isLocalRing
    obtain ⟨r, hr, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
      p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (M i))
      (Localization.AtPrime p.asIdeal)
    exact ⟨r, hr, hfree⟩
  -- The product of the localizing elements is a common multiple outside the prime.
  choose r hr hfree using hlocal
  refine ⟨∏ i ∈ s.attach, r i, Submonoid.prod_mem _ (fun i _ ↦ hr i), fun i hi ↦ ?_⟩
  let j : s := ⟨i, hi⟩
  let : Module.Free (Localization.Away (r j)) (LocalizedModule.Away (r j) (M i)) := hfree j
  exact free_tensor_away_of_dvd (M i) (Finset.dvd_prod_of_mem r (Finset.mem_attach s j))

end Module
