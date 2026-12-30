/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.Basic

/-!
# Containment of embedded localizations in local subalgebras

An embedded localization lies in another subalgebra exactly when its denominators
become units there. For a local subalgebra, choose a maximal ideal of the base
containing the contraction of its maximal ideal. Any embedded localization at
that choice lies in the local subalgebra.

This generalizes the local overring argument of the GromovWitten contributors in
[`Algebra/TameFactorization.lean`, B2(d)](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/Algebra/TameFactorization.lean#L888-L911)
(Apache 2.0). A common factorization at every maximal localization thus gives one
in any local overring by transporting its generator and units along the inclusion.
The contraction need neither be maximal nor have height one.
-/

public section

variable {R K : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]

/-- An embedded localization is contained in a subalgebra exactly when the latter
inverts the denominators. -/
theorem Submonoid.subalgebra_le_iff (S : Submonoid R) (A B : Subalgebra R K) [IsLocalization S A] :
    A ≤ B ↔ ∀ s : S, IsUnit (algebraMap R B s) := by
  constructor
  · intro h s
    rw [← (Subalgebra.inclusion h).commutes]
    exact (IsLocalization.map_units A s).map (Subalgebra.inclusion h)
  · intro h
    let f : A →ₐ[R] B := IsLocalization.liftAlgHom (f := Algebra.ofId R B) (M := S) h
    have hf : B.val.comp f = A.val := (IsLocalization.algHom_subsingleton S).elim _ _
    simpa only [hf, Subalgebra.range_val] using AlgHom.range_comp_le_range f B.val

/-- For a local subalgebra there is a maximal ideal of the base at which every
embedded localization is contained in that subalgebra. -/
theorem Subalgebra.exists_maximal_subalgebra_le (B : Subalgebra R K) [IsLocalRing B] :
    ∃ m : MaximalSpectrum R, ∀ A : Subalgebra R K,
      IsLocalization m.asIdeal.primeCompl A → A ≤ B := by
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _
    (Ideal.comap_ne_top (algebraMap R B) (IsLocalRing.maximalIdeal.isMaximal B).ne_top)
  refine ⟨⟨p, hp⟩, fun A _ ↦ (p.primeCompl.subalgebra_le_iff A B).mpr fun s ↦ ?_⟩
  exact IsLocalRing.notMem_maximalIdeal.mp fun hs ↦
    Ideal.mem_primeCompl_iff.mp s.property (hle (Ideal.mem_comap.mpr hs))
