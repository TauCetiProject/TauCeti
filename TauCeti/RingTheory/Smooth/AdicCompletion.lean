/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.AdicCompletion
public import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Lifting maps from formally smooth algebras to their adic completions

Let `I` be an ideal of `R`, let `A` be a formally smooth `R`-algebra and `Â` its completion at
`I A`. For an `R`-algebra `S` complete and separated for `I S`, every `R`-algebra map
`A → S ⧸ I S` lifts to an `R`-algebra map `Â → S`
(`Algebra.FormallySmooth.exists_adicCompletion_lift`): it lifts to a map `A → S` by
`Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete`, which extends to `Â` by
`AdicCompletion.liftOfComplete`.

## Main results

* `Algebra.FormallySmooth.exists_adicCompletion_lift`: maps from a formally smooth algebra into the
  reduction of a complete algebra lift to its completion.
-/

public section

namespace Algebra.FormallySmooth

variable {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S] [Algebra R S]
  [FormallySmooth R A] (I : Ideal R)

/-- For a formally smooth `R`-algebra `A` and an `R`-algebra `S` complete and separated for
`I S`, every `R`-algebra map `A → S ⧸ I S` lifts to an `R`-algebra map from the `I`-adic
completion of `A` to `S`. -/
theorem exists_adicCompletion_lift [IsAdicComplete (I.map (algebraMap R S)) S]
    (g : A →ₐ[R] S ⧸ I.map (algebraMap R S)) :
    ∃ h : AdicCompletion (I.map (algebraMap R A)) A →ₐ[R] S,
      (Ideal.Quotient.mkₐ R _).comp (h.comp (IsScalarTower.toAlgHom R A _)) = g := by
  obtain ⟨φ, rfl⟩ := exists_mkₐ_comp_eq_of_isAdicComplete g
  have hφ : (I.map (algebraMap R A)).map (φ : A →+* S) ≤ I.map (algebraMap R S) := by
    rw [Ideal.map_map, AlgHom.comp_algebraMap]
  refine ⟨{ AdicCompletion.liftOfComplete (φ : A →+* S) hφ with commutes' := fun r ↦ ?_ },
    AlgHom.ext fun x ↦ ?_⟩
  · simp [AdicCompletion.algebraMap_apply]
  · simp

end Algebra.FormallySmooth
