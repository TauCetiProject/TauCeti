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

Let `A` be a formally smooth `R`-algebra, `J` an ideal of `A` and `S` a ring complete and separated
for an ideal `K`. A ring homomorphism `A → S ⧸ K` which kills `J` and whose restriction to `R` is
the reduction of a given `s : R → S` lifts to a ring homomorphism from the `J`-adic completion of
`A` to `S` with restriction `s` to `R`
(`Algebra.FormallySmooth.exists_adicCompletion_ringHom_lift`). The ring `S` is not assumed to be an
`R`-algebra, so `s` can be twisted by an endomorphism of `R`, as for Frobenius lifts.

Let `I` be an ideal of `R` and `Â` the completion of `A` at `I A`. For an `R`-algebra `S` complete
and separated for `I S`, every `R`-algebra map `A → S ⧸ I S` lifts to an `R`-algebra map `Â → S`
(`Algebra.FormallySmooth.exists_adicCompletion_lift`).

## Main results

* `Algebra.FormallySmooth.exists_adicCompletion_ringHom_lift`: ring homomorphisms from a formally
  smooth algebra into the reduction of a complete ring lift to its completion, with a prescribed
  restriction to the base.
* `Algebra.FormallySmooth.exists_adicCompletion_lift`: maps from a formally smooth algebra into the
  reduction of a complete algebra lift to its completion.
-/

public section

namespace Algebra.FormallySmooth

variable {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S]
  [FormallySmooth R A]

/-- Let `A` be a formally smooth `R`-algebra, `J` an ideal of `A` and `S` a ring complete and
separated for an ideal `K`. Every ring homomorphism `g : A →+* S ⧸ K` which kills `J` and whose
restriction to `R` is the reduction of `s : R →+* S` lifts to a ring homomorphism from the `J`-adic
completion of `A` to `S` whose restriction to `R` is `s`. -/
theorem exists_adicCompletion_ringHom_lift {J : Ideal A} {K : Ideal S} [IsAdicComplete K S]
    {s : R →+* S} {g : A →+* S ⧸ K}
    (hg : g.comp (algebraMap R A) = (Ideal.Quotient.mk K).comp s) (hJ : J ≤ RingHom.ker g) :
    ∃ h : AdicCompletion J A →+* S, h.comp (algebraMap R _) = s ∧
      ∀ x, Ideal.Quotient.mk K (h (algebraMap A _ x)) = g x := by
  -- With the algebra structure `s.toAlgebra`, `algebraMap R S` is `s` and `algebraMap R (S ⧸ K)`
  -- is `(Ideal.Quotient.mk K).comp s`, by definitional unfolding. So `hg` supplies the
  -- `commutes'` field, the composite with `mkₐ` is `mk K` applied to `φ x`, and `φ.commutes r`
  -- is the equation `φ (algebraMap R A r) = s r`.
  let := s.toAlgebra
  obtain ⟨φ, hφ⟩ := exists_mkₐ_comp_eq_of_isAdicComplete (R := R) (I := K)
    { g with commutes' := fun r ↦ congr($hg r) }
  have hφ (x : A) : Ideal.Quotient.mk K (φ x) = g x := congr($hφ x)
  have hJK : J.map (φ : A →+* S) ≤ K := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    exact (hφ x).trans (hJ hx)
  refine ⟨AdicCompletion.liftOfComplete (φ : A →+* S) hJK, RingHom.ext fun r ↦ ?_,
    fun x ↦ by simpa using hφ x⟩
  rw [IsScalarTower.algebraMap_eq R A, ← RingHom.comp_assoc]
  exact (AdicCompletion.liftOfComplete_algebraMap _ hJK _).trans (φ.commutes r)

/-- For an ideal `I` of `R`, a formally smooth `R`-algebra `A` and an `R`-algebra `S` complete and
separated for `I S`, every `R`-algebra map `A → S ⧸ I S` lifts to an `R`-algebra map from the
`I`-adic completion of `A` to `S`. -/
theorem exists_adicCompletion_lift [Algebra R S] (I : Ideal R)
    [IsAdicComplete (I.map (algebraMap R S)) S] (g : A →ₐ[R] S ⧸ I.map (algebraMap R S)) :
    ∃ h : AdicCompletion (I.map (algebraMap R A)) A →ₐ[R] S,
      (Ideal.Quotient.mkₐ R _).comp (h.comp (IsScalarTower.toAlgHom R A _)) = g := by
  obtain ⟨h, hR, hg⟩ := exists_adicCompletion_ringHom_lift (J := I.map (algebraMap R A))
    (s := algebraMap R S) g.comp_algebraMap <| by
      rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, g.comp_algebraMap]
      exact fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  exact ⟨{ h with commutes' := fun r ↦ congr($hR r) }, AlgHom.ext hg⟩

end Algebra.FormallySmooth
