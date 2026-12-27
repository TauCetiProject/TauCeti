/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.UniversalValues.Injective
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Evaluation uniqueness at selected roots

Habiro's evaluation uniqueness theorem (`TauCeti.CycloCompletion.universalValues_injective`)
determines an element of `R[q]^S` by its universal values, its residues in the residue algebras
`R[q]/(Φ_m)`. This file evaluates at one selected root `ζ_m` of each `Φ_m` instead.

Let `ζ` be a root of `Φ_n` in a faithful `R`-algebra `K`, and let `F` be an integrally closed
domain that is a faithful `R`-algebra, for example a field containing `R`. If `Φ_n` is
irreducible over `F`, it divides every polynomial over `R` vanishing at `ζ`
(`Polynomial.Monic.dvd_of_aeval_eq_zero`), so evaluation at `ζ` is injective on `R[q]/(Φ_n)`
(`TauCeti.CycloCompletion.evalRoot_eq_zero_iff`). Hence the values at selected roots
determine the universal values, and **Habiro's Theorem 6.2** follows: over a ring algebraic over
`ℤ`, with `S` connected, if infinitely many orders `m` of `T ⊆ S` are adjacent to one order of `S`
and every `Φ_m`, `m ∈ T`, is irreducible over `F`, the values at the selected roots determine the
elements of `R[q]^S` (`TauCeti.CycloCompletion.pi_evalRoot_injective`). Over `ℤ` every `Φ_m` is
irreducible over `ℚ`, so the values at infinitely many roots of prime order determine an element of
the Habiro ring.

The irreducibility cannot be dropped from `TauCeti.CycloCompletion.evalRoot_eq_zero_iff`: over
`ℂ`, where `Φ_4 = (q - i)(q + i)`, evaluation at `i` kills the class of `q - i` modulo `Φ_4`, which
is not zero.

## Main results

* `TauCeti.CycloCompletion.evalRoot_eq_zero_iff`: at a root of `Φ_n`, if `Φ_n` is irreducible over
  an integrally closed domain containing `R`, a completed element vanishes exactly when its residue
  modulo `Φ_n` does.
* `TauCeti.CycloCompletion.pi_evalRoot_injective`: **Habiro's Theorem 6.2**, evaluation
  uniqueness at selected roots.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 6.2 and its proof, pp. 1140–1141.
-/

public section

open Polynomial

namespace TauCeti

open PolyFamilyLimit

namespace CycloCompletion

variable {R : Type*} [CommRing R] {S T : Set ℕ}

/-- Let `ζ` be a root of `Φ_n` in a faithful `R`-algebra `K`, and let `F` be an integrally closed
domain that is a faithful `R`-algebra, for example a field containing `R`. If `Φ_n` is irreducible
over `F`, a completed element vanishes at `ζ` exactly when its residue modulo `Φ_n` vanishes. -/
theorem evalRoot_eq_zero_iff {F K : Type*} [CommRing F] [IsDomain F] [IsIntegrallyClosed F]
    [Algebra R F] [FaithfulSMul R F] [Semiring K] [Algebra R K] [FaithfulSMul R K] {n : ℕ}
    (hn : n ∈ S) {ζ : K} (hζ : aeval ζ (cyclotomic n R) = 0) (hirr : Irreducible (cyclotomic n F))
    {x : CycloCompletion R S} :
    evalRoot hn ζ hζ x = 0 ↔
      proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩ : cycloIndex R S) x = 0 := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩ : cycloIndex R S) x)
  rw [evalRoot_eq_aeval_of_proj_eq_mk hn ζ hζ dvd_rfl hp.symm, ← hp, AdjoinRoot.mk_eq_zero]
  exact ⟨(cyclotomic.monic n R).dvd_of_aeval_eq_zero (F := F) (by rwa [map_cyclotomic]) hζ,
    fun ⟨q, hq⟩ ↦ by rw [hq, map_mul, hζ, zero_mul]⟩

/-- **Habiro's Theorem 6.2.** Let `R` be algebraic over `ℤ`, let `S` be connected over `R`, and let
`T ⊆ S` contain infinitely many orders adjacent to one order `n ∈ S`. Select a root `ζ_m` of `Φ_m`
for each `m ∈ T` in a faithful `R`-algebra `K`, and let `F` be an integrally closed domain that is
a faithful `R`-algebra, for example a field containing `R`. If every `Φ_m`, `m ∈ T`, is
irreducible over `F`, the values at the selected roots determine the elements of
`R[q]^S`. -/
theorem pi_evalRoot_injective [Algebra.IsAlgebraic ℤ R] {F K : Type*} [CommRing F] [IsDomain F]
    [IsIntegrallyClosed F] [Algebra R F] [FaithfulSMul R F] [Semiring K] [Algebra R K]
    [FaithfulSMul R K] (hS : IsCycloAdjConnected R S) (hTS : T ⊆ S) {n : ℕ} (hn : n ∈ S)
    (hadj : {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite) (ζ : T → K)
    (hζ : ∀ m : T, aeval (ζ m) (cyclotomic (m : ℕ) R) = 0)
    (hirr : ∀ m : T, Irreducible (cyclotomic (m : ℕ) F)) :
    Function.Injective (AlgHom.pi fun m : T ↦ evalRoot (hTS m.property) (ζ m) (hζ m)) := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R F).isDomain (algebraMap R F)
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦
    (injective_iff_map_eq_zero _).1 (universalValues_injective hS hTS hn hadj) x (funext fun m ↦ ?_)
  rw [universalValues_apply, Pi.zero_apply,
    ← evalRoot_eq_zero_iff (hTS m.property) (hζ m) (hirr m)]
  exact congrFun hx m

end CycloCompletion

end TauCeti
