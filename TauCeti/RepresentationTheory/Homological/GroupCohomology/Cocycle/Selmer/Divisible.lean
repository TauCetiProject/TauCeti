/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Length

/-!
# Divisible-coefficient lengths of cocycle Selmer modules

Let `G` be a compact topological space with multiplication, `O` a discrete valuation ring, `A` an
`O`-algebra, `ρ : G → A`, `X ⊆ G`, and `L ⊆ G →₀ A`. Combining the torsion property of Selmer
modules with torsion coefficients (`TauCeti.isTorsion_cocycleSelmerModule`) with
`IsDiscreteValuationRing.length_eq_length_torsionBy_of_lt_addVal` and the torsion-identification
lemma `TauCeti.length_cocycleSelmerModule_eq_length_torsionBy` shows that if an injective
`A`-linear map `f : V →ₗ[A] W` identifies `V` with the `a`-torsion of a torsion `O`-module `W` and
`Module.length O (cocycleSelmerModule O V ρ X L) < addVal O a`, then `a` annihilates the entire
Selmer module with coefficients in `W`, so the two Selmer modules have the same length
(`TauCeti.length_cocycleSelmerModule_eq_of_lt_addVal`). In particular, for `ρ : G → Matrix n n O`
and `a ≠ 0`, if the Selmer module with coefficients `(O ⧸ Ideal.span {a}) ^ n` has length strictly
less than `addVal O a`, then it has the same length as the divisible-coefficient Selmer module with
coefficients `(K ⧸ O) ^ n` (`TauCeti.length_cocycleSelmerModule_divisible_eq_quotient`).

## Main results

* `TauCeti.length_cocycleSelmerModule_eq_of_lt_addVal`: over a discrete valuation ring `O`, if `V`
  embeds as the `a`-torsion of a torsion `O`-module `W` and the `V`-Selmer module has length
  `< addVal O a`, then the `W`-Selmer module has the same length.
* `TauCeti.length_cocycleSelmerModule_divisible_eq_quotient`: specialization to
  `(O ⧸ Ideal.span {a}) ^ n` and `(K ⧸ O) ^ n` for a discrete valuation ring `O` with fraction
  field `K` and `a ≠ 0`.

## Provenance

Adapted from `New.Selmer.length_selmerModule_divisibleQuot_le` in
`src/New/Congruences/Selmer/Line.lean` of https://github.com/lsernau/grh-lean (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized
here to arbitrary compact spaces `G`, arbitrary torsion `O`-modules `V, W`,
`TauCeti.cocycleSelmerModule`, and upgraded to equality of lengths.
-/

public section

noncomputable section

open IsDiscreteValuationRing Module Submodule

namespace TauCeti

section Length

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [Mul G]
  {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {A : Type*} [Semiring A] [Algebra O A]
  {V : Type*} [AddCommGroup V] [Module O V] [Module A V] [IsScalarTower O A V]
  {W : Type*} [AddCommGroup W] [Module O W] [Module A W] [IsScalarTower O A W]

/-- Over a discrete valuation ring `O` on a compact space `G`, if an injective `A`-linear map
`f : V →ₗ[A] W` identifies `V` with the `a`-torsion of a torsion `O`-module `W` and
`Module.length O (cocycleSelmerModule O V ρ X L) < addVal O a`, then the Selmer module with
coefficients in `W` has the same length as that with coefficients in `V`. -/
theorem length_cocycleSelmerModule_eq_of_lt_addVal {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    {f : V →ₗ[A] W} (hf : Function.Injective f) {a : O}
    (hrange : LinearMap.range (f.restrictScalars O) = torsionBy O W a)
    (hW : Module.IsTorsion O W)
    (hlt : Module.length O (cocycleSelmerModule O V ρ X L) < addVal O a) :
    Module.length O (cocycleSelmerModule O W ρ X L) =
      Module.length O (cocycleSelmerModule O V ρ X L) := by
  have heq := length_cocycleSelmerModule_eq_length_torsionBy (ρ := ρ) (X := X) (L := L) hf hrange
  rw [heq] at hlt ⊢
  exact length_eq_length_torsionBy_of_lt_addVal (isTorsion_cocycleSelmerModule ρ X L hW) hlt

end Length

section Divisible

open scoped Matrix.Module

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [Mul G]
  {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Divisible-coefficient Selmer length from a modulo-`a` length bound.** Over a discrete
valuation ring `O` with fraction field `K` and a compact space `G`, if `a ≠ 0` and the cocycle
Selmer module with coefficients `(O ⧸ Ideal.span {a}) ^ n` has length strictly less than
`addVal O a`, then the divisible-coefficient Selmer module with coefficients `(K ⧸ O) ^ n` has the
same length. -/
theorem length_cocycleSelmerModule_divisible_eq_quotient
    (ρ : G → Matrix n n O) (X : Set G) (L : Set (G →₀ Matrix n n O)) {a : O} (ha : a ≠ 0)
    (hlt : Module.length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L) < addVal O a) :
    Module.length O
        (cocycleSelmerModule O (n → K ⧸ LinearMap.range (Algebra.linearMap O K)) ρ X L) =
      Module.length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L) := by
  have hW : Module.IsTorsion O (n → K ⧸ LinearMap.range (Algebra.linearMap O K)) := by
    refine Module.IsTorsion.pi fun _ v ↦ ?_
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨d, s, hs⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors O) r
    refine ⟨d, ?_⟩
    rw [← hr, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨s, by simpa [Submonoid.smul_def, Algebra.smul_def] using hs⟩
  exact length_cocycleSelmerModule_eq_of_lt_addVal
    (LinearMap.mapMatrixModule_injective (divQuotient_injective (K := K) ha))
    (range_restrictScalars_mapMatrixModule (range_divQuotient (K := K) ha)) hW hlt

end Divisible

end TauCeti

end
