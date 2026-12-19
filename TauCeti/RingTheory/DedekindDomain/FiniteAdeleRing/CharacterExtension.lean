/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Idele class characters from a local character

Let `R` be a Dedekind domain with fraction field `K`, `𝔸_{K,f}ˣ` its finite ideles, and `T` a set
of finite places such that the principal ideles `Kˣ` and the ideles `U^T` that are units off `T`
generate `𝔸_{K,f}ˣ` (such `T` exist for a finite class group, by
`IsDedekindDomain.FiniteAdeleRing.exists_finite_sIntegralUnits_sup_range_unitEmbedding_eq_top`).
A continuous character `ψ` of `𝔸_{K,f}ˣ` trivial on the principal ideles in `U^T` agrees on `U^T`
with a continuous character of `𝔸_{K,f}ˣ` trivial on `Kˣ`; for instance `ψ(a) = χ(a_v)`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.exists_continuous_ideleClassCharacter_eqOn_sIntegralUnits`:
  the idele class character agreeing with `ψ` on `U^T`.
* `IsDedekindDomain.FiniteAdeleRing.exists_continuous_ideleClassCharacter_of_local`: the case
  `ψ(a) = χ(a_v)`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.

## Provenance

`IsDedekindDomain.FiniteAdeleRing.exists_continuous_ideleClassCharacter_of_local` is adapted from
`New.Selmer.exists_ideleClassChar_of_local` in `grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean`
of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
restated for a Dedekind domain and generalized to a character `ψ` of the finite ideles.
-/

public section

open IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {T : Set (HeightOneSpectrum R)} {C : Type*} [Monoid C] [TopologicalSpace C]
  [ContinuousMul C]

/-- **Idele class characters agreeing with a character on `U^T`.** If the ideles that are units
off `T` and `Kˣ` generate the finite ideles, a continuous character `ψ` trivial on the principal
ideles in `U^T` agrees on `U^T` with a continuous character `θ` that is trivial on `Kˣ`. -/
theorem exists_continuous_ideleClassCharacter_eqOn_sIntegralUnits
    (hT : sIntegralUnits R K T ⊔ (unitEmbedding R K).range = ⊤)
    {ψ : (FiniteAdeleRing R K)ˣ →* C} (hψ : Continuous ψ)
    (hψT : ∀ x : Kˣ, unitEmbedding R K x ∈ sIntegralUnits R K T → ψ (unitEmbedding R K x) = 1) :
    ∃ θ : (FiniteAdeleRing R K)ˣ →* C, Continuous θ ∧
      (∀ x : Kˣ, θ (unitEmbedding R K x) = 1) ∧ ∀ a ∈ sIntegralUnits R K T, θ a = ψ a := by
  obtain ⟨θ, ⟨hθ, hθK⟩, -⟩ := MonoidHom.existsUnique_extend_of_sup_eq_top
    (ψ.comp (sIntegralUnits R K T).subtype) hT (by rintro ⟨-, ha⟩ ⟨x, rfl⟩; exact hψT x ha)
  have hθT (a : (FiniteAdeleRing R K)ˣ) (ha : a ∈ sIntegralUnits R K T) : θ a = ψ a :=
    DFunLike.congr_fun hθ ⟨a, ha⟩
  -- `θ = ψ` on the open subgroup `U^T`, so `θ` is continuous at `1`
  have hcont : ContinuousOn θ (sIntegralUnits R K T : Set (FiniteAdeleRing R K)ˣ) :=
    hψ.continuousOn.congr fun a ha ↦ hθT a ha
  refine ⟨θ, continuous_of_continuousAt_one θ (hcont.continuousAt
    ((TauCeti.isOpen_sIntegralUnits R K T).mem_nhds (one_mem _))), fun x ↦ hθK ⟨x, rfl⟩, hθT⟩

/-- **Idele class characters from a local character.** Under the hypothesis of
`exists_continuous_ideleClassCharacter_eqOn_sIntegralUnits`, a continuous character `χ` of `K_vˣ`
trivial on the `x ∈ Kˣ` whose principal idele is a unit off `T` gives a continuous character `θ`
trivial on `Kˣ` with `θ a = χ (a_v)` for every idele `a` that is a unit off `T`. -/
theorem exists_continuous_ideleClassCharacter_of_local
    (hT : sIntegralUnits R K T ⊔ (unitEmbedding R K).range = ⊤) {v : HeightOneSpectrum R}
    {χ : (v.adicCompletion K)ˣ →* C} (hχ : Continuous χ)
    (hχT : ∀ x : Kˣ, unitEmbedding R K x ∈ sIntegralUnits R K T →
      χ (unitsProj K v (unitEmbedding R K x)) = 1) :
    ∃ θ : (FiniteAdeleRing R K)ˣ →* C, Continuous θ ∧
      (∀ x : Kˣ, θ (unitEmbedding R K x) = 1) ∧
      ∀ a ∈ sIntegralUnits R K T, θ a = χ (unitsProj K v a) :=
  exists_continuous_ideleClassCharacter_eqOn_sIntegralUnits (ψ := χ.comp (unitsProj K v)) hT
    (hχ.comp (continuous_unitsProj (K := K) v)) hχT

end IsDedekindDomain.FiniteAdeleRing
