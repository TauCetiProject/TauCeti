/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles

/-!
# Vectors of finite adeles that become `S`-integral after scaling

Let `R` be a Dedekind domain with fraction field `K`, let `δ ∈ R` and let `S` be a set of
places of `R`. A vector `x` of `𝔸_fⁱ` is *`δ`-integral outside `S`* if every coordinate of `δ x`
is integral at every place outside `S`. These vectors form an additive subgroup of `𝔸_fⁱ` that
contains the integral vectors `Ôⁱ`. For a prime `p` and `S` the places not above `p`, these are
the vectors that are `δ`-integral above `p`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.integralAfter R K ι δ S`: the additive subgroup of
  `ι → FiniteAdeleRing R K` of the vectors `x` with `δ x` integral outside `S`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_integralAfter`: membership is `S`-integrality of every
  coordinate of `δ x`.
* `IsDedekindDomain.FiniteAdeleRing.piIntegralAdeles_le_integralAfter`: `Ôⁱ` is contained in
  every `integralAfter R K ι δ S`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean` (`New.Parameters.integralAfter`) and
`grh/src/New/Derivatives/Vacuum/JetIntegrality.lean` (`New.Parameters.integralAfter.stdLattice_le`),
generalized from the cyclotomic fields there to any Dedekind domain and any set of places.
-/

public section

noncomputable section

namespace IsDedekindDomain.FiniteAdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (ι : Type*)

/-- The vectors `x` of `𝔸_fⁱ` that are **`δ`-integral outside `S`**: every coordinate of `δ x`
is integral at every place outside `S`. -/
def integralAfter (δ : R) (S : Set (HeightOneSpectrum R)) :
    AddSubgroup (ι → FiniteAdeleRing R K) :=
  (AddSubgroup.pi Set.univ fun _ ↦ (sIntegralAdeles R K S).toSubring.toAddSubgroup).comap
    ((AddMonoidHom.mulLeft (algebraMap R (FiniteAdeleRing R K) δ)).compLeft ι)

variable {R K ι}

/-- `integralAfter R K ι δ S` is the preimage under multiplication by `δ` of the vectors whose
coordinates are all integral outside `S`. -/
theorem integralAfter_def (δ : R) (S : Set (HeightOneSpectrum R)) :
    integralAfter R K ι δ S =
      (AddSubgroup.pi Set.univ fun _ ↦ (sIntegralAdeles R K S).toSubring.toAddSubgroup).comap
        ((AddMonoidHom.mulLeft (algebraMap R (FiniteAdeleRing R K) δ)).compLeft ι) :=
  (rfl)

/-- A vector is `δ`-integral outside `S` exactly when every coordinate of `δ x` is integral
outside `S`. -/
@[simp]
theorem mem_integralAfter {δ : R} {S : Set (HeightOneSpectrum R)} {x : ι → FiniteAdeleRing R K} :
    x ∈ integralAfter R K ι δ S ↔
      ∀ i, algebraMap R (FiniteAdeleRing R K) δ * x i ∈ sIntegralAdeles R K S := by
  simp only [integralAfter_def, AddSubgroup.mem_comap, AddSubgroup.mem_pi, Set.mem_univ,
    forall_const, AddMonoidHom.compLeft_apply, Function.comp_apply, AddMonoidHom.coe_mulLeft,
    Subring.mem_toAddSubgroup, Subalgebra.mem_toSubring]

variable (R K ι) in
/-- Every integral vector is `δ`-integral outside `S`: `Ôⁱ ≤ integralAfter R K ι δ S`. -/
theorem piIntegralAdeles_le_integralAfter (δ : R) (S : Set (HeightOneSpectrum R)) :
    piIntegralAdeles R K ι ≤ integralAfter R K ι δ S := fun x hx ↦ by
  refine mem_integralAfter.2 fun i ↦ mul_mem (Subalgebra.algebraMap_mem _ δ) ?_
  exact sIntegralAdeles_mono R K (Set.empty_subset S)
    (by rw [sIntegralAdeles_empty]; exact mem_piIntegralAdeles.1 hx i)

end IsDedekindDomain.FiniteAdeleRing
