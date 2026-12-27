/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.RingTheory.DedekindDomain.SInteger.Power

/-!
# Elements with an everywhere integral unit as a power

Let `R` be a Dedekind domain with fraction field `K`. A unit of `R` is an element of `Kˣ` whose
principal finite idele is a unit of the local integers at every place
(`IsDedekindDomain.FiniteAdeleRing.comap_unitEmbedding_integralUnits`). This file shows that it is
enough to know this for one power with nonzero exponent.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.exists_map_algebraMap_eq_of_unitEmbedding_pow_mem`: an element
  of `Kˣ` is a unit of `R` if a power of its principal finite idele with nonzero exponent is a local
  unit at every place.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An element of `Kˣ` is the image of a unit of `R` if a power of its principal finite idele with
nonzero exponent is a unit of the local integers at every place. -/
theorem exists_map_algebraMap_eq_of_unitEmbedding_pow_mem {x : Kˣ} {m : ℕ} (hm : m ≠ 0)
    (hx : unitEmbedding R K x ^ m ∈ integralUnits R K) :
    ∃ u : Rˣ, Units.map (algebraMap R K : R →* K) u = x := by
  rw [← map_pow, ← Subgroup.mem_comap, comap_unitEmbedding_integralUnits] at hx
  obtain ⟨u, hu⟩ := hx
  obtain ⟨e, he⟩ := (Set.mem_unit_empty_iff K).1 <| (Set.pow_mem_unit_iff _ K hm).1 <|
    (Set.mem_unit_empty_iff K).2 ⟨u, by simpa using congrArg Units.val hu⟩
  exact ⟨e, Units.ext he⟩

end IsDedekindDomain.FiniteAdeleRing
