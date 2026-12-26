/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# The norm valuation in an extension of nonarchimedean normed fields

Let `L/K` be an extension of ultrametric normed fields, that is, `L` is a normed `K`-algebra. The
norm of `L` restricts to the norm of `K`, so the valuation `NormedField.valuation` of `L` extends
that of `K`. Through Mathlib's API for `Valuation.HasExtension` this gives the local homomorphism
of valuation rings `𝒪_K → 𝒪_L` and the extension of residue fields.

## Main results

* `NormedField.comap_algebraMap_valuation`: the valuation of `L` restricts to that of `K`.
* `NormedField.hasExtension_valuation`: the valuation of `L` extends that of `K`.
-/

public section

namespace NormedField

variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L] [IsUltrametricDist L]
  [NormedAlgebra K L]

/-- The norm valuation of a normed field extension `L/K` restricts to the norm valuation of `K`. -/
@[simp]
theorem comap_algebraMap_valuation :
    (valuation (K := L)).comap (algebraMap K L) = valuation (K := K) :=
  Valuation.ext fun x ↦ by
    rw [Valuation.comap_apply, valuation_apply, valuation_apply, nnNorm_algebraMap']

/-- The norm valuation of a normed field extension `L/K` extends the norm valuation of `K`. -/
instance hasExtension_valuation :
    (valuation (K := K)).HasExtension (valuation (K := L)) where
  val_isEquiv_comap := by rw [comap_algebraMap_valuation]; exact .refl

end NormedField
