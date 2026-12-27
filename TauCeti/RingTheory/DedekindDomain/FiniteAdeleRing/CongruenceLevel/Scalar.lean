/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Scalar

/-!
# Scalar matrices in the level `K₀(N)`

The level `K₀(N)` of `GL₂(𝔸_f)` contains the scalar matrices of all everywhere-integral units
`Ô^×`. So the centre of `GL₂(Ô)` acts on functions of level `K₀(N)` through a character of the
level.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.map_scalar_integralUnits_le_level0`: `Ô^× · 1 ≤ K₀(N)`.
-/

public section

open Matrix TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- `K₀(N)` contains the scalar matrices of the everywhere-integral units `Ô^×`. -/
theorem map_scalar_integralUnits_le_level0 (N : Ideal R) :
    (integralUnits R K).map (GeneralLinearGroup.scalar (Fin 2)) ≤ level0 K N := by
  rw [← range_units_map_val_eq_integralUnits, level0_def]
  rintro _ ⟨_, ⟨ε, rfl⟩, rfl⟩
  exact ⟨GeneralLinearGroup.scalar (Fin 2) ε, GL2K0.scalar_mem _ ε, by
    rw [integralGL_def, GeneralLinearGroup.map_scalar]⟩

end IsDedekindDomain.FiniteAdeleRing
