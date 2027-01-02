/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Units.BaseChange
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.RightTranslation
import TauCeti.Algebra.Algebra.Units.Hom

/-!
# Right translation on the units of a base change with a central character

Let `D` be a nonzero algebra over a commutative ring `K`, free as a module, let `R` be a commutative
`K`-algebra with `K → R` injective, and let `A` be the base change of `D` to `R`. A unitary
character `ω` of `Rˣ` that is trivial on `Kˣ` extends to the unitary character `d z ↦ ω z` of the
group `Dˣ Rˣ` of products of a unit of `D` and a scalar unit over `R`. This file shows that scalar
units act through `ω`, by right translation, on the space `TauCeti.EquivariantL2` of functions on
`Aˣ` that transform under this character and are square integrable on `Dˣ Rˣ \ Aˣ`. The functions
that represent its elements are described in
`TauCeti/MeasureTheory/Function/EquivariantL2/BaseChange.lean`. For matrix algebras this is
`TauCeti.EquivariantL2.rightTranslation_scalar`.

The main case is that of a division algebra `D` over a number field `K`, with adele ring `R`.

## Main results

* `TauCeti.EquivariantL2.rightTranslation_unitsMap_algebraMap`: scalar units act through `ω`.
-/

public section

open MeasureTheory MulAction

namespace TauCeti

variable {𝕜 K R D A E : Type*} [RCLike 𝕜] [CommRing K] [CommRing R] [Algebra K R]
  [FaithfulSMul K R] [Ring D] [Algebra K D] [Module.Free K D] [Nontrivial D] [Ring A]
  [Algebra R A] [Algebra K A] [IsScalarTower K R A]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [MeasurableSpace Aˣ] {f : D →ₐ[K] A}
  (hf : IsBaseChange R f.toLinearMap) {ω : Rˣ →* unitary 𝕜}
  (hω : ∀ x : Kˣ, ω (Units.map (algebraMap K R : K →* R) x) = 1)
  {ρ : Measure (orbitRel.Quotient
    ↥((Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) Aˣ)}

/-- **The central character**: a scalar unit `z` over `R` acts by right translation on the space of
square integrable functions with character `d z ↦ ω z` as the scalar `ω z`. -/
@[simp]
theorem EquivariantL2.rightTranslation_unitsMap_algebraMap [MeasurableMul Aˣ]
    [SMulInvariantMeasure Aˣᵐᵒᵖ (orbitRel.Quotient
      ↥((Units.map (f : D →* A)).range ⊔ (Units.map (algebraMap R A : R →* A)).range) Aˣ) ρ]
    (z : Rˣ) (u : EquivariantL2 (hf.unitsMulScalarsCharacter ω hω) ρ E) :
    rightTranslation Aˣ E (hf.unitsMulScalarsCharacter ω hω) ρ
      (Units.map (algebraMap R A : R →* A) z) u = (ω z : 𝕜) • u := by
  have hz : Units.map (algebraMap R A : R →* A) z ∈
    (Units.map (algebraMap R A : R →* A)).range := ⟨z, rfl⟩
  simpa only [IsBaseChange.unitsMulScalarsCharacter_algebraMap] using
    rightTranslation_apply_of_mem_center (ω := hf.unitsMulScalarsCharacter ω hω)
      ⟨_, Subgroup.mem_sup_right hz⟩ (Subgroup.range_unitsMap_algebraMap_le_center R A hz) u

end TauCeti
