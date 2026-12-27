/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Evaluation
public import TauCeti.RingTheory.Kaehler.DualDerivation
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Connections in coordinates

Contraction against the coordinate functionals of a basis tests whether a section is
horizontal. For Kähler differentials, these contractions are the covariant derivatives along
the dual derivations, which give the horizontality test used in Cartier descent.
-/

public section

open scoped TensorProduct KaehlerDifferential

namespace TauCeti.ModuleConnection

/-- A section is horizontal precisely when its contractions against the coordinate
functionals of a basis of the differential module all vanish. -/
theorem apply_eq_zero_iff_contract_coord {R A Ω M : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid Ω] [Module R Ω] [Module A Ω] {d : Derivation R A Ω}
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    (c : ModuleConnection d M) {ι : Type*} (b : Module.Basis ι A Ω) (m : M) :
    c m = 0 ↔ ∀ i, c.contract (b.coord i) m = 0 := by
  refine ⟨fun h i ↦ c.contract_apply_eq_zero_of_apply_eq_zero _ h, fun h ↦ ?_⟩
  classical
  apply (TensorProduct.equivFinsuppOfBasisRight b (M := M)).injective
  ext i
  simp [TensorProduct.equivFinsuppOfBasisRight_apply_eq_tensorComponent, ← contract_apply, h]

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- A section is horizontal precisely when its covariant derivatives along the dual derivations
of a basis of Kähler differentials all vanish. -/
theorem apply_eq_zero_iff_evalDerivation_dualDerivation
    (c : ModuleConnection (KaehlerDifferential.D R A) M) {ι : Type*}
    (b : Module.Basis ι A Ω[A⁄R]) (m : M) :
    c m = 0 ↔ ∀ i, c.evalDerivation (b.dualDerivation i) m = 0 := by
  simpa only [evalDerivation_eq_contract, b.liftKaehlerDifferential_dualDerivation] using
    c.apply_eq_zero_iff_contract_coord b m

end TauCeti.ModuleConnection
