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

A basis of the Kähler differentials determines a connection through its covariant
derivatives along the dual derivations. In particular these covariant derivatives suffice to
test whether a section is horizontal, as needed for Cartier descent.
-/

public section

open scoped TensorProduct KaehlerDifferential

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- A section is horizontal precisely when its covariant derivatives along the dual derivations
of a basis of Kähler differentials all vanish. -/
theorem apply_eq_zero_iff_evalDerivation_dualDerivation
    (c : ModuleConnection (KaehlerDifferential.D R A) M) {ι : Type*}
    (b : Module.Basis ι A Ω[A⁄R]) (m : M) :
    c m = 0 ↔ ∀ i, c.evalDerivation (b.dualDerivation i) m = 0 := by
  refine ⟨fun h i ↦ c.evalDerivation_apply_eq_zero_of_apply_eq_zero _ h, fun h ↦ ?_⟩
  have he (i : ι) : (b.dualDerivation i).liftKaehlerDifferential = b.coord i := by
    have hd : KaehlerDifferential.linearMapEquivDerivation R A (b.coord i) =
        b.dualDerivation i := by
      ext a
      simp [Module.Basis.coord_apply]
    rw [← KaehlerDifferential.linearMapEquivDerivation_symm_apply, ← hd,
      LinearEquiv.symm_apply_apply]
  have hz (i : ι) : LinearMap.tensorComponent (b.coord i) (c m) = 0 := by
    simpa only [evalDerivation_eq_contract, contract_apply, he] using h i
  classical
  apply (TensorProduct.equivFinsuppOfBasisRight b (M := M)).injective
  ext i
  simp [TensorProduct.equivFinsuppOfBasisRight_apply_eq_tensorComponent, hz]

end TauCeti.ModuleConnection
