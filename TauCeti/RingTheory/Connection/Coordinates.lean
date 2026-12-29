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
horizontal, whether two connections coincide, and whether a linear map is horizontal. For Kähler
differentials, these contractions are the covariant derivatives along the dual derivations, which
give the horizontality tests used in Cartier descent.

## Main results

* `TauCeti.ModuleConnection.apply_eq_zero_iff_contract_coord`,
  `TauCeti.ModuleConnection.apply_eq_zero_iff_evalDerivation_dualDerivation`: horizontal section
  tests in coordinates.
* `TauCeti.ModuleConnection.eq_iff_contract_coord`,
  `TauCeti.ModuleConnection.eq_iff_evalDerivation_dualDerivation`: equality of connections in
  coordinates.
* `TauCeti.ModuleConnection.isHorizontal_iff_contract_coord`,
  `TauCeti.ModuleConnection.isHorizontal_iff_evalDerivation_dualDerivation`: horizontality of linear
  maps in coordinates.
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

/-- Two connections on `M` are equal precisely when their contractions against the coordinate
functionals of a basis of `Ω` agree. -/
theorem eq_iff_contract_coord {R A Ω M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid Ω] [Module R Ω] [Module A Ω] {d : Derivation R A Ω}
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    (c₁ c₂ : ModuleConnection d M) {ι : Type*} (b : Module.Basis ι A Ω) :
    c₁ = c₂ ↔ ∀ i, c₁.contract (b.coord i) = c₂.contract (b.coord i) := by
  refine ⟨fun h i ↦ h ▸ rfl, fun h ↦ ModuleConnection.ext fun m ↦ ?_⟩
  classical
  apply (TensorProduct.equivFinsuppOfBasisRight b (M := M)).injective
  ext i
  simp only [TensorProduct.equivFinsuppOfBasisRight_apply_eq_tensorComponent, ← contract_apply]
  exact congrArg (fun f ↦ f m) (h i)

/-- A linear map `f : M →ₗ[A] N` is horizontal precisely when it commutes with contraction against
the coordinate functionals of a basis of `Ω`. -/
theorem isHorizontal_iff_contract_coord {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid Ω] [Module R Ω] [Module A Ω] {d : Derivation R A Ω}
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]
    (c : ModuleConnection d M) (c' : ModuleConnection d N) (f : M →ₗ[A] N)
    {ι : Type*} (b : Module.Basis ι A Ω) :
    c.IsHorizontal c' f ↔ ∀ i m, c'.contract (b.coord i) (f m) = f (c.contract (b.coord i) m) := by
  refine ⟨fun hf i m ↦ hf.contract (b.coord i) m, fun h ↦ (isHorizontal_iff ..).mpr fun m ↦ ?_⟩
  classical
  apply (TensorProduct.equivFinsuppOfBasisRight b (M := N)).injective
  ext i
  simp only [TensorProduct.equivFinsuppOfBasisRight_apply_eq_tensorComponent, ← contract_apply,
    LinearMap.rTensor, LinearMap.tensorComponent_map, LinearMap.comp_id]
  exact h i m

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

/-- Two Kähler-valued connections on `M` are equal precisely when their covariant derivatives along
the dual derivations of a basis of `Ω[A⁄R]` agree. -/
theorem eq_iff_evalDerivation_dualDerivation
    (c₁ c₂ : ModuleConnection (KaehlerDifferential.D R A) M) {ι : Type*}
    (b : Module.Basis ι A Ω[A⁄R]) :
    c₁ = c₂ ↔ ∀ i, c₁.evalDerivation (b.dualDerivation i) =
      c₂.evalDerivation (b.dualDerivation i) := by
  simpa only [evalDerivation_eq_contract, b.liftKaehlerDifferential_dualDerivation] using
    c₁.eq_iff_contract_coord c₂ b

/-- A linear map `f : M →ₗ[A] N` is horizontal for Kähler-valued connections precisely when it
commutes with the covariant derivatives along the dual derivations of a basis of `Ω[A⁄R]`. -/
theorem isHorizontal_iff_evalDerivation_dualDerivation {N : Type*} [AddCommMonoid N] [Module A N]
    [Module R N] [IsScalarTower R A N]
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (f : M →ₗ[A] N)
    {ι : Type*} (b : Module.Basis ι A Ω[A⁄R]) :
    c.IsHorizontal c' f ↔ ∀ i m,
      c'.evalDerivation (b.dualDerivation i) (f m) =
        f (c.evalDerivation (b.dualDerivation i) m) := by
  simpa only [evalDerivation_eq_contract, b.liftKaehlerDifferential_dualDerivation] using
    c.isHorizontal_iff_contract_coord c' f b

end TauCeti.ModuleConnection
