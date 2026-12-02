/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Basic
public import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Evaluation of connections on derivations

Contracting the one-forms of a Kähler-valued connection against a derivation gives the
covariant derivative on the module. `TauCeti.ModuleConnection.evalDerivation` is linear in
the derivation over the algebra and linear in the section over the base. Its Leibniz rule
identifies the correction term for multiplying a section by a scalar.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, (1.0.4) and (1.1.0).
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open scoped TensorProduct

namespace TauCeti.ModuleConnection

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- The covariant derivative along an `R`-derivation of `A`, linear over `A` in the derivation. -/
noncomputable def evalDerivation (c : ModuleConnection (KaehlerDifferential.D R A) M) :
    Derivation R A A →ₗ[A] Module.End R M :=
  c.toLinearMap.lcomp A M ∘ₗ
    LinearMap.restrictScalarsₗ R A _ _ A ∘ₗ
    LinearMap.llcomp A _ _ _ (TensorProduct.rid A M).toLinearMap ∘ₗ
    LinearMap.lTensorHom M ∘ₗ (KaehlerDifferential.linearMapEquivDerivation R A).symm.toLinearMap

/-- Evaluating a connection contracts its one-form factor with the lift of the derivation. -/
theorem evalDerivation_apply (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (D : Derivation R A A) (m : M) :
    c.evalDerivation D m = TensorProduct.rid A M (D.liftKaehlerDifferential.lTensor M (c m)) := by
  simp only [evalDerivation, LinearMap.comp_apply, LinearMap.lcomp_apply, toLinearMap_apply,
    LinearMap.restrictScalarsₗ_apply, LinearMap.restrictScalars_apply, LinearMap.llcomp_apply,
    LinearMap.coe_lTensorHom, LinearEquiv.coe_toLinearMap,
    KaehlerDifferential.linearMapEquivDerivation_symm_apply]

/-- The covariant derivative differentiates both the scalar and the section in a scalar product. -/
@[simp]
theorem evalDerivation_leibniz (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (D : Derivation R A A) (a : A) (m : M) :
    c.evalDerivation D (a • m) = a • c.evalDerivation D m + D a • m := by
  simp [evalDerivation_apply, Derivation.liftKaehlerDifferential_comp_D]

/-- Every covariant derivative vanishes on a section whose connection is zero. -/
theorem evalDerivation_apply_eq_zero_of_apply_eq_zero
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A)
    {m : M} (hm : c m = 0) : c.evalDerivation D m = 0 := by
  simp [evalDerivation_apply, hm]

/-- On the scalar module with its canonical connection, evaluation recovers the derivation. -/
@[simp]
theorem evalDerivation_moduleConnection (D : Derivation R A A) :
    (KaehlerDifferential.D R A).moduleConnection.evalDerivation D = D.toLinearMap := by
  ext a
  simp [evalDerivation_apply, Derivation.liftKaehlerDifferential_comp_D]

variable [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- A horizontal linear map intertwines the covariant derivatives along each derivation. -/
theorem IsHorizontal.evalDerivation
    {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (D : Derivation R A A) (m : M) :
    c'.evalDerivation D (f m) = f (c.evalDerivation D m) := by
  rw [evalDerivation_apply, evalDerivation_apply, (isHorizontal_iff c c' f).mp hf m]
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  exact LinearMap.rid_rTensor_apply f _

end TauCeti.ModuleConnection
