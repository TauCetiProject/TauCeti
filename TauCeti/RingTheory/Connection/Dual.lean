/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat
import Mathlib.LinearAlgebra.Contraction

/-!
# Dual connection on finite projective modules

For a derivation `d : Derivation R A Ω` and a connection `c : ModuleConnection d M` on a finite
projective `A`-module `M`, the **dual connection** `c.dual : ModuleConnection d (Module.Dual A M)`
is constructed via `dualTensorHomEquiv A M Ω : Module.Dual A M ⊗[A] Ω ≃ₗ[A] (M →ₗ[A] Ω)` from the
`A`-linear map `f ↦ (m ↦ d (f m) - (lid A Ω) (rTensor Ω f (c m)))`.

For any `φ : Ω →ₗ[A] A`, contraction satisfies
`c.dual.contract φ f m = φ (d (f m)) - f (c.contract φ m)`.
Specializing to `d = KaehlerDifferential.D R A` and `φ = D.liftKaehlerDifferential` yields Katz's
duality identity ([Kat72, (6.0.0.2)]):
`f (c.evalDerivation D m) + c.dual.evalDerivation D f m = D (f m)`,
and implies that the dual of a flat connection is flat.

## Main definitions

* `TauCeti.ModuleConnection.dual`: the dual connection on `Module.Dual A M` when `M` is finite
  projective over `A`.

## Main results

* `TauCeti.ModuleConnection.dualTensorHomEquiv_dual`: characterizes `c.dual` under
  `dualTensorHomEquiv A M Ω`.
* `TauCeti.ModuleConnection.contract_dual_apply`: contraction formula for `c.dual` with any
  `φ : Ω →ₗ[A] A`.
* `TauCeti.ModuleConnection.evalDerivation_dual_apply`,
  `TauCeti.ModuleConnection.add_evalDerivation_dual_apply`: Katz's dual covariant derivative law
  `f (∇_D m) + (∇^∨_D f) m = D (f m)` ([Kat72, (6.0.0.2)]).
* `TauCeti.ModuleConnection.IsFlat.dual`: the dual of a flat connection is flat.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (6.0.0.2).
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section DualDef

variable {R A Ω M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommGroup M] [Module A M]

private def dualHom {d : Derivation R A Ω} (c : ModuleConnection d M) (f : Module.Dual A M) :
    M →ₗ[A] Ω where
  toFun m := d (f m) - TensorProduct.lid A Ω (LinearMap.rTensor Ω f (c m))
  map_add' m₁ m₂ := by
    simp only [map_add]
    abel
  map_smul' a m := by
    simp only [RingHom.id_apply, map_smul, smul_eq_mul, d.leibniz, c.leibniz, map_add,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_sub]
    abel

/-- The **dual connection** `c.dual` on `Module.Dual A M` for a finite projective `A`-module `M`,
characterized by
`dualTensorHomEquiv A M Ω (c.dual f) m = d (f m) - (lid A Ω) (rTensor Ω f (c m))`. -/
noncomputable def dual [Module.Projective A M] [Module.Finite A M] {d : Derivation R A Ω}
    (c : ModuleConnection d M) : ModuleConnection d (Module.Dual A M) where
  toFun f := (dualTensorHomEquiv A M Ω).symm (dualHom c f)
  map_zero' := by
    have h0 : dualHom c (0 : Module.Dual A M) = 0 := by
      ext m
      simp [dualHom]
    rw [h0, map_zero]
  map_add' f₁ f₂ := by
    rw [← map_add]
    congr 1
    ext m
    simp only [dualHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      LinearMap.rTensor_add]
    abel
  leibniz' a f := by
    apply (dualTensorHomEquiv A M Ω).injective
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearEquiv.apply_symm_apply, map_add,
      map_smul]
    ext m
    have hdt : dualTensorHomEquiv A M Ω (f ⊗ₜ[A] d a) m = f m • d a := by simp
    simp only [dualHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.smul_apply, hdt, smul_eq_mul, d.leibniz, LinearMap.rTensor_smul, map_smul,
      smul_sub]
    abel

/-- Characterization of `c.dual` under `dualTensorHomEquiv A M Ω`. -/
@[simp]
theorem dualTensorHomEquiv_dual [Module.Projective A M] [Module.Finite A M] {d : Derivation R A Ω}
    (c : ModuleConnection d M) (f : Module.Dual A M) (m : M) :
    dualTensorHomEquiv A M Ω (c.dual f) m =
      d (f m) - TensorProduct.lid A Ω (LinearMap.rTensor Ω f (c m)) := by
  change dualTensorHomEquiv A M Ω ((dualTensorHomEquiv A M Ω).symm (dualHom c f)) m = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Contraction of the dual connection with any `φ : Ω →ₗ[A] A`:
`c.dual.contract φ f m = φ (d (f m)) - f (c.contract φ m)`. -/
@[simp]
theorem contract_dual_apply [Module.Projective A M] [Module.Finite A M]
    [Module R M] [IsScalarTower R A M] {d : Derivation R A Ω}
    (c : ModuleConnection d M) (φ : Ω →ₗ[A] A) (f : Module.Dual A M) (m : M) :
    c.dual.contract φ f m = φ (d (f m)) - f (c.contract φ m) := by
  have hlink : ∀ t : Module.Dual A M ⊗[A] Ω,
      LinearMap.tensorComponent φ t m = φ (dualTensorHomEquiv A M Ω t m) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul g ω => simp [smul_eq_mul, mul_comm]
    | add u v ihu ihv => simp only [map_add, LinearMap.add_apply, ihu, ihv]
  have hright : ∀ u : M ⊗[A] Ω,
      φ (TensorProduct.lid A Ω (LinearMap.rTensor Ω f u)) = f (LinearMap.tensorComponent φ u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul m' ω => simp [smul_eq_mul, mul_comm]
    | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  rw [contract_apply, contract_apply, hlink, dualTensorHomEquiv_dual, map_sub, hright]

end DualDef

section DualEval

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Explicit evaluation of the dual covariant derivative:
`(c.dual.evalDerivation D f) m = D (f m) - f (c.evalDerivation D m)`. -/
@[simp]
theorem evalDerivation_dual_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A)
    (f : Module.Dual A M) (m : M) :
    c.dual.evalDerivation D f m = D (f m) - f (c.evalDerivation D m) := by
  simp [evalDerivation_eq_contract]

/-- **Katz's dual covariant derivative law** ([Kat72, (6.0.0.2)]):
`f (∇_D m) + (∇^∨_D f) m = D (f m)`. -/
theorem add_evalDerivation_dual_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A)
    (f : Module.Dual A M) (m : M) :
    f (c.evalDerivation D m) + c.dual.evalDerivation D f m = D (f m) := by
  rw [evalDerivation_dual_apply, add_sub_cancel]

/-- The dual of a flat connection is flat. -/
theorem IsFlat.dual [Module.Projective A M] [Module.Finite A M]
    {c : ModuleConnection (KaehlerDifferential.D R A) M} (hc : c.IsFlat) :
    c.dual.IsFlat := by
  rw [isFlat_iff]
  intro D E
  refine LinearMap.ext fun f ↦ LinearMap.ext fun m ↦ ?_
  have hm := LinearMap.congr_fun (hc.evalDerivation_lie D E) m
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp] at hm ⊢
  simp only [evalDerivation_dual_apply, Derivation.commutator_apply, hm, map_sub]
  abel

end DualEval

end TauCeti.ModuleConnection
