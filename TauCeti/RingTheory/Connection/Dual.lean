/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat
import TauCeti.LinearAlgebra.Contraction

/-!
# Dual connection on finite projective modules

For a derivation `d : Derivation R A Ω` and a connection `c : ModuleConnection d M` on a finite
projective `A`-module `M`, the **dual connection** `c.dual : ModuleConnection d (Module.Dual A M)`
is constructed via `dualTensorHomEquiv A M Ω : Module.Dual A M ⊗[A] Ω ≃ₗ[A] (M →ₗ[A] Ω)` using,
for each fixed `f`, the `A`-linear map `m ↦ d (f m) - (lid A Ω) (rTensor Ω f (c m))`.

For any `φ : Ω →ₗ[A] A`, contraction satisfies
`c.dual.contract φ f m = φ (d (f m)) - f (c.contract φ m)`.
Specializing to `d = KaehlerDifferential.D R A` and `φ = D.liftKaehlerDifferential` yields Katz's
duality identity ([Kat72, (6.0.0.2)]):
`f (c.evalDerivation D m) + c.dual.evalDerivation D f m = D (f m)`,
its iterated Leibniz formula `iterate_apply_dual`, and flatness of the dual connection when `c` is
flat.

## Main definitions

* `TauCeti.ModuleConnection.dual`: the dual connection on `Module.Dual A M` when `M` is finite
  projective over `A`.

## Main results

* `TauCeti.ModuleConnection.dualTensorHomEquiv_dual`: characterizes `c.dual` under
  `dualTensorHomEquiv A M Ω`.
* `TauCeti.ModuleConnection.isHorizontal_moduleConnection_iff`: a linear functional is horizontal
  into `d.moduleConnection` iff it is a horizontal section of `c.dual`.
* `TauCeti.ModuleConnection.IsHorizontal.dualMap`: dualizing a horizontal map gives a horizontal
  map between the dual connections.
* `TauCeti.ModuleConnection.contract_dual_apply`: contraction formula for `c.dual` with any
  `φ : Ω →ₗ[A] A`.
* `TauCeti.ModuleConnection.evalDerivation_dual_apply`,
  `TauCeti.ModuleConnection.add_evalDerivation_dual_apply`: Katz's dual covariant derivative law
  `f (∇_D m) + (∇^∨_D f) m = D (f m)` ([Kat72, (6.0.0.2)]).
* `TauCeti.ModuleConnection.IsFlat.dual`: the dual of a flat connection is flat.
* `TauCeti.ModuleConnection.iterate_apply_dual`: iterated Leibniz formula for `D^[k] (f m)`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (6.0.0.2).
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section DualDef

variable {R A Ω M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommMonoid M] [Module A M]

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
  toAddMonoidHom :=
    (dualTensorHomEquiv A M Ω).symm.toLinearMap.toAddMonoidHom.comp
      (AddMonoidHom.mk' (dualHom c) fun f₁ f₂ ↦ by
        ext m
        simp only [dualHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          LinearMap.rTensor_add]
        abel)
  leibniz' a f := by
    apply (dualTensorHomEquiv A M Ω).injective
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
      AddMonoidHom.mk'_apply, LinearEquiv.apply_symm_apply, map_add, map_smul]
    ext m
    simp only [dualHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.smul_apply, dualTensorHomEquiv_tmul, smul_eq_mul, d.leibniz,
      LinearMap.rTensor_smul, map_smul, smul_sub]
    abel

/-- Characterization of `c.dual` under `dualTensorHomEquiv A M Ω`. -/
@[simp]
theorem dualTensorHomEquiv_dual [Module.Projective A M] [Module.Finite A M] {d : Derivation R A Ω}
    (c : ModuleConnection d M) (f : Module.Dual A M) (m : M) :
    dualTensorHomEquiv A M Ω (c.dual f) m =
      d (f m) - TensorProduct.lid A Ω (LinearMap.rTensor Ω f (c m)) := by
  -- By definition of `dual`, `c.dual f = (dualTensorHomEquiv A M Ω).symm (dualHom c f)`.
  have hdef : c.dual f = (dualTensorHomEquiv A M Ω).symm (dualHom c f) := rfl
  rw [hdef, LinearEquiv.apply_symm_apply]
  rfl

/-- A linear functional `f : Module.Dual A M` is horizontal from `c` to the canonical scalar
connection `d.moduleConnection` if and only if it is a horizontal section of `c.dual`. -/
theorem isHorizontal_moduleConnection_iff [Module.Projective A M] [Module.Finite A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (f : Module.Dual A M) :
    c.IsHorizontal d.moduleConnection f ↔ c.dual f = 0 := by
  rw [isHorizontal_iff, ← (dualTensorHomEquiv A M Ω).map_eq_zero_iff, LinearMap.ext_iff]
  refine forall_congr' fun m ↦ ?_
  rw [dualTensorHomEquiv_dual, LinearMap.zero_apply, sub_eq_zero,
    Derivation.moduleConnection_apply, ← (TensorProduct.lid A Ω).injective.eq_iff,
    TensorProduct.lid_tmul, one_smul]

/-- Dualizing a horizontal map `f : M →ₗ[A] N` yields a horizontal map
`f.dualMap : Module.Dual A N →ₗ[A] Module.Dual A M` from `c'.dual` to `c.dual`. -/
theorem IsHorizontal.dualMap {N : Type*} [AddCommMonoid N] [Module A N]
    [Module.Projective A M] [Module.Finite A M] [Module.Projective A N] [Module.Finite A N]
    {d : Derivation R A Ω} {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) :
    c'.dual.IsHorizontal c.dual f.dualMap := by
  have hcompat (u : Module.Dual A N ⊗[A] Ω) (m : M) :
      dualTensorHomEquiv A M Ω (f.dualMap.rTensor Ω u) m =
        dualTensorHomEquiv A N Ω u (f m) :=
    LinearMap.congr_fun (LinearMap.congr_fun (dualTensorHom_comp_rTensor_dualMap f) u) m
  rw [isHorizontal_iff] at hf ⊢
  intro g
  apply (dualTensorHomEquiv A M Ω).injective
  ext m
  have hfg : f.dualMap g = g.comp f := rfl
  simp only [dualTensorHomEquiv_dual, hcompat, hf m, hfg, LinearMap.comp_apply,
    LinearMap.rTensor_comp_apply]

end DualDef

section DualContract

variable {R A Ω M : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Contraction of the dual connection with any `φ : Ω →ₗ[A] A`:
`c.dual.contract φ f m = φ (d (f m)) - f (c.contract φ m)`. -/
@[simp]
theorem contract_dual_apply [Module.Projective A M] [Module.Finite A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (φ : Ω →ₗ[A] A) (f : Module.Dual A M)
    (m : M) :
    c.dual.contract φ f m = φ (d (f m)) - f (c.contract φ m) := by
  have hright : ∀ u : M ⊗[A] Ω,
      φ (TensorProduct.lid A Ω (LinearMap.rTensor Ω f u)) = f (LinearMap.tensorComponent φ u) :=
    fun u ↦ (LinearMap.congr_fun (LinearMap.comp_tensorComponent f φ) u).symm
  rw [contract_apply, contract_apply, LinearMap.tensorComponent_apply_eq_dualTensorHom,
    show dualTensorHom A M Ω (c.dual f) = dualTensorHomEquiv A M Ω (c.dual f) from rfl,
    dualTensorHomEquiv_dual, map_sub, hright]

end DualContract

section DualEval

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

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
theorem IsFlat.dual {M : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [Module.Projective A M] [Module.Finite A M]
    {c : ModuleConnection (KaehlerDifferential.D R A) M} (hc : c.IsFlat) :
    c.dual.IsFlat := by
  rw [isFlat_iff]
  intro D E
  refine LinearMap.ext fun f ↦ LinearMap.ext fun m ↦ ?_
  have hm := LinearMap.congr_fun (hc.evalDerivation_lie D E) m
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp] at hm ⊢
  simp only [evalDerivation_dual_apply, Derivation.commutator_apply, hm, map_sub]
  abel

/-- Iterated Leibniz formula for `D^[k] (f m)` via `c` and `c.dual`. -/
theorem iterate_apply_dual [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A) (k : ℕ)
    (f : Module.Dual A M) (m : M) :
    D^[k] (f m) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j) •
          ((c.dual.evalDerivation D ^ j) f ((c.evalDerivation D ^ (k - j)) m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [map_nsmul, ← add_evalDerivation_dual_apply c D, nsmul_add, Finset.sum_add_distrib]
    rw [Finset.sum_choose_succ_nsmul (fun i j ↦
      (c.dual.evalDerivation D ^ i) f ((c.evalDerivation D ^ j) m)) k]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.sub_add_comm hjle, pow_succ', mul_apply_eq_comp]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_apply_eq_comp]

end DualEval

end TauCeti.ModuleConnection
