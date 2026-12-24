/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.DeRham
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
public import TauCeti.RingTheory.Derivation.PCurvature.RankOne
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# Twisting connections by one-forms and rank-one connections

Adding an `A`-linear map `θ : M →ₗ[A] M ⊗[A] Ω` to a connection `c : ModuleConnection d M`
yields another connection `c.addLinearMap θ`, and conversely the difference `c₁.sub c₂` of two
connections on `M` is `A`-linear. Thus, over commutative rings, the connections on `M` form an
affine space over `M →ₗ[A] M ⊗[A] Ω` as soon as at least one connection on `M` exists. A module may
have no connection at all.

Specializing to `M = A` and `d = KaehlerDifferential.D R A`, any one-form `ω : Ω[A⁄R]` defines
the **rank-one connection** `ModuleConnection.rankOne ω` on `A` sending
`a ↦ 1 ⊗ da + a ⊗ ω`:

* its covariant derivative along `D : Derivation R A A` is `D + mulLeft (ω D)`
  (`ModuleConnection.evalDerivation_rankOne`);
* its curvature sends `a ↦ a ⊗ dω`, so `rankOne ω` is integrable if and only if `ω` is closed
  (`ModuleConnection.isIntegrable_rankOne_iff`);
* in prime characteristic `p`, its `p`-curvature along `D` is multiplication by
  `(ω D) ^ p + D^[p - 1] (ω D) - ω (D^[p])` (`ModuleConnection.pCurvature_rankOne_apply`),
  bridging `ModuleConnection` to `Derivation.rankOne_pCurvature_eq`.

## Main definitions

* `TauCeti.ModuleConnection.addLinearMap`: twist a connection by an `A`-linear map
  `M →ₗ[A] M ⊗[A] Ω`.
* `TauCeti.ModuleConnection.sub`: the `A`-linear difference of two connections on `M`.
* `TauCeti.ModuleConnection.rankOne`: the rank-one connection `a ↦ 1 ⊗ da + a ⊗ ω` on `A`.

## Main results

* `TauCeti.ModuleConnection.evalDerivation_rankOne`: `∇_D = D + mulLeft (ω D)`.
* `TauCeti.ModuleConnection.curvature_rankOne` and `isIntegrable_rankOne_iff`:
  `rankOne ω` is integrable if and only if `dω = 0`.
* `TauCeti.ModuleConnection.pCurvature_rankOne_apply`: Katz's `p`-curvature formula for
  `rankOne ω` along a derivation `D`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Proposition 7.1.2 and Corollary 7.1.3.
-/

public section

open scoped TensorProduct

namespace TauCeti.ModuleConnection

section Twist

variable {R A Ω M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] [AddCommMonoid M] [Module A M]
  {d : Derivation R A Ω}

/-- Twist a connection `c` by an `A`-linear map `θ : M →ₗ[A] M ⊗[A] Ω`. -/
def addLinearMap (c : ModuleConnection d M) (θ : M →ₗ[A] M ⊗[A] Ω) :
    ModuleConnection d M where
  toAddMonoidHom := c.toAddMonoidHom + θ.toAddMonoidHom
  leibniz' a m := by
    simp only [_root_.add_apply, toAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
      leibniz, LinearMap.map_smul, smul_add]
    abel

@[simp]
theorem addLinearMap_apply (c : ModuleConnection d M) (θ : M →ₗ[A] M ⊗[A] Ω) (m : M) :
    c.addLinearMap θ m = c m + θ m := by
  rfl

@[simp]
theorem addLinearMap_zero (c : ModuleConnection d M) : c.addLinearMap 0 = c := by
  ext m
  simp

theorem addLinearMap_add (c : ModuleConnection d M) (θ₁ θ₂ : M →ₗ[A] M ⊗[A] Ω) :
    c.addLinearMap (θ₁ + θ₂) = (c.addLinearMap θ₁).addLinearMap θ₂ := by
  ext m
  simp [add_assoc]

end Twist

section Sub

variable {R A Ω M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [AddCommGroup M] [Module A M]
  {d : Derivation R A Ω}

/-- The difference of two connections on `M` is an `A`-linear map `M →ₗ[A] M ⊗[A] Ω`. -/
def sub (c₁ c₂ : ModuleConnection d M) : M →ₗ[A] M ⊗[A] Ω where
  toFun m := c₁ m - c₂ m
  map_add' m n := by simp only [map_add]; abel
  map_smul' a m := by
    simp only [leibniz, RingHom.id_apply, smul_sub]
    abel

@[simp]
theorem sub_apply (c₁ c₂ : ModuleConnection d M) (m : M) : c₁.sub c₂ m = c₁ m - c₂ m := by
  rfl

@[simp]
theorem addLinearMap_sub (c₁ c₂ : ModuleConnection d M) :
    c₂.addLinearMap (c₁.sub c₂) = c₁ := by
  ext m
  simp

@[simp]
theorem sub_addLinearMap (c : ModuleConnection d M) (θ : M →ₗ[A] M ⊗[A] Ω) :
    (c.addLinearMap θ).sub c = θ := by
  ext m
  simp

end Sub

section RankOne

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The **rank-one connection** on `A` attached to a one-form `ω : Ω[A⁄R]`, sending
`a ↦ 1 ⊗ da + a ⊗ ω`. -/
noncomputable def rankOne (ω : Ω[A⁄R]) : ModuleConnection (KaehlerDifferential.D R A) A :=
  (KaehlerDifferential.D R A).moduleConnection.addLinearMap
    ((TensorProduct.mk A A Ω[A⁄R]).flip ω)

@[simp]
theorem rankOne_apply (ω : Ω[A⁄R]) (a : A) :
    rankOne ω a = (1 : A) ⊗ₜ[A] KaehlerDifferential.D R A a + a ⊗ₜ[A] ω := by
  simp [rankOne]

/-- The covariant derivative of `rankOne ω` along a derivation `D` is `D + mulLeft (ω D)`. -/
@[simp]
theorem evalDerivation_rankOne (ω : Ω[A⁄R]) (D : Derivation R A A) :
    (rankOne ω).evalDerivation D =
      D.toLinearMap + LinearMap.mulLeft R (D.liftKaehlerDifferential ω) := by
  ext a
  simp only [evalDerivation_apply, rankOne_apply, map_add, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, one_mul,
    LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply, mul_comm]

/-- The curvature of `rankOne ω` sends `a` to `a ⊗ₜ dω`. -/
@[simp]
theorem curvature_rankOne (ω : Ω[A⁄R]) (a : A) :
    (rankOne ω).curvature (KaehlerDeRham.isExtDeriv_extDeriv R A) a =
      a ⊗ₜ[A] KaehlerDeRham.extDeriv R A (ExteriorAlgebra.ι A ω) := by
  rw [curvature_apply, rankOne_apply, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    map_add, extDeriv_tmul, extDeriv_tmul]
  simp only [rankOne_apply, map_add, LinearMap.lTensor_tmul, LinearMap.mulRight_apply,
    KaehlerDeRham.extDeriv_ι_D, TensorProduct.tmul_zero, add_zero, Derivation.map_one_eq_zero,
    zero_add]
  have hsq : ExteriorAlgebra.ι A ω * ExteriorAlgebra.ι A ω = 0 :=
    ExteriorAlgebra.ι_sq_zero ω
  have hanti :
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * ExteriorAlgebra.ι A ω +
        ExteriorAlgebra.ι A ω * ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) = 0 :=
    ExteriorAlgebra.ι_add_mul_swap _ _
  simp only [hsq, TensorProduct.tmul_zero, add_zero]
  rw [show (1 : A) ⊗ₜ[A]
        (ExteriorAlgebra.ι A ω * ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)) +
      ((1 : A) ⊗ₜ[A]
        (ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * ExteriorAlgebra.ι A ω) +
        a ⊗ₜ[A] KaehlerDeRham.extDeriv R A (ExteriorAlgebra.ι A ω)) =
      (1 : A) ⊗ₜ[A]
        (ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * ExteriorAlgebra.ι A ω +
          ExteriorAlgebra.ι A ω * ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)) +
        a ⊗ₜ[A] KaehlerDeRham.extDeriv R A (ExteriorAlgebra.ι A ω) by
    rw [TensorProduct.tmul_add]; abel, hanti, TensorProduct.tmul_zero, zero_add]

/-- The rank-one connection `rankOne ω` is integrable if and only if `ω` is closed (`dω = 0`). -/
theorem isIntegrable_rankOne_iff (ω : Ω[A⁄R]) :
    (rankOne ω).IsIntegrable (KaehlerDeRham.isExtDeriv_extDeriv R A) ↔
      KaehlerDeRham.extDeriv R A (ExteriorAlgebra.ι A ω) = 0 := by
  rw [isIntegrable_iff]
  constructor
  · intro h
    have h1 := h 1
    rw [curvature_rankOne] at h1
    simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using
      congrArg (TensorProduct.lid A (ExteriorAlgebra A Ω[A⁄R])) h1
  · intro h a
    rw [curvature_rankOne, h, TensorProduct.tmul_zero]

/-- In prime characteristic `p`, the `p`-curvature of `rankOne ω` along `D` is multiplication by
`(ω D) ^ p + D^[p - 1] (ω D) - ω (D^[p])`. -/
theorem pCurvature_rankOne_apply (p : ℕ) [Fact p.Prime] [CharP A p]
    (ω : Ω[A⁄R]) (D : Derivation R A A) (a : A) :
    (rankOne ω).pCurvature p D a =
      (D.liftKaehlerDifferential ω ^ p + D^[p - 1] (D.liftKaehlerDifferential ω) -
        (D.pPow p).liftKaehlerDifferential ω) * a := by
  have h := LinearMap.congr_fun
    (D.rankOne_pCurvature_eq p (D.liftKaehlerDifferential ω)
      ((D.pPow p).liftKaehlerDifferential ω)) a
  simpa only [pCurvature_apply, evalDerivation_rankOne, LinearMap.sub_apply,
    LinearMap.mulLeft_apply] using h

/-- For a unit `u : Aˣ`, the logarithmic rank-one connection `rankOne (-(u⁻¹ • du))` annihilates
`u` and therefore has vanishing `p`-curvature. -/
theorem pCurvature_rankOne_neg_dlog (p : ℕ) [ExpChar A p] (u : Aˣ)
    (D : Derivation R A A) :
    (rankOne (-((↑u⁻¹ : A) • KaehlerDifferential.D R A u))).pCurvature p D = 0 := by
  refine pCurvature_eq_zero_of_mem_nonZeroDivisors_of_apply_eq_zero _ p
    u.isUnit.mem_nonZeroDivisors ?_ D
  rw [rankOne_apply, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul, smul_eq_mul,
    Units.inv_mul, add_neg_cancel]

end RankOne

end TauCeti.ModuleConnection
