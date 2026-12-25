/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.DeRham
public import TauCeti.RingTheory.Connection.Evaluation

/-!
# Twisting connections by one-forms and rank-one connections

Adding an `A`-linear map `θ : M →ₗ[A] M ⊗[A] Ω` to a connection `c : ModuleConnection d M`
yields another connection `c.addLinearMap θ`, and conversely the difference `c₁.difference c₂` of
two connections on `M` is `A`-linear whenever `M` is an `AddCommGroup`. Thus the connections on `M`
form an affine space over `M →ₗ[A] M ⊗[A] Ω` as soon as at least one connection on `M` exists. A
module may have no connection at all.

For any derivation `d : Derivation R A Ω` and any one-form `ω : Ω`, twisting `d.moduleConnection`
by `a ↦ a ⊗ ω` defines the **rank-one connection** `ModuleConnection.rankOne d ω` on `A` sending
`a ↦ 1 ⊗ da + a ⊗ ω`:

* for any exterior derivative `D` extending `d`, its curvature sends `a ↦ a ⊗ D (ι A ω)`, so
  `rankOne d ω` is integrable if and only if `D (ι A ω) = 0`
  (`ModuleConnection.curvature_rankOne`, `ModuleConnection.isIntegrable_rankOne_iff`);
* for `d = KaehlerDifferential.D R A`, its covariant derivative along `D : Derivation R A A` is
  `D + mulLeft (ω D)` (`ModuleConnection.evalDerivation_rankOne`).

## Main definitions

* `TauCeti.ModuleConnection.addLinearMap`: twist a connection by an `A`-linear map
  `M →ₗ[A] M ⊗[A] Ω`.
* `TauCeti.ModuleConnection.difference`: the `A`-linear difference of two connections on `M`.
* `TauCeti.ModuleConnection.rankOne`: the rank-one connection `a ↦ 1 ⊗ da + a ⊗ ω` on `A`.

## Main results

* `TauCeti.ModuleConnection.evalDerivation_addLinearMap`: covariant derivative of a twisted
  connection.
* `TauCeti.ModuleConnection.curvature_rankOne` and `isIntegrable_rankOne_iff`:
  `rankOne d ω` is integrable if and only if `D (ι A ω) = 0`.
* `TauCeti.ModuleConnection.evalDerivation_rankOne`: `∇_D = D + mulLeft (ω D)`.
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

section Difference

variable {R A Ω M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] [AddCommGroup M] [Module A M]
  {d : Derivation R A Ω}

/-- The difference of two connections on `M` is an `A`-linear map `M →ₗ[A] M ⊗[A] Ω`. -/
def difference (c₁ c₂ : ModuleConnection d M) : M →ₗ[A] M ⊗[A] Ω where
  toFun m := c₁ m - c₂ m
  map_add' m n := by simp only [map_add]; abel
  map_smul' a m := by
    simp only [leibniz, RingHom.id_apply, smul_sub]
    abel

@[simp]
theorem difference_apply (c₁ c₂ : ModuleConnection d M) (m : M) :
    c₁.difference c₂ m = c₁ m - c₂ m := by
  rfl

@[simp]
theorem addLinearMap_difference (c₁ c₂ : ModuleConnection d M) :
    c₂.addLinearMap (c₁.difference c₂) = c₁ := by
  ext m
  simp

@[simp]
theorem difference_addLinearMap (c : ModuleConnection d M) (θ : M →ₗ[A] M ⊗[A] Ω) :
    (c.addLinearMap θ).difference c = θ := by
  ext m
  simp

end Difference

section RankOne

variable {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω]

/-- The **rank-one connection** on `A` determined by a one-form `ω : Ω` for a derivation `d`:
`a ↦ 1 ⊗ da + a ⊗ ω`, obtained by twisting `d.moduleConnection` by `a ↦ a ⊗ ω`. -/
def rankOne (d : Derivation R A Ω) (ω : Ω) : ModuleConnection d A :=
  d.moduleConnection.addLinearMap ((TensorProduct.mk A A Ω).flip ω)

@[simp]
theorem rankOne_apply (d : Derivation R A Ω) (ω : Ω) (a : A) :
    rankOne d ω a = (1 : A) ⊗ₜ[A] d a + a ⊗ₜ[A] ω := by
  simp [rankOne]

/-- The rank-one connection attached to the zero one-form is `d.moduleConnection`. -/
@[simp]
theorem rankOne_zero (d : Derivation R A Ω) : rankOne d (0 : Ω) = d.moduleConnection := by
  simp [rankOne]

end RankOne

section Curvature

variable {R A Ω : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]

/-- The curvature of `rankOne d ω` with respect to an exterior derivative `D` extending `d` sends
`a` to `a ⊗ₜ D (ι A ω)`. -/
@[simp]
theorem curvature_rankOne {d : Derivation R A Ω}
    {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω} (hD : d.IsExtDeriv D)
    (ω : Ω) (a : A) :
    (rankOne d ω).curvature hD a = a ⊗ₜ[A] D (ExteriorAlgebra.ι A ω) := by
  have hanti :
      ExteriorAlgebra.ι A ω * ExteriorAlgebra.ι A (d a) =
        -(ExteriorAlgebra.ι A (d a) * ExteriorAlgebra.ι A ω) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  simp only [curvature_apply, rankOne_apply, map_add, LinearMap.lTensor_tmul, extDeriv_tmul,
    LinearMap.mulRight_apply, hD.map_ι_d, Derivation.map_one_eq_zero, ExteriorAlgebra.ι_sq_zero,
    TensorProduct.tmul_zero, add_zero, zero_add, hanti, TensorProduct.tmul_neg, neg_add_cancel_left]

/-- The rank-one connection `rankOne d ω` is integrable for `hD` if and only if `ω` is closed
(`D (ι A ω) = 0`). -/
theorem isIntegrable_rankOne_iff {d : Derivation R A Ω}
    {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω} (hD : d.IsExtDeriv D) (ω : Ω) :
    (rankOne d ω).IsIntegrable hD ↔ D (ExteriorAlgebra.ι A ω) = 0 := by
  rw [isIntegrable_iff]
  constructor
  · intro h
    have h1 := h 1
    rw [curvature_rankOne] at h1
    simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using
      congrArg (TensorProduct.lid A (ExteriorAlgebra A Ω)) h1
  · intro h a
    rw [curvature_rankOne, h, TensorProduct.tmul_zero]

end Curvature

section Kaehler

open scoped KaehlerDifferential

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Twisting a Kähler-valued connection by `θ` shifts its covariant derivative along `D` by the
contraction of `θ` with `D`. -/
@[simp]
theorem evalDerivation_addLinearMap (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (θ : M →ₗ[A] M ⊗[A] Ω[A⁄R]) (D : Derivation R A A) :
    (c.addLinearMap θ).evalDerivation D = c.evalDerivation D +
      ((TensorProduct.rid A M).toLinearMap ∘ₗ
        (D.liftKaehlerDifferential.lTensor M ∘ₗ θ)).restrictScalars R := by
  ext m
  simp [evalDerivation_apply]

/-- The covariant derivative of `rankOne (KaehlerDifferential.D R A) ω` along a derivation `D` is
`D + mulLeft (ω D)`. -/
@[simp]
theorem evalDerivation_rankOne (ω : Ω[A⁄R]) (D : Derivation R A A) :
    (rankOne (KaehlerDifferential.D R A) ω).evalDerivation D =
      D.toLinearMap + LinearMap.mulLeft R (D.liftKaehlerDifferential ω) := by
  rw [rankOne, evalDerivation_addLinearMap, evalDerivation_moduleConnection]
  ext a
  simp [mul_comm]

end Kaehler

end TauCeti.ModuleConnection
