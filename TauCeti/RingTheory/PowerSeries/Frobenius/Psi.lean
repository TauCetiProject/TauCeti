/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Frobenius.Trace

/-!
# Integral ψ over p-adically complete coefficient rings

For prime p and p-adically complete commutative coefficients with p regular, the zeroth
Frobenius coordinate ψ satisfies `τ f = p * ψ f`, `ψ (φ a * f) = a * ψ f` and `ψ (φ a) = a`.
It is continuous for compact Hausdorff topological coefficients. See Coleman,
*Division Values in Local Fields*, Theorem 4 and Corollary 5, for the trace operator.
-/

public section

namespace PowerSeries
variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
  [IsAdicComplete (Ideal.span {(p : R)}) R] (hp : IsSMulRegular R (p : R))
local notation "coords" =>
  @Module.Basis.repr _ _ _ _ _ (@Algebra.toModule _ _ _ _ (frobeniusAlgebra R p))
    (frobeniusBasis R p hp)

/-- Integral averaging in the multiplicative coordinate, given by the coefficient of 1
in the basis of powers of `1 + X` over Frobenius scalars. -/
noncomputable def frobeniusPsi : R⟦X⟧ →ₗ[R] R⟦X⟧ :=
  -- Only the source of the coordinate map uses the Frobenius scalar action.
  haveI : @IsScalarTower R R⟦X⟧ R⟦X⟧ _ (frobeniusAlgebra R p).toSMul _ :=
    letI := frobeniusAlgebra R p
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [algebraMap_frobeniusAlgebra_apply, AlgHom.commutes]
  @LinearMap.restrictScalars R _ _ _ _ _ _ _ _ _ (frobeniusAlgebra R p).toModule _ _
    (@Module.Basis.coord _ _ _ _ _ (frobeniusAlgebra R p).toModule (frobeniusBasis R p hp) 0)

theorem frobeniusPsi_apply (f : R⟦X⟧) : frobeniusPsi p hp f = coords f 0 := by
  simp only [frobeniusPsi, LinearMap.restrictScalars_apply, Module.Basis.coord_apply]

/-- Integral averaging commutes with maps between p-adically complete rings with p regular. -/
theorem map_frobeniusPsi {S : Type*} [CommRing S] [IsAdicComplete (Ideal.span {(p : S)}) S]
    (hp' : IsSMulRegular S (p : S)) (ι : R →+* S) (f : R⟦X⟧) :
    map ι (frobeniusPsi p hp f) = frobeniusPsi p hp' (map ι f) := by
  rw [frobeniusPsi_apply, frobeniusPsi_apply]
  exact map_frobeniusBasis_repr p hp hp' ι f 0

/-- The native trace is p times integral averaging. -/
theorem trace_frobeniusAlgebra_eq_mul_frobeniusPsi (f : R⟦X⟧) :
    @Algebra.trace R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p) f = p * frobeniusPsi p hp f := by
  rw [frobeniusPsi_apply, trace_frobeniusAlgebra_eq_mul_repr_zero p hp]

/-- The trace equation characterizes the integral average uniquely. -/
theorem frobeniusPsi_eq_iff (f g : R⟦X⟧) :
    frobeniusPsi p hp f = g ↔
      @Algebra.trace R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p) f = p * g := by
  have h := trace_frobeniusAlgebra_eq_mul_frobeniusPsi p hp f
  exact ⟨fun e ↦ e ▸ h, (existsUnique_trace_frobeniusAlgebra_eq_mul p hp f).unique h⟩

/-- The projection formula for integral averaging is `ψ (φ a * f) = a * ψ f`. -/
@[simp] theorem frobeniusPsi_frobeniusSubst_mul (a f : R⟦X⟧) :
    frobeniusPsi p hp (frobeniusSubst R p a * f) = a * frobeniusPsi p hp f := by
  rw [frobeniusPsi_apply, frobeniusBasis_repr_frobeniusSubst_mul, frobeniusPsi_apply]

@[simp] theorem frobeniusPsi_one_add_X_pow (n : ℕ) :
    frobeniusPsi p hp ((1 + X) ^ n) = if p ∣ n then (1 + X) ^ (n / p) else 0 := by
  simp [frobeniusPsi_apply, frobeniusBasis_repr_one_add_X_pow]

@[simp] theorem frobeniusPsi_one : frobeniusPsi p hp 1 = 1 := by
  simpa using frobeniusPsi_one_add_X_pow p hp 0

@[simp] theorem frobeniusPsi_one_add_X : frobeniusPsi p hp (1 + X) = 0 := by
  simpa [(Fact.out : p.Prime).ne_one] using frobeniusPsi_one_add_X_pow p hp 1

/-- Integral averaging is a left inverse of Frobenius substitution. -/
@[simp] theorem frobeniusPsi_frobeniusSubst (a : R⟦X⟧) :
    frobeniusPsi p hp (frobeniusSubst R p a) = a := by
  rw [frobeniusPsi_eq_iff, trace_frobeniusAlgebra_frobeniusSubst p hp]

@[simp] theorem frobeniusPsi_C (c : R) : frobeniusPsi p hp (C c) = C c := by
  simpa only [frobeniusSubst_C] using frobeniusPsi_frobeniusSubst p hp (C c)

open scoped WithPiTopology
variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]

/-- For compact Hausdorff coefficients, ψ is continuous for coefficientwise convergence. -/
theorem continuous_frobeniusPsi : Continuous (frobeniusPsi p hp) := by
  rw [funext (frobeniusPsi_apply p hp)]
  exact (continuous_apply (0 : Fin p)).comp (continuous_frobeniusBasis_repr p hp)

end PowerSeries
