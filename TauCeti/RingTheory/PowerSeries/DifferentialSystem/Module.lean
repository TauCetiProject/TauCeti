/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.LinearAlgebra.Projection.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.RingTheory.PowerSeries.DifferentialEquation

/-!
# Differential equations over formal power series, with values in a module

Let `K` be a commutative ring, `R` a commutative `K`-algebra that contains `ℚ`, and `V` a finite
projective `K`-module. Let `Φ` be a map from `R⟦X⟧ ⊗ V` to itself that respects congruences modulo
the powers of `X`. Then the differential equation `v' = Φ v` has exactly one solution
`v ∈ R⟦X⟧ ⊗ V` with a given value `v(0) ∈ R ⊗ V`
(`PowerSeries.existsUnique_rTensor_derivative_eq`). This applies to every `R⟦X⟧`-linear endomorphism
(`Module.End.existsUnique_rTensor_derivative_eq`).

More generally, let `V` and `P` be complementary submodules of a `K`-module `M`, with `V` finite
projective, and let `d/dX + T` be a connection on `R⟦X⟧ ⊗ M`. Then every element of `R ⊗ V` is the
value at `X = 0` of exactly one `x ∈ R⟦X⟧ ⊗ V` that is horizontal modulo `R⟦X⟧ ⊗ P`
(`IsCompl.existsUnique_mem_baseChange_derivative_add_mem`).
-/

public section

open PowerSeries TensorProduct

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] [Algebra ℚ R]

/-- **Differential equations with values in a module.** Let `V` be a finite projective `K`-module
and let `v₀ ∈ R ⊗ V`. Let `Φ` be a map from `R⟦X⟧ ⊗ V` to itself, not necessarily linear, that
respects congruences modulo the powers of `X` between elements with value `v₀` at `X = 0`. Then
the equation `v' = Φ v` has exactly one solution `v ∈ R⟦X⟧ ⊗ V` with `v(0) = v₀`. -/
theorem PowerSeries.existsUnique_rTensor_derivative_eq {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Module.Projective K V] {Φ : R⟦X⟧ ⊗[K] V → R⟦X⟧ ⊗[K] V}
    (v₀ : R ⊗[K] V)
    (hΦ : ∀ (n : ℕ) z w, (constantCoeffAlgHom K).toLinearMap.rTensor V z = v₀ →
      (constantCoeffAlgHom K).toLinearMap.rTensor V (z + (X ^ n : R⟦X⟧) • w) = v₀ →
        ∃ w', Φ (z + (X ^ n : R⟦X⟧) • w) - Φ z = (X ^ n : R⟦X⟧) • w') :
    ∃! v, (constantCoeffAlgHom K).toLinearMap.rTensor V v = v₀ ∧
      (derivative.restrictScalars K).toLinearMap.rTensor V v = Φ v := by
  obtain ⟨n, m, c, hcm⟩ := TauCeti.exists_sum_dual_smul_eq (R := K) (M := V)
  have hsum {N : Type _} [AddCommGroup N] [Module K N] (z : N ⊗[K] V) :
      ∑ i, LinearMap.tensorComponent (c i) z ⊗ₜ[K] m i = z :=
    LinearMap.sum_tensorComponent_tmul m c hcm z
  -- Solve the equation in the coordinates of the dual basis.
  obtain ⟨y, ⟨hy₀, hy⟩, huniq⟩ := existsUnique_forall_derivative_eq_of_X_pow_dvd
    (fun y i ↦ LinearMap.tensorComponent (c i) (Φ (∑ j, y j ⊗ₜ m j)))
    (fun i ↦ LinearMap.tensorComponent (c i) v₀) fun {y z k} hy hz hyz i ↦ by
      have h₀ {y : Fin n → R⟦X⟧}
          (hy : ∀ i, constantCoeff (y i) = LinearMap.tensorComponent (c i) v₀) :
          (constantCoeffAlgHom K).toLinearMap.rTensor V (∑ j, y j ⊗ₜ m j) = v₀ := by
        simpa [hy] using hsum v₀
      choose w hw using hyz
      have h : ∑ j, y j ⊗ₜ[K] m j = ∑ j, z j ⊗ₜ[K] m j + (X ^ k : R⟦X⟧) • ∑ j, w j ⊗ₜ[K] m j := by
        simp only [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, ← sub_tmul, hw, Finset.smul_sum,
          smul_tmul', smul_eq_mul]
      obtain ⟨w', hw'⟩ := hΦ k (∑ j, z j ⊗ₜ[K] m j) (∑ j, w j ⊗ₜ[K] m j) (h₀ hz) (h ▸ h₀ hy)
      rw [← map_sub, h, hw', LinearMap.tensorComponent_eq_liftBaseChange, map_smul]
      exact Dvd.intro _ rfl
  refine ⟨∑ i, y i ⊗ₜ m i, ⟨?_, ?_⟩, fun v ⟨hv₀, hv⟩ ↦ ?_⟩
  · simpa [hy₀] using hsum v₀
  · simpa [hy] using hsum (Φ (∑ i, y i ⊗ₜ m i))
  · have hv' := huniq (fun i ↦ LinearMap.tensorComponent (c i) v) ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [← hsum v, ← hv']
    · rw [← hv₀, LinearMap.tensorComponent_rTensor]
      simp
    · rw [hsum, ← hv, LinearMap.tensorComponent_rTensor]
      simp

/-- **Linear differential equations with values in a module.** Let `V` be a finite projective
`K`-module and `T` an `R⟦X⟧`-linear endomorphism of `R⟦X⟧ ⊗ V`. For every `v₀ ∈ R ⊗ V` the equation
`v' = T v` has exactly one solution `v ∈ R⟦X⟧ ⊗ V` with `v(0) = v₀`. -/
theorem Module.End.existsUnique_rTensor_derivative_eq {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Module.Projective K V] (T : Module.End R⟦X⟧ (R⟦X⟧ ⊗[K] V))
    (v₀ : R ⊗[K] V) :
    ∃! v, (constantCoeffAlgHom K).toLinearMap.rTensor V v = v₀ ∧
      (derivative.restrictScalars K).toLinearMap.rTensor V v = T v :=
  PowerSeries.existsUnique_rTensor_derivative_eq v₀
    fun _ _ w _ _ ↦ ⟨T w, by rw [map_add, map_smul, add_sub_cancel_left]⟩

/-- **Horizontal elements modulo a complement.** Let `V` and `P` be complementary submodules of a
`K`-module `M`, with `V` finite projective, and let `T` be an `R⟦X⟧`-linear endomorphism of
`R⟦X⟧ ⊗ M`. Every `x₀ ∈ R ⊗ V` is the value at `X = 0` of exactly one `x ∈ R⟦X⟧ ⊗ V` such that
`x' + T x` lies in `R⟦X⟧ ⊗ P`. -/
theorem IsCompl.existsUnique_mem_baseChange_derivative_add_mem {M : Type*} [AddCommGroup M]
    [Module K M] {V P : Submodule K M} (h : IsCompl V P) [Module.Finite K V] [Module.Projective K V]
    (T : Module.End R⟦X⟧ (R⟦X⟧ ⊗[K] M)) {x₀ : R ⊗[K] M} (hx₀ : x₀ ∈ V.baseChange R) :
    ∃! x, x ∈ V.baseChange R⟦X⟧ ∧ (constantCoeffAlgHom K).toLinearMap.rTensor M x = x₀ ∧
      (derivative.restrictScalars K).toLinearMap.rTensor M x + T x ∈ P.baseChange R⟦X⟧ := by
  obtain ⟨v₀, rfl⟩ := hx₀
  have hinj : Function.Injective (V.subtype.baseChange R) :=
    V.baseChange_subtype_injective_of_isComplemented ⟨P, h⟩
  -- The condition on `x = v` in `R⟦X⟧ ⊗ V` is the equation `v' = -π (T v)`.
  have hiff (v : R⟦X⟧ ⊗[K] V) : (derivative.restrictScalars K).toLinearMap.rTensor M
        (V.subtype.baseChange R⟦X⟧ v) + T (V.subtype.baseChange R⟦X⟧ v) ∈ P.baseChange R⟦X⟧ ↔
      (derivative.restrictScalars K).toLinearMap.rTensor V v =
        (-((V.projectionOnto P h).baseChange R⟦X⟧ ∘ₗ T ∘ₗ V.subtype.baseChange R⟦X⟧)) v := by
    rw [← Submodule.baseChange_projectionOnto_eq_zero_iff h, map_add,
      LinearMap.baseChange_eq_lTensor V.subtype, ← LinearMap.lTensor_rTensor_comm,
      ← LinearMap.baseChange_eq_lTensor V.subtype,
      Submodule.baseChange_projectionOnto_baseChange_subtype,
      add_eq_zero_iff_eq_neg, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  have h₀ (v : R⟦X⟧ ⊗[K] V) : (constantCoeffAlgHom K).toLinearMap.rTensor M
      (V.subtype.baseChange R⟦X⟧ v) = V.subtype.baseChange R v₀ ↔
        (constantCoeffAlgHom K).toLinearMap.rTensor V v = v₀ := by
    rw [LinearMap.rTensor_baseChange, hinj.eq_iff]
  obtain ⟨v, ⟨hv₀, hv⟩, huniq⟩ := Module.End.existsUnique_rTensor_derivative_eq
    (-((V.projectionOnto P h).baseChange R⟦X⟧ ∘ₗ T ∘ₗ V.subtype.baseChange R⟦X⟧)) v₀
  refine ⟨V.subtype.baseChange R⟦X⟧ v, ⟨⟨v, rfl⟩, (h₀ v).2 hv₀, (hiff v).2 hv⟩, ?_⟩
  rintro _ ⟨⟨w, rfl⟩, hw₀, hw⟩
  rw [huniq w ⟨(h₀ w).1 hw₀, (hiff w).1 hw⟩]
