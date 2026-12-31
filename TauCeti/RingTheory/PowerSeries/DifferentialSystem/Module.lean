/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.Data.Nat.Recursion
import TauCeti.LinearAlgebra.Projection.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.RingTheory.MvPowerSeries.BaseChange

/-!
# Differential equations over formal power series, with values in a module

Let `K` be a commutative ring, `R` a commutative `K`-algebra that contains `ℚ`, and `V` a finitely
presented `K`-module. Let `Φ` be a map from `R⟦X⟧ ⊗ V` to itself that respects congruences modulo
the powers of `X`. Then the differential equation `v' = Φ v` has exactly one solution
`v ∈ R⟦X⟧ ⊗ V` with a given value `v(0) ∈ R ⊗ V`
(`PowerSeries.existsUnique_rTensor_derivative_eq`). Indeed, `v` is the same as the sequence of its
coefficients in `R ⊗ V`, and the equation determines these one after the other. This applies to
every `R⟦X⟧`-linear endomorphism (`Module.End.existsUnique_rTensor_derivative_eq`).

More generally, let `V` and `P` be complementary submodules of a `K`-module `M`, with `V` finitely
presented, and let `d/dX + T` be a connection on `R⟦X⟧ ⊗ M`. Then every element of `R ⊗ V` is the
value at `X = 0` of exactly one `x ∈ R⟦X⟧ ⊗ V` that is horizontal modulo `R⟦X⟧ ⊗ P`
(`IsCompl.existsUnique_mem_baseChange_derivative_add_mem`).
-/

public section

open PowerSeries TensorProduct

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- The coefficients of the derivative of an element of `R⟦X⟧ ⊗ V`. -/
private theorem rTensor_coeff_derivative {V : Type*} [AddCommGroup V] [Module K V] (n : ℕ)
    (v : R⟦X⟧ ⊗[K] V) :
    ((coeff n).restrictScalars K).rTensor V
      ((derivative.restrictScalars K).toLinearMap.rTensor V v) =
        ((n + 1 : ℕ) : R) • ((coeff (n + 1)).restrictScalars K).rTensor V v := by
  induction v using TensorProduct.inductionOn with
  | tmul f v => simp [smul_tmul', coeff_derivative, mul_comm]
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]

/-- **Differential equations with values in a module.** Let `V` be a finitely presented `K`-module
and let `v₀ ∈ R ⊗ V`. Let `Φ` be a map from `R⟦X⟧ ⊗ V` to itself, not necessarily linear, that
respects congruences modulo the powers of `X` between elements with value `v₀` at `X = 0`. Then
the equation `v' = Φ v` has exactly one solution `v ∈ R⟦X⟧ ⊗ V` with `v(0) = v₀`. -/
theorem PowerSeries.existsUnique_rTensor_derivative_eq [Algebra ℚ R] {V : Type*} [AddCommGroup V]
    [Module K V] [Module.FinitePresentation K V] (Φ : R⟦X⟧ ⊗[K] V → R⟦X⟧ ⊗[K] V) (v₀ : R ⊗[K] V)
    (hΦ : ∀ (n : ℕ) z w, (constantCoeffAlgHom K).toLinearMap.rTensor V z = v₀ →
      (constantCoeffAlgHom K).toLinearMap.rTensor V (z + (X ^ n : R⟦X⟧) • w) = v₀ →
        ∃ w', Φ (z + (X ^ n : R⟦X⟧) • w) - Φ z = (X ^ n : R⟦X⟧) • w') :
    ∃! v, (constantCoeffAlgHom K).toLinearMap.rTensor V v = v₀ ∧
      (derivative.restrictScalars K).toLinearMap.rTensor V v = Φ v := by
  have hc₀ : (constantCoeffAlgHom K).toLinearMap.rTensor V =
      ((coeff 0).restrictScalars K).rTensor V :=
    congrArg (LinearMap.rTensor V) (LinearMap.ext fun f : R⟦X⟧ ↦ by simp)
  rw [hc₀] at hΦ ⊢
  -- An element of `R⟦X⟧ ⊗ V` is the same as the sequence of its coefficients in `R ⊗ V`.
  let e : R⟦X⟧ ⊗[K] V ≃ (ℕ → R ⊗[K] V) := .ofBijective _ (rTensor_coeff_bijective K R V)
  have he (v : R⟦X⟧ ⊗[K] V) (n : ℕ) : e v n = ((coeff n).restrictScalars K).rTensor V v := rfl
  simp only [← he] at hΦ ⊢
  -- The coefficient of degree `n` of `Φ z` depends only on those of `z` up to degree `n`.
  have hcΦ {n : ℕ} {z w : R⟦X⟧ ⊗[K] V} (hz : e z 0 = v₀) (hzw : ∀ k < n + 1, e z k = e w k) :
      e (Φ z) n = e (Φ w) n := by
    obtain ⟨u, hu⟩ := (exists_X_pow_smul_eq_iff (v := w - z)).2 fun k hk ↦ by
      rw [map_sub, ← he, ← he, ← hzw k hk, sub_self]
    obtain rfl : z + (X ^ (n + 1) : R⟦X⟧) • u = w := by rw [hu, add_sub_cancel]
    have h := exists_X_pow_smul_eq_iff.1
      ((hΦ (n + 1) z u hz (by rw [← hzw 0 n.succ_pos, hz])).imp fun _ ↦ Eq.symm) n n.lt_succ_self
    rwa [map_sub, sub_eq_zero, ← he, ← he, eq_comm] at h
  -- So the equation determines the coefficients one after the other.
  let P : ℕ → (ℕ → R ⊗[K] V) → R ⊗[K] V → Prop
    | 0, _, x => x = v₀
    | n + 1, s, x => s 0 = v₀ → ((n + 1 : ℕ) : R) • x = e (Φ (e.symm s)) n
  have hP : ∃! s, ∀ k, P k s (s k) := by
    refine Nat.existsUnique_forall_of_existsUnique P (fun k s t x hst ↦ ?_) fun k s hs ↦ ?_
    · cases k with
      | zero => rfl
      | succ n =>
        simp only [P, ← hst 0 n.succ_pos]
        refine forall_congr' fun hs ↦ ?_
        rw [hcΦ (z := e.symm s) (w := e.symm t) (by simpa using hs) (by simpa using hst)]
    · cases k with
      | zero => exact existsUnique_eq
      | succ n =>
        have hn : IsUnit ((n + 1 : ℕ) : R) := by
          simpa using (IsUnit.mk0 ((n + 1 : ℕ) : ℚ) (mod_cast n.succ_ne_zero)).map (algebraMap ℚ R)
        simpa [P, show s 0 = v₀ from hs 0 n.succ_pos] using
          (MulAction.bijective hn.unit).existsUnique (e (Φ (e.symm s)) n)
  refine (e.existsUnique_congr fun {v} ↦ ?_).2 hP
  have hd : (derivative.restrictScalars K).toLinearMap.rTensor V v = Φ v ↔
      ∀ n, ((n + 1 : ℕ) : R) • e v (n + 1) = e (Φ v) n := by
    simp only [← e.injective.eq_iff, funext_iff, he, rTensor_coeff_derivative]
  rw [hd]
  refine ⟨fun h k ↦ ?_, fun h ↦ ⟨h 0, fun n ↦ by simpa [P] using h (n + 1) (h 0)⟩⟩
  cases k with
  | zero => exact h.1
  | succ n => exact fun _ ↦ by simpa using h.2 n

/-- **Linear differential equations with values in a module.** Let `V` be a finitely presented
`K`-module and `T` an `R⟦X⟧`-linear endomorphism of `R⟦X⟧ ⊗ V`. For every `v₀ ∈ R ⊗ V` the equation
`v' = T v` has exactly one solution `v ∈ R⟦X⟧ ⊗ V` with `v(0) = v₀`. -/
theorem Module.End.existsUnique_rTensor_derivative_eq [Algebra ℚ R] {V : Type*} [AddCommGroup V]
    [Module K V] [Module.FinitePresentation K V] (T : Module.End R⟦X⟧ (R⟦X⟧ ⊗[K] V))
    (v₀ : R ⊗[K] V) :
    ∃! v, (constantCoeffAlgHom K).toLinearMap.rTensor V v = v₀ ∧
      (derivative.restrictScalars K).toLinearMap.rTensor V v = T v :=
  PowerSeries.existsUnique_rTensor_derivative_eq T v₀
    fun _ _ w _ _ ↦ ⟨T w, by rw [map_add, map_smul, add_sub_cancel_left]⟩

/-- **Horizontal elements modulo a complement.** Let `V` and `P` be complementary submodules of a
`K`-module `M`, with `V` finitely presented, and let `T` be an `R⟦X⟧`-linear endomorphism of
`R⟦X⟧ ⊗ M`. Every `x₀ ∈ R ⊗ V` is the value at `X = 0` of exactly one `x ∈ R⟦X⟧ ⊗ V` such that
`x' + T x` lies in `R⟦X⟧ ⊗ P`. -/
theorem IsCompl.existsUnique_mem_baseChange_derivative_add_mem [Algebra ℚ R] {M : Type*}
    [AddCommGroup M] [Module K M] {V P : Submodule K M} (h : IsCompl V P)
    [Module.FinitePresentation K V] (T : Module.End R⟦X⟧ (R⟦X⟧ ⊗[K] M)) {x₀ : R ⊗[K] M}
    (hx₀ : x₀ ∈ V.baseChange R) :
    ∃! x, x ∈ V.baseChange R⟦X⟧ ∧ (constantCoeffAlgHom K).toLinearMap.rTensor M x = x₀ ∧
      (derivative.restrictScalars K).toLinearMap.rTensor M x + T x ∈ P.baseChange R⟦X⟧ := by
  obtain ⟨v₀, rfl⟩ := hx₀
  have hinj : Function.Injective (V.subtype.baseChange R) :=
    V.baseChange_subtype_injective_of_isComplemented ⟨P, h⟩
  have hsub (v : R⟦X⟧ ⊗[K] V) : V.subtype.baseChange R⟦X⟧
      ((derivative.restrictScalars K).toLinearMap.rTensor V v) =
        (derivative.restrictScalars K).toLinearMap.rTensor M (V.subtype.baseChange R⟦X⟧ v) := by
    simp only [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_rTensor_comm]
  -- The condition on `x = v` in `R⟦X⟧ ⊗ V` is the equation `v' = -π (T v)`.
  have hiff (v : R⟦X⟧ ⊗[K] V) : (derivative.restrictScalars K).toLinearMap.rTensor M
        (V.subtype.baseChange R⟦X⟧ v) + T (V.subtype.baseChange R⟦X⟧ v) ∈ P.baseChange R⟦X⟧ ↔
      (derivative.restrictScalars K).toLinearMap.rTensor V v =
        (-((V.projectionOnto P h).baseChange R⟦X⟧ ∘ₗ T ∘ₗ V.subtype.baseChange R⟦X⟧)) v := by
    rw [← Submodule.baseChange_projectionOnto_eq_zero_iff h, map_add, ← hsub]
    simp only [Submodule.baseChange_projectionOnto_baseChange_subtype, add_eq_zero_iff_eq_neg,
      LinearMap.neg_apply, LinearMap.comp_apply]
  have h₀ (v : R⟦X⟧ ⊗[K] V) : (constantCoeffAlgHom K).toLinearMap.rTensor M
      (V.subtype.baseChange R⟦X⟧ v) = V.subtype.baseChange R v₀ ↔
        (constantCoeffAlgHom K).toLinearMap.rTensor V v = v₀ := by
    rw [LinearMap.rTensor_baseChange, hinj.eq_iff]
  obtain ⟨v, ⟨hv₀, hv⟩, huniq⟩ := Module.End.existsUnique_rTensor_derivative_eq
    (-((V.projectionOnto P h).baseChange R⟦X⟧ ∘ₗ T ∘ₗ V.subtype.baseChange R⟦X⟧)) v₀
  refine ⟨V.subtype.baseChange R⟦X⟧ v, ⟨⟨v, rfl⟩, (h₀ v).2 hv₀, (hiff v).2 hv⟩, ?_⟩
  rintro _ ⟨⟨w, rfl⟩, hw₀, hw⟩
  rw [huniq w ⟨(h₀ w).1 hw₀, (hiff w).1 hw⟩]
