/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FractionalIdeal.Section

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Fractional ideal of a linear map between generic fibres

Let `R` be a domain with fraction field `K`, and let `φ : K ⊗ M → K ⊗ N` be a nonzero `K`-linear
map between the generic fibres of two `R`-modules. The scalars `a : K` for which `a • φ` sends the
image of `M` into the image of `N` form a fractional ideal, when `N` is finitely generated. It
measures how far `φ` is from an integral map: it contains `1` exactly when `φ` sends the image of
`M` into the image of `N`.

Let `R` be the ring of integers of a number field, and let `M` and `N` be lattices. Let `‖φ‖_𝔭` be
the operator norm of `φ` for the two lattices at a prime `𝔭`, and let `c_𝔭` be the multiplicity of
`𝔭` in the ideal `I_φ` of `φ`. Then `log ‖φ‖_𝔭 = c_𝔭 * log N(𝔭)`. So `log N(I_φ)` is the sum of
`log ‖φ‖_𝔭` over all primes, the contribution of the finite places to the height of `φ` before the
division by the degree of the number field.

For the map `K ⊗ R → K ⊗ N` that sends `1` to a generic section `t` of a rank-one module, this is
the fractional ideal `TauCeti.FractionalIdeal.ofSection` of `t`.

## Main declarations

* `TauCeti.FractionalIdeal.ofLinearMap`: the fractional ideal of a nonzero linear map, with its
  membership criterion `TauCeti.FractionalIdeal.mem_ofLinearMap_iff`.
* `TauCeti.FractionalIdeal.ofLinearMap_ne_zero`: it is nonzero when `M` is finitely generated.
* `TauCeti.FractionalIdeal.ofLinearMap_smul`: scaling `φ` by `a` multiplies the ideal by `a⁻¹`.
* `TauCeti.FractionalIdeal.ofLinearMap_mul_ofLinearMap_le`: the product of the ideals of `ψ` and
  `φ` lies in the ideal of `ψ ∘ φ`.
* `TauCeti.FractionalIdeal.one_le_ofLinearMap_iff`: the ideal contains `1` exactly when `φ` is
  integral.
-/

public noncomputable section

open scoped TensorProduct nonZeroDivisors

namespace TauCeti.FractionalIdeal

open _root_.FractionalIdeal

variable {R K M N P : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

omit [IsFractionRing R K] in
/-- For a nonzero vector `t` of a vector space `V` over `K`, the map `K ⊗ R → V` that sends `1 ⊗ 1`
to `t` is nonzero. -/
theorem toSpanSingleton_comp_rid_ne_zero {V : Type*} [AddCommGroup V] [Module K V] {t : V}
    (ht : t ≠ 0) :
    LinearMap.toSpanSingleton K V t ∘ₗ (TensorProduct.AlgebraTensorModule.rid R K K).toLinearMap ≠
      0 :=
  fun h ↦ ht (by simpa using LinearMap.congr_fun h (1 ⊗ₜ 1))

section Target

variable [Module.Finite R N]

/-- The fractional ideal of scalars `a` for which `a • φ` sends the image of `M` into the image of
`N`, where `φ` is a nonzero linear map between the generic fibres of `M` and `N` and `N` is finitely
generated. -/
def ofLinearMap (φ : K ⊗[R] M →ₗ[K] K ⊗[R] N) (hφ : φ ≠ 0) : FractionalIdeal R⁰ K :=
  ⟨⨅ x : M, (LinearMap.range (TensorProduct.mk R K N 1)).comap
      ((LinearMap.toSpanSingleton K (K ⊗[R] N) (φ (1 ⊗ₜ x))).restrictScalars R), by
    obtain ⟨x, hx⟩ : ∃ x : M, φ (1 ⊗ₜ x) ≠ 0 := by
      by_contra! h
      exact hφ (by ext x; simpa using h x)
    -- A functional with value one at `φ (1 ⊗ x)` embeds the scalars into the image of `N`.
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hx
    refine isFractional_of_le (J := ⟨LinearMap.range
      ((l.restrictScalars R).comp (TensorProduct.mk R K N 1)),
      isFractional_of_fg (Submodule.fg_range _)⟩) ((iInf_le _ x).trans ?_)
    rintro a ⟨y, hy⟩
    exact ⟨y, by simpa [hl] using congrArg l hy⟩⟩

/-- A scalar `a` is in the fractional ideal of `φ` exactly when `a • φ` sends the image of `M` into
the image of `N`. -/
theorem mem_ofLinearMap_iff {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N} (hφ : φ ≠ 0) {a : K} :
    a ∈ ofLinearMap φ hφ ↔ ∀ x : M, ∃ y : N, a • φ (1 ⊗ₜ x) = 1 ⊗ₜ[R] y := by
  rw [← mem_coeToSubmodule, ofLinearMap, coeToSubmodule_mk, Submodule.mem_iInf]
  simp [eq_comm]

/-- The fractional ideal of a nonzero linear map out of a finitely generated module is nonzero, by
clearing the denominators of the images of the generators. -/
theorem ofLinearMap_ne_zero [Module.Finite R M] {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N} (hφ : φ ≠ 0) :
    ofLinearMap φ hφ ≠ 0 := by
  obtain ⟨r, hr, h⟩ := Submodule.FG.exists_smul_mem_of_le_span R⁰ (F := K)
    (M := (⊤ : Submodule R N).map (TensorProduct.mk R K N 1))
    (Submodule.fg_range ((φ.restrictScalars R).comp (TensorProduct.mk R K M 1)))
    (by rw [← Submodule.baseChange_eq_span, Submodule.baseChange_top]; simp)
  have hmem : algebraMap R K r ∈ ofLinearMap φ hφ := (mem_ofLinearMap_iff hφ).2 fun x ↦ by
    obtain ⟨y, -, hy⟩ := h _ ⟨x, rfl⟩
    exact ⟨y, by simpa using hy.symm⟩
  intro h0
  rw [h0, mem_zero_iff] at hmem
  exact (IsLocalization.map_units K (⟨r, hr⟩ : R⁰)).ne_zero hmem

/-- Scaling a linear map by a nonzero scalar multiplies its fractional ideal by the inverse
principal ideal. -/
theorem ofLinearMap_smul {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N} (hφ : φ ≠ 0) {a : K} (ha : a ≠ 0) :
    ofLinearMap (a • φ) (smul_ne_zero ha hφ) = spanSingleton R⁰ a⁻¹ * ofLinearMap φ hφ := by
  ext b
  rw [mem_ofLinearMap_iff, mem_singleton_mul]
  constructor
  · intro h
    exact ⟨a * b, (mem_ofLinearMap_iff hφ).2 fun x ↦ by simpa [smul_smul, mul_comm] using h x,
      (inv_mul_cancel_left₀ ha b).symm⟩
  · rintro ⟨c, hc, rfl⟩ x
    simpa [smul_smul, mul_right_comm, ha] using (mem_ofLinearMap_iff hφ).1 hc x

/-- The fractional ideal of `φ` contains `1` exactly when `φ` sends the image of `M` into the image
of `N`. -/
theorem one_le_ofLinearMap_iff {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N} (hφ : φ ≠ 0) :
    1 ≤ ofLinearMap φ hφ ↔ ∀ x : M, ∃ y : N, φ (1 ⊗ₜ x) = 1 ⊗ₜ[R] y := by
  simp [FractionalIdeal.one_le, mem_ofLinearMap_iff]

/-- The fractional ideal of the map `K ⊗ R → K ⊗ N` that sends `1 ⊗ 1` to a nonzero section `t` of
a rank-one generic fibre is the fractional ideal of `t`. -/
theorem ofLinearMap_toSpanSingleton_comp_rid (hN : Module.finrank K (K ⊗[R] N) = 1)
    {t : K ⊗[R] N} (ht : t ≠ 0) :
    ofLinearMap (R := R) _ (toSpanSingleton_comp_rid_ne_zero ht) = ofSection hN ht := by
  ext a
  rw [mem_ofLinearMap_iff, mem_ofSection_iff]
  refine ⟨fun h ↦ by simpa using h 1, fun ⟨y, hy⟩ r ↦ ⟨r • y, ?_⟩⟩
  simp [← hy, smul_comm a r]

end Target

/-- The product of the fractional ideals of `ψ` and `φ` lies in the fractional ideal of the
composite `ψ ∘ φ`. -/
theorem ofLinearMap_mul_ofLinearMap_le [Module.Finite R N] [Module.Finite R P]
    {ψ : K ⊗[R] N →ₗ[K] K ⊗[R] P} {φ : K ⊗[R] M →ₗ[K] K ⊗[R] N} (hψ : ψ ≠ 0) (hφ : φ ≠ 0)
    (hψφ : ψ ∘ₗ φ ≠ 0) :
    ofLinearMap ψ hψ * ofLinearMap φ hφ ≤ ofLinearMap (ψ ∘ₗ φ) hψφ := by
  refine FractionalIdeal.mul_le.2 fun b hb a ha ↦ (mem_ofLinearMap_iff hψφ).2 fun x ↦ ?_
  obtain ⟨y, hy⟩ := (mem_ofLinearMap_iff hφ).1 ha x
  obtain ⟨z, hz⟩ := (mem_ofLinearMap_iff hψ).1 hb y
  exact ⟨z, by rw [LinearMap.comp_apply, mul_smul, ← map_smul, hy, hz]⟩

end TauCeti.FractionalIdeal
