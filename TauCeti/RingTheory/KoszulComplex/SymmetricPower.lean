/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.RingTheory.KoszulComplex.BaseChange
import TauCeti.RingTheory.GradedAlgebra.DecomposeTensor

/-!
# The graded pieces of the Koszul complex of a symmetric algebra

Let `V` be a module over a commutative ring `R`. The Koszul differential
`Sym V ⊗ ⋀ᵏ⁺¹ V → Sym V ⊗ ⋀ᵏ V` of the symmetric algebra raises the symmetric degree by one, so the
Koszul complex is the direct sum of the complexes
`0 → ⋀ᵈ V → V ⊗ ⋀ᵈ⁻¹ V → ⋯ → Symᵈ⁻¹ V ⊗ V → Symᵈ V → 0` of total degree `d`. For `d > 0` and `V`
flat over `R`, these are exact. They express the symmetric powers by exterior powers over any ring.

## Main definitions

* `TauCeti.SymmetricAlgebra.symmetricPowerKoszulDifferential`: the component
  `Symᵐ V ⊗ ⋀ᵏ⁺¹ V → Symᵐ⁺¹ V ⊗ ⋀ᵏ V` of the Koszul differential.

## Main results

* `TauCeti.SymmetricAlgebra.symmetricPowerKoszulDifferential_zero_right_surjective`:
  `Symᵐ V ⊗ ⋀¹ V → Symᵐ⁺¹ V ⊗ ⋀⁰ V` is surjective.
* `TauCeti.SymmetricAlgebra.exact_symmetricPowerKoszulDifferential`,
  `TauCeti.SymmetricAlgebra.symmetricPowerKoszulDifferential_zero_left_injective`: for `V` flat, the
  complexes are exact in the middle and on the left.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §4.5.
-/

public section

open scoped TensorProduct

namespace TauCeti.SymmetricAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

variable (R V) in
/-- The inclusion `Symᵐ V ⊗ ⋀ᵏ V → Sym V ⊗ ⋀ᵏ V`. -/
private noncomputable abbrev incl (m k : ℕ) :
    homogeneousSubmodule R V m ⊗[R] ⋀[R]^k V →ₗ[R] SymmetricAlgebra R V ⊗[R] ⋀[R]^k V :=
  (homogeneousSubmodule R V m).subtype.rTensor (⋀[R]^k V)

private theorem incl_injective (m k : ℕ) : Function.Injective (incl R V m k) :=
  DirectSum.subtype_rTensor_injective (homogeneousSubmodule R V) _ m

private theorem range_incl (m k : ℕ) : LinearMap.range (incl R V m k) =
    DirectSum.decomposeTensor (homogeneousSubmodule R V) (⋀[R]^k V) m :=
  (DirectSum.decomposeTensor_apply _ _).symm

variable (R V) in
/-- The projection used for the Koszul differential is the one used for `A ⊗ H` in
`TauCeti.RingTheory.GradedAlgebra.DecomposeTensor`. -/
private theorem proj_eq_homogeneousComponent (m : ℕ) :
    GradedAlgebra.proj (homogeneousSubmodule R V) m =
      homogeneousComponent (homogeneousSubmodule R V) m := by
  ext
  simp

private theorem rTensor_proj_incl {m k : ℕ} (y : homogeneousSubmodule R V m ⊗[R] ⋀[R]^k V) :
    (GradedAlgebra.proj (homogeneousSubmodule R V) m).rTensor _ (incl R V m k y) =
      incl R V m k y := by
  rw [proj_eq_homogeneousComponent, ← DirectSum.mem_decomposeTensor_iff_rTensor_homogeneousComponent, ← range_incl]
  exact LinearMap.mem_range_self ..

private theorem rTensor_proj_mem_range_incl (m k : ℕ) (z : SymmetricAlgebra R V ⊗[R] ⋀[R]^k V) :
    (GradedAlgebra.proj (homogeneousSubmodule R V) m).rTensor _ z ∈
      LinearMap.range (incl R V m k) := by
  rw [proj_eq_homogeneousComponent, range_incl]
  exact DirectSum.rTensor_homogeneousComponent_mem_decomposeTensor _ z

private theorem koszulDifferential_incl_mem (m k : ℕ)
    (y : homogeneousSubmodule R V m ⊗[R] ⋀[R]^(k + 1) V) :
    (SymmetricAlgebra.ι R V).baseChangeKoszulDifferential k (incl R V m (k + 1) y) ∈
      LinearMap.range (incl R V (m + 1) k) := by
  rw [← rTensor_proj_incl, ← LinearMap.rTensor_proj_baseChangeKoszulDifferential (d := 1) _
    (ι_mem_homogeneousSubmodule R V)]
  exact rTensor_proj_mem_range_incl (m + 1) k _

variable (R V) in
/-- The component `Symᵐ V ⊗ ⋀ᵏ⁺¹ V → Symᵐ⁺¹ V ⊗ ⋀ᵏ V` of the Koszul differential of `Sym V`. -/
noncomputable def symmetricPowerKoszulDifferential (m k : ℕ) :
    homogeneousSubmodule R V m ⊗[R] ⋀[R]^(k + 1) V →ₗ[R]
      homogeneousSubmodule R V (m + 1) ⊗[R] ⋀[R]^k V :=
  LinearMap.codRestrictOfInjective
    (((SymmetricAlgebra.ι R V).baseChangeKoszulDifferential k).restrictScalars R ∘ₗ
      incl R V m (k + 1)) (incl R V (m + 1) k) (incl_injective _ _)
    (koszulDifferential_incl_mem m k)

/-- The components are the restrictions of the Koszul differential of `Sym V`. -/
@[simp]
theorem subtype_rTensor_symmetricPowerKoszulDifferential (m k : ℕ)
    (y : homogeneousSubmodule R V m ⊗[R] ⋀[R]^(k + 1) V) :
    (homogeneousSubmodule R V (m + 1)).subtype.rTensor _
        (symmetricPowerKoszulDifferential R V m k y) =
      (SymmetricAlgebra.ι R V).baseChangeKoszulDifferential k
        ((homogeneousSubmodule R V m).subtype.rTensor _ y) :=
  LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ y

/-- The composite of two consecutive components of the Koszul differential is zero, on elements. -/
@[simp]
theorem symmetricPowerKoszulDifferential_symmetricPowerKoszulDifferential (m k : ℕ)
    (y : homogeneousSubmodule R V m ⊗[R] ⋀[R]^(k + 2) V) :
    symmetricPowerKoszulDifferential R V (m + 1) k
      (symmetricPowerKoszulDifferential R V m (k + 1) y) = 0 :=
  incl_injective _ _ <| by
    rw [subtype_rTensor_symmetricPowerKoszulDifferential,
      subtype_rTensor_symmetricPowerKoszulDifferential, map_zero]
    exact LinearMap.congr_fun
      ((SymmetricAlgebra.ι R V).baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential k) _

/-- The composite of two consecutive components of the Koszul differential is zero. -/
@[simp]
theorem symmetricPowerKoszulDifferential_comp_symmetricPowerKoszulDifferential (m k : ℕ) :
    symmetricPowerKoszulDifferential R V (m + 1) k ∘ₗ
      symmetricPowerKoszulDifferential R V m (k + 1) = 0 :=
  LinearMap.ext (symmetricPowerKoszulDifferential_symmetricPowerKoszulDifferential m k)

section Exact

variable [Module.Flat R V]

/-- For a flat module `V`, the sequences
`Symᵐ V ⊗ ⋀ᵏ⁺² V → Symᵐ⁺¹ V ⊗ ⋀ᵏ⁺¹ V → Symᵐ⁺² V ⊗ ⋀ᵏ V` are exact. -/
theorem exact_symmetricPowerKoszulDifferential (m k : ℕ) :
    Function.Exact (symmetricPowerKoszulDifferential R V m (k + 1))
      (symmetricPowerKoszulDifferential R V (m + 1) k) := by
  refine fun y ↦ ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸
    symmetricPowerKoszulDifferential_symmetricPowerKoszulDifferential m k x⟩
  rw [← map_eq_zero_iff _ (incl_injective _ _), subtype_rTensor_symmetricPowerKoszulDifferential,
    exact_baseChangeKoszulDifferential_symmetricAlgebra k] at hy
  obtain ⟨x, hx⟩ := hy
  -- The component of degree `m` of a primitive is again a primitive.
  obtain ⟨z, hz⟩ := rTensor_proj_mem_range_incl m (k + 2) x
  refine ⟨z, incl_injective _ _ ?_⟩
  rw [subtype_rTensor_symmetricPowerKoszulDifferential, hz,
    ← LinearMap.rTensor_proj_baseChangeKoszulDifferential (d := 1) _
      (ι_mem_homogeneousSubmodule R V), hx, rTensor_proj_incl]

/-- For a flat module `V`, the map `Sym⁰ V ⊗ ⋀ᵏ⁺¹ V → Sym¹ V ⊗ ⋀ᵏ V` is injective. -/
theorem symmetricPowerKoszulDifferential_zero_left_injective (k : ℕ) :
    Function.Injective (symmetricPowerKoszulDifferential R V 0 k) := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ incl_injective _ _ ?_
  rw [← map_eq_zero_iff _ (incl_injective _ _), subtype_rTensor_symmetricPowerKoszulDifferential,
    exact_baseChangeKoszulDifferential_symmetricAlgebra k] at hy
  obtain ⟨x, hx⟩ := hy
  rw [map_zero, ← rTensor_proj_incl, ← hx]
  exact LinearMap.rTensor_proj_baseChangeKoszulDifferential_of_not_le (d := 1) _
    (ι_mem_homogeneousSubmodule R V) (by simp) _ x

end Exact

/-- The map `Symᵐ V ⊗ ⋀¹ V → Symᵐ⁺¹ V ⊗ ⋀⁰ V` is surjective. -/
theorem symmetricPowerKoszulDifferential_zero_right_surjective (m : ℕ) :
    Function.Surjective (symmetricPowerKoszulDifferential R V m 0) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨⟨s, hs⟩, x, rfl⟩
  suffices h : s ⊗ₜ[R] x ∈ LinearMap.range
      (((SymmetricAlgebra.ι R V).baseChangeKoszulDifferential 0).restrictScalars R ∘ₗ
        incl R V m 1) by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, incl_injective _ _ ((subtype_rTensor_symmetricPowerKoszulDifferential ..).trans hy)⟩
  rw [homogeneousSubmodule_add] at hs
  induction hs using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    rw [homogeneousSubmodule, pow_one] at hb
    obtain ⟨v, rfl⟩ := hb
    exact ⟨⟨a, ha⟩ ⊗ₜ ExteriorAlgebra.wedgeLeft v 0 x, by
      simp [LinearMap.baseChangeKoszulDifferential_zero_tmul_wedgeLeft]⟩
  | add a _ b _ ha hb => simpa only [TensorProduct.add_tmul] using add_mem ha hb

end TauCeti.SymmetricAlgebra
