/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.RingTheory.KoszulComplex.Strand.Basic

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
/-- The component `Symᵐ V ⊗ ⋀ᵏ⁺¹ V → Symᵐ⁺¹ V ⊗ ⋀ᵏ V` of the Koszul differential of `Sym V`. -/
noncomputable def symmetricPowerKoszulDifferential (m k : ℕ) :
    homogeneousSubmodule R V m ⊗[R] ⋀[R]^(k + 1) V →ₗ[R]
      homogeneousSubmodule R V (m + 1) ⊗[R] ⋀[R]^k V :=
  (SymmetricAlgebra.ι R V).strandKoszulDifferential (homogeneousSubmodule R V) m (m + 1) k

/-- The component `Symᵐ V ⊗ ⋀ᵏ⁺¹ V → Symᵐ⁺¹ V ⊗ ⋀ᵏ V` is the differential from degree `m` to degree
`m + 1` of a strand of the Koszul complex of `V → Sym V`. -/
theorem symmetricPowerKoszulDifferential_def (m k : ℕ) :
    symmetricPowerKoszulDifferential R V m k =
      (SymmetricAlgebra.ι R V).strandKoszulDifferential (homogeneousSubmodule R V) m (m + 1) k :=
  (rfl)

/-- The components are the restrictions of the Koszul differential of `Sym V`. -/
@[simp]
theorem subtype_rTensor_symmetricPowerKoszulDifferential (m k : ℕ)
    (y : homogeneousSubmodule R V m ⊗[R] ⋀[R]^(k + 1) V) :
    (homogeneousSubmodule R V (m + 1)).subtype.rTensor _
        (symmetricPowerKoszulDifferential R V m k y) =
      (SymmetricAlgebra.ι R V).baseChangeKoszulDifferential k
        ((homogeneousSubmodule R V m).subtype.rTensor _ y) := by
  rw [symmetricPowerKoszulDifferential_def]
  exact (SymmetricAlgebra.ι R V).rTensor_subtype_strandKoszulDifferential
    (ι_mem_homogeneousSubmodule R V) rfl k y

/-- The composite of two consecutive components of the Koszul differential is zero, on elements. -/
@[simp]
theorem symmetricPowerKoszulDifferential_symmetricPowerKoszulDifferential (m k : ℕ)
    (y : homogeneousSubmodule R V m ⊗[R] ⋀[R]^(k + 2) V) :
    symmetricPowerKoszulDifferential R V (m + 1) k
      (symmetricPowerKoszulDifferential R V m (k + 1) y) = 0 := by
  rw [symmetricPowerKoszulDifferential_def, symmetricPowerKoszulDifferential_def,
    ← LinearMap.comp_apply,
    (SymmetricAlgebra.ι R V).strandKoszulDifferential_comp_strandKoszulDifferential
      (ι_mem_homogeneousSubmodule R V) m (m + 1) (m + 1 + 1) k, LinearMap.zero_apply]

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
  rw [symmetricPowerKoszulDifferential_def, symmetricPowerKoszulDifferential_def]
  exact (SymmetricAlgebra.ι R V).exact_strandKoszulDifferential (ι_mem_homogeneousSubmodule R V)
    (.all 1) rfl rfl (exact_baseChangeKoszulDifferential_symmetricAlgebra k)

/-- For a flat module `V`, the map `Sym⁰ V ⊗ ⋀ᵏ⁺¹ V → Sym¹ V ⊗ ⋀ᵏ V` is injective. -/
theorem symmetricPowerKoszulDifferential_zero_left_injective (k : ℕ) :
    Function.Injective (symmetricPowerKoszulDifferential R V 0 k) := by
  rw [symmetricPowerKoszulDifferential_def]
  exact (SymmetricAlgebra.ι R V).strandKoszulDifferential_injective
    (ι_mem_homogeneousSubmodule R V) rfl (by simp)
    (exact_baseChangeKoszulDifferential_symmetricAlgebra k)

end Exact

/-- The map `Symᵐ V ⊗ ⋀¹ V → Symᵐ⁺¹ V ⊗ ⋀⁰ V` is surjective. -/
theorem symmetricPowerKoszulDifferential_zero_right_surjective (m : ℕ) :
    Function.Surjective (symmetricPowerKoszulDifferential R V m 0) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨⟨s, hs⟩, x, rfl⟩
  rw [symmetricPowerKoszulDifferential_def]
  suffices h : s ⊗ₜ[R] x ∈ ((SymmetricAlgebra.ι R V).baseChangeKoszulDifferential 0).range from
    ((SymmetricAlgebra.ι R V).mem_range_strandKoszulDifferential_iff
      (ι_mem_homogeneousSubmodule R V) (.all 1) rfl).2
      (by simpa only [LinearMap.rTensor_tmul, Submodule.subtype_apply] using h)
  rw [homogeneousSubmodule_add] at hs
  induction hs using Submodule.mul_induction_on' with
  | mem_mul_mem a _ b hb =>
    rw [homogeneousSubmodule, pow_one] at hb
    obtain ⟨v, rfl⟩ := hb
    exact ⟨a ⊗ₜ ExteriorAlgebra.wedgeLeft v 0 x, by
      simp [LinearMap.baseChangeKoszulDifferential_zero_tmul_wedgeLeft]⟩
  | add a _ b _ ha hb => simpa only [TensorProduct.add_tmul] using add_mem ha hb

end TauCeti.SymmetricAlgebra
