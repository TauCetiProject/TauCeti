/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorPower.ZPow.TensorPower
public import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor

/-!
# Divided powers of a line

Let `L` be a module over a commutative ring `R` which is free of rank one. Then the homogeneous
divided powers `Γ^j_R(L)` are the tensor powers `L^{⊗j}`: Roby's comparison
`DividedPowerAlgebra.toTensorPower`, which sends `dp R j x` to `x ⊗ ⋯ ⊗ x`, is bijective, and
composing it with `TauCeti.tensorZPow.tensorPowerEquiv` identifies `Γ^j_R(L)` with the integer
tensor power `TauCeti.tensorZPow R L j`. In the trivialization `e` of `L` the divided power
`dp R j x` has coordinate `(e⁻¹ x) ^ j`, so `dp R j (e 1)` is the basis vector `(e 1)^{⊗j}` and
every element of `Γ^j_R(L)` is a multiple of it.

No factorial enters: over every base the divided power `γ_j(e 1)` of a basis vector is a basis
vector, while the power `(e 1)^j` in the symmetric algebra corresponds to `j! • γ_j(e 1)`. This is
the identification of `Γ^j(⋀²M)` with the `j`-th power of the determinant line of a free module
`M` of rank two, through which the integral Clebsch–Gordan maps of Kings–Loeffler–Zerbes take
values in a twist by a negative power of the determinant.

## Main declarations

* `DividedPowerAlgebra.toTensorPower_bijective`: for a line, the divided powers are the tensor
  powers.
* `DividedPowerAlgebra.tensorZPowEquiv R L j`: the equivalence `Γ^j_R(L) ≃ L^{⊗j}`.
* `DividedPowerAlgebra.val_tensorZPowEquiv_dp`, `DividedPowerAlgebra.tensorZPowEquiv_dp`,
  `DividedPowerAlgebra.tensorZPowEquiv_symm_trivialization`: its values on divided powers and the
  inverse on basis vectors.
* `DividedPowerAlgebra.tensorZPowEquiv_mapHomogeneousSubmodule`: its naturality in linear
  equivalences of lines.

## References

* [N. Roby, *Lois polynômes et lois formelles en théorie des modules* (1963), III]
* [G. Kings, D. Loeffler, S. L. Zerbes, *Rankin–Eisenstein classes for modular forms*,
  §5.1](https://arxiv.org/abs/1501.03289v2)
-/

public section

noncomputable section

open TauCeti

namespace DividedPowerAlgebra

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Nonempty (R ≃ₗ[R] L)]

/-- For a module `L` free of rank one, Roby's comparison `Γ^j_R(L) → ⨂[R]^j L` is bijective. -/
theorem toTensorPower_bijective (j : ℕ) :
    Function.Bijective (toTensorPower (R := R) (M := L) j) := by
  obtain ⟨e⟩ := ‹Nonempty (R ≃ₗ[R] L)›
  have : Module.Projective R L := .of_equiv e
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [← subtype_comp_symmetricTensorMap, LinearMap.coe_comp]
    exact Subtype.val_injective.comp (symmetricTensorMap_bijective j).injective
  · -- `t` is a multiple of `e 1 ⊗ ⋯ ⊗ e 1`, the image of `dp R j (e 1)`
    let c := (tensorZPow.tensorPowerEquiv R L j t).val e
    refine ⟨c • ⟨dp R j (e 1), dp_mem_homogeneousSubmodule j (e 1)⟩,
      (tensorZPow.tensorPowerEquiv R L j).injective ?_⟩
    rw [map_smul, toTensorPower_dp, map_smul, ← tensorZPow.trivialization_natCast_apply_one,
      ← map_smul, smul_eq_mul, mul_one, tensorZPow.trivialization_val]

variable (R L) in
/-- **The divided powers of a line are its tensor powers**: for a module `L` free of rank one, the
equivalence `Γ^j_R(L) ≃ L^{⊗j}` sending `dp R j x` to `x ⊗ ⋯ ⊗ x`, the element with coordinate
`(e⁻¹ x) ^ j` in the trivialization `e` of `L`. -/
def tensorZPowEquiv (j : ℕ) : homogeneousSubmodule (R := R) (M := L) j ≃ₗ[R] tensorZPow R L j :=
  LinearEquiv.ofBijective _ (toTensorPower_bijective j) ≪≫ₗ tensorZPow.tensorPowerEquiv R L j

/-- The image of `x ∈ Γ^j_R(L)` in `L^{⊗j}` is the image of its tensor power. -/
theorem tensorZPowEquiv_apply (j : ℕ) (x : homogeneousSubmodule (R := R) (M := L) j) :
    tensorZPowEquiv R L j x = tensorZPow.tensorPowerEquiv R L j (toTensorPower j x) :=
  (rfl)

/-- The coordinate of `dp R j x ∈ L^{⊗j}` in a trivialization `e` of `L` is `(e⁻¹ x) ^ j`. -/
@[simp]
theorem val_tensorZPowEquiv_dp (j : ℕ) (x : L) (e : R ≃ₗ[R] L) :
    (tensorZPowEquiv R L j ⟨dp R j x, dp_mem_homogeneousSubmodule j x⟩).val e = e.symm x ^ j := by
  simp [tensorZPowEquiv_apply]

/-- The divided power `dp R j (e r)` is `r ^ j` times the basis vector `(e 1)^{⊗j}` of `L^{⊗j}`
induced by the trivialization `e`. -/
theorem tensorZPowEquiv_dp (j : ℕ) (e : R ≃ₗ[R] L) (r : R) :
    tensorZPowEquiv R L j ⟨dp R j (e r), dp_mem_homogeneousSubmodule j (e r)⟩ =
      tensorZPow.trivialization e j (r ^ j) :=
  tensorZPow.eq_trivialization_iff.2 (by simp)

/-- The basis vector `(e 1)^{⊗j}` of `L^{⊗j}` induced by a trivialization `e` of `L` is the divided
power `dp R j (e 1)`: every element of `Γ^j_R(L)` is a multiple of `dp R j (e 1)`. -/
@[simp]
theorem tensorZPowEquiv_symm_trivialization (j : ℕ) (e : R ≃ₗ[R] L) (r : R) :
    (tensorZPowEquiv R L j).symm (tensorZPow.trivialization e j r) =
      r • ⟨dp R j (e 1), dp_mem_homogeneousSubmodule j (e 1)⟩ := by
  rw [LinearEquiv.symm_apply_eq, map_smul, tensorZPowEquiv_dp, one_pow, ← map_smul, smul_eq_mul,
    mul_one]

/-- The identification of `Γ^j_R(L)` with `L^{⊗j}` is natural in linear equivalences of lines. -/
@[simp]
theorem tensorZPowEquiv_mapHomogeneousSubmodule {L' : Type*} [AddCommGroup L'] [Module R L']
    [Nonempty (R ≃ₗ[R] L')] (j : ℕ) (φ : L ≃ₗ[R] L')
    (x : homogeneousSubmodule (R := R) (M := L) j) :
    tensorZPowEquiv R L' j (mapHomogeneousSubmodule φ.toLinearMap j x) =
      tensorZPow.congr j φ (tensorZPowEquiv R L j x) := by
  rw [tensorZPowEquiv_apply, tensorZPowEquiv_apply, tensorZPow.congr_tensorPowerEquiv,
    ← LinearMap.comp_apply (toTensorPower j), toTensorPower_comp_mapHomogeneousSubmodule,
    LinearMap.comp_apply]

end DividedPowerAlgebra
