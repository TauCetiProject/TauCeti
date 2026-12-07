/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.DividedPowers.Basic
public import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Envelope

/-!
# Comparison of divided power algebras with the rational pre-envelope

Let `T` be a commutative ring, `J ⊆ T` a subset, and `D` a `T`-algebra carrying divided powers
`γ : DividedPowers I` on an ideal `I` containing the image of `J`. For any `x : T` with
`algebraMap T D x ∈ I` and any `T`-algebra map `f : D →ₐ[T] T ⊗[ℤ] ℚ`, the general factorial
formula `DividedPowers.map_dpow_eq_inv_factorial_smul` forces
`f (γ.dpow n (algebraMap T D x)) = (x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹`
(`DividedPowers.algHom_dpow_algebraMap_eq_tmul`).

When `D` is generated as a `T`-algebra by the divided powers `γ.dpow n (algebraMap T D x)` for
`x ∈ J`, the range of `f` is `TauCeti.rationalPDPreEnvelope T J`
(`TauCeti.rationalPDPreEnvelope.range_eq_of_adjoin_dpow`). This yields:

* `TauCeti.rationalPDPreEnvelope.comparisonHom`: the surjective `T`-algebra homomorphism
  `D →ₐ[T] rationalPDPreEnvelope T J` (`comparisonHom_surjective`).
* `TauCeti.rationalPDPreEnvelope.quotientKerAlgEquiv`: the `T`-algebra isomorphism
  `D ⧸ RingHom.ker f ≃ₐ[T] rationalPDPreEnvelope T J`.
* `TauCeti.rationalPDPreEnvelope.completedComparisonHom`,
  `TauCeti.rationalPDPreEnvelope.completedComparisonHom_of`, and
  `TauCeti.rationalPDPreEnvelope.completedComparisonHom_surjective`: the induced `T`-algebra
  surjection `AdicCompletion (Ideal.span {(p : D)}) D →ₐ[T] completedPDEnvelope p J`.

## References

* P. Berthelot and A. Ogus, *Notes on crystalline cohomology*, Princeton Univ. Press (1978), §3.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean`.
-/

public section

open scoped Nat TensorProduct

section DividedPowerEval

variable {T D : Type*} [CommRing T] [CommRing D] [Algebra T D] {I : Ideal D}

/-- For `x : T` with `algebraMap T D x ∈ I`, any `T`-algebra map `f : D →ₐ[T] T ⊗[ℤ] ℚ` sends
`γ.dpow n (algebraMap T D x)` to `(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹`. -/
theorem DividedPowers.algHom_dpow_algebraMap_eq_tmul (γ : DividedPowers I)
    (f : D →ₐ[T] T ⊗[ℤ] ℚ) {x : T} (hx : algebraMap T D x ∈ I) (n : ℕ) :
    f (γ.dpow n (algebraMap T D x)) = (x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ := by
  let _ : Algebra ℚ (T ⊗[ℤ] ℚ) := Algebra.TensorProduct.rightAlgebra
  have h := γ.map_dpow_eq_inv_factorial_smul f.toRingHom hx n
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.TensorProduct.tmul_pow, one_pow, Algebra.smul_def,
    Algebra.TensorProduct.right_algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one] at h
  exact h

end DividedPowerEval

namespace TauCeti.rationalPDPreEnvelope

variable {T D : Type*} [CommRing T] [CommRing D] [Algebra T D] {J : Set T} {I : Ideal D}

/-- If `D` is generated over `T` by the divided powers `γ.dpow n (algebraMap T D x)` for `x ∈ J`,
then the range of any `T`-algebra map `f : D →ₐ[T] T ⊗[ℤ] ℚ` equals `rationalPDPreEnvelope T J`. -/
theorem range_eq_of_adjoin_dpow (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    f.range = rationalPDPreEnvelope T J := by
  rw [← Algebra.map_top, ← hgen, AlgHom.map_adjoin, rationalPDPreEnvelope_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, n, rfl⟩, rfl⟩
    exact ⟨x, hx, n, (γ.algHom_dpow_algebraMap_eq_tmul f (hJ x hx) n).symm⟩
  · rintro ⟨x, hx, n, rfl⟩
    exact ⟨γ.dpow n (algebraMap T D x), ⟨x, hx, n, rfl⟩,
      γ.algHom_dpow_algebraMap_eq_tmul f (hJ x hx) n⟩

/-- When `D` is generated over `T` by the divided powers of `J`, any `T`-algebra map
`f : D →ₐ[T] T ⊗[ℤ] ℚ` corestricts to a `T`-algebra map `D →ₐ[T] rationalPDPreEnvelope T J`. -/
noncomputable def comparisonHom (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    D →ₐ[T] rationalPDPreEnvelope T J :=
  f.codRestrict (rationalPDPreEnvelope T J) fun d =>
    (range_eq_of_adjoin_dpow γ f hJ hgen) ▸ ⟨d, rfl⟩

/-- The underlying element of `comparisonHom γ f hJ hgen d` in `T ⊗[ℤ] ℚ` is `f d`. -/
@[simp]
theorem coe_comparisonHom_apply (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) (d : D) :
    (comparisonHom γ f hJ hgen d : T ⊗[ℤ] ℚ) = f d := by
  simp [comparisonHom]

/-- Under the generation hypothesis, `comparisonHom` is surjective onto
`rationalPDPreEnvelope T J`. -/
theorem comparisonHom_surjective (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    Function.Surjective (comparisonHom γ f hJ hgen) := by
  rintro ⟨y, hy⟩
  rw [← range_eq_of_adjoin_dpow γ f hJ hgen] at hy
  rcases hy with ⟨d, rfl⟩
  exact ⟨d, Subtype.ext rfl⟩

/-- When `D` is generated over `T` by the divided powers of `J`, any `T`-algebra map
`f : D →ₐ[T] T ⊗[ℤ] ℚ` induces a `T`-algebra isomorphism
`D ⧸ RingHom.ker f ≃ₐ[T] rationalPDPreEnvelope T J`. -/
noncomputable def quotientKerAlgEquiv (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    (D ⧸ RingHom.ker f) ≃ₐ[T] rationalPDPreEnvelope T J :=
  (Ideal.quotientEquivAlgOfEq T (by
      ext d
      simp only [RingHom.mem_ker, Subtype.ext_iff, coe_comparisonHom_apply,
        ZeroMemClass.coe_zero])).trans
    (Ideal.quotientKerAlgEquivOfSurjective (comparisonHom_surjective γ f hJ hgen))

@[simp]
theorem quotientKerAlgEquiv_mk (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) (d : D) :
    ((quotientKerAlgEquiv γ f hJ hgen (Ideal.Quotient.mk (RingHom.ker f) d) :
      rationalPDPreEnvelope T J) : T ⊗[ℤ] ℚ) = f d := by
  simp [quotientKerAlgEquiv]

/-- The `T`-algebra homomorphism from the `p`-adic completion of `D` to `completedPDEnvelope p J`
induced by `comparisonHom`. -/
noncomputable def completedComparisonHom (p : ℕ) (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    AdicCompletion (Ideal.span {(p : D)}) D →ₐ[T] completedPDEnvelope p J :=
  AdicCompletion.mapₐ (comparisonHom γ f hJ hgen) (Ideal.span_le.mpr (by simp))

/-- `completedComparisonHom` extends `comparisonHom` along the canonical completion maps. -/
@[simp]
theorem completedComparisonHom_of (p : ℕ) (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) (d : D) :
    completedComparisonHom p γ f hJ hgen (AdicCompletion.of (Ideal.span {(p : D)}) D d) =
      AdicCompletion.of (Ideal.span {(p : rationalPDPreEnvelope T J)})
        (rationalPDPreEnvelope T J) (comparisonHom γ f hJ hgen d) :=
  AdicCompletion.mapₐ_of _ _ d

/-- Under the generation hypothesis, the induced `T`-algebra homomorphism from the `p`-adic
completion of `D` to `completedPDEnvelope p J` is surjective. -/
theorem completedComparisonHom_surjective (p : ℕ) (γ : DividedPowers I) (f : D →ₐ[T] T ⊗[ℤ] ℚ)
    (hJ : ∀ x ∈ J, algebraMap T D x ∈ I)
    (hgen : Algebra.adjoin T
      {d : D | ∃ x ∈ J, ∃ n : ℕ, d = γ.dpow n (algebraMap T D x)} = ⊤) :
    Function.Surjective (completedComparisonHom p γ f hJ hgen) := by
  unfold completedComparisonHom
  refine AdicCompletion.mapₐ_surjective (S' := rationalPDPreEnvelope T J)
    (comparisonHom γ f hJ hgen) _ (comparisonHom_surjective γ f hJ hgen) ?_
  simp [Ideal.map_span]

end TauCeti.rationalPDPreEnvelope
