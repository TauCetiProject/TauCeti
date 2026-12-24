/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Supercommutativity of the graded tensor product

The Koszul tensor product of two internally graded supercommutative algebras is supercommutative
in total degree. If only the right factor is supercommutative, its image still supercommutes with
every homogeneous tensor. The results use Mathlib’s `GradedTensorProduct` multiplication with
Tau Ceti’s `gradedTensorGrading`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {K A B : Type*} [CommRing K] [Ring A] [Ring B]
  [Algebra K A] [Algebra K B] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (hA : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q →
    a * b = (p * q).negOnePow • (b * a))
  (hB : ∀ {p q : ℤ} {a b : B}, a ∈ ℬ p → b ∈ ℬ q →
    a * b = (p * q).negOnePow • (b * a))

include hA hB

private theorem tmul_supercommute {p q r s : ℤ} {a a' : A} {b b' : B}
    (ha : a ∈ 𝒜 p) (hb : b ∈ ℬ q) (ha' : a' ∈ 𝒜 r) (hb' : b' ∈ ℬ s) :
    (a ᵍ⊗ₜ[K] b * a' ᵍ⊗ₜ[K] b' : 𝒜 ᵍ⊗[K] ℬ) =
      ((p + q) * (r + s)).negOnePow • (a' ᵍ⊗ₜ[K] b' * a ᵍ⊗ₜ[K] b) := by
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a ⟨b, hb⟩ ⟨a', ha'⟩ b',
    GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a' ⟨b', hb'⟩ ⟨a, ha⟩ b]
  rw [hA ha ha', hB hb hb']
  simp only [← Int.negOnePow_def, negOnePow_smul_eq_negOnePowCast_smul (R := K),
    negOnePowCast_eq_intCast, gradedTensor_smul_tmul, gradedTensor_tmul_smul, smul_smul]
  have heven : (2 * (p * s)).negOnePow = 1 :=
    Int.negOnePow_even _ ⟨p * s, by ring⟩
  have hsign : (q * r + (q * s + p * r)).negOnePow =
      ((p + q) * (r + s) + s * p).negOnePow := by
    calc
      _ = (q * r + (q * s + p * r)).negOnePow * (2 * (p * s)).negOnePow := by
        rw [heven, mul_one]
      _ = (q * r + (q * s + p * r) + 2 * (p * s)).negOnePow :=
        (Int.negOnePow_add _ _).symm
      _ = _ := congrArg Int.negOnePow (by ring)
  match_scalars
  simp only [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg (fun u : ℤˣ => ((u : ℤ) : K)) hsign

/-- Supercommutativity of the two factors implies supercommutativity in total degree
of their Koszul tensor product. -/
theorem mul_eq_negOnePow_smul_mul_of_mem_gradedTensorGrading
    {m n : ℤ} {u v : 𝒜 ᵍ⊗[K] ℬ}
    (hu : u ∈ gradedTensorGrading 𝒜 ℬ m) (hv : v ∈ gradedTensorGrading 𝒜 ℬ n) :
    u * v = (m * n).negOnePow • (v * u) := by
  let μ := GradedTensorProduct.mulHom 𝒜 ℬ
  have hfirst : gradedTensorGrading 𝒜 ℬ m ≤
      LinearMap.ker (μ.flip v - (m * n).negOnePow • μ v) := by
    refine gradedTensorGrading_le_of_add_eq 𝒜 ℬ (fun p q hpq a ha b hb => ?_)
    have hsecond : gradedTensorGrading 𝒜 ℬ n ≤
        LinearMap.ker (μ (a ᵍ⊗ₜ[K] b) - (m * n).negOnePow • μ.flip (a ᵍ⊗ₜ[K] b)) := by
      refine gradedTensorGrading_le_of_add_eq 𝒜 ℬ (fun r s hrs a' ha' b' hb' => ?_)
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.flip_apply, μ, ← GradedTensorProduct.mul_def, sub_eq_zero]
      simpa only [← hpq, ← hrs] using tmul_supercommute hA hB ha hb ha' hb'
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.flip_apply, μ] using hsecond hv
  rw [GradedTensorProduct.mul_def, GradedTensorProduct.mul_def]
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, μ, sub_eq_zero] using hfirst hu

omit hA in
/-- If the right factor `B` is supercommutative, every homogeneous element of the Koszul tensor
product `A ⊗ B` supercommutes with the elements `1 ⊗ b`. No condition on `A` is needed. -/
theorem mul_one_tmul_eq_negOnePow_smul_of_mem_gradedTensorGrading
    {m n : ℤ} {u : 𝒜 ᵍ⊗[K] ℬ} {b : B}
    (hu : u ∈ gradedTensorGrading 𝒜 ℬ m) (hb : b ∈ ℬ n) :
    u * (1 : A) ᵍ⊗ₜ[K] b = (m * n).negOnePow • ((1 : A) ᵍ⊗ₜ[K] b * u) := by
  let μ := GradedTensorProduct.mulHom 𝒜 ℬ
  have key : gradedTensorGrading 𝒜 ℬ m ≤ LinearMap.ker
      (μ.flip ((1 : A) ᵍ⊗ₜ[K] b) - (m * n).negOnePow • μ ((1 : A) ᵍ⊗ₜ[K] b)) := by
    refine gradedTensorGrading_le_of_add_eq 𝒜 ℬ (fun p q hpq a ha b' hb' => ?_)
    have hsign : (q * n).negOnePow = (m * n).negOnePow * (n * p).negOnePow := by
      rw [← hpq, add_mul, Int.negOnePow_add, mul_comm n p, mul_right_comm, Int.units_mul_self,
        one_mul]
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.flip_apply, μ, ← GradedTensorProduct.mul_def, sub_eq_zero]
    rw [GradedTensorProduct.tmul_coe_mul_one_tmul 𝒜 ℬ a ⟨b', hb'⟩ b,
      GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ 1 ⟨b, hb⟩ ⟨a, ha⟩ b', one_mul, hB hb' hb,
      ← Int.negOnePow_def, smul_smul, ← hsign]
    simp only [negOnePow_smul_eq_negOnePowCast_smul (R := K), gradedTensor_tmul_smul]
  rw [GradedTensorProduct.mul_def, GradedTensorProduct.mul_def]
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, μ, sub_eq_zero] using key hu

end TauCeti
