/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
import TauCeti.Algebra.GradedMonoid

/-!
# Plethysm and degrees

Let `B` be an algebra with a pre-λ structure, graded by `𝒜`, in which the positive λ-operations
scale degrees: `λᵏ` sends `𝒜 i` into `𝒜 (k • i)`. A symmetric function `f` of degree `n` is a
polynomial of weighted degree `n` in the elementary symmetric functions, `eᵣ` having weight `r`,
and its plethysm `f[g]` is the same polynomial in the `λʳ(g)`. Consequently:

* if `g` is homogeneous of degree `i`, then `f[g]` is homogeneous of degree `n • i`;
* if `g` has no components of degree less than `d`, then `f[g]` has no components of degree less
  than `n * d`.

For the symmetric functions over a ring `A` with a pre-λ structure, with the λ-operations
`TauCeti.PreLambdaStructure.symmetricFunction`, this says that the plethysm of homogeneous
symmetric functions of degrees `n` and `d` has degree `n * d`, and that `f[g]` has no components of
degree less than `n` when `f` has degree `n` and `g` has no constant term. For such `g`, the second
statement makes the sum `Σₙ fₙ[g]` over the homogeneous components `fₙ` of an element of the
completion `Λ̂_A` meaningful degree by degree, as needed for the plethystic exponential
`Ω[g] = Σₙ hₙ[g]`.

## Main results

* `TauCeti.SymmetricFunction.plethysm_mem_graded`: `f[g]` lies in `𝒜 (n • i)` for `f` of degree
  `n` and `g` with `λᵏ g ∈ 𝒜 (k • i)` for every `k ≠ 0`.
* `TauCeti.SymmetricFunction.plethysm_mem_degreeIdeal`: `f[g]` has no components of degree less
  than `n * d` for `f` of degree `n` and `g` without components of degree less than `d`.
* `TauCeti.SymmetricFunction.decompose_plethysm_eq_zero_of_lt`: for a grading by `ℕ`, the
  components of `f[g]` of degree less than `n * d` vanish for `f` of degree `n` and `g` without
  components of degree less than `d`.
* `TauCeti.SymmetricFunction.plethysm_symmetricFunction_mem_summand`: in the symmetric functions,
  `f[g]` has degree `n * d` for `f` of degree `n` and `g` of degree `d`.
* `TauCeti.SymmetricFunction.plethysm_symmetricFunction_apply_eq_zero_of_lt`: in the symmetric
  functions, the component of degree `k` of `f[g]` vanishes for `k < n * d` when `f` has degree `n`
  and the components of `g` of degree less than `d` vanish.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
-/

public section

open _root_.DirectSum

namespace TauCeti

namespace SymmetricFunction

open PreLambdaStructure

section Graded

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {Λ : PreLambdaStructure B}

/-- **The plethysm multiplies degrees**: if `λᵏ g` lies in the graded piece `𝒜 (k • i)` for every
`k ≠ 0`, then `f[g]` lies in `𝒜 (n • i)` for every symmetric function `f` of degree `n`. -/
theorem plethysm_mem_graded {ι S : Type*} [AddMonoid ι] [SetLike S B] [AddSubmonoidClass S B]
    [SMulMemClass S R B] (𝒜 : ι → S) [SetLike.GradedMonoid 𝒜] {i : ι} {g : B}
    (hg : ∀ k ≠ 0, Λ.lambda k g ∈ 𝒜 (k • i)) {n : ℕ} {f : SymmetricFunction R}
    (hf : f ∈ summand R (fun k => stableSymmetricSubmodule R k) n) :
    plethysm R Λ g f ∈ 𝒜 (n • i) := by
  -- The pieces `𝒜 (k • i)` form a grading by `ℕ`, in which `λ^(r + 1) g` has degree `r + 1`.
  have := SetLike.GradedMonoid.comp 𝒜 (multiplesHom ι i)
  obtain ⟨f, rfl⟩ := mem_summand.1 hf
  rw [← (esymmAlgEquiv R).apply_symm_apply (of _ n f), esymmAlgEquiv_apply, plethysm_esymmAlgHom]
  simpa only [Function.comp_apply, multiplesHom_apply] using
    (isWeightedHomogeneous_esymmAlgEquiv_symm_of R f).aeval_mem (𝒜 := 𝒜 ∘ multiplesHom ι i)
      fun r => by
        simpa only [Function.comp_apply, multiplesHom_apply] using hg (r + 1) r.succ_ne_zero

/-- **The plethysm multiplies lower degree bounds**: let the positive λ-operations of `B` scale
degrees, `λᵏ` sending `𝒜 i` into `𝒜 (k • i)` for `k ≠ 0`, for a nonnegative degree `δ`. If `g` has
no components of degree less than `d`, then `f[g]` has no components of degree less than `n * d`
for every symmetric function `f` of degree `n`. -/
theorem plethysm_mem_degreeIdeal {ι S : Type*} [AddMonoid ι] [DecidableEq ι] [CommSemiring S]
    [Algebra S B] (𝒜 : ι → Submodule S B) [GradedAlgebra 𝒜] (δ : ι →+ ℤ)
    (hneg : ∀ i, δ i < 0 → 𝒜 i = ⊥) (hΛ : ∀ k ≠ 0, ∀ i, ∀ x ∈ 𝒜 i, Λ.lambda k x ∈ 𝒜 (k • i))
    {d : ℕ} {g : B} (hg : g ∈ GradedAlgebra.degreeIdeal 𝒜 δ hneg d) {n : ℕ}
    {f : SymmetricFunction R} (hf : f ∈ summand R (fun k => stableSymmetricSubmodule R k) n) :
    plethysm R Λ g f ∈ GradedAlgebra.degreeIdeal 𝒜 δ hneg (n * d) := by
  -- The degree ideals, as `R`-submodules, are the terms of a filtration, a grading by `ℕ` in
  -- which `λᵏ g` has degree `k • d`.
  have h := plethysm_mem_graded ((GradedAlgebra.degreeFiltration 𝒜 δ hneg).toSubmodule R)
    (i := d) (fun k _ => by
      simpa only [GradedAlgebra.mem_degreeFiltration_toSubmodule_iff, smul_eq_mul] using
        lambda_mem_degreeIdeal 𝒜 δ hneg hΛ hg k) hf
  simpa only [GradedAlgebra.mem_degreeFiltration_toSubmodule_iff, smul_eq_mul] using h

/-- **The plethysm has no components below the product of the degrees**, for a grading by `ℕ` in
which the positive λ-operations scale degrees, `λᵏ` sending `ℬ i` into `ℬ (k * i)` for `k ≠ 0`: if
the components of `g` of degree less than `d` vanish, then so do the components of `f[g]` of degree
less than `n * d`, for every symmetric function `f` of degree `n`. -/
theorem decompose_plethysm_eq_zero_of_lt {S : Type*} [CommSemiring S] [Algebra S B]
    (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ]
    (hΛ : ∀ k ≠ 0, ∀ i, ∀ x ∈ ℬ i, Λ.lambda k x ∈ ℬ (k * i)) {d : ℕ} {g : B}
    (hg : ∀ m < d, (decompose ℬ g m : B) = 0) {n : ℕ} {f : SymmetricFunction R}
    (hf : f ∈ summand R (fun k => stableSymmetricSubmodule R k) n) {k : ℕ} (hk : k < n * d) :
    (decompose ℬ (plethysm R Λ g f) k : B) = 0 := by
  have hneg : ∀ i, Nat.castAddMonoidHom ℤ i < 0 → ℬ i = ⊥ := fun i hi => by
    rw [Nat.coe_castAddMonoidHom] at hi
    omega
  -- For a grading by `ℕ`, membership in the degree ideals is the vanishing of components.
  have key {x : B} {m : ℕ} :
      x ∈ GradedAlgebra.degreeIdeal ℬ (Nat.castAddMonoidHom ℤ) hneg m ↔
        ∀ i < m, (decompose ℬ x i : B) = 0 := by
    simp only [GradedAlgebra.mem_degreeIdeal_iff, TauCeti.DirectSum.mem_degreeTail_iff,
      Nat.coe_castAddMonoidHom, Nat.cast_lt]
  exact key.1 (plethysm_mem_degreeIdeal ℬ _ hneg (fun k hk i x hx => by
    simpa only [smul_eq_mul] using hΛ k hk i x hx) (key.2 hg) hf) k hk

end Graded

section SymmetricFunction

variable {A : Type*} [CommRing A] (Λ : PreLambdaStructure A)

/-- **The plethysm of homogeneous symmetric functions is homogeneous**: for `f` of degree `n` and
`g` of degree `d`, with coefficients in a ring with a pre-λ structure, `f[g]` has degree
`n * d`. -/
theorem plethysm_symmetricFunction_mem_summand {n d : ℕ} {f g : SymmetricFunction A}
    (hf : f ∈ summand A (fun k => stableSymmetricSubmodule A k) n)
    (hg : g ∈ summand A (fun k => stableSymmetricSubmodule A k) d) :
    plethysm A (symmetricFunction Λ) g f ∈ summand A (fun k => stableSymmetricSubmodule A k)
      (n * d) := by
  have h := plethysm_mem_graded (Λ := symmetricFunction Λ)
    (summand A fun k => stableSymmetricSubmodule A k) (i := d) (fun k _ => by
      rw [smul_eq_mul]
      exact symmetricFunction_lambda_mem_summand Λ hg k) hf
  rwa [smul_eq_mul] at h

/-- **The plethysm has no components below the product of the degrees**: if `f` is a symmetric
function of degree `n` and the components of `g` of degree less than `d` vanish, then the
components of `f[g]` of degree less than `n * d` vanish. For `d = 1`, the components of `f[g]` of
degree less than `n` vanish when `g` has no constant term. -/
theorem plethysm_symmetricFunction_apply_eq_zero_of_lt {n d : ℕ} {f g : SymmetricFunction A}
    (hf : f ∈ summand A (fun k => stableSymmetricSubmodule A k) n) (hg : ∀ m < d, g m = 0)
    {k : ℕ} (hk : k < n * d) : plethysm A (symmetricFunction Λ) g f k = 0 := by
  have h := decompose_plethysm_eq_zero_of_lt (Λ := symmetricFunction Λ)
    (summand A fun k => stableSymmetricSubmodule A k)
    (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
    (fun m hm => by rw [coe_decompose_summand, hg m hm, map_zero]) hf hk
  rwa [coe_decompose_summand, map_eq_zero_iff _ (of_injective k)] at h

end SymmetricFunction

end SymmetricFunction

end TauCeti
