/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Points of affine space with étale coordinates

Let `R` be a commutative ring, `K` a separably closed field over `R` and `P` a nonzero polynomial
over `K`. This file finds a point of affine space over `K` at which `P` does not vanish and whose
coordinates come from an étale `R`-algebra `E`: there are elements `eᵢ` of `E` and a homomorphism `χ
: E → K` over `R` with `P (χ eᵢ) ≠ 0` (`MvPolynomial.exists_etale_aeval_ne_zero`). In geometric
terms, every nonempty open subset of the fibre of `𝔸ⁿ_R` over a geometric point meets the image of a
morphism `Spec E ⟶ 𝔸ⁿ_R` with `Spec E` étale over `R`.

The coordinates are roots of unity. The algebra `E` is `R[1/n, x]/(xⁿ - 1)` for an integer `n` that
is invertible in `K` and larger than the degree of `P`; a nonzero polynomial does not vanish on all
points whose coordinates are `n`-th roots of unity.

These points are used to cut a smooth atlas of a stack down to an étale one.

## Main results

* `MvPolynomial.exists_etale_aeval_ne_zero`: the existence of the point.
-/

public section

open Polynomial

universe u v w

/-- The standard étale pair of `R[1/n, x]/(xⁿ - 1)`. -/
private noncomputable def rootsOfUnityPair (R : Type u) [CommRing R] (n : ℕ) (hn : n ≠ 0) :
    StandardEtalePair R where
  f := X ^ n - 1
  monic_f := monic_X_pow_sub_C 1 hn
  g := C (n : R)
  cond := ⟨X, -C (n : R), 1, by
    have : (X : R[X]) ^ (n - 1) * X = X ^ n := pow_sub_one_mul hn X
    simp only [derivative_sub, derivative_X_pow, derivative_one]
    linear_combination C (n : R) * this⟩

namespace MvPolynomial

/-- The case of finitely many variables of `MvPolynomial.exists_etale_aeval_ne_zero`. -/
private theorem exists_etale_aeval_ne_zero_of_finite (R : Type u) [CommRing R] {K : Type v}
    [Field K] [IsSepClosed K] [Algebra R K] {σ : Type w} [Finite σ] {P : MvPolynomial σ K}
    (hP : P ≠ 0) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E) (e : σ → E)
      (χ : E →ₐ[R] K), eval (χ ∘ e) P ≠ 0 := by
  -- `n` is invertible in `K` and larger than the degree of `P`.
  obtain ⟨n, hnK, hn⟩ : ∃ n : ℕ, (n : K) ≠ 0 ∧ P.totalDegree < n := by
    by_cases h : ((P.totalDegree + 1 : ℕ) : K) = 0
    · refine ⟨P.totalDegree + 2, fun h' ↦ one_ne_zero (α := K) ?_, by lia⟩
      push_cast at h h'
      linear_combination h' - h
    · exact ⟨_, h, by lia⟩
  have : NeZero (n : K) := ⟨hnK⟩
  have hn0 : n ≠ 0 := by lia
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  -- `P` does not vanish on all points whose coordinates are powers of `ζ`.
  obtain ⟨a, ha⟩ : ∃ a : σ → ℕ, eval (fun i ↦ ζ ^ a i) P ≠ 0 := by
    classical
    by_contra! h
    let S : Finset K := (Finset.range n).image (ζ ^ ·)
    have hS : S.card = n := by
      rw [Finset.card_image_of_injOn fun i hi j hj hij ↦
        hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij, Finset.card_range]
    refine hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ S) (fun i ↦ ?_) fun x hx ↦ ?_)
    · exact hS ▸ (degreeOf_le_totalDegree P i).trans_lt hn
    · choose a _ ha using fun i ↦ Finset.mem_image.1 (hx i)
      simpa only [ha] using h a
  let p := rootsOfUnityPair R n hn0
  have hp : p.HasMap ζ := ⟨by simp [p, rootsOfUnityPair, hζ.pow_eq_one],
    by simpa [p, rootsOfUnityPair] using hnK⟩
  exact ⟨p.Ring, inferInstance, inferInstance, inferInstance, fun i ↦ p.X ^ a i, p.lift ζ hp,
    by simpa [Function.comp_def] using ha⟩

/-- **Points with étale coordinates.** Let `K` be a separably closed field over a commutative ring
`R`, and let `P` be a nonzero polynomial over `K`. There are an étale
`R`-algebra `E`, elements `eᵢ` of `E` and a homomorphism `χ : E → K` over `R` such that `P` does not
vanish at the point `(χ eᵢ)`. -/
theorem exists_etale_aeval_ne_zero (R : Type u) [CommRing R] {K : Type v} [Field K]
    [IsSepClosed K] [Algebra R K] {σ : Type w} {P : MvPolynomial σ K} (hP : P ≠ 0) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E) (e : σ → E)
      (χ : E →ₐ[R] K), eval (χ ∘ e) P ≠ 0 := by
  classical
  obtain ⟨s, Q, rfl⟩ := exists_finset_rename P
  obtain ⟨E, _, _, _, e, χ, h⟩ :=
    exists_etale_aeval_ne_zero_of_finite R (P := Q) (by rintro rfl; simp at hP)
  refine ⟨E, _, _, inferInstance, fun i ↦ if hi : i ∈ s then e ⟨i, hi⟩ else 0, χ, ?_⟩
  rw [eval_rename]
  convert h
  ext i
  simp

end MvPolynomial
