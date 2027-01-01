/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.MvPolynomial.Funext

/-!
# Points of affine space with étale coordinates

Let `R` be a commutative ring, `K` a separably closed field over `R` and `P` a nonzero polynomial
over `K`. This file finds a point of affine space over `K` at which `P` does not vanish and whose
coordinates come from an étale `R`-algebra `E`: there are elements `eᵢ` of `E` and a homomorphism `χ
: E → K` over `R` with `P (χ eᵢ) ≠ 0` (`MvPolynomial.exists_etale_eval_ne_zero`). In geometric
terms, every nonempty open subset of the fibre of `𝔸ⁿ_R` over a geometric point meets the image of a
morphism `Spec E ⟶ 𝔸ⁿ_R` with `Spec E` étale over `R`.

The coordinates are roots of unity. The algebra `E` is `R[1/n, x]/(xⁿ - 1)` for an integer `n` that
is invertible in `K` and larger than the degree of `P`; a nonzero polynomial does not vanish on all
points whose coordinates are `n`-th roots of unity.

These points are used to cut a smooth atlas of a stack down to an étale one.

## Main results

* `MvPolynomial.exists_etale_eval_ne_zero`: the existence of the point.

## References

* G. Laumon, L. Moret-Bailly, *Champs algébriques*, Théorème 8.1, and M. Olsson, *Algebraic Spaces
  and Stacks*, Theorem 8.3.3: the proof that an algebraic stack with unramified diagonal is
  Deligne-Mumford slices a smooth atlas over points of affine space. The points built here, with
  coordinates that are roots of unity, serve that step.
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

/-- **Points with étale coordinates.** Let `K` be a separably closed field over a commutative ring
`R`, and let `P` be a nonzero polynomial over `K`. There are an étale
`R`-algebra `E`, elements `eᵢ` of `E` and a homomorphism `χ : E → K` over `R` such that `P` does not
vanish at the point `(χ eᵢ)`. -/
theorem exists_etale_eval_ne_zero (R : Type u) [CommRing R] {K : Type v} [Field K]
    [IsSepClosed K] [Algebra R K] {σ : Type w} {P : MvPolynomial σ K} (hP : P ≠ 0) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E) (e : σ → E)
      (χ : E →ₐ[R] K), eval (χ ∘ e) P ≠ 0 := by
  -- `n` is invertible in `K` and larger than the degree of `P`.
  obtain ⟨n, -, hn, hnK⟩ := TauCeti.exists_prime_lt_natCast_ne_zero K P.totalDegree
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
    -- Otherwise the number `n` of these powers is at most the degree of `P`.
    have hle := (finite_and_ncard_le_of_eval_eq_zero hP (degreeOf_le_totalDegree P)
      (U := (S : Set K)) fun x hx ↦ by
        choose a _ ha using fun i ↦ Finset.mem_image.1 (hx i)
        simpa only [ha] using h a).2
    rw [Set.ncard_coe_finset, hS] at hle
    exact hn.not_ge hle
  let p := rootsOfUnityPair R n hn0
  have hp : p.HasMap ζ := ⟨by simp [p, rootsOfUnityPair, hζ.pow_eq_one],
    by simpa [p, rootsOfUnityPair] using hnK⟩
  exact ⟨p.Ring, inferInstance, inferInstance, inferInstance, fun i ↦ p.X ^ a i, p.lift ζ hp,
    by simpa [Function.comp_def] using ha⟩

end MvPolynomial
