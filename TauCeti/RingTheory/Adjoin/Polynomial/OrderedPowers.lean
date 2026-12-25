/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Ordered products of powers of integral elements

Monic annihilating polynomials bound the exponents needed to span ordered products of powers,
even when the elements of the algebra do not commute.
-/

public section

open Polynomial

namespace TauCeti.Algebra

/-- An ordered product of powers of elements with monic annihilators lies in the span of
ordered products with each exponent strictly below the degree of its annihilator. -/
theorem orderedPowerProduct_mem_span_bounded {R B : Type*} [CommRing R] [Semiring B]
    [Algebra R B] {n : ℕ} (x : Fin n → B) {p : Fin n → R[X]} (hp : ∀ i, (p i).Monic)
    (hz : ∀ i, aeval (x i) (p i) = 0) (a : Fin n → ℕ) :
    (List.ofFn fun i => x i ^ a i).prod ∈ Submodule.span R
      (Set.range fun b : ∀ i, Fin (p i).natDegree =>
        (List.ofFn fun i => x i ^ (b i).val).prod) := by
  classical
  let S (i : Fin n) : Set B := Set.range fun b : Fin (p i).natDegree => x i ^ b.val
  let product := MultilinearMap.mkPiAlgebraFin R n B
  have hx (i : Fin n) : x i ^ a i ∈ Submodule.span R (S i) := by
    simpa only [aeval_X_pow] using (hp i).aeval_mem_span_pow (hz i) (Polynomial.X ^ a i)
  have hset : product '' Set.univ.pi S ⊆ Set.range
      (fun b : ∀ i, Fin (p i).natDegree => (List.ofFn fun i => x i ^ (b i).val).prod) := by
    rintro _ ⟨z, h, rfl⟩
    choose b hb using fun i => h i (Set.mem_univ i)
    exact ⟨b, by simp only [product, MultilinearMap.mkPiAlgebraFin_apply, hb]⟩
  exact Submodule.span_mono hset (product.map_mem_span_image_pi S hx)

end TauCeti.Algebra
