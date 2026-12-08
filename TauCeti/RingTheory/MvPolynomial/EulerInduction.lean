/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.PoincareLemma

/-!
# Induction over polynomials killed by prescribed second derivatives

Let `K` be a field of characteristic zero and `r` a relation on the variables `σ`. Call a
polynomial `P ∈ K[X_σ]` *`r`-harmonic* if `∂_i ∂_j P = 0` whenever `r i j`. A submodule `S` of
`K[X_σ]` contains every `r`-harmonic polynomial as soon as `1 ∈ S` and `X_j P ∈ S` for every
`P ∈ S` with `∂_i P = 0` whenever `r i j`. The proof inducts on the degree of a homogeneous
component and writes `(n + 1) P_{n+1} = ∑ j, X_j (∂_j P)_n` by Euler's identity; the first
derivatives of an `r`-harmonic polynomial are again `r`-harmonic.

## Main results

* `MvPolynomial.mem_of_pderiv_pderiv_eq_zero`: the induction principle.

## Provenance

Adapted from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file `src/Lib/Weil/Fock/OscillatorPair.lean`
(`New.Fock.harmonic_induction`).
-/

public section

namespace MvPolynomial

variable {σ K : Type*} [Finite σ] [Field K] [CharZero K]

/-- Let `r` be a relation on the variables and `S` a submodule of `K[X_σ]` containing `1` and
containing `X_j P` whenever `P ∈ S` and `∂_i P = 0` for every `i` with `r i j`. Then `S`
contains every polynomial `P` with `∂_i ∂_j P = 0` whenever `r i j`. -/
theorem mem_of_pderiv_pderiv_eq_zero {r : σ → σ → Prop} (S : Submodule K (MvPolynomial σ K))
    (h_one : 1 ∈ S) (h_mul : ∀ j, ∀ P ∈ S, (∀ i, r i j → pderiv i P = 0) → X j * P ∈ S)
    {P : MvPolynomial σ K} (hP : ∀ i j, r i j → pderiv i (pderiv j P) = 0) : P ∈ S := by
  have := Fintype.ofFinite σ
  -- Every homogeneous component lies in `S`, by induction on its degree.
  have h_comp (n : ℕ) : ∀ P : MvPolynomial σ K, (∀ i j, r i j → pderiv i (pderiv j P) = 0) →
      homogeneousComponent n P ∈ S := by
    induction n with
    | zero =>
      intro P _
      rw [homogeneousComponent_zero, C_eq_smul_one]
      exact S.smul_mem _ h_one
    | succ n ih =>
      intro P hP
      -- Euler's identity for the component of degree `n + 1`.
      have h_euler : ((n + 1 : ℕ) : K) • homogeneousComponent (n + 1) P =
          ∑ j, X j * homogeneousComponent n (pderiv j P) := by
        simp only [homogeneousComponent_pderiv,
          (homogeneousComponent_mem (n + 1) P).sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]
      rw [← S.smul_mem_iff (NeZero.natCast_ne (n + 1) K), h_euler]
      refine Submodule.sum_mem _ fun j _ ↦ h_mul j _ (ih _ fun i k hik ↦ ?_) fun i hij ↦ ?_
      · rw [pderiv_comm k j, pderiv_comm i j, hP i k hik, map_zero]
      · cases n with
        | zero => simp [homogeneousComponent_zero]
        | succ m => rw [← homogeneousComponent_pderiv, hP i j hij, map_zero]
  rw [← P.sum_homogeneousComponent]
  exact Submodule.sum_mem _ fun n _ ↦ h_comp n P hP

end MvPolynomial
