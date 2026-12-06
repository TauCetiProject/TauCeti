/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Etale.Reduced
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# The number of points of a zero-dimensional ideal

Let `I` be an ideal of `k[X_σ]` over a perfect field `k` whose quotient `A = k[X_σ] ⧸ I` is
finite-dimensional. Its points `zeroLocus K I` in a separably closed (for instance algebraically
closed) extension `K` of `k` number exactly `finrank k A` if and only if `I` is radical
(`MvPolynomial.card_zeroLocus_eq_finrank_iff_isRadical`).

A point `a : σ → K` of `I` is the same as the `k`-algebra map `A → K` sending the class of `X i`
to `a i`, so this is the count of points of a finite algebra over a perfect field,
`TauCeti.card_algHom_eq_finrank_iff_isReduced`, applied to `A`, which is reduced exactly when
`I` is radical. Perfectness is needed: over `k = 𝔽₂(t)` the prime ideal `(X ^ 2 + t)` has a
two-dimensional quotient and a single point over an algebraic closure.

## References

* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.1 (the related count of points with multiplicity).
-/

public section

namespace MvPolynomial

/-- **A zero-dimensional ideal has as many points as the dimension of its quotient exactly when
it is radical.** Let `k` be a perfect field, `K` a separably closed field extending `k`, and `I`
an ideal of `MvPolynomial σ k` whose quotient is finite-dimensional over `k`. The number of points
of `I` with coordinates in `K` equals the dimension of the quotient if and only if `I` is
radical. -/
theorem card_zeroLocus_eq_finrank_iff_isRadical {σ k : Type*} [Field k] [PerfectField k]
    (K : Type*) [Field K] [IsSepClosed K] [Algebra k K] (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    Nat.card (zeroLocus K I) = Module.finrank k (MvPolynomial σ k ⧸ I) ↔ I.IsRadical := by
  -- A point of `I` is the same as a `k`-algebra map from the quotient to `K`.
  have hcomp (φ : MvPolynomial σ k ⧸ I →ₐ[k] K) :
      aeval (fun i ↦ φ (Ideal.Quotient.mk I (X i))) = φ.comp (Ideal.Quotient.mkₐ k I) :=
    algHom_ext fun i ↦ by simp
  have hpt (φ : MvPolynomial σ k ⧸ I →ₐ[k] K) :
      (fun i ↦ φ (Ideal.Quotient.mk I (X i))) ∈ zeroLocus K I := fun p hp ↦ by
    rw [hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp,
      map_zero]
  let e : (MvPolynomial σ k ⧸ I →ₐ[k] K) ≃ zeroLocus K I :=
    Equiv.ofBijective (fun φ ↦ ⟨_, hpt φ⟩)
      ⟨fun φ ψ h ↦ Ideal.Quotient.algHom_ext k <| by
          rw [← hcomp, ← hcomp]
          exact congrArg aeval (congrArg Subtype.val h),
        fun a ↦ ⟨Ideal.Quotient.liftₐ I (aeval a.val) a.property, Subtype.ext <| funext fun i ↦ by
          simpa using DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I _ a.property) (X i)⟩⟩
  rw [← Nat.card_congr e, TauCeti.card_algHom_eq_finrank_iff_isReduced,
    Ideal.isRadical_iff_quotient_reduced]

end MvPolynomial
