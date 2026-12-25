/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Degree
import TauCeti.Algebra.Polynomial.EvenComp

/-!
# Subrings of polynomial rings that are not factorially closed

The ring of invariants of an exponential map on a domain is factorially closed, and a factorially
closed subring of a domain is algebraically closed in it. The two examples here show what these
statements exclude, and that the second has no converse.

* `k[x²] ⊆ k[x]` is not factorially closed, because `x * x` lies in it and `x` does not. So over a
  domain `k` it is not the ring of invariants of any exponential map on `k[x]`.
* `k[xy] ⊆ k[x, y]` is not factorially closed, because `x * y` lies in it and `x` does not, but over
  a domain `k` it is algebraically closed in `k[x, y]`.

## Main results

* `TauCeti.Polynomial.not_isFactoriallyClosed_adjoin_X_sq`,
  `TauCeti.ExponentialMap.invariants_toSubring_ne_adjoin_X_sq`: the first example.
* `TauCeti.MvPolynomial.not_isFactoriallyClosed_adjoin_X_mul_X`,
  `TauCeti.MvPolynomial.mem_adjoin_X_mul_X_of_isAlgebraic`: the second example.
-/

public section

namespace TauCeti

variable {k : Type*} [CommRing k]

section OneVariable

open _root_.Polynomial

/-- `k[x²]` is not factorially closed in `k[x]`. -/
theorem Polynomial.not_isFactoriallyClosed_adjoin_X_sq [Nontrivial k] :
    ¬ (Algebra.adjoin k {(X : k[X]) ^ 2}).toSubring.IsFactoriallyClosed := fun h ↦ by
  refine X_notMem_adjoin_X_sq (R := k) (Subalgebra.mem_toSubring.mp ?_)
  refine h.mem_of_mul_mem_left (b := X) ?_ ?_
  · simp [← sq, Algebra.self_mem_adjoin_singleton]
  · simpa only [← sq] using (monic_X_pow (R := k) 2).ne_zero

/-- `k[x²]` is not the ring of invariants of any exponential map on `k[x]`, over any ring of
scalars. -/
theorem ExponentialMap.invariants_toSubring_ne_adjoin_X_sq [IsDomain k] {R : Type*}
    [CommRing R] [Algebra R k[X]] (φ : ExponentialMap R k[X]) :
    φ.invariants.toSubring ≠ (Algebra.adjoin k {(X : k[X]) ^ 2}).toSubring := fun h ↦
  Polynomial.not_isFactoriallyClosed_adjoin_X_sq (h ▸ φ.isFactoriallyClosed_invariants)

end OneVariable

section TwoVariables

open _root_.MvPolynomial

/-- `k[xy]` is not factorially closed in `k[x, y]`. -/
theorem MvPolynomial.not_isFactoriallyClosed_adjoin_X_mul_X [Nontrivial k] :
    ¬ (Algebra.adjoin k {(X 0 * X 1 : MvPolynomial (Fin 2) k)}).toSubring.IsFactoriallyClosed :=
  fun h ↦ by
  -- the specialisation `x ↦ x`, `y ↦ 0` sends `k[xy]` to constants
  let ψ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := aeval ![Polynomial.X, 0]
  let χ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := aeval ![1, Polynomial.X]
  have h0 : (X 0 * X 1 : MvPolynomial (Fin 2) k) ≠ 0 := fun h ↦
    Polynomial.X_ne_zero (R := k) <| by simpa [χ] using congrArg χ h
  have hX : (X 0 : MvPolynomial (Fin 2) k) ∈ Algebra.adjoin k {X 0 * X 1} :=
    h.mem_of_mul_mem_left (Algebra.self_mem_adjoin_singleton k _) h0
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hX
  obtain ⟨f, hf⟩ := hX
  have hdeg := congrArg (fun p ↦ (ψ p).natDegree) hf
  simp [ψ, ← Polynomial.aeval_algHom_apply, ← Polynomial.coeff_zero_eq_aeval_zero'] at hdeg

/-- `k[xy]` is algebraically closed in `k[x, y]` when `k` is a domain. With
`TauCeti.MvPolynomial.not_isFactoriallyClosed_adjoin_X_mul_X`, this shows that being factorially
closed is strictly stronger than being algebraically closed in the ambient domain. -/
theorem MvPolynomial.mem_adjoin_X_mul_X_of_isAlgebraic [IsDomain k] {a : MvPolynomial (Fin 2) k}
    (ha : IsAlgebraic (Algebra.adjoin k {(X 0 * X 1 : MvPolynomial (Fin 2) k)}) a) :
    a ∈ Algebra.adjoin k {(X 0 * X 1 : MvPolynomial (Fin 2) k)} := by
  -- `ψ : x ↦ 1, y ↦ z` followed by `ι : z ↦ xy` is a retraction onto `k[xy]`
  let ψ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := aeval ![1, Polynomial.X]
  let ι : Polynomial k →ₐ[k] MvPolynomial (Fin 2) k := Polynomial.aeval (X 0 * X 1)
  have hψι (p : Polynomial k) : ψ (ι p) = p := by
    simp [ψ, ι, ← Polynomial.aeval_algHom_apply]
  have hι (p : Polynomial k) : ι p ∈ Algebra.adjoin k {(X 0 * X 1 : MvPolynomial (Fin 2) k)} :=
    Polynomial.aeval_mem_adjoin_singleton k _
  by_contra hmem
  have h0 : a - ι (ψ a) ≠ 0 := fun h ↦ hmem (sub_eq_zero.mp h ▸ hι _)
  -- an algebraic element of the kernel of `ψ` divides a nonzero element of `k[xy]` in that kernel
  obtain ⟨⟨r, hr⟩, hr0, hdvd⟩ := (ha.sub (isAlgebraic_algebraMap
    (⟨_, hι (ψ a)⟩ : Algebra.adjoin k {(X 0 * X 1 : MvPolynomial (Fin 2) k)}))).exists_ne_zero_dvd
      (mem_nonZeroDivisors_of_ne_zero h0)
  obtain ⟨p, rfl⟩ : ∃ p, ι p = r := by
    rwa [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hr
  have hp : ψ (a - ι (ψ a)) ∣ ψ (ι p) := map_dvd ψ hdvd
  rw [map_sub, hψι, hψι, sub_self, zero_dvd_iff] at hp
  exact hr0 (Subtype.ext (by simp [hp]))

end TwoVariables

end TauCeti
