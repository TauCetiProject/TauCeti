/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Bimodule.Basic
public import TauCeti.LinearAlgebra.Multilinear.Curry
public import TauCeti.RingTheory.HochschildCohomology.Coboundary
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Hochschild cochains with coefficients in the dual bimodule

Let `A` be an algebra over a commutative semiring `R` and let `N` be an `R`-module. On the dual
bimodule `A →ₗ[R] N`, the scoped instances of `TauCeti.LinearAlgebra.Dual.Bimodule.Basic` give
the actions `(x • f) y = f (y * x)` and `(op x • f) y = f (x * y)`.

Currying the first argument (`TauCeti.multilinearCurryFirstEquiv`) identifies the `N`-valued
cochains in `n + 1` arguments, the degree-`n` cochains on which the Hochschild coboundary `b` of
`TauCeti.RingTheory.CyclicCohomology.Cochain` acts, with the `(A →ₗ[R] N)`-valued cochains in `n`
arguments. Under this identification `b` is the coboundary `δ` with coefficients in the dual
bimodule: the face multiplying `a₀ a₁` is the left action of `a₁`, and the cyclic face
`(aₙ₊₁ a₀, a₁, …, aₙ)` is the right action of `aₙ₊₁`. Thus the cochain complex underlying cyclic
cohomology is the Hochschild complex of `A` with coefficients in its dual.

## Main results

* `TauCeti.hochschildBimoduleCoface_multilinearCurryFirstEquiv`: each coface with coefficients
  in the dual bimodule is the corresponding Hochschild coface of the uncurried cochain.
* `TauCeti.multilinearCurryFirstEquiv_hochschildCoboundary`: currying intertwines `b` and `δ`.
* `TauCeti.hochschildCoboundary_multilinearCurryFirstEquiv_symm`: the same comparison read in
  the other direction.

## References

* A. Connes, *Noncommutative Geometry*, Chapter III, §1.
* J.-L. Loday, *Cyclic Homology*, §§1.5, 2.1.
-/

public section

open MulOpposite

namespace TauCeti

open DualBimodule

variable {R A N : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup N]
  [Module R N] {n : ℕ}

/-- Each coface with coefficients in the dual bimodule is the corresponding Hochschild coface of
the uncurried cochain. -/
theorem hochschildBimoduleCoface_multilinearCurryFirstEquiv (i : Fin (n + 2))
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N) (a : Fin (n + 1) → A) (x : A) :
    hochschildBimoduleCoface R A (A →ₗ[R] N) i
        (multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N φ) a x =
      φ (hochschildFace i (Fin.cons x a)) := by
  induction i using Fin.cases with
  | zero =>
    rw [hochschildBimoduleCoface_zero_apply, smul_linearMap_apply,
      multilinearCurryFirstEquiv_apply_apply,
      ← Fin.castSucc_zero (n := n + 1), hochschildFace_castSucc, Fin.castSucc_zero (n := n + 1),
      Fin.contractNth_zero_cons]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hochschildBimoduleCoface_last_apply, op_smul_linearMap_apply, unop_op,
        multilinearCurryFirstEquiv_apply_apply, hochschildFace_last, ← Fin.succ_last,
        Fin.cons_succ, Fin.cons_zero]
      simp only [Fin.init_def, Fin.cons_succ]
    | cast j =>
      rw [hochschildBimoduleCoface_castSucc_succ_apply, multilinearCurryFirstEquiv_apply_apply,
        Fin.succ_castSucc, hochschildFace_castSucc, ← Fin.succ_castSucc,
        Fin.contractNth_succ_cons]

/-- Under currying of the first argument, the Hochschild coboundary `b` of `N`-valued cochains
is the Hochschild coboundary `δ` with coefficients in the dual bimodule `A →ₗ[R] N`. -/
theorem multilinearCurryFirstEquiv_hochschildCoboundary
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N) :
    multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) N
        (hochschildCoboundary R A N n φ) =
      hochschildBimoduleCoboundary R A (A →ₗ[R] N) n
        (multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N φ) := by
  ext a x
  rw [multilinearCurryFirstEquiv_apply_apply, hochschildCoboundary_apply,
    hochschildBimoduleCoboundary_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, hochschildBimoduleCoface_multilinearCurryFirstEquiv]

/-- Uncurrying the first argument turns the Hochschild coboundary `δ` with coefficients in the
dual bimodule into the Hochschild coboundary `b` of `N`-valued cochains. -/
theorem hochschildCoboundary_multilinearCurryFirstEquiv_symm
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (A →ₗ[R] N)) :
    hochschildCoboundary R A N n
        ((multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) N).symm ψ) =
      (multilinearCurryFirstEquiv (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) N).symm
        (hochschildBimoduleCoboundary R A (A →ₗ[R] N) n ψ) := by
  rw [LinearEquiv.eq_symm_apply, multilinearCurryFirstEquiv_hochschildCoboundary,
    LinearEquiv.apply_symm_apply]

end TauCeti
