/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.AnalyticSubst
public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.Basic

/-!
# Analytic substitution into the integral Monsky–Washnitzer algebra

Let `R` be a complete ultrametric normed ring and `R°` its closed unit ball. For integral
overconvergent series `g₁, …, g_k ∈ R°⟨Y⟩†`, analytic substitution `f ↦ f(g)` of overconvergent
series (`TauCeti.Dagger.washnitzerAlgebra.analyticSubst`) contracts the Gauss norm, so it carries
`R°⟨X₁, …, X_k⟩†` into `R°⟨Y⟩†`. This gives an `R°`-algebra homomorphism
`R°⟨X⟩† → R°⟨Y⟩†` extending the polynomial evaluation `R°[X] → R°⟨Y⟩†`, `Xᵢ ↦ gᵢ`.

Combined with `TauCeti.Dagger.intWashnitzerAlgebra.algHom_ext` (in `IntegralWashnitzer/Basic`),
which says that over a normed field `K` a `K°`-algebra homomorphism out of `K°⟨X⟩†` into a target
separated for the adic topology of a nonzero `ϖ ∈ K°` is determined by the images of the
variables, this gives the universal property of `K°⟨X⟩†` among quotients of integral
Monsky–Washnitzer algebras, from which the universal property of weak completions follows
(van der Put, §2).

## Main definitions

* `TauCeti.Dagger.intWashnitzerAlgebra.analyticSubst`: the substitution
  `R°⟨X₁, …, X_k⟩† →ₐ[R°] R°⟨Y⟩†`, `f ↦ f(g)`.

## Main results

* `TauCeti.Dagger.intWashnitzerAlgebra.analyticSubst_comp_ofMvPolynomial`: on polynomials the
  substitution is polynomial evaluation at `g`.

## References

* M. van der Put, *The cohomology of Monsky and Washnitzer*, Mém. Soc. Math. France 23 (1986),
  §2.
-/

public section

namespace TauCeti.Dagger.intWashnitzerAlgebra

section AnalyticSubst

variable {k : ℕ} {τ R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [CompleteSpace R] (g : Fin k → intWashnitzerAlgebra τ R)

/-- **Analytic substitution of integral overconvergent series.** For `g₁, …, g_k ∈ R°⟨Y⟩†`, the
`R°`-algebra homomorphism `R°⟨X₁, …, X_k⟩† → R°⟨Y⟩†` sending `f = ∑ₜ fₜ Xᵗ` to the convergent
sum `∑ₜ fₜ gᵗ`, the restriction of `TauCeti.Dagger.washnitzerAlgebra.analyticSubst`. -/
noncomputable def analyticSubst :
    intWashnitzerAlgebra (Fin k) R →ₐ[Subring.unitClosedBall R] intWashnitzerAlgebra τ R where
  toFun f := ⟨washnitzerAlgebra.analyticSubst (fun i ↦ toWashnitzerAlgebra τ R (g i))
      (fun i ↦ norm_toWashnitzerAlgebra_le_one (g i)) (toWashnitzerAlgebra (Fin k) R f),
    mem_intWashnitzerAlgebra_iff_norm_le_one.2 <|
      (washnitzerAlgebra.norm_analyticSubst_le _ _ _).trans
        (norm_toWashnitzerAlgebra_le_one f)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' f f' := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' f f' := Subtype.ext (by simp)
  commutes' a := Subtype.ext (by simp [MvPowerSeries.algebraMap_apply])

/-- Integral analytic substitution is analytic substitution of the underlying overconvergent
series. -/
@[simp]
theorem toWashnitzerAlgebra_analyticSubst (f : intWashnitzerAlgebra (Fin k) R) :
    toWashnitzerAlgebra τ R (analyticSubst g f) =
      washnitzerAlgebra.analyticSubst (fun i ↦ toWashnitzerAlgebra τ R (g i))
        (fun i ↦ norm_toWashnitzerAlgebra_le_one (g i)) (toWashnitzerAlgebra (Fin k) R f) :=
  toWashnitzerAlgebra_mk _ _

/-- Integral analytic substitution sends the variable `Xᵢ` to `gᵢ`. -/
theorem analyticSubst_ofMvPolynomial_X (i : Fin k) :
    analyticSubst g (ofMvPolynomial (Fin k) R (MvPolynomial.X i)) = g i := by
  apply toWashnitzerAlgebra_injective
  rw [toWashnitzerAlgebra_analyticSubst, ← washnitzerAlgebra.analyticSubst_X _
    (fun i ↦ norm_toWashnitzerAlgebra_le_one (g i)) i]
  congr 1
  exact Subtype.ext (by simp [washnitzerAlgebra.coe_X])

/-- On polynomials, integral analytic substitution is polynomial evaluation at `g`. -/
theorem analyticSubst_comp_ofMvPolynomial :
    (analyticSubst g).comp (ofMvPolynomial (Fin k) R) = MvPolynomial.aeval g :=
  MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, analyticSubst_ofMvPolynomial_X, MvPolynomial.aeval_X]

/-- Integral analytic substitution sends a polynomial `p` to its value `p(g)`. -/
@[simp]
theorem analyticSubst_ofMvPolynomial (p : MvPolynomial (Fin k) (Subring.unitClosedBall R)) :
    analyticSubst g (ofMvPolynomial (Fin k) R p) = MvPolynomial.aeval g p :=
  DFunLike.congr_fun (analyticSubst_comp_ofMvPolynomial g) p

end AnalyticSubst

end TauCeti.Dagger.intWashnitzerAlgebra
