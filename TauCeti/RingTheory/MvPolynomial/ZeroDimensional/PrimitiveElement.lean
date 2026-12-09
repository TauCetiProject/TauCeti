/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.ZeroLocus
import TauCeti.Algebra.Module.Submodule.Union
import TauCeti.FieldTheory.Minpoly.AlgHom

/-!
# A linear form generating a zero-dimensional quotient

Let `I` be an ideal of `MvPolynomial σ k` over a field `k` whose quotient
`A = MvPolynomial σ k ⧸ I` is finite-dimensional, and let `K` be a field extension of `k` over
which `I` has at least `dim A` points (by `card_algHom_le_finrank` it then has exactly `dim A`).
Each point `a` gives the `k`-algebra homomorphism `A →ₐ[k] K` evaluating at `a`
(`Ideal.zeroLocusEquivAlgHom`), and there are finitely many points (`Ideal.finite_zeroLocus`).

* `Ideal.aeval_mk_surjective_of_injOn_zeroLocus`: if a polynomial `f` takes pairwise distinct
  values at the points of `I` over `K`, its class generates `A` as a `k`-algebra. These values
  are the values of the class of `f` under the evaluation homomorphisms, so this is
  `TauCeti.aeval_surjective_of_injective_algHom_apply`.
* `Ideal.exists_surjective_aeval_linearForm`: if `σ` is finite and `k` infinite, some linear form
  `ℓ = ∑ i, c i • X i` with coefficients in `k` separates the points
  (`Set.Finite.exists_injOn_sum_smul`), so its class generates `A` and
  `A ≅ k[T] ⧸ (minpoly k ℓ)`. Such a generator is what the linear change of coordinates before
  the shape lemma provides (Sturmfels, *Solving Systems of Polynomial Equations*, p. 15, the
  sentence before Proposition 2.3): a nonzero generating form `ℓ` can be completed to a linear
  coordinate system whose last coordinate is `ℓ`.

Neither hypothesis of `Ideal.exists_surjective_aeval_linearForm`, that `k` is infinite and that
`I` has at least `dim A` points, can be dropped in general. Over `𝔽₂` the ideal
`(x² - x, y² - y)` has the four points of `𝔽₂²` and `dim A = 4`, while every linear form `ℓ`
satisfies `ℓ² = ℓ` in `A`; more generally, for at least two variables the conclusion holds for
every such ideal exactly when `k` is infinite
(`TauCeti.infinite_iff_forall_exists_surjective_aeval_linearForm`). Over `ℚ` every linear form in
`ℚ[x, y] ⧸ (x², y²)` has `ℓ³ = 0`, while `dim A = 4`.
-/

public section

open MvPolynomial Module

namespace Ideal

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K] (I : Ideal (MvPolynomial σ k))
  [Module.Finite k (MvPolynomial σ k ⧸ I)]

/-- Let `I` be an ideal of `MvPolynomial σ k` with finite-dimensional quotient `A`, having at
least `dim A` points over a field extension `K` of `k`. If a polynomial `f` takes pairwise
distinct values at these points, the class of `f` generates `A` as a `k`-algebra. -/
theorem aeval_mk_surjective_of_injOn_zeroLocus (f : MvPolynomial σ k)
    (hcard : finrank k (MvPolynomial σ k ⧸ I) ≤ Nat.card (zeroLocus K I))
    (hinj : (zeroLocus K I).InjOn fun a ↦ aeval a f) :
    Function.Surjective (Polynomial.aeval (R := k) (Ideal.Quotient.mk I f)) := by
  refine TauCeti.aeval_surjective_of_injective_algHom_apply (zeroLocusEquivAlgHom I) hcard
    fun a b hab ↦ Subtype.ext (hinj a.property b.property ?_)
  simpa only [zeroLocusEquivAlgHom_apply_mk] using hab

/-- **A generating linear form.** Let `I` be an ideal of `MvPolynomial σ k`, with `σ` finite and
`k` infinite, whose quotient `A` is finite-dimensional and has at least `dim A` points over a
field extension `K` of `k`. Then some linear form `ℓ = ∑ i, c i • X i` with coefficients in `k`
generates `A` as a `k`-algebra. -/
theorem exists_surjective_aeval_linearForm [Fintype σ] [Infinite k]
    (hcard : finrank k (MvPolynomial σ k ⧸ I) ≤ Nat.card (zeroLocus K I)) :
    ∃ c : σ → k, Function.Surjective
      (Polynomial.aeval (R := k) (Ideal.Quotient.mk I (∑ i, C (c i) * X i))) := by
  obtain ⟨c, hc⟩ := (I.finite_zeroLocus K).exists_injOn_sum_smul (k := k)
  refine ⟨c, I.aeval_mk_surjective_of_injOn_zeroLocus _ hcard ?_⟩
  simpa [Algebra.smul_def] using hc

end Ideal
