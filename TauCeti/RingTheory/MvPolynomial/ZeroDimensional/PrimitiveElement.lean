/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.ZeroLocus
import TauCeti.Algebra.Module.Submodule.Union
import TauCeti.FieldTheory.Minpoly.AlgHom
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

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
* `Ideal.injOn_zeroLocus_of_aeval_mk_surjective`: conversely, over any field extension `K` and
  without finiteness, if the class of `f` generates `A` then `f` separates the points of `I`,
  since an algebra homomorphism out of `A` is determined by its value at a generator. Together,
  `Ideal.aeval_mk_surjective_iff_injOn_zeroLocus`.
* `Ideal.exists_surjective_aeval_linearForm`: if `σ` is finite and `k` infinite, some linear form
  `ℓ = ∑ i, c i • X i` with coefficients in `k` separates the points
  (`Set.Finite.exists_injOn_sum_smul`), so its class generates `A` and
  `A ≅ k[T] ⧸ (minpoly k ℓ)`.
* `Ideal.exists_injOn_zeroLocus_comap_linearSubst`: if `σ` is finite, `k` infinite and `I` has
  finitely many points over `K`, an invertible linear change of variables `M` makes a chosen
  coordinate `j` separate the points of the pulled-back ideal `J = I.comap (linearSubst M)`.
  The separating form `ℓ` is completed to an invertible matrix whose row `j` is `ℓ`
  (`Matrix.exists_isUnit_det_row_eq`), and the points of `J` are the images of those of `I`
  (`Ideal.zeroLocus_comap_linearSubst`).
* `Ideal.exists_injOn_zeroLocus_and_surjective_aeval_comap_linearSubst`: if moreover `A` is
  finite-dimensional with at least `dim A` points over `K`, then for the same change of variables
  the class of `X j` also generates `MvPolynomial σ k ⧸ J` as a `k`-algebra. That quotient is
  isomorphic to `A` (`Ideal.quotientComapLinearSubstEquiv`), and `J` has as many points as `I`
  (`Ideal.card_zeroLocus_comap_linearSubst`). This is the linear change of coordinates before the
  shape lemma (Sturmfels, *Solving Systems of Polynomial Equations*, p. 15, the sentence before
  Proposition 2.3): with `j` the last variable, `J` has distinct last coordinates and its last
  variable generates its quotient.

Neither hypothesis of `Ideal.exists_surjective_aeval_linearForm`, that `k` is infinite and that
`I` has at least `dim A` points, can be dropped in general. Over `𝔽₂` the ideal
`(x² - x, y² - y)` has the four points of `𝔽₂²` and `dim A = 4`, while every linear form `ℓ`
satisfies `ℓ² = ℓ` in `A`; more generally, for at least two variables the conclusion holds for
every such ideal exactly when `k` is infinite
(`TauCeti.infinite_iff_forall_exists_surjective_aeval_linearForm`). Over `ℚ` every linear form in
`ℚ[x, y] ⧸ (x², y²)` has `ℓ³ = 0`, while `dim A = 4`; over every field no element generates this
quotient (`MvPolynomial.not_surjective_aeval_mk_span_range_X_sq`).
-/

public section

open MvPolynomial Module

namespace Ideal

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K] (I : Ideal (MvPolynomial σ k))

/-- If the class of a polynomial `f` generates the quotient by `I` as a `k`-algebra, then `f`
takes pairwise distinct values at the points of `I` over any field extension `K` of `k`: a point
is determined by its evaluation homomorphism on the quotient, and this homomorphism by its value
at the generator. -/
theorem injOn_zeroLocus_of_aeval_mk_surjective (f : MvPolynomial σ k)
    (hsurj : Function.Surjective (Polynomial.aeval (R := k) (Ideal.Quotient.mk I f))) :
    (zeroLocus K I).InjOn fun a ↦ aeval a f := by
  intro a ha b hb hab
  have hadj : Algebra.adjoin k {Ideal.Quotient.mk I f} = ⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
    exact hsurj
  have h := AlgHom.ext_of_adjoin_eq_top hadj (φ₁ := zeroLocusEquivAlgHom I ⟨a, ha⟩)
    (φ₂ := zeroLocusEquivAlgHom I ⟨b, hb⟩)
    (Set.eqOn_singleton.2 (by simpa only [zeroLocusEquivAlgHom_apply_mk] using hab))
  exact congrArg Subtype.val ((zeroLocusEquivAlgHom I).injective h)

/-- **A separating coordinate.** Let `I` be an ideal of `MvPolynomial σ k`, with `σ` finite and
`k` infinite, having finitely many points over a field extension `K` of `k`. For every variable
`j` there is an invertible matrix `M` over `k` such that, after the linear change of variables
by `M`, the `j`-th coordinate takes pairwise distinct values at the points of the pulled-back
ideal `I.comap (linearSubst M)`. -/
theorem exists_injOn_zeroLocus_comap_linearSubst [Fintype σ] [DecidableEq σ] [Infinite k]
    (hI : (zeroLocus K I).Finite) (j : σ) :
    ∃ M : GL σ k, Set.InjOn (fun a ↦ a j)
      (zeroLocus K (I.comap (linearSubst M.val : MvPolynomial σ k →+* MvPolynomial σ k))) := by
  -- Separating `0` from the `j`-th basis vector as well forces the coefficient `c j` to be
  -- nonzero, so that `c` is a row of an invertible matrix.
  obtain ⟨c, hc⟩ := ((hI.insert (Pi.single j 1)).insert 0).exists_injOn_sum_smul (k := k)
  have hcj : c j ≠ 0 := fun h ↦ by
    have hsum : ∑ i, c i • (0 : σ → K) i = ∑ i, c i • (Pi.single j 1 : σ → K) i := by
      simp [Pi.single_apply, h]
    simpa using congrFun (hc (by simp) (by simp) hsum) j
  obtain ⟨A, hA, hrow⟩ := Matrix.exists_isUnit_det_row_eq j (isUnit_iff_ne_zero.mpr hcj)
  let M : GL σ k := ((Matrix.isUnit_iff_isUnit_det A).mpr hA).unit
  have hcoord (x : σ → K) : (M.val.map (algebraMap k K)).mulVec x j = ∑ i, c i • x i := by
    simp [M, Matrix.mulVec, dotProduct, ← hrow, Algebra.smul_def]
  refine ⟨M, ?_⟩
  rw [zeroLocus_comap_linearSubst]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  rw [hc (by simp [ha]) (by simp [hb]) ((hcoord a).symm.trans (hab.trans (hcoord b)))]

variable [Module.Finite k (MvPolynomial σ k ⧸ I)]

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

/-- Let `I` be an ideal of `MvPolynomial σ k` with finite-dimensional quotient `A`, having at
least `dim A` points over a field extension `K` of `k`. The class of a polynomial `f` generates
`A` as a `k`-algebra exactly when `f` takes pairwise distinct values at these points. -/
theorem aeval_mk_surjective_iff_injOn_zeroLocus (f : MvPolynomial σ k)
    (hcard : finrank k (MvPolynomial σ k ⧸ I) ≤ Nat.card (zeroLocus K I)) :
    Function.Surjective (Polynomial.aeval (R := k) (Ideal.Quotient.mk I f)) ↔
      (zeroLocus K I).InjOn fun a ↦ aeval a f :=
  ⟨I.injOn_zeroLocus_of_aeval_mk_surjective f, I.aeval_mk_surjective_of_injOn_zeroLocus f hcard⟩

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

/-- **The linear change of coordinates before the shape lemma.** Let `I` be an ideal of
`MvPolynomial σ k`, with `σ` finite and `k` infinite, whose quotient `A` is finite-dimensional
and has at least `dim A` points over a field extension `K` of `k`. For every variable `j` there
is an invertible matrix `M` over `k` such that the pulled-back ideal
`J = I.comap (linearSubst M)`, whose quotient is isomorphic to `A`
(`Ideal.quotientComapLinearSubstEquiv`) and which has as many points as `I`
(`Ideal.card_zeroLocus_comap_linearSubst`), has pairwise distinct `j`-th coordinates at its
points, and the class of `X j` generates `MvPolynomial σ k ⧸ J` as a `k`-algebra. -/
theorem exists_injOn_zeroLocus_and_surjective_aeval_comap_linearSubst [Fintype σ]
    [DecidableEq σ] [Infinite k]
    (hcard : finrank k (MvPolynomial σ k ⧸ I) ≤ Nat.card (zeroLocus K I)) (j : σ) :
    ∃ M : GL σ k,
      Set.InjOn (fun a ↦ a j)
          (zeroLocus K (I.comap (linearSubst M.val : MvPolynomial σ k →+* MvPolynomial σ k))) ∧
        Function.Surjective (Polynomial.aeval (R := k) (Ideal.Quotient.mk
          (I.comap (linearSubst M.val : MvPolynomial σ k →+* MvPolynomial σ k)) (X j))) := by
  obtain ⟨M, hM⟩ := I.exists_injOn_zeroLocus_comap_linearSubst (I.finite_zeroLocus K) j
  let e := (I.quotientComapLinearSubstEquiv M).toLinearEquiv
  have : Module.Finite k
      (MvPolynomial σ k ⧸ I.comap (linearSubst M.val : MvPolynomial σ k →+* MvPolynomial σ k)) :=
    Module.Finite.equiv e.symm
  refine ⟨M, hM, aeval_mk_surjective_of_injOn_zeroLocus (K := K) _ _ ?_ ?_⟩
  · rwa [e.finrank_eq, card_zeroLocus_comap_linearSubst]
  · simpa using hM

end Ideal
