/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Gamma.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Degree.Basic

import TauCeti.Algebra.DirectSum.DegreeTail
import TauCeti.Combinatorics.Enumerative.Inversion
import TauCeti.RingTheory.FilteredAlgebra.Basic
import TauCeti.RingTheory.GradedAlgebra.Degree.Filtration
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.PowerSum

/-!
# Plethysm in the γ-structure

For a pre-λ structure `Λ` on `B` and `x` in `B`, the plethysm `f ↦ f[x]` of symmetric functions
sends `eₙ` to `λⁿ x`. The γ-operations form another pre-λ structure `Λ.gamma` on `B`, whose plethysm
sends `eₙ` to `γⁿ x`. The two differ by an automorphism of the ring of symmetric functions, the same
for every `B` and `x`:

```text
eₙ₊₁ ↦ ∑ j ≤ n, (n choose j) eⱼ₊₁,
```

which is invertible by binomial inversion. So an identity between polynomials in the λ-operations of
one element can be rewritten as an identity in its γ-operations, without denominators.

The plethysm of the γ-structure is the one adapted to the γ-filtration `Fⁿ` of an ideal `I`: for
`x ∈ I`, it sends the symmetric functions without components of degree less than `n` into `Fⁿ`.

## Main definitions

* `TauCeti.SymmetricFunction.gammaEquiv`: the automorphism `eₙ₊₁ ↦ ∑ j ≤ n, (n choose j) eⱼ₊₁`.
* `TauCeti.SymmetricFunction.gammaWeightIdeal`: the polynomials in the `gammaEquiv eⱼ` whose
  monomials have weight at least `n`, where `gammaEquiv eⱼ` has weight `j`. If `1` is a line element
  of the coefficients, then `gammaEquiv eⱼ = γʲ e₁`.

## Main results

* `TauCeti.SymmetricFunction.plethysm_gammaEquiv`: `(gammaEquiv f)[x]` is the plethysm of `f` with
  `x` in the γ-structure.
* `TauCeti.SymmetricFunction.gammaEquiv_of_stableEsymm_eq_gamma_lambda`: `gammaEquiv` sends `eₙ` to
  `γⁿ e₁`, if `1` is a line element of the coefficients.
* `TauCeti.SymmetricFunction.plethysm_gamma_mem_gammaFiltration`: the plethysm in the γ-structure of
  a symmetric function without components of degree less than `n` with an element of `I` lies in
  `Fⁿ`.
* `TauCeti.SymmetricFunction.plethysm_mem_gammaFiltration`: the plethysm with an element of `I`
  sends the polynomials in the `gammaEquiv eⱼ` of weight at least `n` into `Fⁿ`.
* `TauCeti.SymmetricFunction.mem_gammaWeightIdeal_of_natCast_mul_mem`: the quotients by the
  filtration by weight are torsion-free, over coefficients without additive torsion.

## References

* C. A. Weibel, *The K-book*, §II.4, the γ-operations and the γ-filtration.
-/

public noncomputable section

namespace TauCeti

namespace SymmetricFunction

open _root_.DirectSum PreLambdaStructure

variable (R : Type*) [CommRing R]

/-- **The change of generators from the λ- to the γ-operations**: the automorphism of the ring of
symmetric functions with `eₙ₊₁ ↦ ∑ j ≤ n, (n choose j) eⱼ₊₁`. Its inverse is
`eₙ₊₁ ↦ ∑ j ≤ n, (-1)ⁿ⁻ʲ (n choose j) eⱼ₊₁`. -/
def gammaEquiv : SymmetricFunction R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofAlgHom
    (liftEsymm R fun n => ∑ j ∈ Finset.range (n + 1),
      n.choose j • of _ (j + 1) (stableEsymm R (j + 1)))
    (liftEsymm R fun n => ∑ j ∈ Finset.range (n + 1),
      ((-1 : ℤ) ^ (n - j) * n.choose j) • of _ (j + 1) (stableEsymm R (j + 1)))
    (algHom_ext fun n => by
      simpa [map_sum] using ((sum_choose_eq_iff
        (fun j => (of _ (j + 1) (stableEsymm R (j + 1)) : SymmetricFunction R)) _).1
        (fun _ => rfl) n).symm)
    (algHom_ext fun n => by
      simpa [map_sum] using ((sum_choose_eq_iff _
        fun j => (of _ (j + 1) (stableEsymm R (j + 1)) : SymmetricFunction R)).2
        (fun _ => rfl) n).symm)

@[simp]
theorem gammaEquiv_of_stableEsymm (n : ℕ) :
    gammaEquiv R (of _ (n + 1) (stableEsymm R (n + 1))) =
      ∑ j ∈ Finset.range (n + 1), n.choose j • of _ (j + 1) (stableEsymm R (j + 1)) :=
  liftEsymm_apply_of_stableEsymm _ n

@[simp]
theorem gammaEquiv_symm_of_stableEsymm (n : ℕ) :
    (gammaEquiv R).symm (of _ (n + 1) (stableEsymm R (n + 1))) =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - j) * n.choose j) • of _ (j + 1) (stableEsymm R (j + 1)) :=
  liftEsymm_apply_of_stableEsymm _ n

variable {R} {B : Type*} [CommRing B] [Algebra R B] {Λ : PreLambdaStructure B}

/-- **The plethysm in the γ-structure**: the plethysm with `x` in the γ-structure, which sends `eₙ`
to `γⁿ x`, is the plethysm with `x` after `TauCeti.SymmetricFunction.gammaEquiv`. -/
@[simp]
theorem plethysm_gammaEquiv (x : B) (f : SymmetricFunction R) :
    plethysm R Λ x (gammaEquiv R f) = plethysm R Λ.gamma x f := by
  have h : (plethysm R Λ x).comp (gammaEquiv R : SymmetricFunction R →ₐ[R] _) =
      plethysm R Λ.gamma x :=
    algHom_ext fun n => by simp [gamma_lambda_succ]
  exact DFunLike.congr_fun h f

/-- The plethysm with `x` in terms of the γ-structure: the inverse form of
`TauCeti.SymmetricFunction.plethysm_gammaEquiv`. -/
@[simp]
theorem plethysm_gamma_gammaEquiv_symm (x : B) (f : SymmetricFunction R) :
    plethysm R Λ.gamma x ((gammaEquiv R).symm f) = plethysm R Λ x f := by
  rw [← plethysm_gammaEquiv, AlgEquiv.apply_symm_apply]

/-- **The automorphism `gammaEquiv` sends `eₙ` to `γⁿ e₁`**, if `1` is a line element of the
coefficients. -/
theorem gammaEquiv_of_stableEsymm_eq_gamma_lambda {Λ : PreLambdaStructure R} (h : Λ.IsLine 1)
    (n : ℕ) : gammaEquiv R (of _ n (stableEsymm R n)) =
      (symmetricFunction Λ).gamma.lambda n (of _ 1 (stableEsymm R 1)) := by
  rw [← plethysm_of_stableEsymm (R := R), ← plethysm_gammaEquiv, ← stablePsum_one_eq_stableEsymm,
    plethysm_stablePsum_one h, AlgHom.id_apply]

/-- The inverse of `TauCeti.SymmetricFunction.gammaEquiv` sends `γⁿ e₁` to `eₙ`, if `1` is a line
element of the coefficients. -/
@[simp]
theorem gammaEquiv_symm_gamma_lambda_of_stableEsymm_one {Λ : PreLambdaStructure R}
    (h : Λ.IsLine 1) (n : ℕ) :
    (gammaEquiv R).symm ((symmetricFunction Λ).gamma.lambda n (of _ 1 (stableEsymm R 1))) =
      of _ n (stableEsymm R n) := by
  rw [← gammaEquiv_of_stableEsymm_eq_gamma_lambda h, AlgEquiv.symm_apply_apply]

/-- **The plethysm in the γ-structure respects the γ-filtration**: for `x ∈ I`, it sends the
symmetric functions without components of degree less than `n`, the polynomials in the `eₖ` whose
monomials have weight at least `n`, into `Fⁿ`. -/
theorem plethysm_gamma_mem_gammaFiltration {I : Ideal B} {x : B} (hx : x ∈ I) {n : ℕ}
    {f : SymmetricFunction R} (hf : ∀ i < n, f i = 0) :
    plethysm R Λ.gamma x f ∈ Λ.gammaFiltration I n := by
  classical
  have := SMulMemClass.ofIsScalarTower (Ideal B) R B B
  rw [← sum_support_of f, map_sum]
  refine Ideal.sum_mem _ fun i hi => ?_
  have hin : n ≤ i := not_lt.1 fun h => DFinsupp.mem_support_iff.1 hi (hf i h)
  refine gammaFiltration_antitone hin ?_
  simpa using plethysm_mem_graded (Λ.gammaFiltration I) (i := 1)
    (fun k _ => by simpa using gamma_lambda_mem_gammaFiltration hx k)
    (of_mem_summand (M := fun k => stableSymmetricSubmodule R k) i (f i))

/-! ### The filtration by weight -/

variable (R) in
/-- The **filtration by weight in the γ-operations**: the ideal of the polynomials in the
`gammaEquiv eⱼ` whose monomials have weight at least `n`, where `gammaEquiv eⱼ` has weight `j`. It
is the image under `TauCeti.SymmetricFunction.gammaEquiv` of the symmetric functions without
components of degree less than `n`. If `1` is a line element of the coefficients, for instance for
the binomial structure on `ℤ`, then `gammaEquiv eⱼ = γʲ e₁`
(`TauCeti.SymmetricFunction.gammaEquiv_of_stableEsymm_eq_gamma_lambda`). -/
def gammaWeightIdeal (n : ℕ) : Ideal (SymmetricFunction R) :=
  ((GradedAlgebra.degreeFiltration (DirectSum.summand R fun k => stableSymmetricSubmodule R k)
    (Nat.castAddMonoidHom ℤ) (fun i hi => absurd hi (Int.natCast_nonneg i).not_gt)).ideal n).comap
      (gammaEquiv R).symm

variable {n : ℕ} {f : SymmetricFunction R}

theorem mem_gammaWeightIdeal : f ∈ gammaWeightIdeal R n ↔ ∀ j < n, (gammaEquiv R).symm f j = 0 := by
  simp [gammaWeightIdeal, TauCeti.DirectSum.mem_degreeTail_summand_iff]

@[simp]
theorem gammaWeightIdeal_zero : gammaWeightIdeal R 0 = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_gammaWeightIdeal.2 fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem gammaWeightIdeal_antitone : Antitone (gammaWeightIdeal R) := fun _ _ h _ hf =>
  mem_gammaWeightIdeal.2 fun j hj => mem_gammaWeightIdeal.1 hf j (hj.trans_le h)

/-- The weight of a product is at least the sum of the weights. -/
instance gammaWeightIdeal_gradedMonoid : SetLike.GradedMonoid (gammaWeightIdeal R) := by
  -- by definition, the ideals are the preimages of those of the filtration by degree
  delta gammaWeightIdeal
  exact Ideal.gradedMonoid_comap _
    ((gammaEquiv R).symm : SymmetricFunction R →+* SymmetricFunction R)

/-- `γⁿ e₁` has weight `n`, if `1` is a line element of the coefficients. -/
theorem gamma_lambda_mem_gammaWeightIdeal {Λ : PreLambdaStructure R} (h : Λ.IsLine 1) (n : ℕ) :
    (symmetricFunction Λ).gamma.lambda n (of _ 1 (stableEsymm R 1)) ∈ gammaWeightIdeal R n := by
  rw [mem_gammaWeightIdeal, gammaEquiv_symm_gamma_lambda_of_stableEsymm_one h]
  exact fun j hj => DirectSum.of_eq_of_ne _ _ _ hj.ne

/-- The quotients by the ideals of the filtration by weight are torsion-free, over
coefficients without additive torsion. -/
theorem mem_gammaWeightIdeal_of_natCast_mul_mem [IsAddTorsionFree R] {i : ℕ} (hi : i ≠ 0)
    (h : (i : SymmetricFunction R) * f ∈ gammaWeightIdeal R n) : f ∈ gammaWeightIdeal R n := by
  rw [mem_gammaWeightIdeal] at h ⊢
  intro j hj
  have h := h j hj
  rw [← nsmul_eq_mul, map_nsmul, DirectSum.smul_apply] at h
  ext d m
  have h := congrArg (fun g => (g.val d : MvPolynomial (Fin d) R).coeff m) h
  exact (nsmul_eq_zero_iff_right hi).1 (by simpa using h)

/-- For `x ∈ I`, the plethysm with `x` sends the symmetric functions of weight at least `n` in the
`gammaEquiv eⱼ` into `Fⁿ`. -/
theorem plethysm_mem_gammaFiltration {I : Ideal B} {x : B} (hx : x ∈ I)
    (hf : f ∈ gammaWeightIdeal R n) : plethysm R Λ x f ∈ Λ.gammaFiltration I n := by
  rw [← plethysm_gamma_gammaEquiv_symm]
  exact plethysm_gamma_mem_gammaFiltration hx (mem_gammaWeightIdeal.1 hf)

end SymmetricFunction

end TauCeti
