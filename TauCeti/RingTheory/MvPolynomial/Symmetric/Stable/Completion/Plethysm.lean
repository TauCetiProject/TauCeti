/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.GradedCompletion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.PowerSum

/-!
# Plethysm by the completion of the symmetric functions and the plethystic exponential

Let `B = ⨁ₙ Bₙ` be an `ℕ`-graded commutative ring with a pre-λ structure whose positive
λ-operations scale degrees, and give its completion `B̂` (`TauCeti.gradedCompletion`) the
λ-operations `TauCeti.PreLambdaStructure.IsDegreeLocal.gradedCompletion`. Let `g` be an element of
`B̂` with term of degree `0` equal to `0`. For a symmetric function `fₙ` of degree `n`, the
plethysm `fₙ[g]` has no terms of degree less than `n`
(`TauCeti.SymmetricFunction.coeff_plethysm_gradedCompletion_eq_zero_of_coeff_zero`). So the
plethysm extends to every element `f = Σₙ fₙ` of the completion `Λ̂_R` of the symmetric functions
as `f[g] = Σₙ fₙ[g]`, a sum with finitely many nonzero terms in each degree: the term of degree
`d` of `f[g]` is that of `(f₀ + ⋯ + f_d)[g]`. This is an algebra homomorphism `Λ̂_R → B̂`,
extending the plethysm of symmetric functions.

The main case is `B̂ = Λ̂_A`, the completion of the symmetric functions over a ring `A` with a
pre-λ structure, and `g` in the ideal `Λ̂⁺` of the elements of `Λ̂_A` with term of degree `0` equal
to `0`. When `1` is a line element of `A`, plethysm with `X = p₁` is then the identity of `Λ̂_A`.

For `Ω = Σₙ hₙ`, this defines the **plethystic exponential** `Ω[g] = Σₙ hₙ[g]`. When `1` is a line
element of `A`, `Ω[X] = Ω` in `Λ̂_A`.

## Main definitions

* `TauCeti.CompletedSymmetricFunction.plethysm hΛ g hg`: the plethysm `f ↦ f[g]`, an algebra
  homomorphism from `Λ̂_R` to `B̂`.
* `TauCeti.CompletedSymmetricFunction.plethysticExp hΛ g hg`: the plethystic exponential
  `Ω[g] = Σₙ hₙ[g]`.

## Main results

* `TauCeti.SymmetricFunction.coeff_plethysm_completedSymmetricFunction_eq_zero_of_coeff_zero`: in
  `Λ̂_A`, `f[g]` has no terms of degree less than `n`, for `f` of degree `n` and `g` in `Λ̂⁺`.
* `TauCeti.CompletedSymmetricFunction.coeff_plethysm`,
  `TauCeti.CompletedSymmetricFunction.jet_plethysm`: the terms of `f[g]` of degree less than `N`
  are those of `x[g]`, for any symmetric function `x` with the same terms as `f` in these degrees.
* `TauCeti.CompletedSymmetricFunction.plethysm_toGradedCompletion`: the plethysm of `Λ̂_R` extends
  the plethysm of symmetric functions.
* `TauCeti.CompletedSymmetricFunction.coeff_plethysm_toGradedCompletion_of_mem`,
  `TauCeti.CompletedSymmetricFunction.coeff_plethysm_toGradedCompletion_of_mem_one`: for `a ∈ B`
  homogeneous of degree `i ≠ 0`, the term of degree `d * i` of `f[a]` is `f_d[a]`; in particular,
  for `i = 1`, the term of degree `d` of `f[a]` is `f_d[a]`.
* `TauCeti.CompletedSymmetricFunction.coeff_plethysticExp`: the term of degree `d` of `Ω[g]` is
  the sum over `n ≤ d` of the terms of degree `d` of `hₙ[g]`.
* `TauCeti.CompletedSymmetricFunction.plethysm_stablePsum_one`,
  `TauCeti.CompletedSymmetricFunction.plethysticExp_stablePsum_one`: `f[X] = f` and `Ω[X] = Ω` in
  `Λ̂_A`, when `1` is a line element of `A`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8, Example 6: plethysm with an element of the completion without constant term.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, Section 2: the plethystic exponential.
-/

public noncomputable section

open _root_.DirectSum

open PowerSeries hiding jet jet_eq_jet_iff trunc trunc_apply

namespace TauCeti

open PreLambdaStructure gradedCompletion

namespace SymmetricFunction

variable {A : Type*} [CommRing A] (Λ : PreLambdaStructure A)

/-- **Plethysm with an element of `Λ̂⁺`**: for `f` of degree `n` and `g` in the completion with
term of degree `0` equal to `0`, the terms of `f[g]` of degree less than `n` vanish. -/
theorem coeff_plethysm_completedSymmetricFunction_eq_zero_of_coeff_zero
    {g : CompletedSymmetricFunction A} (hg : coeff 0 (g : PowerSeries (SymmetricFunction A)) = 0)
    {n : ℕ} {f : SymmetricFunction A}
    (hf : f ∈ summand A (fun k => stableSymmetricSubmodule A k) n) {k : ℕ} (hk : k < n) :
    coeff k (plethysm A (completedSymmetricFunction Λ) g f : PowerSeries (SymmetricFunction A)) =
      0 :=
  coeff_plethysm_gradedCompletion_eq_zero_of_coeff_zero
    (symmetricFunction_lambda_mem_summand_of_ne_zero Λ) hg hf hk

end SymmetricFunction

namespace CompletedSymmetricFunction

section GradedCompletion

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {ℬ : ℕ → Submodule R B}
  [GradedAlgebra ℬ] {Λ : PreLambdaStructure B}
  (hΛ : ∀ k ≠ 0, ∀ i, ∀ x ∈ ℬ i, Λ.lambda k x ∈ ℬ (k * i))

/-- For `g` without term of degree `0`, the terms of `x[g]` of degree less than `N` only depend on
the components of the symmetric function `x` of degree less than `N`. -/
private theorem jet_plethysm_eq_of_jet_eq {g : gradedCompletion ℬ}
    (hg : coeff 0 (g : PowerSeries B) = 0) {N : ℕ} {x y : SymmetricFunction R}
    (h : jet _ N (toGradedCompletion _ x : CompletedSymmetricFunction R) =
      jet _ N (toGradedCompletion _ y : CompletedSymmetricFunction R)) :
    jet ℬ N (SymmetricFunction.plethysm R (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g x) =
      jet ℬ N
        (SymmetricFunction.plethysm R (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g y) := by
  classical
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine (jet_eq_jet_iff (g := 0)).2 (fun d hd => ?_) |>.trans (map_zero _)
  -- Split `x - y` into its components: those of degree less than `N` vanish, and the others
  -- contribute no terms of degree `d < N`.
  rw [← sum_support_decompose (summand R fun k => stableSymmetricSubmodule R k) (x - y),
    map_sum, AddSubmonoidClass.coe_finsetSum, map_sum, ZeroMemClass.coe_zero, map_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i < N
  · have hxy : decompose (summand R fun k => stableSymmetricSubmodule R k) (x - y) i = 0 := by
      rw [decompose_sub, DirectSum.sub_apply, jet_toGradedCompletion_eq_iff.1 h i hi, sub_self]
    simp only [hxy, ZeroMemClass.coe_zero, map_zero]
  · exact SymmetricFunction.coeff_plethysm_gradedCompletion_eq_zero_of_coeff_zero hΛ hg
      (Submodule.coe_mem _) (by omega)

/-- The family `Σ_d (f₀ + ⋯ + f_d)[g]_d`, the plethysm of `f` with `g`. -/
private def plethysmAux (g : gradedCompletion ℬ) (f : CompletedSymmetricFunction R) :
    gradedCompletion ℬ :=
  ⟨PowerSeries.mk fun d => coeff d (SymmetricFunction.plethysm R
      (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g (trunc _ (d + 1) f) : PowerSeries B),
    (mem_gradedCompletion_iff _).2 fun d => by
      rw [PowerSeries.coeff_mk]
      exact (mem_gradedCompletion_iff _).1 (Subtype.property _) d⟩

private theorem coeff_plethysmAux (g : gradedCompletion ℬ) (f : CompletedSymmetricFunction R)
    (d : ℕ) :
    coeff d (plethysmAux hΛ g f : PowerSeries B) =
      coeff d (SymmetricFunction.plethysm R (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g
        (trunc _ (d + 1) f) : PowerSeries B) := by
  simp only [plethysmAux, PowerSeries.coeff_mk]

private theorem jet_plethysmAux {g : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0)
    {N : ℕ} {f : CompletedSymmetricFunction R} {x : SymmetricFunction R}
    (h : jet _ N (toGradedCompletion _ x : CompletedSymmetricFunction R) = jet _ N f) :
    jet ℬ N (plethysmAux hΛ g f) =
      jet ℬ N (SymmetricFunction.plethysm R (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g
        x) :=
  jet_eq_jet_iff.2 fun d hd => by
    rw [coeff_plethysmAux]
    refine jet_eq_jet_iff.1 (jet_plethysm_eq_of_jet_eq hΛ hg ?_) d d.lt_succ_self
    rw [jet_toGradedCompletion_trunc, jet_eq_jet_iff]
    exact fun m hm => (jet_eq_jet_iff.1 h m (by omega)).symm

/-- **The plethysm `f[g]` of an element `f = Σₙ fₙ` of the completion `Λ̂_R`** with an element `g`
of the completion of `B` whose term of degree `0` is `0`, when the positive λ-operations of `B`
scale degrees: the sum `Σₙ fₙ[g]`, whose term of degree `d` is that of `(f₀ + ⋯ + f_d)[g]`
(`TauCeti.CompletedSymmetricFunction.coeff_plethysm`), as the terms of `fₙ[g]` of degree less
than `n` vanish. It is an algebra homomorphism. -/
def plethysm (g : gradedCompletion ℬ) (hg : coeff 0 (g : PowerSeries B) = 0) :
    CompletedSymmetricFunction R →ₐ[R] gradedCompletion ℬ where
  toFun := plethysmAux hΛ g
  map_one' := eq_of_forall_jet_eq fun N => by
    rw [jet_plethysmAux hΛ hg (x := 1) (by rw [map_one]), map_one]
  map_mul' f f' := eq_of_forall_jet_eq fun N => by
    rw [jet_plethysmAux hΛ hg (x := trunc _ N f * trunc _ N f') (by
      simp only [map_mul, jet_toGradedCompletion_trunc])]
    simp only [map_mul, jet_plethysmAux hΛ hg (jet_toGradedCompletion_trunc N _)]
  map_zero' := eq_of_forall_jet_eq fun N => by
    rw [jet_plethysmAux hΛ hg (x := 0) (by rw [map_zero]), map_zero]
  map_add' f f' := eq_of_forall_jet_eq fun N => by
    rw [jet_plethysmAux hΛ hg (x := trunc _ N f + trunc _ N f') (by
      simp only [map_add, jet_toGradedCompletion_trunc])]
    simp only [map_add, jet_plethysmAux hΛ hg (jet_toGradedCompletion_trunc N _)]
  commutes' r := eq_of_forall_jet_eq fun N => by
    rw [jet_plethysmAux hΛ hg (x := algebraMap R _ r) (by rw [AlgHom.commutes]), AlgHom.commutes]

/-- **The terms of `f[g]`**: the term of degree `d` of `f[g]` is that of `(f₀ + ⋯ + f_d)[g]`. -/
theorem coeff_plethysm {g : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0)
    (f : CompletedSymmetricFunction R) (d : ℕ) :
    coeff d (plethysm hΛ g hg f : PowerSeries B) =
      coeff d (SymmetricFunction.plethysm R (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g
        (trunc _ (d + 1) f) : PowerSeries B) :=
  coeff_plethysmAux hΛ g f d

/-- **`f[g]` has no term of degree `0`** when `f` has none. -/
@[simp]
theorem coeff_zero_plethysm {g : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0)
    {f : CompletedSymmetricFunction R}
    (hf : coeff 0 (f : PowerSeries (SymmetricFunction R)) = 0) :
    coeff 0 (plethysm hΛ g hg f : PowerSeries B) = 0 := by
  simp [coeff_plethysm, trunc_apply, hf]

/-- **The jets of `f[g]`**: if the symmetric function `x` has the same terms as `f` in the degrees
less than `N`, then `x[g]` has the same terms as `f[g]` in these degrees. -/
theorem jet_plethysm {g : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0) {N : ℕ}
    {f : CompletedSymmetricFunction R} {x : SymmetricFunction R}
    (h : jet _ N (toGradedCompletion _ x : CompletedSymmetricFunction R) = jet _ N f) :
    jet ℬ N (plethysm hΛ g hg f) =
      jet ℬ N (SymmetricFunction.plethysm R (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g
        x) :=
  jet_plethysmAux hΛ hg h

/-- **The plethysm of `Λ̂_R` extends the plethysm of symmetric functions.** -/
@[simp]
theorem plethysm_toGradedCompletion {g : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0)
    (x : SymmetricFunction R) :
    plethysm hΛ g hg (toGradedCompletion _ x) =
      SymmetricFunction.plethysm R (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g x :=
  eq_of_forall_jet_eq fun _ => jet_plethysm hΛ hg rfl

/-- **Plethysm with a homogeneous element of positive degree scales degrees**: if `a ∈ B` is
homogeneous of degree `i ≠ 0`, the term of degree `d * i` of `f[a]` is the plethysm `f_d[a]` of the
component `f_d` of degree `d` of `f`. -/
theorem coeff_plethysm_toGradedCompletion_of_mem {i : ℕ} {a : B} (ha : a ∈ ℬ i) (hi : i ≠ 0)
    (f : CompletedSymmetricFunction R) (d : ℕ) :
    coeff (d * i) (plethysm hΛ (toGradedCompletion ℬ a)
      (coeff_toGradedCompletion_of_mem_ne ha hi) f : PowerSeries B) =
      SymmetricFunction.plethysm R Λ a (coeff d (f : PowerSeries (SymmetricFunction R))) := by
  classical
  -- plethysm with `a` maps the symmetric functions of degree `n` into `ℬ (n * i)`, so it commutes
  -- with the homogeneous projections
  have hmem (n : ℕ) (x : SymmetricFunction R)
      (hx : x ∈ summand R (fun k => stableSymmetricSubmodule R k) n) :
      (SymmetricFunction.plethysm R Λ a : SymmetricFunction R →+ B) x ∈ ℬ (n * i) := by
    simpa using SymmetricFunction.plethysm_mem_graded ℬ (i := i)
      (fun k hk => by simpa using hΛ k hk i a ha) hx
  have h := DirectSum.map_decompose_shift _ ℬ _ (· * i) (mul_left_injective₀ hi) hmem d
    (trunc _ (d * i + 1) f)
  rw [AddMonoidHom.coe_ofClass] at h
  rw [coeff_plethysm, SymmetricFunction.plethysm_gradedCompletion_toGradedCompletion,
    coeff_toGradedCompletion, ← h, gradedCompletion.coe_decompose_trunc,
    ite_eq_left (Nat.lt_succ_of_le (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hi)))]

/-- **Plethysm with an element of degree one preserves degrees**: if `a ∈ B` is homogeneous of
degree `1`, the term of degree `d` of `f[a]` is the plethysm `f_d[a]` of the component `f_d` of
degree `d` of `f`. -/
theorem coeff_plethysm_toGradedCompletion_of_mem_one {a : B} (ha : a ∈ ℬ 1)
    (f : CompletedSymmetricFunction R) (d : ℕ) :
    coeff d (plethysm hΛ (toGradedCompletion ℬ a)
      (coeff_toGradedCompletion_of_mem_ne ha one_ne_zero) f : PowerSeries B) =
      SymmetricFunction.plethysm R Λ a (coeff d (f : PowerSeries (SymmetricFunction R))) := by
  simpa only [mul_one] using coeff_plethysm_toGradedCompletion_of_mem hΛ ha one_ne_zero f d

/-- **The plethystic exponential** `Ω[g] = Σₙ hₙ[g]` of an element `g` of the completion of `B`
without term of degree `0`, the plethysm of `Ω = Σₙ hₙ` with `g`. -/
def plethysticExp (g : gradedCompletion ℬ) (hg : coeff 0 (g : PowerSeries B) = 0) :
    gradedCompletion ℬ :=
  plethysm hΛ g hg (hsymmSum R)

theorem plethysticExp_def {g : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0) :
    plethysticExp hΛ g hg = plethysm hΛ g hg (hsymmSum R) :=
  (rfl)

/-- **The terms of `Ω[g]`**: the term of degree `d` of `Ω[g]` is the sum over `n ≤ d` of the terms
of degree `d` of `hₙ[g]`. -/
theorem coeff_plethysticExp {g : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0)
    (d : ℕ) :
    coeff d (plethysticExp hΛ g hg : PowerSeries B) =
      ∑ n ∈ Finset.range (d + 1), coeff d (SymmetricFunction.plethysm R
        (isDegreeLocal_of_lambda_mem ℬ hΛ).gradedCompletion g (of _ n (stableHsymm R n)) :
          PowerSeries B) := by
  simp only [plethysticExp_def, coeff_plethysm, trunc_apply, coeff_hsymmSum, map_sum,
    AddSubmonoidClass.coe_finsetSum]

end GradedCompletion

section CoeffZero

variable {A : Type*} [CommSemiring A]

/-- The image of `X = p₁` in the completion has no term of degree `0`. -/
theorem coeff_zero_toGradedCompletion_stablePsum_one :
    coeff 0 ((toGradedCompletion _ (of _ 1 (stablePsum A one_ne_zero)) :
      CompletedSymmetricFunction A) : PowerSeries (SymmetricFunction A)) = 0 :=
  coeff_toGradedCompletion_of_mem_ne (of_mem_summand 1 _) one_ne_zero

/-- For `c ∈ A`, the image of `c X = c p₁` in the completion has no term of degree `0`. -/
theorem coeff_zero_toGradedCompletion_smul_stablePsum_one (c : A) :
    coeff 0 ((toGradedCompletion _ (c • of _ 1 (stablePsum A one_ne_zero)) :
      CompletedSymmetricFunction A) : PowerSeries (SymmetricFunction A)) = 0 :=
  coeff_toGradedCompletion_of_mem_ne (Submodule.smul_mem _ c (of_mem_summand 1 _)) one_ne_zero

end CoeffZero

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-- **Plethysm with `X = p₁` is the identity** of the completion, if `1` is a line element of the
coefficients. -/
theorem plethysm_stablePsum_one (h : Λ.IsLine 1) :
    plethysm (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ (of _ 1 (stablePsum A one_ne_zero)))
      coeff_zero_toGradedCompletion_stablePsum_one = AlgHom.id A _ :=
  AlgHom.ext fun f => eq_of_forall_jet_eq fun N => by
    rw [jet_plethysm _ _ (jet_toGradedCompletion_trunc N f),
      SymmetricFunction.plethysm_gradedCompletion_toGradedCompletion,
      SymmetricFunction.plethysm_stablePsum_one h]
    simp only [AlgHom.id_apply, jet_toGradedCompletion_trunc]

/-- **`Ω[X] = Ω`** in the completion, if `1` is a line element of the coefficients. -/
theorem plethysticExp_stablePsum_one (h : Λ.IsLine 1) :
    plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
      (toGradedCompletion _ (of _ 1 (stablePsum A one_ne_zero)))
      coeff_zero_toGradedCompletion_stablePsum_one = hsymmSum A := by
  rw [plethysticExp_def, plethysm_stablePsum_one h, AlgHom.id_apply]

end CompletedSymmetricFunction

end TauCeti
