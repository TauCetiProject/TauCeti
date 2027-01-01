/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Special
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization
import Mathlib.Tactic.LinearCombination

/-!
# Plethysm of symmetric functions into λ-rings

Let `R` be a commutative ring and `B` a commutative `R`-algebra with a pre-λ structure `Λ`. The
**plethysm** `f[g]` of a symmetric function `f ∈ Λ_R` with an element `g ∈ B` is the value at `g`
of the specialization `Λ_R →ₐ[R] B` sending the elementary symmetric function `eₙ` to `λⁿ(g)`.
For `R = ℤ` this is the ring homomorphism `ev_g : Λ_ℤ → B` with `ev_g(e₁) = g` and
`ev_g(eₙ) = λⁿ(g)`, the evaluation that the universal property of `Λ_ℤ` among special λ-rings
singles out. For general `R` the coefficients of `f` pass through the bracket: `f ↦ f[g]` is the
`R`-linear extension of `ev_g`. On the generators,

`eₙ[g] = λⁿ(g)`, `hₙ[g] = (-1)ⁿ λⁿ(-g)`, `pₙ[g] = ψⁿ(g)` for `n ≠ 0`,

where `ψⁿ` is the Adams operation of `Λ`. The plethysm is natural under morphisms of pre-λ
structures that are `R`-linear, in particular under all morphisms when `R = ℤ`, and the coefficients
may change along a ring homomorphism `R → R'` at the same time.

Since the total operation `λ_t` turns sums into products, `g ↦ (f ↦ f[g])` is a homomorphism
from the additive group of `B` to the convolution group of specializations
`WithConv (Λ_R →ₐ[R] B)`. Written with the comultiplication `Δ f = ∑ f₁ ⊗ f₂`, the counit `ε` and
the antipode `S` of `Λ_R`, this says

`f[g + h] = ∑ f₁[g] f₂[h]`, `f[0] = ε(f)`, `f[-g] = (S f)[g]`.

A line element `l` of `B`, one with `λⁿ(l) = 0` for `n ≥ 2`, behaves as a single variable: `f[l]`
is the value of `f` at `l`, and more generally `f[l₀ + ⋯ + l_(d-1)]` is the evaluation of `f` at
the family `(l₀, …, l_(d-1))` of line elements. For example, in `ℤ` with the binomial structure,
where `1` is a line element, `f[d]` for a natural number `d` is the value of `f` at `d`
variables equal to `1`.

None of this needs the pre-λ structure to be special. Specialness enters with the scaling rule
`f[t g] = tⁿ f[g]` for `f` of degree `n` and a line element `t`: in a special λ-ring
`λʳ(t g) = tʳ λʳ(g)`, and `f` is a polynomial of weighted degree `n` in the `eᵣ`.

## Main definitions

* `TauCeti.SymmetricFunction.plethysm R Λ g`: the plethysm `f ↦ f[g]`, as a specialization
  `Λ_R →ₐ[R] B`.

## Main results

* `TauCeti.SymmetricFunction.plethysm_of_stableEsymm`,
  `TauCeti.SymmetricFunction.plethysm_of_stableHsymm`,
  `TauCeti.SymmetricFunction.plethysm_of_stablePsum`: `eₙ[g] = λⁿ(g)`, `hₙ[g] = (-1)ⁿ λⁿ(-g)` and
  `pₙ[g] = ψⁿ(g)`; for a partition `μ`,
  `TauCeti.SymmetricFunction.plethysm_of_stablePsumPart` is `p_μ[g] = ∏ᵢ ψ^(μᵢ)(g)`.
* `TauCeti.SymmetricFunction.plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two`,
  `TauCeti.SymmetricFunction.plethysm_of_stableHsymm_two_sub_plethysm_of_stableEsymm_two`:
  `h₂[g] + e₂[g] = g²` and `h₂[g] - e₂[g] = ψ²(g)`.
* `TauCeti.SymmetricFunction.plethysm_map_algebraMap`: the coefficients of the outer function
  pass through the bracket.
* `TauCeti.PreLambdaHom.map_plethysm`, `TauCeti.PreLambdaHom.map_plethysm_int`: naturality;
  `TauCeti.PreLambdaHom.map_plethysm_eq_plethysm_map` lets the coefficients of the outer function
  change too.
* `TauCeti.SymmetricFunction.toConv_plethysm_add`,
  `TauCeti.SymmetricFunction.plethysm_zero_apply`, `TauCeti.SymmetricFunction.plethysm_neg_apply`:
  `f[g + h] = ∑ f₁[g] f₂[h]`, `f[0] = ε(f)` and `f[-g] = (S f)[g]`; in particular
  `TauCeti.SymmetricFunction.plethysm_add_of_stableHsymm`, `hₙ[g + h] = Σ_(i + j = n) hᵢ[g] hⱼ[h]`.
* `TauCeti.SymmetricFunction.toConv_plethysm_sum`: plethysm turns finite sums into convolution
  products.
* `TauCeti.SymmetricFunction.plethysm_sum_of_isLine`: plethysm with a sum of line elements is the
  evaluation at those elements; `TauCeti.SymmetricFunction.plethysm_sum_of_stableHsymm_of_isLine`
  computes `hₙ[∑ᵢ lᵢ]` for a family of line elements indexed by any finite type.
* `TauCeti.SymmetricFunction.plethysm_mul_of_isLine`: `f[t g] = tⁿ f[g]` for `f` of degree `n`
  and a line element `t` of a special λ-ring, in particular
  `TauCeti.SymmetricFunction.plethysm_mul_of_stablePsum_of_isLine`, `pₙ[t g] = tⁿ pₙ[g]`.
* `TauCeti.SymmetricFunction.plethysm_zsmul_of_stablePsum`: `pₙ[c g] = c pₙ[g]` for an integer
  `c`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
* D. Knutson, *λ-rings and the representation theory of the symmetric group*, Chapter I.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/SymmetricFunction/Plethysm/PowerSumCoordinate.lean`, for another
  formalization of `p_μ[g] = ∏ᵢ ψ^(μᵢ)(g)`, `EnumerativeCombinatorics.plethysm_psumPartFun`.
-/

public section

open Finset MvPolynomial WithConv

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B]
  {Λ : PreLambdaStructure B}

variable (R Λ) in
/-- **The plethysm** `f ↦ f[g]` of the symmetric functions over `R` with an element `g` of an
`R`-algebra `B` with a pre-λ structure `Λ`: the specialization sending `eₙ` to `λⁿ(g)`. -/
noncomputable def plethysm (g : B) : SymmetricFunction R →ₐ[R] B :=
  liftEsymm R fun r => Λ.lambda (r + 1) g

/-- **The plethysm of `eₙ` is the λ-operation**: `eₙ[g] = λⁿ(g)`. -/
@[simp]
theorem plethysm_of_stableEsymm (g : B) (n : ℕ) :
    plethysm R Λ g (DirectSum.of _ n (stableEsymm R n)) = Λ.lambda n g := by
  cases n with
  | zero => rw [of_stableEsymm_zero, map_one, Λ.lambda_zero]
  | succ n => exact liftEsymm_apply_of_stableEsymm _ n

/-- The plethysm of a polynomial in the elementary symmetric functions is the same polynomial in
the λ-operations. -/
@[simp]
theorem plethysm_esymmAlgHom (g : B) (p : MvPolynomial ℕ R) :
    plethysm R Λ g (esymmAlgHom R p) = aeval (fun r => Λ.lambda (r + 1) g) p := by
  have h : (plethysm R Λ g).comp (esymmAlgHom R) = aeval fun r => Λ.lambda (r + 1) g :=
    MvPolynomial.algHom_ext fun r => by simp
  exact DFunLike.congr_fun h p

/-- **The plethysm is natural** in the coefficients and in the λ-ring together: a morphism
`φ : B → B'` of pre-λ structures that is semilinear over a ring homomorphism `ψ : R → R'` sends
`f[g]` to `(ψ f)[φ g]`, where `ψ f` is `f` with its coefficients mapped along `ψ`. -/
theorem _root_.TauCeti.PreLambdaHom.map_plethysm_eq_plethysm_map {R' B' : Type*}
    [CommRing R'] [CommRing B'] [Algebra R' B'] {Λ' : PreLambdaStructure B'}
    (φ : PreLambdaHom Λ Λ') (ψ : R →+* R')
    (h : (algebraMap R' B').comp ψ = (φ : B →+* B').comp (algebraMap R B)) (g : B)
    (x : SymmetricFunction R) :
    φ (plethysm R Λ g x) = plethysm R' Λ' (φ g) (map ψ x) := by
  obtain ⟨p, rfl⟩ := esymmAlgHom_surjective R x
  rw [map_esymmAlgHom, plethysm_esymmAlgHom, plethysm_esymmAlgHom, ← RingHom.coe_coe φ,
    map_aeval_eq_aeval_map ψ _ h]
  simp only [RingHom.coe_coe, φ.map_lambda]

/-- **The coefficients of the outer function pass through the bracket**: for a tower
`R → R' → B`, the plethysm over `R'` of a symmetric function with coefficients from `R` is its
plethysm over `R`. -/
@[simp]
theorem plethysm_map_algebraMap {R' : Type*} [CommRing R'] [Algebra R R'] [Algebra R' B]
    [IsScalarTower R R' B] (g : B) (x : SymmetricFunction R) :
    plethysm R' Λ g (map (algebraMap R R') x) = plethysm R Λ g x := by
  have h := (PreLambdaHom.id Λ).map_plethysm_eq_plethysm_map (algebraMap R R')
    (RingHom.ext fun r => by simp [← IsScalarTower.algebraMap_apply]) g x
  simpa only [PreLambdaHom.coe_id, id_eq] using h.symm

/-- **The plethysm of `pₙ` is the Adams operation**: `pₙ[g] = ψⁿ(g)` for `n ≠ 0`. -/
@[simp]
theorem plethysm_of_stablePsum (g : B) {n : ℕ} (hn : n ≠ 0) :
    plethysm R Λ g (DirectSum.of _ n (stablePsum R hn)) = Λ.adams n g := by
  -- `pₙ` is the universal Adams polynomial in the `eᵢ`, over `ℤ` and hence over `R`
  have h : plethysm ℤ Λ g (DirectSum.of _ n (stablePsum ℤ hn)) = Λ.adams n g := by
    rw [← esymmAlgHom_lambdaAdamsPoly hn, plethysm_esymmAlgHom, Λ.adams_eq_aeval_lambdaAdamsPoly]
  rw [← h, ← plethysm_map_algebraMap (R := ℤ) (R' := R), map_of, stableSymmetricMap_stablePsum]

/-- **The plethysm of `p_μ` is a product of Adams operations**: `p_μ[g] = ∏ᵢ ψ^(μᵢ)(g)`, the product
over the parts of `μ`. -/
@[simp]
theorem plethysm_of_stablePsumPart (g : B) {n : ℕ} (μ : n.Partition) :
    plethysm R Λ g (DirectSum.of _ n (stablePsumPart R μ)) =
      (μ.parts.map fun i => Λ.adams i g).prod :=
  map_of_stablePsumPart R (plethysm R Λ g) (plethysm_of_stablePsum g) μ

/-! ### Naturality -/

/-- **The plethysm is natural** under morphisms of pre-λ structures that are `R`-linear. -/
theorem _root_.TauCeti.PreLambdaHom.map_plethysm {B' : Type*} [CommRing B'] [Algebra R B']
    {Λ' : PreLambdaStructure B'} (φ : PreLambdaHom Λ Λ')
    (hφ : ∀ r : R, φ (algebraMap R B r) = algebraMap R B' r) (g : B) (x : SymmetricFunction R) :
    φ (plethysm R Λ g x) = plethysm R Λ' (φ g) x := by
  rw [φ.map_plethysm_eq_plethysm_map (.id R) (RingHom.ext fun r => (hφ r).symm), map_id,
    RingHom.id_apply]

/-- **The evaluation `ev_g : Λ_ℤ → B` is natural** under every morphism of pre-λ structures. -/
theorem _root_.TauCeti.PreLambdaHom.map_plethysm_int {B' : Type*} [CommRing B']
    {Λ' : PreLambdaStructure B'} (φ : PreLambdaHom Λ Λ') (g : B) (x : SymmetricFunction ℤ) :
    φ (plethysm ℤ Λ g x) = plethysm ℤ Λ' (φ g) x :=
  φ.map_plethysm (fun r => by rw [eq_intCast, eq_intCast, map_intCast]) g x

/-! ### Plethysm with sums, zero and negatives -/

/-- **Plethysm turns sums into convolution products**: `f[g + h] = ∑ f₁[g] f₂[h]` for
`Δ f = ∑ f₁ ⊗ f₂`. -/
theorem toConv_plethysm_add (g h : B) :
    toConv (plethysm R Λ (g + h)) = toConv (plethysm R Λ g) * toConv (plethysm R Λ h) := by
  refine WithConv.ext <| algHom_ext fun r => ?_
  rw [ofConv_toConv, plethysm_of_stableEsymm, Λ.lambda_add, convMul_apply_of_stableEsymm]
  simp only [plethysm_of_stableEsymm]

/-- **The plethysm of `hₙ` with a sum**: `hₙ[g + h] = Σ_(i + j = n) hᵢ[g] hⱼ[h]`. -/
theorem plethysm_add_of_stableHsymm (g h : B) (n : ℕ) :
    plethysm R Λ (g + h) (DirectSum.of _ n (stableHsymm R n)) =
      ∑ p ∈ antidiagonal n, plethysm R Λ g (DirectSum.of _ p.1 (stableHsymm R p.1)) *
        plethysm R Λ h (DirectSum.of _ p.2 (stableHsymm R p.2)) := by
  rw [← ofConv_toConv (plethysm R Λ (g + h)), toConv_plethysm_add, convMul_apply_of_stableHsymm]

/-- The plethysm with `0` is the identity of the convolution group. -/
@[simp]
theorem toConv_plethysm_zero : toConv (plethysm R Λ 0) = 1 := by
  have h := toConv_plethysm_add (R := R) (Λ := Λ) 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

/-- **Plethysm turns finite sums into convolution products**. -/
theorem toConv_plethysm_sum {ι : Type*} (s : Finset ι) (g : ι → B) :
    toConv (plethysm R Λ (∑ i ∈ s, g i)) = ∏ i ∈ s, toConv (plethysm R Λ (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, toConv_plethysm_zero, prod_empty]
  | insert i s hi ih => rw [sum_insert hi, toConv_plethysm_add, ih, prod_insert hi]

/-- **The plethysm with `0` is the counit**: `f[0] = ε(f)`. -/
@[simp]
theorem plethysm_zero_apply (x : SymmetricFunction R) :
    plethysm R Λ 0 x = algebraMap R B (Coalgebra.counit x) := by
  rw [← ofConv_toConv (plethysm R Λ 0), toConv_plethysm_zero, AlgHom.convOne_apply]

/-- The plethysm with `-g` is the convolution inverse of the plethysm with `g`. -/
@[simp]
theorem toConv_plethysm_neg (g : B) :
    toConv (plethysm R Λ (-g)) = (toConv (plethysm R Λ g))⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← toConv_plethysm_add, neg_add_cancel, toConv_plethysm_zero]

/-- **The plethysm with `-g` is the plethysm with `g` after the antipode**: `f[-g] = (S f)[g]`. -/
theorem plethysm_neg_apply (g : B) (x : SymmetricFunction R) :
    plethysm R Λ (-g) x = plethysm R Λ g (HopfAlgebra.antipode R x) := by
  rw [← ofConv_toConv (plethysm R Λ (-g)), toConv_plethysm_neg, WithConv.algHom_inv_apply,
    ofConv_toConv]

/-- **The plethysm of `hₙ`**: `hₙ[g] = (-1)ⁿ λⁿ(-g)`. -/
@[simp]
theorem plethysm_of_stableHsymm (g : B) (n : ℕ) :
    plethysm R Λ g (DirectSum.of _ n (stableHsymm R n)) = (-1) ^ n * Λ.lambda n (-g) := by
  have h := convInv_apply_of_stableEsymm (toConv (plethysm R Λ g)) n
  rw [← toConv_plethysm_neg] at h
  simp only [plethysm_of_stableEsymm, Algebra.smul_def, map_pow, map_neg, map_one] at h
  simp [h, ← mul_assoc, ← mul_pow]

variable (R) in
/-- **`h₂[g] + e₂[g] = g²`** for the plethysms with any element `g` of an algebra with a pre-λ
structure. -/
theorem plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two (g : B) :
    plethysm R Λ g (DirectSum.of _ 2 (stableHsymm R 2)) +
      plethysm R Λ g (DirectSum.of _ 2 (stableEsymm R 2)) = g ^ 2 := by
  have h : Λ.lambda 2 (-g) + (-(g * g) + Λ.lambda 2 g) = 0 := by
    simpa [Nat.antidiagonal_succ] using (Λ.lambda_add 2 g (-g)).symm
  rw [plethysm_of_stableHsymm, plethysm_of_stableEsymm]
  linear_combination h

variable (R) in
/-- **`h₂[g] - e₂[g] = ψ²(g)`**, the value `p₂[g]` of the second Adams operation at `g`. -/
theorem plethysm_of_stableHsymm_two_sub_plethysm_of_stableEsymm_two (g : B) :
    plethysm R Λ g (DirectSum.of _ 2 (stableHsymm R 2)) -
      plethysm R Λ g (DirectSum.of _ 2 (stableEsymm R 2)) = Λ.adams 2 g := by
  rw [Λ.adams_two, ← plethysm_of_stableEsymm (R := R) (Λ := Λ) g 2,
    ← plethysm_of_stableHsymm_two_add_plethysm_of_stableEsymm_two R (Λ := Λ) g]
  ring

/-! ### Line elements -/

/-- **Plethysm with a line element is evaluation at one variable**: `f[l] = f(l)`. -/
theorem plethysm_of_isLine {l : B} (hl : Λ.IsLine l) : plethysm R Λ l = eval R ![l] := by
  refine algHom_ext fun r => ?_
  rw [plethysm_of_stableEsymm]
  rcases r with _ | r
  · simp [esymm_one]
  · rw [hl.lambda_eq_zero (by omega), eval_of_stableEsymm_of_lt _ (by omega)]

/-- **Plethysm with a sum of line elements is evaluation**: `f[l₀ + ⋯ + l_(d-1)]` is the value
of `f` at `(l₀, …, l_(d-1))`. -/
theorem plethysm_sum_of_isLine {d : ℕ} (l : Fin d → B) (hl : ∀ i, Λ.IsLine (l i)) :
    plethysm R Λ (∑ i, l i) = eval R l :=
  toConv_injective <| by
    rw [toConv_eval_eq_prod, toConv_plethysm_sum]
    exact prod_congr rfl fun i _ => by rw [plethysm_of_isLine (hl i)]

/-- **Plethysm of `hₙ` with a sum of line elements**: for a family `l` of line elements indexed
by a finite type `ι`, `hₙ[∑ᵢ lᵢ]` is the complete homogeneous symmetric polynomial `hₙ` in the
variables `ι`, evaluated at `l`. -/
theorem plethysm_sum_of_stableHsymm_of_isLine {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ι → B)
    (hl : ∀ i, Λ.IsLine (l i)) (n : ℕ) :
    plethysm R Λ (∑ i, l i) (DirectSum.of _ n (stableHsymm R n)) = aeval l (hsymm ι R n) := by
  let e := Fintype.equivFin ι
  rw [← e.symm.sum_comp, plethysm_sum_of_isLine _ fun i => hl _, eval_apply, specialization_of,
    coe_stableSymmetricProj_stableHsymm, ← rename_hsymm (R := R) (n := n) (e := e.symm),
    aeval_rename, Function.comp_def]

/-! ### Adams operations and scaling -/

/-- `pₙ[c g] = c pₙ[g]` for an integer `c`. -/
theorem plethysm_zsmul_of_stablePsum (c : ℤ) (g : B) {n : ℕ} (hn : n ≠ 0) :
    plethysm R Λ (c • g) (DirectSum.of _ n (stablePsum R hn)) =
      c • plethysm R Λ g (DirectSum.of _ n (stablePsum R hn)) := by
  rw [plethysm_of_stablePsum, plethysm_of_stablePsum, map_zsmul]

/-- **Scaling by a line element**: `f[t g] = tⁿ f[g]` for a symmetric function `f` of degree `n`
and a line element `t` of a special λ-ring. Each `λʳ(t g) = tʳ λʳ(g)` carries the factor `tʳ`, and
`f` is a polynomial of weighted degree `n` in the `eᵣ`. -/
theorem plethysm_mul_of_isLine (hΛ : Λ.IsSpecial) {t : B} (ht : Λ.IsLine t) (g : B) {n : ℕ}
    (f : stableSymmetricSubmodule R n) :
    plethysm R Λ (t * g) (DirectSum.of _ n f) = t ^ n * plethysm R Λ g (DirectSum.of _ n f) :=
  apply_eq_pow_mul_apply_of_stableEsymm (fun r _ => by
    rw [plethysm_of_stableEsymm, plethysm_of_stableEsymm, mul_comm t,
      hΛ.lambda_mul_of_isLine ht, mul_comm]) f

/-- `pₙ[t g] = tⁿ pₙ[g]` for a line element `t` of a special λ-ring. -/
theorem plethysm_mul_of_stablePsum_of_isLine (hΛ : Λ.IsSpecial) {t : B} (ht : Λ.IsLine t)
    (g : B) {n : ℕ} (hn : n ≠ 0) :
    plethysm R Λ (t * g) (DirectSum.of _ n (stablePsum R hn)) =
      t ^ n * plethysm R Λ g (DirectSum.of _ n (stablePsum R hn)) :=
  plethysm_mul_of_isLine hΛ ht g (stablePsum R hn)

end SymmetricFunction

end TauCeti
