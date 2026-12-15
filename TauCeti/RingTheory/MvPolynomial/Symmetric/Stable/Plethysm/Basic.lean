/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Special
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization
import Mathlib.RingTheory.MvPolynomial.Tower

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
structures that are `R`-linear, in particular under all morphisms when `R = ℤ`.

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
  `pₙ[g] = ψⁿ(g)`.
* `TauCeti.SymmetricFunction.plethysm_map_algebraMap`: the coefficients of the outer function
  pass through the bracket.
* `TauCeti.PreLambdaHom.map_plethysm`, `TauCeti.PreLambdaHom.map_plethysm_int`: naturality.
* `TauCeti.SymmetricFunction.toConv_plethysm_add`,
  `TauCeti.SymmetricFunction.plethysm_zero_apply`, `TauCeti.SymmetricFunction.plethysm_neg_apply`:
  `f[g + h] = ∑ f₁[g] f₂[h]`, `f[0] = ε(f)` and `f[-g] = (S f)[g]`.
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

/-- **The coefficients of the outer function pass through the bracket**: for a tower
`R → R' → B`, the plethysm over `R'` of a symmetric function with coefficients from `R` is its
plethysm over `R`. -/
@[simp]
theorem plethysm_map_algebraMap {R' : Type*} [CommRing R'] [Algebra R R'] [Algebra R' B]
    [IsScalarTower R R' B] (g : B) (x : SymmetricFunction R) :
    plethysm R' Λ g (map (algebraMap R R') x) = plethysm R Λ g x := by
  obtain ⟨p, rfl⟩ := esymmAlgHom_surjective R x
  rw [map_esymmAlgHom, plethysm_esymmAlgHom, plethysm_esymmAlgHom, aeval_map_algebraMap]

/-- **The plethysm of `pₙ` is the Adams operation**: `pₙ[g] = ψⁿ(g)` for `n ≠ 0`. -/
@[simp]
theorem plethysm_of_stablePsum (g : B) {n : ℕ} (hn : n ≠ 0) :
    plethysm R Λ g (DirectSum.of _ n (stablePsum R hn)) = Λ.adams n g := by
  -- `pₙ` is the universal Adams polynomial in the `eᵢ`, over `ℤ` and hence over `R`
  have h : plethysm ℤ Λ g (DirectSum.of _ n (stablePsum ℤ hn)) = Λ.adams n g := by
    rw [← esymmAlgHom_lambdaAdamsPoly hn, plethysm_esymmAlgHom, Λ.adams_eq_aeval_lambdaAdamsPoly]
  rw [← h, ← plethysm_map_algebraMap (R := ℤ) (R' := R), map_of, stableSymmetricMap_stablePsum]

/-! ### Naturality -/

/-- **The plethysm is natural** under morphisms of pre-λ structures that are `R`-linear. -/
theorem _root_.TauCeti.PreLambdaHom.map_plethysm {B' : Type*} [CommRing B'] [Algebra R B']
    {Λ' : PreLambdaStructure B'} (φ : PreLambdaHom Λ Λ')
    (hφ : ∀ r : R, φ (algebraMap R B r) = algebraMap R B' r) (g : B) (x : SymmetricFunction R) :
    φ (plethysm R Λ g x) = plethysm R Λ' (φ g) x := by
  obtain ⟨p, rfl⟩ := esymmAlgHom_surjective R x
  let φ' : B →ₐ[R] B' := { φ.toRingHom with commutes' := hφ }
  have hcoe : ⇑φ' = φ := by rw [AlgHom.coe_mk, φ.coe_toRingHom]
  rw [plethysm_esymmAlgHom, plethysm_esymmAlgHom, ← hcoe, comp_aeval_apply]
  simp only [hcoe, φ.map_lambda]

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

/-- The plethysm with `0` is the identity of the convolution group. -/
@[simp]
theorem toConv_plethysm_zero : toConv (plethysm R Λ 0) = 1 := by
  have h := toConv_plethysm_add (R := R) (Λ := Λ) 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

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
    plethysm R Λ (∑ i, l i) = eval R l := by
  refine toConv_injective ?_
  induction d with
  | zero =>
    rw [Fin.sum_univ_zero, toConv_plethysm_zero, Subsingleton.elim l Fin.elim0, toConv_eval_elim0]
  | succ d ih =>
    -- `fun k => l k.castSucc` is `Fin.init l` by definition (`Fin.init_def`)
    have happend : Fin.append (fun k => l k.castSucc) ![l (Fin.last d)] = l :=
      (Fin.append_right_eq_snoc _ _).trans (Fin.snoc_init_self l)
    rw [Fin.sum_univ_castSucc, toConv_plethysm_add, ih _ fun i => hl _,
      plethysm_of_isLine (hl _), toConv_eval_mul_toConv_eval, happend]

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
    plethysm R Λ (t * g) (DirectSum.of _ n f) = t ^ n * plethysm R Λ g (DirectSum.of _ n f) := by
  have hl : (fun r => Λ.lambda (r + 1) (t * g)) = fun r => t ^ (r + 1) * Λ.lambda (r + 1) g :=
    funext fun r => by rw [mul_comm t, hΛ.lambda_mul_of_isLine ht, mul_comm]
  rw [← (esymmAlgEquiv R).apply_symm_apply (DirectSum.of _ n f), esymmAlgEquiv_apply,
    plethysm_esymmAlgHom, plethysm_esymmAlgHom, hl,
    (isWeightedHomogeneous_esymmAlgEquiv_symm_of R f).aeval_pow_mul]

/-- `pₙ[t g] = tⁿ pₙ[g]` for a line element `t` of a special λ-ring. -/
theorem plethysm_mul_of_stablePsum_of_isLine (hΛ : Λ.IsSpecial) {t : B} (ht : Λ.IsLine t)
    (g : B) {n : ℕ} (hn : n ≠ 0) :
    plethysm R Λ (t * g) (DirectSum.of _ n (stablePsum R hn)) =
      t ^ n * plethysm R Λ g (DirectSum.of _ n (stablePsum R hn)) :=
  plethysm_mul_of_isLine hΛ ht g (stablePsum R hn)

end SymmetricFunction

end TauCeti
