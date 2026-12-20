/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InternalComul
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PsumScale
import TauCeti.Data.Finsupp.Antidiagonal

/-!
# The substitution of a product of alphabets `f ↦ f[X·φ]`

Let `A` be a commutative ring. A specialization `φ : Λ_A →ₐ[A] A` is read as an alphabet with
letters in `A`: the evaluation at `a₀, …, a_(d-1)` is the alphabet `a₀ + ⋯ + a_(d-1)`, and the
convolution of two specializations is the sum of their alphabets. This file constructs, for every
`φ`, the endomorphism `f ↦ f[X·φ]` of the `A`-algebra `Λ_A` that multiplies the alphabet `X` of the
symmetric functions by `φ`. The internal coproduct `δ` (`TauCeti.SymmetricFunction.internalComul`)
evaluates `f` at the products of the letters of two alphabets, and `f[X·φ]` is obtained from `δ(f)`
by applying `φ` to one tensor factor. Since `δ(hₙ)` is the Cauchy element
`∑_(μ ⊢ n) m_μ ⊗ h_μ = ∑_(μ ⊢ n) h_μ ⊗ m_μ` and `δ(pₙ) = pₙ ⊗ pₙ`,

`hₙ[X·φ] = ∑_(μ ⊢ n) φ(m_μ) h_μ = ∑_(μ ⊢ n) φ(h_μ) m_μ` and `pₙ[X·φ] = φ(pₙ) pₙ`.

Multiplication of alphabets distributes over their sum, `f[X·(φ + ψ)] = ∑ f₁[X·φ] f₂[X·ψ]` for
`Δ f = ∑ f₁ ⊗ f₂`: the map `φ ↦ (f ↦ f[X·φ])` is a homomorphism from the convolution group of
specializations to the convolution group of endomorphisms, so it also turns the negative of an
alphabet into the convolution inverse. For one letter `t`, `f[t X] = tⁿ f` in degree `n`.

No λ-structure on `A` is used. When `B` is an `A`-algebra with the structure of a special λ-ring in
which the images of the letters `a₀, …, a_(d-1)` are line elements, `f[X·(a₀ + ⋯ + a_(d-1))]` is the
plethystic substitution: its plethysm with any `g ∈ B` is `f[(a₀ + ⋯ + a_(d-1)) g]`.

The distributivity is proved on the `hₙ` by comparing coefficients in finitely many variables `xᵢ`:
the coefficient of `x^a` in `hₙ[X·φ]` is `∏ᵢ φ(h_(aᵢ))` when `a` has degree `n`, and
`(φ ∗ ψ)(h_k) = ∑_(i + j = k) φ(hᵢ) ψ(hⱼ)`.

## Main definitions

* `TauCeti.SymmetricFunction.mulAlphabet`: the homomorphism `φ ↦ (f ↦ f[X·φ])` of convolution
  groups.

## Main results

* `TauCeti.SymmetricFunction.mulAlphabet_apply`: the substitution through the internal coproduct.
* `TauCeti.SymmetricFunction.mulAlphabet_of_stableHsymm`,
  `TauCeti.SymmetricFunction.mulAlphabet_of_stableHsymm_eq_sum_stableMsymm`,
  `TauCeti.SymmetricFunction.mulAlphabet_of_stableEsymm`,
  `TauCeti.SymmetricFunction.mulAlphabet_of_stablePsum`: the values on the `hₙ`, the `eₙ` and the
  `pₙ`.
* `TauCeti.SymmetricFunction.mulAlphabet_eval_single_of`: `f[t X] = tⁿ f` for `f` of degree `n`.
* `TauCeti.SymmetricFunction.mulAlphabet_eval_eq_prod`: `f ↦ f[(a₀ + ⋯ + a_(d-1)) X]` is the
  convolution product of the scalings `f ↦ f[aᵢ X]`.
* `TauCeti.SymmetricFunction.toConv_psumScale`: over a `ℚ`-algebra, the scaling
  `TauCeti.SymmetricFunction.psumScale c` of the power sums, `pᵣ ↦ c(r) pᵣ`, is the substitution
  `f ↦ f[X·φ]` for the specialization `φ` with `φ(pᵣ) = c(r)`.
* `TauCeti.SymmetricFunction.map_mulAlphabet`: the substitution commutes with the change of
  coefficients.
* `TauCeti.SymmetricFunction.plethysm_mulAlphabet_eval_of_isLine`: the comparison with plethysm.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4, (4.2) for the Cauchy element `∑ h_μ ⊗ m_μ`, and Section 8 for plethysm.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011).
-/

public section

open Finset TensorProduct WithConv

namespace TauCeti.SymmetricFunction

variable {A : Type*} [CommRing A]

/-- The algebra homomorphism `f ↦ f[X·φ]`: apply `φ` to one tensor factor of the internal coproduct,
which evaluates `f` at the products of the letters of two alphabets. -/
private noncomputable def mulAlphabetAux (φ : SymmetricFunction A →ₐ[A] A) :
    SymmetricFunction A →ₐ[A] SymmetricFunction A :=
  ((Algebra.TensorProduct.lid A _).toAlgHom.comp
    (Algebra.TensorProduct.map φ (AlgHom.id A _))).comp (internalComul A)

private theorem mulAlphabetAux_of_stableHsymm (φ : SymmetricFunction A →ₐ[A] A) (n : ℕ) :
    mulAlphabetAux φ (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : n.Partition, φ (DirectSum.of _ n (stableHsymmPart A μ)) •
        DirectSum.of _ n (stableMsymm A μ) := by
  rw [mulAlphabetAux, AlgHom.comp_apply, internalComul_of_stableHsymm,
    stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm]
  simp [← DirectSum.lof_eq_of A]

/-- The coefficient of `x^a` in the specialization of `hₙ[X·φ]` to finitely many variables is
`∏ᵢ φ(h_(aᵢ))` if `a` has degree `n`, and `0` otherwise. -/
private theorem coeff_specialization_mulAlphabetAux (φ : SymmetricFunction A →ₐ[A] A) (n : ℕ)
    {d : ℕ} (a : Fin d →₀ ℕ) :
    (specialization A d (mulAlphabetAux φ (DirectSum.of _ n (stableHsymm A n)))).coeff a =
      if a.degree = n then ∏ i, φ (DirectSum.of _ (a i) (stableHsymm A (a i))) else 0 := by
  simp only [mulAlphabetAux_of_stableHsymm, map_sum, map_smul, specialization_of,
    coe_stableSymmetricProj_stableMsymm]
  split_ifs with h
  · rw [coeff_sum_smul_msymm A _ h, ← map_prod, prod_of_stableHsymm A a h]
  · simp [coeff_msymm_eq_zero_of_degree_ne A _ h]

private theorem mulAlphabetAux_convMul (φ ψ : WithConv (SymmetricFunction A →ₐ[A] A)) :
    toConv (mulAlphabetAux (φ * ψ).ofConv) =
      toConv (mulAlphabetAux φ.ofConv) * toConv (mulAlphabetAux ψ.ofConv) := by
  refine WithConv.ext <| algHom_ext_of_stableHsymm fun r => ext_specialization fun d =>
    MvPolynomial.ext _ _ fun a => ?_
  rw [convMul_apply_of_stableHsymm]
  simp only [map_sum, map_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul,
    coeff_specialization_mulAlphabetAux, convMul_apply_of_stableHsymm,
    Finsupp.prod_univ_sum_antidiagonal, ite_zero_mul_ite_zero, prod_mul_distrib]
  -- a splitting `a = b + c` occurs on the right only for the degrees `(deg b, deg c)`
  rw [sum_comm, ite_sum_zero]
  refine sum_congr rfl fun p hp => ?_
  simp only [← Prod.ext_iff (x := (p.1.degree, p.2.degree)), sum_ite_eq, mem_antidiagonal,
    ← map_add, mem_antidiagonal.mp hp]

/-- **Multiplication of the alphabet by a specialization**: `mulAlphabet φ` is the endomorphism
`f ↦ f[X·φ]` of the `A`-algebra `Λ_A` with `hₙ[X·φ] = ∑_(μ ⊢ n) φ(m_μ) h_μ`
(`TauCeti.SymmetricFunction.mulAlphabet_of_stableHsymm`). It is a homomorphism in `φ` for the
convolution products: `f[X·(φ + ψ)] = ∑ f₁[X·φ] f₂[X·ψ]` for `Δ f = ∑ f₁ ⊗ f₂`. -/
noncomputable def mulAlphabet : WithConv (SymmetricFunction A →ₐ[A] A) →*
    WithConv (SymmetricFunction A →ₐ[A] SymmetricFunction A) :=
  MonoidHom.mk' (fun φ => toConv (mulAlphabetAux φ.ofConv)) mulAlphabetAux_convMul

/-- **Multiplication of the alphabet through the internal coproduct**: `f[X·φ]` is obtained from
`δ(f)` by applying `φ` to the first tensor factor. -/
theorem mulAlphabet_apply (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (x : SymmetricFunction A) :
    mulAlphabet φ x = Algebra.TensorProduct.lid A _
      (Algebra.TensorProduct.map φ.ofConv (AlgHom.id A _) (internalComul A x)) :=
  (rfl)

/-- **The value on `hₙ`**: `hₙ[X·φ] = ∑_(μ ⊢ n) φ(m_μ) h_μ`. -/
theorem mulAlphabet_of_stableHsymm (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (n : ℕ) :
    mulAlphabet φ (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : n.Partition, φ (DirectSum.of _ n (stableMsymm A μ)) •
        DirectSum.of _ n (stableHsymmPart A μ) := by
  rw [mulAlphabet_apply, internalComul_of_stableHsymm, ← comm_stableCauchy,
    stableCauchy_eq_sum_stableHsymmPart_tmul_stableMsymm]
  simp [← DirectSum.lof_eq_of A]

/-- **The value on `hₙ` in the monomial basis**: `hₙ[X·φ] = ∑_(μ ⊢ n) φ(h_μ) m_μ`. -/
theorem mulAlphabet_of_stableHsymm_eq_sum_stableMsymm
    (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (n : ℕ) :
    mulAlphabet φ (DirectSum.of _ n (stableHsymm A n)) =
      ∑ μ : n.Partition, φ (DirectSum.of _ n (stableHsymmPart A μ)) •
        DirectSum.of _ n (stableMsymm A μ) :=
  mulAlphabetAux_of_stableHsymm φ.ofConv n

/-- **The value on `eₙ`**: `eₙ[X·φ] = ∑_(μ ⊢ n) φ(e_μ) m_μ`. -/
theorem mulAlphabet_of_stableEsymm (φ : WithConv (SymmetricFunction A →ₐ[A] A)) (n : ℕ) :
    mulAlphabet φ (DirectSum.of _ n (stableEsymm A n)) =
      ∑ μ : n.Partition, φ (DirectSum.of _ n (stableEsymmPart A μ)) •
        DirectSum.of _ n (stableMsymm A μ) := by
  rw [mulAlphabet_apply, internalComul_of_stableEsymm,
    stableDualCauchy_eq_sum_stableEsymmPart_tmul_stableMsymm]
  simp [← DirectSum.lof_eq_of A]

/-- **The value on `pₙ`**: `pₙ[X·φ] = φ(pₙ) pₙ` for `n ≠ 0`. -/
@[simp]
theorem mulAlphabet_of_stablePsum (φ : WithConv (SymmetricFunction A →ₐ[A] A)) {n : ℕ}
    (hn : n ≠ 0) :
    mulAlphabet φ (DirectSum.of _ n (stablePsum A hn)) =
      φ (DirectSum.of _ n (stablePsum A hn)) • DirectSum.of _ n (stablePsum A hn) := by
  simp [mulAlphabet_apply]

/-- **Scaling the alphabet by one letter**: `f[t X] = tⁿ f` for `f` of degree `n`. -/
@[simp]
theorem mulAlphabet_eval_single_of (t : A) {n : ℕ} (f : stableSymmetricSubmodule A n) :
    mulAlphabet (toConv (eval A ![t])) (DirectSum.of _ n f) = t ^ n • DirectSum.of _ n f := by
  have hh (n : ℕ) : mulAlphabet (toConv (eval A ![t])) (DirectSum.of _ n (stableHsymm A n)) =
      t ^ n • DirectSum.of _ n (stableHsymm A n) := by
    have hμ (μ : n.Partition) : eval A ![t] (DirectSum.of _ n (stableHsymmPart A μ)) = t ^ n := by
      have hpow (s : Multiset ℕ) : (s.map (t ^ ·)).prod = t ^ s.sum := by
        induction s using Multiset.induction_on <;> simp_all [pow_add]
      rw [of_stableHsymmPart, map_multiset_prod, Multiset.map_map]
      simp only [Function.comp_def, eval_single_of_stableHsymm, hpow, μ.parts_sum]
    rw [mulAlphabet_of_stableHsymm_eq_sum_stableMsymm, stableHsymm_eq_sum_stableMsymm, map_sum,
      smul_sum]
    exact sum_congr rfl fun μ _ => by rw [ofConv_toConv, hμ]
  -- `ω` exchanges the `hₙ` and the `eₙ` and preserves the degree
  have h := apply_eq_pow_mul_apply_of_stableEsymm
    (φ := (mulAlphabet (toConv (eval A ![t]))).ofConv.comp (omega A).toAlgHom)
    (ψ := (omega A).toAlgHom) (c := algebraMap A _ t)
    (fun r => by simp [hh, Algebra.smul_def]) (stableOmega A n f)
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_of, stableOmega_stableOmega] at h
  rw [h, ← map_pow, Algebra.smul_def]

/-- **Multiplication of the alphabet by the letter `1` is the identity.** -/
@[simp]
theorem mulAlphabet_eval_one : mulAlphabet (toConv (eval A ![1])) = toConv (AlgHom.id A _) :=
  WithConv.ext <| algHom_ext_of_stableHsymm fun r => by simp

/-- **Multiplication of the alphabet by finitely many letters**: `f ↦ f[(a₀ + ⋯ + a_(d-1)) X]` is
the convolution product of the scalings `f ↦ f[aᵢ X]`. -/
theorem mulAlphabet_eval_eq_prod {d : ℕ} (a : Fin d → A) :
    mulAlphabet (toConv (eval A a)) = ∏ i, mulAlphabet (toConv (eval A ![a i])) := by
  rw [toConv_eval_eq_prod, map_prod]

/-- **The scaling is a substitution of alphabets**: `psumScale c` is `f ↦ f[X·φ]` for the
specialization `φ` of `Λ_A` with `φ(pᵣ) = c(r)` for `r ≥ 1`. -/
theorem toConv_psumScale [Algebra ℚ A] (c : ℕ → A) :
    toConv (psumScale c) = mulAlphabet (toConv (liftPsum A fun r => c (r + 1))) :=
  WithConv.ext <| algHom_ext_of_stablePsum fun r => by simp

/-- **The substitution commutes with the change of coefficients**: for a ring homomorphism
`g : A → B` and specializations `φ` of `Λ_A` and `ψ` of `Λ_B` with `g(φ(hₙ)) = ψ(hₙ)` for `n ≥ 1`,
changing the coefficients of `f[X·φ]` along `g` gives the image of `f` with the alphabet multiplied
by `ψ`. -/
theorem map_mulAlphabet {B : Type*} [CommRing B] (g : A →+* B)
    {φ : WithConv (SymmetricFunction A →ₐ[A] A)} {ψ : WithConv (SymmetricFunction B →ₐ[B] B)}
    (h : ∀ r, g (φ (DirectSum.of _ (r + 1) (stableHsymm A (r + 1)))) =
      ψ (DirectSum.of _ (r + 1) (stableHsymm B (r + 1)))) (x : SymmetricFunction A) :
    map g (mulAlphabet φ x) = mulAlphabet ψ (map g x) := by
  have hφ (y : SymmetricFunction A) : g (φ y) = ψ (map g y) :=
    DFunLike.congr_fun (f := g.comp φ.ofConv.toRingHom) (g := ψ.ofConv.toRingHom.comp (map g))
      (ringHom_ext_of_stableHsymm (fun r => by simp) fun r => by simpa using h r) y
  refine DFunLike.congr_fun (f := (map g).comp (mulAlphabet φ).ofConv.toRingHom)
    (g := (mulAlphabet ψ).ofConv.toRingHom.comp (map g))
    (ringHom_ext_of_stableHsymm (fun r => by simp) fun r => ?_) x
  simp [mulAlphabet_of_stableHsymm, hφ]

/-! ### Comparison with plethysm -/

/-- **Multiplication of the alphabet by line elements is plethystic**: if the `A`-algebra `B` is a
special λ-ring in which the images of `a₀, …, a_(d-1) ∈ A` are line elements, the plethysm of
`f[(a₀ + ⋯ + a_(d-1)) X]` with `g ∈ B` is `f[(a₀ + ⋯ + a_(d-1)) g]`. -/
theorem plethysm_mulAlphabet_eval_of_isLine {B : Type*} [CommRing B] [Algebra A B]
    {Λ : PreLambdaStructure B} (hΛ : Λ.IsSpecial) {d : ℕ} {a : Fin d → A}
    (ha : ∀ i, Λ.IsLine (algebraMap A B (a i))) (g : B) (x : SymmetricFunction A) :
    plethysm A Λ g (mulAlphabet (toConv (eval A a)) x) =
      plethysm A Λ ((∑ i, algebraMap A B (a i)) * g) x := by
  have hline (i : Fin d) : AlgHom.mapValue (plethysm A Λ g)
      (mulAlphabet (toConv (eval A ![a i]))) = toConv (plethysm A Λ (algebraMap A B (a i) * g)) :=
    WithConv.ext <| algHom_ext_of_stableHsymm fun r => by
      simp [plethysm_mul_of_isLine hΛ (ha i), Algebra.smul_def]
  have h : AlgHom.mapValue (plethysm A Λ g) (mulAlphabet (toConv (eval A a))) =
      toConv (plethysm A Λ ((∑ i, algebraMap A B (a i)) * g)) := by
    rw [mulAlphabet_eval_eq_prod, map_prod, sum_mul, toConv_plethysm_sum]
    exact prod_congr rfl fun i _ => hline i
  rw [AlgHom.mapValue_apply] at h
  exact DFunLike.congr_fun (WithConv.toConv_injective h) x

end TauCeti.SymmetricFunction
