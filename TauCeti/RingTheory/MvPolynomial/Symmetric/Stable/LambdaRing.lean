/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators

/-!
# The λ-operations on the symmetric functions over `ℤ`

The ring `Λ` of symmetric functions over `ℤ` carries the pre-λ structure
`TauCeti.PreLambdaStructure.symmetricFunction` computed in finite alphabets: the specialization of
`λⁿ f` to `d` variables is `λⁿ` of the specialization of `f`, for the line-monomial structure
`TauCeti.PreLambdaStructure.mvPolynomial` on `ℤ[x₀, …, x_(d-1)]`, in which every monomial is a line
element. This makes sense because the λ-operations of the polynomial rings preserve the symmetric
polynomials, commute with setting the last variable to zero, and multiply a bound on the total
degree by `n`; so the polynomials `λⁿ (f(x₀, …, x_(d-1)))` form a compatible family of symmetric
polynomials of bounded degree, which is the family of specializations of exactly one symmetric
function.

It is the only pre-λ structure on `Λ` for which every specialization to finitely many variables
commutes with the λ-operations, and it is special, since the specializations jointly embed `Λ` into
a product of the special λ-rings `ℤ[x₀, …, x_(d-1)]`. In it `λⁿ e₁ = eₙ`, so a morphism of pre-λ
structures out of `Λ` is determined by its value on `e₁`. Its Adams operations are the operations
`ψ_n` of substituting `xᵢⁿ` for `xᵢ`. These commute with the λ-operations, since in every finite
alphabet the substitution sends monomials to monomials.

## Main definitions

* `TauCeti.PreLambdaStructure.symmetricFunction`: the pre-λ structure on `Λ` over `ℤ`.
* `TauCeti.PreLambdaStructure.symmetricFunctionSpecialization d`: the specialization to `d`
  variables, as a morphism of pre-λ structures.
* `TauCeti.PreLambdaStructure.symmetricFunctionAdams n`: the operation `ψ_n`, as a morphism of
  pre-λ structures.

## Main results

* `TauCeti.PreLambdaStructure.specialization_symmetricFunction_lambda`: the λ-operations are
  computed in every finite alphabet.
* `TauCeti.PreLambdaStructure.eq_symmetricFunction`: uniqueness.
* `TauCeti.PreLambdaStructure.isSpecial_symmetricFunction`: the structure is special.
* `TauCeti.PreLambdaStructure.symmetricFunction_lambda_of_stableEsymm_one`: `λⁿ e₁ = eₙ`.
* `TauCeti.PreLambdaStructure.symmetricFunction_hom_ext`: a morphism out of `Λ` is determined by
  its value on `e₁`.
* `TauCeti.PreLambdaStructure.symmetricFunction_adams_apply`: the Adams operations are the `ψ_n`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, Sections 2 and 8.
* D. Knutson, *λ-rings and the representation theory of the symmetric group*, Chapter I.
-/

public noncomputable section

open MvPolynomial

namespace TauCeti

open SymmetricFunction

namespace PreLambdaStructure

/-- The λ-operations of the polynomial rings, applied to the specializations of a symmetric
function, are the specializations of a symmetric function. -/
private theorem exists_specialization_eq_lambda (n : ℕ) (f : SymmetricFunction ℤ) :
    ∃ g : SymmetricFunction ℤ, ∀ d,
      specialization ℤ d g = (mvPolynomial (Fin d)).lambda n (specialization ℤ d f) := by
  obtain ⟨hsymm, hcomp, N, hN⟩ :=
    (exists_forall_specialization_eq_iff (p := fun d => specialization ℤ d f)).1 ⟨f, fun _ => rfl⟩
  refine exists_forall_specialization_eq_iff.2 ⟨fun d => ?_, fun d => ?_, n * N, fun d => ?_⟩
  · have h := isLambdaSubring_mvPolynomial_symmetricSubalgebra.lambda_mem n
      ((mem_symmetricSubalgebra _).2 (hsymm d))
    exact (mem_symmetricSubalgebra _).1 h
  · have h := (mvPolynomialKillCompl (Fin.castSucc_injective d)).map_lambda n
      (specialization ℤ (d + 1) f)
    rwa [coe_mvPolynomialKillCompl, ← aeval_snoc_X_zero_eq_killCompl, hcomp d] at h
  · exact (totalDegree_mvPolynomial_lambda_le n _).trans (Nat.mul_le_mul_left n (hN d))

/-- **The pre-λ structure on the symmetric functions over `ℤ`**: `λⁿ f` is the symmetric function
whose specialization to every finite alphabet is `λⁿ` of the specialization of `f`, for the
line-monomial structure on the polynomial ring, in which every monomial is a line element. -/
def symmetricFunction : PreLambdaStructure (SymmetricFunction ℤ) where
  lambda n f := (exists_specialization_eq_lambda n f).choose
  lambda_zero f := ext_specialization fun d => by
    rw [(exists_specialization_eq_lambda 0 f).choose_spec, lambda_zero, map_one]
  lambda_one f := ext_specialization fun d => by
    rw [(exists_specialization_eq_lambda 1 f).choose_spec, lambda_one]
  lambda_add n f g := ext_specialization fun d => by
    rw [(exists_specialization_eq_lambda n (f + g)).choose_spec, map_add, lambda_add, map_sum]
    simp only [map_mul, (exists_specialization_eq_lambda _ _).choose_spec]

/-- **The λ-operations on the symmetric functions are computed in finite alphabets**: the
specialization of `λⁿ f` to `d` variables is `λⁿ` of the specialization of `f`. -/
@[simp]
theorem specialization_symmetricFunction_lambda (d n : ℕ) (f : SymmetricFunction ℤ) :
    specialization ℤ d (symmetricFunction.lambda n f) =
      (mvPolynomial (Fin d)).lambda n (specialization ℤ d f) :=
  (exists_specialization_eq_lambda n f).choose_spec d

/-- The specialization of the symmetric functions to `d` variables, as a morphism of pre-λ
structures. -/
def symmetricFunctionSpecialization (d : ℕ) :
    PreLambdaHom symmetricFunction (mvPolynomial (Fin d)) where
  __ := (specialization ℤ d).toRingHom
  map_lambda' n f := specialization_symmetricFunction_lambda d n f

@[simp]
theorem coe_symmetricFunctionSpecialization (d : ℕ) :
    ⇑(symmetricFunctionSpecialization d) = specialization ℤ d :=
  (rfl)

/-- **Uniqueness of the pre-λ structure on the symmetric functions**: a pre-λ structure on `Λ`
over `ℤ` for which every specialization to finitely many variables commutes with the
λ-operations is `TauCeti.PreLambdaStructure.symmetricFunction`. -/
theorem eq_symmetricFunction {Λ : PreLambdaStructure (SymmetricFunction ℤ)}
    (h : ∀ d n f, specialization ℤ d (Λ.lambda n f) =
      (mvPolynomial (Fin d)).lambda n (specialization ℤ d f)) :
    Λ = symmetricFunction := by
  refine PreLambdaStructure.ext (funext₂ fun n f => ext_specialization fun d => ?_)
  rw [h, specialization_symmetricFunction_lambda]

/-- **The λ-operations on the symmetric functions are special**: the specializations to all finite
alphabets jointly embed `Λ` into the product of the special λ-rings `ℤ[x₀, …, x_(d-1)]`. -/
theorem isSpecial_symmetricFunction : symmetricFunction.IsSpecial :=
  ((isSpecial_pi_iff fun d : ℕ => mvPolynomial (Fin d)).2 fun _ =>
    isSpecial_mvPolynomial _).of_injective (piLift symmetricFunctionSpecialization) fun f g hfg =>
      ext_specialization fun d => by simpa using congrFun hfg d

/-- **The λ-operations on `e₁`** are the elementary symmetric functions: `λⁿ e₁ = eₙ`. -/
@[simp]
theorem symmetricFunction_lambda_of_stableEsymm_one (n : ℕ) :
    symmetricFunction.lambda n (DirectSum.of _ 1 (stableEsymm ℤ 1)) =
      DirectSum.of _ n (stableEsymm ℤ n) :=
  ext_specialization fun d => by simp

/-- **A morphism out of the symmetric functions is determined by its value on `e₁`**: a morphism of
pre-λ structures sends `eₙ = λⁿ e₁` to `λⁿ` of the image of `e₁`, and the `eₙ` generate `Λ`. -/
@[ext 1100]
theorem symmetricFunction_hom_ext {S : Type*} [CommRing S] {Λ : PreLambdaStructure S}
    {φ ψ : PreLambdaHom symmetricFunction Λ}
    (h : φ (DirectSum.of _ 1 (stableEsymm ℤ 1)) = ψ (DirectSum.of _ 1 (stableEsymm ℤ 1))) :
    φ = ψ := by
  have hφψ : (φ : SymmetricFunction ℤ →+* S).comp (esymmAlgHom ℤ : MvPolynomial ℕ ℤ →+* _) =
      (ψ : SymmetricFunction ℤ →+* S).comp (esymmAlgHom ℤ) :=
    MvPolynomial.ringHom_ext (fun c => by simp) fun r => by
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, esymmAlgHom_X]
      rw [← symmetricFunction_lambda_of_stableEsymm_one, φ.map_lambda, ψ.map_lambda, h]
  refine PreLambdaHom.ext fun f => ?_
  obtain ⟨p, rfl⟩ := esymmAlgHom_surjective ℤ f
  exact DFunLike.congr_fun hφψ p

/-- **The Adams operations of the λ-operations on the symmetric functions** are the operations
`ψ_n` of substituting `xᵢⁿ` for `xᵢ`, for `n ≥ 1`. -/
@[simp]
theorem symmetricFunction_adams_apply (n : ℕ) [NeZero n] (f : SymmetricFunction ℤ) :
    symmetricFunction.adams n f = SymmetricFunction.adams ℤ n f :=
  ext_specialization fun d => by
    rw [← coe_symmetricFunctionSpecialization, PreLambdaHom.map_adams,
      coe_symmetricFunctionSpecialization, specialization_adams,
      mvPolynomial_adams_apply (NeZero.ne n)]

/-- **The operation `ψ_n` commutes with the λ-operations** on the symmetric functions over `ℤ`, for
`n ≥ 1`: in every finite alphabet it is the substitution `xᵢ ↦ xᵢⁿ`, which sends monomials to
monomials. -/
def symmetricFunctionAdams (n : ℕ) [NeZero n] :
    PreLambdaHom symmetricFunction symmetricFunction where
  __ := (SymmetricFunction.adams ℤ n).toRingHom
  map_lambda' k f := ext_specialization fun d => by
    have h := (mvPolynomialExpand (σ := Fin d) n).map_lambda k (specialization ℤ d f)
    rw [coe_mvPolynomialExpand, ← specialization_symmetricFunction_lambda, ← specialization_adams,
      ← specialization_adams, ← specialization_symmetricFunction_lambda] at h
    exact h

@[simp]
theorem coe_symmetricFunctionAdams (n : ℕ) [NeZero n] :
    ⇑(symmetricFunctionAdams n) = SymmetricFunction.adams ℤ n :=
  (rfl)

end PreLambdaStructure

end TauCeti
