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
# The λ-operations on the symmetric functions over a pre-λ ring

Let `A` be a commutative ring with a pre-λ structure `Λ`. The ring `Λ_A` of symmetric functions
over `A` carries the pre-λ structure `TauCeti.PreLambdaStructure.symmetricFunction Λ` computed in
finite alphabets: the specialization of `λⁿ f` to `d` variables is `λⁿ` of the specialization of
`f`, for the line-monomial structure `TauCeti.PreLambdaStructure.mvPolynomial` on
`A[x₀, …, x_(d-1)]`, in which `λⁿ (a xˢ) = λⁿ(a) x^(n s)`. This makes sense because the
λ-operations of the polynomial rings preserve the symmetric polynomials, commute with setting the
last variable to zero, and multiply a bound on the total degree by `n`; so the polynomials
`λⁿ (f(x₀, …, x_(d-1)))` form a compatible family of symmetric polynomials of bounded degree, which
is the family of specializations of exactly one symmetric function.

It is the only pre-λ structure on `Λ_A` for which every specialization to finitely many variables
commutes with the λ-operations. The scalars `a ↦ a · 1` form a morphism `A → Λ_A`, and the structure
is natural in `A`; in particular, when `1` is a line element of `A`, the base change `Λ_ℤ → Λ_A` is
a morphism from the structure over the binomial structure on `ℤ`. Under the same hypothesis
`λⁿ e₁ = eₙ`. Over the binomial structure on `ℤ` the structure is special, since the
specializations jointly embed `Λ_ℤ` into a product of the special λ-rings `ℤ[x₀, …, x_(d-1)]`, and a
morphism of pre-λ structures out of `Λ_ℤ` is determined by its value on `e₁`.

Write `ψ_n` for the substitution of `xᵢⁿ` for `xᵢ`. It commutes with the λ-operations, since in
every finite alphabet it sends monomials to monomials and fixes the coefficients. The Adams
operations of `Λ_A` are `ψⁿ (a f) = ψⁿ(a) ψ_n(f)` for `a` in `A` and `f` with integer coefficients,
and such products span `Λ_A`. Over the binomial structure on `ℤ` they are the `ψ_n`.

## Main definitions

* `TauCeti.PreLambdaStructure.symmetricFunction Λ`: the pre-λ structure on `Λ_A`.
* `TauCeti.PreLambdaStructure.symmetricFunctionSpecialization Λ d`: the specialization to `d`
  variables, as a morphism of pre-λ structures.
* `TauCeti.PreLambdaStructure.symmetricFunctionHomOfSpecialization`: a ring homomorphism into `Λ_A`
  whose composites with the specializations are morphisms, as a morphism of pre-λ structures.
* `TauCeti.PreLambdaStructure.symmetricFunctionAlgebraMap Λ`: the inclusion of the scalars, as a
  morphism of pre-λ structures.
* `TauCeti.PreLambdaStructure.symmetricFunctionMap f`: the change of coefficients, as a morphism
  of pre-λ structures.
* `TauCeti.PreLambdaStructure.symmetricFunctionAdams Λ n`: the operation `ψ_n`, as a morphism of
  pre-λ structures.

## Main results

* `TauCeti.PreLambdaStructure.specialization_symmetricFunction_lambda`: the λ-operations are
  computed in every finite alphabet.
* `TauCeti.PreLambdaStructure.eq_symmetricFunction`: uniqueness.
* `TauCeti.PreLambdaStructure.isSpecial_symmetricFunction_binomial_int`: over the binomial
  structure on `ℤ` the structure is special.
* `TauCeti.PreLambdaStructure.symmetricFunction_lambda_of_stableEsymm_one`: `λⁿ e₁ = eₙ`.
* `TauCeti.PreLambdaStructure.symmetricFunction_binomial_int_hom_ext`: a morphism out of `Λ_ℤ` is
  determined by its value on `e₁`.
* `TauCeti.PreLambdaStructure.symmetricFunction_adams_smul_map`: `ψⁿ (a f) = ψⁿ(a) ψ_n(f)`,
  `TauCeti.PreLambdaStructure.symmetricFunction_adams_smul_of_stablePsum`:
  `ψⁿ (a pₘ) = ψⁿ(a) p_(nm)`, and
  `TauCeti.PreLambdaStructure.symmetricFunction_binomial_int_adams_apply`: over `ℤ` the Adams
  operations are the `ψ_n`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, Sections 2 and 8.
* D. Knutson, *λ-rings and the representation theory of the symmetric group*, Chapter I.
-/

public noncomputable section

open MvPolynomial

namespace TauCeti

open SymmetricFunction

namespace PreLambdaStructure

variable {A : Type*} [CommRing A] (Λ : PreLambdaStructure A)
variable {B : Type*} [CommRing B] {Λ' : PreLambdaStructure B}
variable {B' : Type*} [CommRing B'] {Λ'' : PreLambdaStructure B'}

/-- The λ-operations of the polynomial rings, applied to the specializations of a symmetric
function, are the specializations of a symmetric function. -/
private theorem exists_specialization_eq_lambda (n : ℕ) (f : SymmetricFunction A) :
    ∃ g : SymmetricFunction A, ∀ d,
      specialization A d g = (mvPolynomial Λ (Fin d)).lambda n (specialization A d f) := by
  obtain ⟨hsymm, hcomp, N, hN⟩ :=
    (exists_forall_specialization_eq_iff (p := fun d => specialization A d f)).1 ⟨f, fun _ => rfl⟩
  refine exists_forall_specialization_eq_iff.2 ⟨fun d => ?_, fun d => ?_, n * N, fun d => ?_⟩
  · have h := (isLambdaSubring_mvPolynomial_symmetricSubalgebra (Λ := Λ)).lambda_mem n
      ((mem_symmetricSubalgebra _).2 (hsymm d))
    exact (mem_symmetricSubalgebra _).1 h
  · have h := (mvPolynomialKillCompl (Λ := Λ) (Fin.castSucc_injective d)).map_lambda n
      (specialization A (d + 1) f)
    rwa [coe_mvPolynomialKillCompl, ← aeval_snoc_X_zero_eq_killCompl, hcomp d] at h
  · exact (totalDegree_mvPolynomial_lambda_le n _).trans (Nat.mul_le_mul_left n (hN d))

/-- **The pre-λ structure on the symmetric functions over a pre-λ ring** `A`: `λⁿ f` is the
symmetric function whose specialization to every finite alphabet is `λⁿ` of the specialization of
`f`, for the line-monomial structure on the polynomial ring, in which
`λⁿ (a xˢ) = λⁿ(a) x^(n s)`. -/
def symmetricFunction : PreLambdaStructure (SymmetricFunction A) where
  lambda n f := (exists_specialization_eq_lambda Λ n f).choose
  lambda_zero f := ext_specialization fun d => by
    rw [(exists_specialization_eq_lambda Λ 0 f).choose_spec, lambda_zero, map_one]
  lambda_one f := ext_specialization fun d => by
    rw [(exists_specialization_eq_lambda Λ 1 f).choose_spec, lambda_one]
  lambda_add n f g := ext_specialization fun d => by
    rw [(exists_specialization_eq_lambda Λ n (f + g)).choose_spec, map_add, lambda_add, map_sum]
    simp only [map_mul, (exists_specialization_eq_lambda Λ _ _).choose_spec]

/-- **The λ-operations on the symmetric functions are computed in finite alphabets**: the
specialization of `λⁿ f` to `d` variables is `λⁿ` of the specialization of `f`. -/
@[simp]
theorem specialization_symmetricFunction_lambda (d n : ℕ) (f : SymmetricFunction A) :
    specialization A d ((symmetricFunction Λ).lambda n f) =
      (mvPolynomial Λ (Fin d)).lambda n (specialization A d f) :=
  (exists_specialization_eq_lambda Λ n f).choose_spec d

/-- The specialization of the symmetric functions to `d` variables, as a morphism of pre-λ
structures. -/
def symmetricFunctionSpecialization (d : ℕ) :
    PreLambdaHom (symmetricFunction Λ) (mvPolynomial Λ (Fin d)) where
  __ := (specialization A d).toRingHom
  map_lambda' n f := specialization_symmetricFunction_lambda Λ d n f

@[simp]
theorem coe_symmetricFunctionSpecialization (d : ℕ) :
    ⇑(symmetricFunctionSpecialization Λ d) = specialization A d :=
  (rfl)

variable {Λ} in
/-- **Uniqueness of the pre-λ structure on the symmetric functions**: a pre-λ structure on `Λ_A`
for which every specialization to finitely many variables commutes with the λ-operations is
`TauCeti.PreLambdaStructure.symmetricFunction Λ`. -/
theorem eq_symmetricFunction {L : PreLambdaStructure (SymmetricFunction A)}
    (h : ∀ d n f, specialization A d (L.lambda n f) =
      (mvPolynomial Λ (Fin d)).lambda n (specialization A d f)) :
    L = symmetricFunction Λ := by
  refine PreLambdaStructure.ext (funext₂ fun n f => ext_specialization fun d => ?_)
  rw [h, specialization_symmetricFunction_lambda]

/-- **The morphisms into the symmetric functions are detected in finite alphabets**: a ring
homomorphism into `Λ_B` whose composite with every specialization is a morphism of pre-λ structures,
as a morphism of pre-λ structures. -/
def symmetricFunctionHomOfSpecialization {R : Type*} [CommRing R] {L : PreLambdaStructure R}
    (φ : R →+* SymmetricFunction B) (ψ : ∀ d, PreLambdaHom L (mvPolynomial Λ' (Fin d)))
    (h : ∀ d x, specialization B d (φ x) = ψ d x) : PreLambdaHom L (symmetricFunction Λ') where
  __ := φ
  map_lambda' n x := ext_specialization fun d =>
    calc specialization B d (φ (L.lambda n x))
      _ = (mvPolynomial Λ' (Fin d)).lambda n (specialization B d (φ x)) := by
        rw [h, h, PreLambdaHom.map_lambda]
      _ = _ := (specialization_symmetricFunction_lambda Λ' d n (φ x)).symm

@[simp]
theorem coe_symmetricFunctionHomOfSpecialization {R : Type*} [CommRing R]
    {L : PreLambdaStructure R} (φ : R →+* SymmetricFunction B)
    (ψ : ∀ d, PreLambdaHom L (mvPolynomial Λ' (Fin d)))
    (h : ∀ d x, specialization B d (φ x) = ψ d x) :
    ⇑(symmetricFunctionHomOfSpecialization φ ψ h) = φ :=
  (rfl)

/-- **The λ-operations on the symmetric functions over `ℤ` are special**: the specializations to all
finite alphabets jointly embed `Λ_ℤ` into the product of the special λ-rings `ℤ[x₀, …, x_(d-1)]`. -/
theorem isSpecial_symmetricFunction_binomial_int : (symmetricFunction (binomial ℤ)).IsSpecial :=
  ((isSpecial_pi_iff fun d : ℕ => mvPolynomial (binomial ℤ) (Fin d)).2 fun _ =>
    isSpecial_mvPolynomial_binomial_int _).of_injective
      (piLift (symmetricFunctionSpecialization (binomial ℤ))) fun f g hfg =>
        ext_specialization fun d => by simpa using congrFun hfg d

/-! ### Scalars and change of coefficients -/

/-- The inclusion `a ↦ a · 1` of the scalars into the symmetric functions, as a morphism of pre-λ
structures. -/
def symmetricFunctionAlgebraMap : PreLambdaHom Λ (symmetricFunction Λ) :=
  symmetricFunctionHomOfSpecialization (algebraMap A (SymmetricFunction A))
    (fun d => mvPolynomialC Λ (Fin d)) fun d a => by simp [MvPolynomial.algebraMap_eq]

@[simp]
theorem coe_symmetricFunctionAlgebraMap :
    ⇑(symmetricFunctionAlgebraMap Λ) = algebraMap A (SymmetricFunction A) :=
  coe_symmetricFunctionHomOfSpecialization _ _ _

/-- The operations on a scalar: `λⁿ (a · 1) = λⁿ(a) · 1`. -/
@[simp]
theorem symmetricFunction_lambda_algebraMap (n : ℕ) (a : A) :
    (symmetricFunction Λ).lambda n (algebraMap A (SymmetricFunction A) a) =
      algebraMap A (SymmetricFunction A) (Λ.lambda n a) :=
  ((symmetricFunctionAlgebraMap Λ).map_lambda n a).symm

variable {Λ}

/-- If `1` is a line element of the coefficients, it is a line element of the symmetric
functions. -/
theorem isLine_symmetricFunction_one (h : Λ.IsLine 1) : (symmetricFunction Λ).IsLine 1 := by
  simpa using (symmetricFunctionAlgebraMap Λ).map_isLine h

/-- **The change of coefficients** `Λ_A → Λ_B` along a morphism of pre-λ structures `A → B` is a
morphism of pre-λ structures. For `TauCeti.PreLambdaStructure.intCastHom` it is the base change
`Λ_ℤ → Λ_A`. -/
def symmetricFunctionMap (f : PreLambdaHom Λ Λ') :
    PreLambdaHom (symmetricFunction Λ) (symmetricFunction Λ') :=
  symmetricFunctionHomOfSpecialization (SymmetricFunction.map (f : A →+* B))
    (fun d => (mvPolynomialMap (Fin d) f).comp (symmetricFunctionSpecialization Λ d)) fun d x => by
      simp

@[simp]
theorem coe_symmetricFunctionMap (f : PreLambdaHom Λ Λ') :
    ⇑(symmetricFunctionMap f) = SymmetricFunction.map (f : A →+* B) :=
  coe_symmetricFunctionHomOfSpecialization _ _ _

/-- The change of coefficients along the identity is the identity. -/
@[simp]
theorem symmetricFunctionMap_id :
    symmetricFunctionMap (PreLambdaHom.id Λ) = PreLambdaHom.id (symmetricFunction Λ) :=
  PreLambdaHom.ext fun x => ext_specialization fun d => MvPolynomial.ext _ _ fun s => by
    simp [MvPolynomial.coeff_map]

/-- The change of coefficients along a composite is the composite of the changes of
coefficients. -/
theorem symmetricFunctionMap_comp (g : PreLambdaHom Λ' Λ'') (f : PreLambdaHom Λ Λ') :
    symmetricFunctionMap (g.comp f) = (symmetricFunctionMap g).comp (symmetricFunctionMap f) :=
  PreLambdaHom.ext fun x => ext_specialization fun d => MvPolynomial.ext _ _ fun s => by
    simp [MvPolynomial.coeff_map]

/-! ### The operations on `e₁` and the Adams operations -/

/-- **The λ-operations on `e₁`** are the elementary symmetric functions: `λⁿ e₁ = eₙ`, if `1` is a
line element of the coefficients. -/
@[simp]
theorem symmetricFunction_lambda_of_stableEsymm_one (h : Λ.IsLine 1) (n : ℕ) :
    (symmetricFunction Λ).lambda n (DirectSum.of _ 1 (stableEsymm A 1)) =
      DirectSum.of _ n (stableEsymm A n) :=
  ext_specialization fun d => by simp [h]

/-- **A morphism out of the symmetric functions over `ℤ` is determined by its value on `e₁`**: a
morphism of pre-λ structures sends `eₙ = λⁿ e₁` to `λⁿ` of the image of `e₁`, and the `eₙ` generate
`Λ_ℤ`. -/
@[ext 1100]
theorem symmetricFunction_binomial_int_hom_ext
    {φ ψ : PreLambdaHom (symmetricFunction (binomial ℤ)) Λ'}
    (h : φ (DirectSum.of _ 1 (stableEsymm ℤ 1)) = ψ (DirectSum.of _ 1 (stableEsymm ℤ 1))) :
    φ = ψ :=
  PreLambdaHom.ext fun f => DFunLike.congr_fun (RingHom.toIntAlgHom_injective
    (SymmetricFunction.algHom_ext (R := ℤ) fun r => by
      -- `eₙ = λⁿ e₁`; the goal is this up to unfolding `RingHom.toIntAlgHom`
      have := congrArg (Λ'.lambda (r + 1)) h
      rwa [← φ.map_lambda, ← ψ.map_lambda,
        symmetricFunction_lambda_of_stableEsymm_one isLine_binomial_one] at this)) f

/-- **The Adams operations on the symmetric functions over a pre-λ ring** `A`:
`ψⁿ (a f) = ψⁿ(a) ψ_n(f)` for `n ≥ 1`, `a` in `A` and `f` with integer coefficients, where `ψ_n` is
the operation of substituting `xᵢⁿ` for `xᵢ`. -/
theorem symmetricFunction_adams_smul_map (n : ℕ) [NeZero n] (a : A) (f : SymmetricFunction ℤ) :
    (symmetricFunction Λ).adams n (a • SymmetricFunction.map (Int.castRingHom A) f) =
      Λ.adams n a • SymmetricFunction.adams A n (SymmetricFunction.map (Int.castRingHom A) f) :=
  ext_specialization fun d => by
    rw [← coe_symmetricFunctionSpecialization Λ, PreLambdaHom.map_adams,
      coe_symmetricFunctionSpecialization]
    simp only [map_smul (specialization A d), specialization_adams, specialization_map,
      mvPolynomial_adams_smul_map]

/-- The Adams operations on the multiples of the power sums: `ψⁿ (a pₘ) = ψⁿ(a) p_(nm)` for
`n, m ≥ 1`. -/
theorem symmetricFunction_adams_smul_of_stablePsum (n : ℕ) [NeZero n] (a : A) {m : ℕ}
    (hm : m ≠ 0) :
    (symmetricFunction Λ).adams n (a • DirectSum.of _ m (stablePsum A hm)) =
      Λ.adams n a • DirectSum.of _ (n * m) (stablePsum A (mul_ne_zero (NeZero.ne n) hm)) := by
  simpa only [map_of, stableSymmetricMap_stablePsum, adams_of_stablePsum] using
    symmetricFunction_adams_smul_map (Λ := Λ) n a (DirectSum.of _ m (stablePsum ℤ hm))

/-- **The Adams operations on the symmetric functions over `ℤ`** are the operations `ψ_n` of
substituting `xᵢⁿ` for `xᵢ`, for `n ≥ 1`. -/
@[simp]
theorem symmetricFunction_binomial_int_adams_apply (n : ℕ) [NeZero n] (f : SymmetricFunction ℤ) :
    (symmetricFunction (binomial ℤ)).adams n f = SymmetricFunction.adams ℤ n f := by
  simpa [binomial_adams_apply (NeZero.ne n)] using
    symmetricFunction_adams_smul_map (Λ := binomial ℤ) n 1 f

variable (Λ) in
/-- **The operation `ψ_n` commutes with the λ-operations** on the symmetric functions, for
`n ≥ 1`: in every finite alphabet it is the substitution `xᵢ ↦ xᵢⁿ`, which sends monomials to
monomials. -/
def symmetricFunctionAdams (n : ℕ) [NeZero n] :
    PreLambdaHom (symmetricFunction Λ) (symmetricFunction Λ) :=
  symmetricFunctionHomOfSpecialization (SymmetricFunction.adams A n).toRingHom
    (fun d => (mvPolynomialExpand n).comp (symmetricFunctionSpecialization Λ d)) fun d x => by
      simp

variable (Λ) in
@[simp]
theorem coe_symmetricFunctionAdams (n : ℕ) [NeZero n] :
    ⇑(symmetricFunctionAdams Λ n) = SymmetricFunction.adams A n :=
  coe_symmetricFunctionHomOfSpecialization _ _ _

end PreLambdaStructure

end TauCeti
