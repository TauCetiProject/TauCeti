/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.FieldTheory.IsAlgClosed.FrobeniusFixedPoints
import TauCeti.RingTheory.Etale.PartialFrobenius.LocallyFinite
import TauCeti.RingTheory.IsTensorProduct.EqLocus
import TauCeti.RingTheory.IsTensorProduct.Pushout

/-!
# Drinfeld's lemma for finite étale covers of `X × Spec Ω`

Let `K` be a finite field with `q` elements, `Ω` an algebraically closed extension of `K`, `A` a
`K`-algebra and `R = Ω ⊗[K] A`. A *partial Frobenius* on a finite étale `R`-algebra `B` is an
injective `A`-algebra endomorphism `φ` of `B` with `φ c = c ^ q` for `c ∈ Ω`. This file proves that
finite étale `R`-algebras with a partial Frobenius descend to `A`: the subalgebra `B ^ φ` of the
elements fixed by `φ` is finite étale over `A`, and `B = Ω ⊗[K] B ^ φ`. Moreover the homomorphisms
compatible with the partial Frobenius endomorphisms are the base changes of the homomorphisms
between the fixed subalgebras.

This is Drinfeld's lemma for the product of `X = Spec A` with a geometric point: `X × Spec Ω` modulo
the partial Frobenius has the same finite étale covers as `X`. No finiteness condition on `A` is
needed.

The injectivity of `φ` and the étaleness of `B` are necessary. On `B = R × R` the endomorphism
`(x, y) ↦ (σ x, σ x)`, for `σ` the Frobenius of `Ω` acting on `R`, is not injective, and its fixed
subalgebra is only one copy of `A`. For `A = K[t]` and `B = R[ε]` with `ε ^ 2 = 0`, which is finite
but not étale over `R = Ω[t]`, the injective endomorphism with `ε ↦ t ε` fixes only `A`.

## Main results

* `TauCeti.PartialFrobenius.apply_eq_self_iff_mem_range`: the elements of `R` itself fixed by its
  partial Frobenius are those of `A`.
* `TauCeti.PartialFrobenius.isPushout_equalizer`: `B` is the base change of `B ^ φ` from `K` to
  `Ω`.
* `TauCeti.PartialFrobenius.isPushout_equalizer_base`: `B` is the base change of `B ^ φ` from `A` to
  `R`.
* `TauCeti.PartialFrobenius.isPushout_of_forall_mem_range_iff`: the same for any `A`-algebra
  identified with `B ^ φ`.
* `TauCeti.PartialFrobenius.etale_equalizer`, `TauCeti.PartialFrobenius.finite_equalizer`: `B ^ φ`
  is finite étale over `A`.
* `TauCeti.PartialFrobenius.existsUnique_algHom`: a homomorphism between fixed subalgebras extends
  uniquely to a homomorphism compatible with the partial Frobenius endomorphisms.

The base change `Ω ⊗[K] C` of a finite étale `A`-algebra `C` has the partial Frobenius
`c ⊗ x ↦ c ^ q ⊗ x`, whose fixed elements are those of `C` by `AlgHom.lTensor_apply_eq_self_iff`.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open scoped TensorProduct

namespace TauCeti.PartialFrobenius

/-- **Fixed elements of the partial Frobenius.** Let `R = Ω ⊗[K] A` for a field `K` with `q`
elements and a `K`-algebra `Ω` with connected spectrum. The elements of `R` fixed by the partial
Frobenius, the `A`-algebra endomorphism with `c ↦ c ^ q` on `Ω`, are those of `A`. -/
theorem apply_eq_self_iff_mem_range {K Ω A R : Type*} [Field K] [CommRing Ω]
    [PreconnectedSpace (PrimeSpectrum Ω)] [Algebra K Ω] [CommRing A] [Algebra K A] [CommRing R]
    [Algebra K R] [Algebra Ω R] [Algebra A R] [IsScalarTower K Ω R] [IsScalarTower K A R]
    [Algebra.IsPushout K Ω A R] (φ : R →ₐ[A] R)
    (hφ : ∀ c : Ω, φ (algebraMap Ω R c) = algebraMap Ω R (c ^ Nat.card K)) (r : R) :
    φ r = r ↔ r ∈ Set.range (algebraMap A R) := by
  cases finite_or_infinite K with
  | inr hK =>
    -- For `K` infinite, `hφ` reads `φ c = 1` for all `c`, so that `R` is zero.
    have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hφ 0)
    exact iff_of_true (Subsingleton.elim _ _) ⟨0, Subsingleton.elim _ _⟩
  | inl hK =>
  have := Fintype.ofFinite K
  have : Algebra.IsPushout K A Ω R := .symm inferInstance
  have h := RingHom.eqLocus_eq_range_of_isPushout (R := K) (R' := A) (A := Ω) (B := Ω) (A' := R)
    (B' := R) (t := (FiniteField.frobeniusAlgHom K Ω).toRingHom) (t' := φ.toRingHom)
    (by
      ext c
      rw [RingHom.mem_eqLocus, RingHom.mem_range, ← Set.mem_range,
        ← FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := K)]
      simp [eq_comm])
    (RingHom.ext fun c ↦ by simp [hφ]) (RingHom.ext fun a ↦ by simp)
  rw [← RingHom.coe_range, ← h]
  simp [eq_comm]

variable {K Ω A R B : Type*} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
  [CommRing A] [Algebra K A] [CommRing R] [Algebra K R] [Algebra Ω R] [Algebra A R]
  [IsScalarTower K Ω R] [IsScalarTower K A R] [Algebra.IsPushout K Ω A R]
  [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
  [Algebra Ω B] [IsScalarTower Ω R B] [Algebra A B] [IsScalarTower A R B] {φ : B →ₐ[A] B}

variable (R)
include R

/-- **Drinfeld's lemma, descent of the algebra.** A finite étale algebra `B` over `R = Ω ⊗[K] A`
with a partial Frobenius `φ` is the base change `Ω ⊗[K] B ^ φ` of its fixed subalgebra. -/
theorem isPushout_equalizer [Algebra K B] [IsScalarTower K A B] [IsScalarTower K Ω B]
    (hφ : ∀ c : Ω, φ (algebraMap Ω B c) = algebraMap Ω B (c ^ Nat.card K))
    (hinj : Function.Injective φ) :
    Algebra.IsPushout K Ω (AlgHom.equalizer φ (.id A B)) B := by
  obtain hK | hK := finite_or_infinite K
  swap
  · -- here `Nat.card K = 0`, and `hφ` for `c = 0` says that `B` is the zero ring
    have : Subsingleton B := subsingleton_of_zero_eq_one (by simpa using hφ 0)
    exact ⟨.of_equiv (LinearEquiv.ofSubsingleton _ _) fun _ ↦ Subsingleton.elim _ _⟩
  have := Fintype.ofFinite K
  let σ : Ω →+* Ω := (FiniteField.frobeniusAlgHom K Ω).toRingHom
  have hσ (c : Ω) : σ c = c ^ Nat.card K := by simp [σ]
  let F : B →ₛₗ[σ] B := { φ with map_smul' c b := by simp [Algebra.smul_def, hφ, hσ] }
  -- `F` is by definition `φ` with its semilinear structure
  have hF (b : B) : F b = φ b := rfl
  -- `W` is the fixed subalgebra as a `K`-subspace. They have the same underlying type, and
  -- `W.subtype` is by definition the structure map of `B` as an algebra over the fixed subalgebra.
  exact ⟨(isLocallyFinite K A R F φ hF).isBaseChange_fixedPoints hσ hinj
    (W := (AlgHom.equalizer φ (.id A B)).toSubmodule.restrictScalars K) fun v ↦ by
      simp [Function.IsFixedPt, hF]⟩

variable (K Ω)

/-- **Drinfeld's lemma, descent along `A → R`.** A finite étale algebra `B` over `R = Ω ⊗[K] A` with
a partial Frobenius `φ` is the base change `R ⊗[A] B ^ φ` of its fixed subalgebra. -/
theorem isPushout_equalizer_base
    (hφ : ∀ c : Ω, φ (algebraMap Ω B c) = algebraMap Ω B (c ^ Nat.card K))
    (hinj : Function.Injective φ) :
    Algebra.IsPushout A R (AlgHom.equalizer φ (.id A B)) B := by
  let : Algebra K B := ((algebraMap A B).comp (algebraMap K A)).toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K R B := .to₁₃₄ K A R B
  have : IsScalarTower K Ω B := .to₁₂₄ K Ω R B
  have hK := (isPushout_equalizer (K := K) R hφ hinj).symm
  have : Algebra.IsPushout K A Ω R := .symm inferInstance
  exact .symm ((Algebra.IsPushout.comp_iff K A Ω R).1 hK)

/-- **Drinfeld's lemma, descent to an algebra of fixed elements.** Let `B` be a finite étale algebra
over `R = Ω ⊗[K] A` with a partial Frobenius `φ`, and `E` an `A`-algebra which `B` identifies with
the elements of `B` fixed by `φ`. Then `B` is the base change `R ⊗[A] E`. -/
theorem isPushout_of_forall_mem_range_iff {E : Type*} [CommRing E] [Algebra A E] [Algebra E B]
    [IsScalarTower A E B]
    (hφ : ∀ c : Ω, φ (algebraMap Ω B c) = algebraMap Ω B (c ^ Nat.card K))
    (hinj : Function.Injective φ) (hE : Function.Injective (algebraMap E B))
    (h : ∀ b, b ∈ Set.range (algebraMap E B) ↔ φ b = b) : Algebra.IsPushout A R E B := by
  let i := IsScalarTower.toAlgHom A E B
  have hi : i.range = AlgHom.equalizer φ (.id A B) := by
    ext b
    simpa [i] using h b
  let e : E ≃ₐ[A] AlgHom.equalizer φ (.id A B) :=
    (AlgEquiv.ofInjective i hE).trans (Subalgebra.equivOfEq _ _ hi)
  have he (x : E) : (e x : B) = algebraMap E B x :=
    AlgEquiv.ofInjective_apply i hE x
  have hB := (isPushout_equalizer_base K Ω R hφ hinj).out.comp_equiv e.toLinearEquiv
  constructor
  convert hB using 1
  ext x
  simp [he]

/-- The fixed subalgebra of a partial Frobenius on a finite étale `R`-algebra is finite étale over
`A`, by faithfully flat descent along `A → R`. -/
private theorem etale_and_finite_equalizer
    (hφ : ∀ c : Ω, φ (algebraMap Ω B c) = algebraMap Ω B (c ^ Nat.card K))
    (hinj : Function.Injective φ) :
    Algebra.Etale A (AlgHom.equalizer φ (.id A B)) ∧
      Module.Finite A (AlgHom.equalizer φ (.id A B)) := by
  have := isPushout_equalizer_base K Ω R hφ hinj
  have : Algebra.IsPushout K A Ω R := .symm inferInstance
  have : Module.FaithfullyFlat A R :=
    .of_linearEquiv _ (A ⊗[K] Ω) (Algebra.IsPushout.equiv K A Ω R).symm.toLinearEquiv
  let e := Algebra.IsPushout.equiv A R (AlgHom.equalizer φ (.id A B)) B
  have : Algebra.Etale R (R ⊗[A] AlgHom.equalizer φ (.id A B)) := .of_equiv e.symm
  have : Module.Finite R (R ⊗[A] AlgHom.equalizer φ (.id A B)) := .equiv e.symm.toLinearEquiv
  exact ⟨.of_etale_tensorProduct_of_faithfullyFlat R, .of_finite_tensorProduct_of_faithfullyFlat R⟩

/-- **Drinfeld's lemma, étaleness.** The fixed subalgebra of a partial Frobenius on a finite étale
algebra over `R = Ω ⊗[K] A` is étale over `A`. -/
theorem etale_equalizer (hφ : ∀ c : Ω, φ (algebraMap Ω B c) = algebraMap Ω B (c ^ Nat.card K))
    (hinj : Function.Injective φ) : Algebra.Etale A (AlgHom.equalizer φ (.id A B)) :=
  (etale_and_finite_equalizer K Ω R hφ hinj).1

/-- **Drinfeld's lemma, finiteness.** The fixed subalgebra of a partial Frobenius on a finite étale
algebra over `R = Ω ⊗[K] A` is a finite `A`-module. -/
theorem finite_equalizer (hφ : ∀ c : Ω, φ (algebraMap Ω B c) = algebraMap Ω B (c ^ Nat.card K))
    (hinj : Function.Injective φ) : Module.Finite A (AlgHom.equalizer φ (.id A B)) :=
  (etale_and_finite_equalizer K Ω R hφ hinj).2

/-- **Drinfeld's lemma, homomorphisms.** Let `B` be a finite étale `R`-algebra with a partial
Frobenius `φ`, and `B'` an `R`-algebra with an endomorphism `φ'` that is also semilinear over
`c ↦ c ^ q`. Every `A`-algebra homomorphism `B ^ φ → B' ^ φ'` extends uniquely to an `R`-algebra
homomorphism `f : B → B'` with `f ∘ φ = φ' ∘ f`. -/
theorem existsUnique_algHom {B' : Type*} [Semiring B'] [Algebra R B'] [Algebra Ω B']
    [IsScalarTower Ω R B'] [Algebra A B'] [IsScalarTower A R B'] {φ' : B' →ₐ[A] B'}
    (hφ : ∀ c : Ω, φ (algebraMap Ω B c) = algebraMap Ω B (c ^ Nat.card K))
    (hinj : Function.Injective φ)
    (hφ' : ∀ c : Ω, φ' (algebraMap Ω B' c) = algebraMap Ω B' (c ^ Nat.card K))
    (g : AlgHom.equalizer φ (.id A B) →ₐ[A] AlgHom.equalizer φ' (.id A B')) :
    ∃! f : B →ₐ[R] B', (∀ x, f (φ x) = φ' (f x)) ∧
      ∀ x : AlgHom.equalizer φ (.id A B), f x = g x := by
  let E := AlgHom.equalizer φ (.id A B)
  let : Algebra K B := ((algebraMap A B).comp (algebraMap K A)).toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K R B := .to₁₃₄ K A R B
  have : IsScalarTower K Ω B := .to₁₂₄ K Ω R B
  have hK : Algebra.IsPushout K Ω E B := isPushout_equalizer R hφ hinj
  have hA : Algebra.IsPushout A E R B := (isPushout_equalizer_base K Ω R hφ hinj).symm
  let g' : E →ₐ[A] B' := (AlgHom.equalizer φ' (.id A B')).val.comp g
  let f : B →ₐ[R] B' := Algebra.IsPushout.lift R g'
  have hf (x : E) : f x = g x := Algebra.IsPushout.lift_algebraMap g' x
  have hfΩ (c : Ω) : f (algebraMap Ω B c) = algebraMap Ω B' c := by
    rw [IsScalarTower.algebraMap_apply Ω R B, f.commutes, ← IsScalarTower.algebraMap_apply]
  refine ⟨f, ⟨fun x ↦ ?_, hf⟩, fun f' hf' ↦ ?_⟩
  · have h : f.toRingHom.comp φ.toRingHom = φ'.toRingHom.comp f.toRingHom := by
      refine Algebra.IsPushout.ringHom_ext (R := K) (S := Ω) (R' := E)
        (RingHom.ext fun c ↦ ?_) (RingHom.ext fun x ↦ ?_)
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, hφ, hφ', hfΩ]
      · have hx : φ (x : B) = x := (AlgHom.mem_equalizer _ _ _).1 x.property
        have hgx : φ' (g x : B') = g x := (AlgHom.mem_equalizer _ _ _).1 (g x).property
        have hxB : algebraMap E B x = x := by simp
        simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, hxB, hx, hf, hgx]
    exact congr($h x)
  · exact Algebra.IsPushout.algHom_ext' (R := A) (S := E) (R' := R)
      (AlgHom.ext fun x ↦ (hf'.2 x).trans (hf x).symm)

end TauCeti.PartialFrobenius
