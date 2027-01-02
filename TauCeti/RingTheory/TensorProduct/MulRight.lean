/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.TensorProduct.Basic

import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Multiplication in a tensor product of algebras

In the tensor product `A ⊗[R] B` of `R`-algebras, right multiplication by `a ⊗ₜ 1` is the
tensor product of right multiplication by `a` on `A` with the identity of `B`
(`LinearMap.rTensor_mulRight_apply`). Together with flatness of `B` this transfers injectivity of
multiplication by `a` from `A` to `A ⊗[R] B`.

For modules `M` and `N` and an algebra `A`, not necessarily commutative, a linear map
`φ : M → N ⊗[R] A` extends uniquely to a map `M ⊗[R] A → N ⊗[R] A` that commutes with right
multiplication by `A`, namely `m ⊗ₜ a ↦ φ m * a` (`LinearMap.extendMulRight`,
`LinearMap.eq_extendMulRight_iff`). The formula makes sense without a unit in `A`. For `A` an
exterior algebra this is the wedge product of forms with values in `Hom(M, N)` with forms with
values in `M`.

An `S`-algebra isomorphism `e : S ⊗[R] A ≃ₐ[S] B` turns the base change to `S` of left
multiplication by `a` on `A` into left multiplication by `e (1 ⊗ₜ a)` on `B`
(`AlgEquiv.linearEquivConj_baseChange_mulLeft`).

For commutative `F`-algebras `B` and `T` and a unit `z ∈ B ⊗[F] T`, right multiplication by `z`
carries the `B`-generating set `{1 ⊗ x | x : T}` to a `B`-spanning set of `B ⊗[F] T`
(`Algebra.TensorProduct.span_range_one_tmul_mul_eq_top`), and any tensor-product map `φ ⊗ f` where
`f` acts by a scalar `a` satisfies `(φ ⊗ f) ((1 ⊗ x) * z) = (1 ⊗ a • x) * (φ ⊗ id) z`
(`Algebra.TensorProduct.tensorMap_one_tmul_mul_of_smul`). Consequently, if `φ` fixes `z` and `f`
acts by `c`, any `B`-linear endomorphism agreeing with `φ ⊗ f` on every `(1 ⊗ x) * z` equals
`(Algebra.lsmul F F T c).baseChange B` (`Algebra.TensorProduct.eq_lsmul_baseChange_of_unit_period`)
and is annihilated by `X - C c` (`Algebra.TensorProduct.eval₂_X_sub_C_eq_zero_of_unit_period`).

## Provenance

The `Algebra.TensorProduct` section is adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/PadicHodge/Characters.lean`
(`New.Period.span_range_one_tmul_mul_eq_top`, `New.Period.isKilledBy_X_sub_C_of_unramified_char`).
-/

public section

open Module Polynomial TensorProduct
open scoped Polynomial TensorProduct

namespace LinearMap

section Algebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Right multiplication by `a ⊗ₜ 1` in `A ⊗[R] B` is the tensor product of right multiplication
by `a` with the identity of `B`. -/
theorem rTensor_mulRight_apply (a : A) (x : A ⊗[R] B) :
    (LinearMap.mulRight R a).rTensor B x = x * (a ⊗ₜ[R] 1) := by
  simpa [LinearMap.mulRight_one, LinearMap.rTensor_def] using
    (LinearMap.congr_fun (LinearMap.mulRight_tmul (R := R) a (1 : B)) x).symm

end Algebra

section ExtendMulRight

variable {R A M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

section NonUnitalNonAssocSemiring

variable [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- The extension of a linear map `φ : M → N ⊗[R] A` to `M ⊗[R] A` by right multiplication:
`m ⊗ₜ a ↦ φ m * a`, where `A` acts on the right factor of `N ⊗[R] A`
(`LinearMap.extendMulRight_tmul`). It is linear in `φ`. If `A` has a unit, it extends `φ` along
`m ↦ m ⊗ₜ 1` (`LinearMap.extendMulRight_tmul_one`). -/
def extendMulRight : (M →ₗ[R] N ⊗[R] A) →ₗ[R] M ⊗[R] A →ₗ[R] N ⊗[R] A :=
  TensorProduct.uncurry (.id R) M A (N ⊗[R] A) ∘ₗ
    llcomp R M (N ⊗[R] A) (A →ₗ[R] N ⊗[R] A) (lTensorHom N ∘ₗ (LinearMap.mul R A).flip).flip

@[simp]
theorem extendMulRight_tmul (φ : M →ₗ[R] N ⊗[R] A) (m : M) (a : A) :
    extendMulRight φ (m ⊗ₜ a) = (mulRight R a).lTensor N (φ m) := by
  have h : (LinearMap.mul R A).flip a = mulRight R a := by
    ext b
    simp
  simp [extendMulRight, h]

theorem extendMulRight_rTensor_comp (f : N →ₗ[R] P) (φ : M →ₗ[R] N ⊗[R] A) :
    extendMulRight (f.rTensor A ∘ₗ φ) = f.rTensor A ∘ₗ extendMulRight φ := by
  ext m a : 3
  simp [lTensor_rTensor_comm]

theorem extendMulRight_comp (φ : N →ₗ[R] P ⊗[R] A) (f : M →ₗ[R] N) :
    extendMulRight (φ ∘ₗ f) = extendMulRight φ ∘ₗ f.rTensor A := by
  ext m a : 3
  simp

/-- A multiplicative linear map `g : A → B`, such as an algebra homomorphism, carries the extension
of `φ` to the extension of `(id ⊗ g) ∘ φ`. -/
theorem lTensor_extendMulRight {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    [SMulCommClass R B B] [IsScalarTower R B B] (g : A →ₗ[R] B)
    (hg : ∀ a b, g (a * b) = g a * g b) (φ : M →ₗ[R] N ⊗[R] A) (x : M ⊗[R] A) :
    g.lTensor N (extendMulRight φ x) = extendMulRight (g.lTensor N ∘ₗ φ) (g.lTensor M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m a =>
    have h : g ∘ₗ mulRight R a = mulRight R (g a) ∘ₗ g := by
      ext b
      simp [hg]
    simp [← lTensor_comp_apply, h]
  | add x y hx hy => simp only [map_add, hx, hy]

end NonUnitalNonAssocSemiring

section NonUnitalSemiring

variable [NonUnitalSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- The map `extendMulRight φ` commutes with right multiplication by elements of `A`. -/
@[simp]
theorem extendMulRight_lTensor_mulRight (φ : M →ₗ[R] N ⊗[R] A) (a : A) (x : M ⊗[R] A) :
    extendMulRight φ ((mulRight R a).lTensor M x) =
      (mulRight R a).lTensor N (extendMulRight φ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m b => simp [mulRight_mul, lTensor_comp]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Extending by right multiplication respects composition. -/
theorem extendMulRight_extendMulRight_comp (ψ : N →ₗ[R] P ⊗[R] A) (φ : M →ₗ[R] N ⊗[R] A) :
    extendMulRight (extendMulRight ψ ∘ₗ φ) = extendMulRight ψ ∘ₗ extendMulRight φ := by
  ext m a : 3
  simp

end NonUnitalSemiring

section NonAssocSemiring

variable [NonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- The map `extendMulRight φ` extends `φ` along `m ↦ m ⊗ₜ 1`. -/
theorem extendMulRight_tmul_one (φ : M →ₗ[R] N ⊗[R] A) (m : M) :
    extendMulRight φ (m ⊗ₜ 1) = φ m := by
  simp

/-- The extension of `m ↦ f m ⊗ₜ 1` is `f ⊗ id`. -/
@[simp]
theorem extendMulRight_flip_mk_one_comp (f : M →ₗ[R] N) :
    extendMulRight ((TensorProduct.mk R N A).flip 1 ∘ₗ f) = f.rTensor A := by
  ext m a : 3
  simp

end NonAssocSemiring

/-- The map `extendMulRight φ` is the only linear map that extends `φ` along `m ↦ m ⊗ₜ 1` and
commutes with right multiplication by elements of `A`. -/
theorem eq_extendMulRight_iff [Semiring A] [Algebra R A] {φ : M →ₗ[R] N ⊗[R] A}
    {F : M ⊗[R] A →ₗ[R] N ⊗[R] A} :
    F = extendMulRight φ ↔ (∀ m, F (m ⊗ₜ 1) = φ m) ∧
      ∀ a x, F ((mulRight R a).lTensor M x) = (mulRight R a).lTensor N (F x) := by
  refine ⟨?_, fun ⟨h₁, h⟩ ↦ TensorProduct.ext' fun m a ↦ ?_⟩
  · rintro rfl
    simp
  · simpa [h₁] using h a (m ⊗ₜ 1)

end ExtendMulRight

end LinearMap

namespace AlgEquiv

variable {R S A B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
  [Algebra R A] [Semiring B] [Algebra S B]

/-- An `S`-algebra isomorphism `e : S ⊗[R] A ≃ₐ[S] B`, such as a splitting of a central simple
algebra `A` over `S`, conjugates the base change of left multiplication by `a : A` to left
multiplication by `e (1 ⊗ₜ a)`. -/
theorem linearEquivConj_baseChange_mulLeft (e : S ⊗[R] A ≃ₐ[S] B) (a : A) :
    e.toLinearEquiv.conj ((LinearMap.mulLeft R a).baseChange S) =
      LinearMap.mulLeft S (e (1 ⊗ₜ a)) := by
  -- `Algebra.baseChange_lmul` is stated with `Algebra.lmul R B f`, whose underlying map is
  -- `LinearMap.mulLeft R f` by definition.
  rw [show (LinearMap.mulLeft R a).baseChange S = LinearMap.mulLeft S (1 ⊗ₜ a) from
    Algebra.baseChange_lmul a]
  exact e.linearEquivConj_mulLeft _

end AlgEquiv

namespace Algebra.TensorProduct

section Semiring

variable {F B R T : Type*} [CommSemiring F] [CommSemiring B] [Algebra F B]
  [CommSemiring T] [Algebra F T]

/-- For a unit `z` of `B ⊗[F] T`, the elements `(1 ⊗ x) * z` (`x : T`) span `B ⊗[F] T` over `B`. -/
theorem span_range_one_tmul_mul_eq_top {z : B ⊗[F] T} (hz : IsUnit z) :
    Submodule.span B (Set.range fun x : T ↦ (1 : B) ⊗ₜ[F] x * z) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun w ↦ ?_
  obtain ⟨v, rfl⟩ : ∃ v : B ⊗[F] T, v * z = w := hz.unit.mulRight_bijective.surjective w
  induction v using TensorProduct.inductionOn with
  | tmul b x =>
    have hsmul : b ⊗ₜ[F] x * z = b • ((1 : B) ⊗ₜ[F] x * z) := by
      rw [← smul_mul_assoc, smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ b (Submodule.subset_span ⟨x, rfl⟩)
  | add v₁ v₂ h₁ h₂ => simpa only [add_mul] using add_mem h₁ h₂

/-- If `f : Module.End F T` acts as scalar multiplication by `a : R`, then `(φ ⊗ f) ((1 ⊗ x) * z)`
equals `(1 ⊗ (a • x)) * ((φ ⊗ id) z)` for any `F`-linear map `φ : B →ₗ[F] B`. -/
theorem tensorMap_one_tmul_mul_of_smul [CommSemiring R] [Algebra R T] {φ : B →ₗ[F] B}
    {f : Module.End F T} {a : R} (hf : ∀ x : T, f x = a • x) (x : T) (z : B ⊗[F] T) :
    TensorProduct.map φ f ((1 : B) ⊗ₜ[F] x * z) =
      (1 : B) ⊗ₜ[F] (a • x) * (φ.rTensor T z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b t => simp [Algebra.TensorProduct.tmul_mul_tmul, hf]
  | add z₁ z₂ h₁ h₂ => simp [mul_add, h₁, h₂]

/-- If `φ : B →ₐ[F] B` fixes a unit `z ∈ B ⊗[F] T` and `f` acts as scalar multiplication by `c`,
then any `B`-linear `β` agreeing with `φ ⊗ f` on every `(1 ⊗ x) * z` equals
`(Algebra.lsmul F F T c).baseChange B`. -/
theorem eq_lsmul_baseChange_of_unit_period [CommSemiring R] [Algebra F R] [Algebra R T]
    [IsScalarTower F R T] {φ : B →ₐ[F] B} {f : Module.End F T} {c : R} (hf : ∀ x : T, f x = c • x)
    {z : B ⊗[F] T} (hz : IsUnit z) (hφz : φ.toLinearMap.rTensor T z = z)
    {β : Module.End B (B ⊗[F] T)}
    (hβ : ∀ x : T, β ((1 : B) ⊗ₜ[F] x * z) =
      TensorProduct.map φ.toLinearMap f ((1 : B) ⊗ₜ[F] x * z)) :
    β = (Algebra.lsmul F F T c).baseChange B := by
  refine LinearMap.ext_on (span_range_one_tmul_mul_eq_top hz) ?_
  rintro _ ⟨x, rfl⟩
  rw [hβ x, tensorMap_one_tmul_mul_of_smul hf, hφz, LinearMap.baseChange_eq_lTensor,
    LinearMap.lTensor_def, tensorMap_one_tmul_mul_of_smul (a := c) (fun _ ↦ by simp),
    LinearMap.rTensor_id_apply]

/-- Under the hypotheses of `eq_lsmul_baseChange_of_unit_period` over rings, `X - C c` annihilates
`β`. -/
theorem eval₂_X_sub_C_eq_zero_of_unit_period {F B R T : Type*} [CommSemiring F] [CommRing B]
    [Algebra F B] [CommRing R] [Algebra F R] [CommRing T] [Algebra F T] [Algebra R T]
    [IsScalarTower F R T] {φ : B →ₐ[F] B} {f : Module.End F T} {c : R} (hf : ∀ x : T, f x = c • x)
    {z : B ⊗[F] T} (hz : IsUnit z) (hφz : φ.toLinearMap.rTensor T z = z)
    {β : Module.End B (B ⊗[F] T)}
    (hβ : ∀ x : T, β ((1 : B) ⊗ₜ[F] x * z) =
      TensorProduct.map φ.toLinearMap f ((1 : B) ⊗ₜ[F] x * z)) :
    (X - C c).eval₂
      ((Module.End.baseChangeHom F B T).comp (Algebra.lsmul F F T)).toRingHom β = 0 := by
  rw [eq_lsmul_baseChange_of_unit_period hf hz hφz hβ, eval₂_sub, eval₂_X, eval₂_C]
  exact sub_self _

end Semiring

end Algebra.TensorProduct
