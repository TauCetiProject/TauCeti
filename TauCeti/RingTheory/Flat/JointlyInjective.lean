/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Polynomial.Eval.Intertwine
import TauCeti.LinearAlgebra.TensorProduct.Pi

/-!
# Flat base change of jointly injective families and polynomial annihilation

Let `R₀` be a commutative semiring, `B` a flat `R₀`-algebra, and `T`, `S i` (`i : κ`, `κ` finite)
`R₀`-modules. This file shows that base change along `B` preserves injectivity of the product map
`LinearMap.pi f : T →ₗ[R₀] ∀ i, S i` and combines this with
`Polynomial.eval₂_eq_zero_of_jointly_injective` to reflect polynomial annihilation of base-changed
endomorphisms:

* `Module.Flat.lTensor_pi_injective`: tensoring on the left with a flat `R₀`-module `M` preserves
  injectivity of `LinearMap.pi f` for any finite family `f : ∀ i : κ, T →ₗ[R₀] S i`.
* `LinearMap.pi_baseChange_injective_of_flat`: over a flat `R₀`-algebra `B`, if `LinearMap.pi f`
  is injective for a finite family `f : ∀ i : κ, T →ₗ[R₀] S i`, then
  `LinearMap.pi fun i ↦ (f i).baseChange B` is injective.
* `LinearMap.eq_zero_of_baseChange_eq_zero_of_flat`: pointwise-vanishing consequence of
  `LinearMap.pi_baseChange_injective_of_flat`.
* `Polynomial.eval₂_baseChange_eq_zero_of_jointly_injective`: if a finite family of `R₀`-linear
  maps `f i : T →ₗ[R₀] S i` with injective `LinearMap.pi f` intertwines coefficient actions
  `c' : R' →+* Module.End R₀ T` and `c i : R →+* Module.End R₀ (S i)` along `φ : R' →+* R` and
  base-changes to maps intertwining `β` with `β' i`, and `Q.map φ` annihilates `β' i` for every
  `i`, then `Q` annihilates `β`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII.
* Adapted and generalized from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/Crystalline/Regularity.lean`
  (`New.Period.IsKilledBy.of_jointly_injective`).
-/

public section

open scoped TensorProduct

section FlatLTensor

variable {R₀ M T κ : Type*} {S : κ → Type*} [CommSemiring R₀] [AddCommMonoid M] [Module R₀ M]
  [Module.Flat R₀ M] [AddCommMonoid T] [Module R₀ T] [Finite κ]
  [∀ i, AddCommMonoid (S i)] [∀ i, Module R₀ (S i)]

/-- Tensoring on the left with a flat `R₀`-module `M` preserves injectivity of `LinearMap.pi f`
for any finite family of `R₀`-linear maps `f i : T →ₗ[R₀] S i`. -/
theorem Module.Flat.lTensor_pi_injective (f : ∀ i : κ, T →ₗ[R₀] S i)
    (hf : Function.Injective (LinearMap.pi f)) :
    Function.Injective (LinearMap.pi fun i ↦ (f i).lTensor M) := by
  classical
  cases nonempty_fintype κ
  intro x y h
  apply Module.Flat.lTensor_preserves_injective_linearMap _ hf
  apply (TensorProduct.piRight R₀ R₀ M S).injective
  simpa [TensorProduct.piRight_apply, TensorProduct.piRightHom_lTensor_pi, funext_iff] using h

end FlatLTensor

@[simp]
theorem Module.End.baseChangeHom_apply {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] (f : Module.End R M) :
    Module.End.baseChangeHom R A M f = f.baseChange A := rfl

section FlatBaseChange

variable {R₀ B T κ : Type*} {S : κ → Type*} [CommSemiring R₀] [Semiring B] [Algebra R₀ B]
  [Module.Flat R₀ B] [AddCommMonoid T] [Module R₀ T] [Finite κ]
  [∀ i, AddCommMonoid (S i)] [∀ i, Module R₀ (S i)]

/-- Over a flat `R₀`-algebra `B`, base change preserves injectivity of `LinearMap.pi f` for any
finite family of `R₀`-linear maps `f i : T →ₗ[R₀] S i`. -/
theorem LinearMap.pi_baseChange_injective_of_flat (f : ∀ i : κ, T →ₗ[R₀] S i)
    (hf : Function.Injective (LinearMap.pi f)) :
    Function.Injective (LinearMap.pi fun i ↦ (f i).baseChange B) := by
  intro x y h
  exact Module.Flat.lTensor_pi_injective (M := B) f hf
    (by simpa [LinearMap.pi_apply, LinearMap.baseChange_eq_lTensor, funext_iff] using h)

/-- Over a flat `R₀`-algebra `B`, if `LinearMap.pi f` is injective for a finite family
`f i : T →ₗ[R₀] S i`, then any element of `B ⊗[R₀] T` killed by every `(f i).baseChange B` is
zero. -/
theorem LinearMap.eq_zero_of_baseChange_eq_zero_of_flat (f : ∀ i : κ, T →ₗ[R₀] S i)
    (hf : Function.Injective (LinearMap.pi f)) {x : B ⊗[R₀] T}
    (hx : ∀ i : κ, (f i).baseChange B x = 0) : x = 0 :=
  LinearMap.pi_baseChange_injective_of_flat f hf (by
    rw [map_zero]
    exact funext fun i ↦ by simpa [LinearMap.pi_apply] using hx i)

/-- Over a flat `R₀`-algebra `B`, let `f i : T →ₗ[R₀] S i` (`i : κ`, `κ` finite) be a family of
`R₀`-linear maps with `LinearMap.pi f` injective that intertwine coefficient actions
`c' : R' →+* Module.End R₀ T` and `c i : R →+* Module.End R₀ (S i)` along `φ : R' →+* R`. If
`(f i).baseChange B` intertwines `β` with `β' i` and `Q.map φ` annihilates `β' i` for every `i`,
then `Q` annihilates `β`. -/
theorem Polynomial.eval₂_baseChange_eq_zero_of_jointly_injective {R' R : Type*}
    [Semiring R'] [Semiring R] {φ : R' →+* R}
    {c' : R' →+* Module.End R₀ T} {c : ∀ i, R →+* Module.End R₀ (S i)}
    (f : ∀ i : κ, T →ₗ[R₀] S i) (hinj : Function.Injective (LinearMap.pi f))
    (hφ : ∀ i a x, f i (c' a x) = c i (φ a) (f i x))
    {β : Module.End B (B ⊗[R₀] T)} {β' : ∀ i, Module.End B (B ⊗[R₀] S i)}
    (hβ : ∀ i x, (f i).baseChange B (β x) = β' i ((f i).baseChange B x)) {Q : Polynomial R'}
    (hQ : ∀ i, Polynomial.eval₂
      ((Module.End.baseChangeHom R₀ B (S i)).toRingHom.comp (c i))
      (β' i) (Q.map φ) = 0) :
    Polynomial.eval₂
      ((Module.End.baseChangeHom R₀ B T).toRingHom.comp c')
      β Q = 0 := by
  refine Polynomial.eval₂_eq_zero_of_jointly_injective
    (fun i ↦ ((f i).baseChange B).toAddMonoidHom)
    (fun _ hx ↦ LinearMap.eq_zero_of_baseChange_eq_zero_of_flat f hinj hx)
    hβ (fun i a y ↦ ?_) hQ
  induction y with
  | tmul b t =>
    simp [LinearMap.baseChange_tmul, hφ]
  | add y₁ y₂ hy₁ hy₂ =>
    simp only [LinearMap.toAddMonoidHom_coe, map_add] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]

end FlatBaseChange
