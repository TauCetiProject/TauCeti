/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.Algebra.Polynomial.Eval.Intertwine

/-!
# Flat base change of jointly injective families and polynomial annihilation

Let `R₀` be a commutative semiring, `B` a flat `R₀`-algebra, and `T`, `S i` (`i : κ`, `κ` finite)
`R₀`-modules. This file shows that base change along `B` preserves injectivity of the product map
`LinearMap.pi f : T →ₗ[R₀] ∀ i, S i`, derives the kernel form for `AddCommGroup` domains, and
combines this with `Polynomial.eval₂_eq_zero_of_jointly_injective` to reflect polynomial
annihilation of
base-changed endomorphisms:

* `Module.End.baseChangeHom_apply`: `Module.End.baseChangeHom R A M g = g.baseChange A`.
* `LinearMap.pi_baseChange_injective_of_flat`: over a flat `R₀`-algebra `B`, if `LinearMap.pi f`
  is injective for a finite family `f : ∀ i : κ, T →ₗ[R₀] S i`, then
  `LinearMap.pi fun i ↦ (f i).baseChange B` is injective.
* `LinearMap.eq_zero_of_baseChange_eq_zero_of_flat`: pointwise-vanishing consequence of
  `LinearMap.pi_baseChange_injective_of_flat`.
* `LinearMap.baseChange_jointly_injective_of_flat`: kernel-form corollary over a commutative
  semiring `R₀` with an `AddCommGroup` domain `T` and `AddCommMonoid` codomains `S i`.
* `Polynomial.eval₂_baseChange_eq_zero_of_jointly_injective`: if a finite family of `φ`-semilinear
  maps `f i : T →ₗ[R₀] S i` with injective `LinearMap.pi f` base-changes to maps intertwining `β`
  with `β' i`, and `Q.map φ` annihilates `β' i` for every `i`, then `Q` annihilates `β`.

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

/-- `Module.End.baseChangeHom` sends an `R`-linear endomorphism `g` to `g.baseChange A`. -/
theorem Module.End.baseChangeHom_apply {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] (g : Module.End R M) :
    Module.End.baseChangeHom R A M g = g.baseChange A :=
  rfl

section FlatBaseChange

variable {R₀ B T κ : Type*} {S : κ → Type*} [CommSemiring R₀] [Semiring B] [Algebra R₀ B]
  [Module.Flat R₀ B] [AddCommMonoid T] [Module R₀ T] [Finite κ]
  [∀ i, AddCommMonoid (S i)] [∀ i, Module R₀ (S i)]

/-- Over a flat `R₀`-algebra `B`, base change preserves injectivity of `LinearMap.pi f` for any
finite family of `R₀`-linear maps `f i : T →ₗ[R₀] S i`. -/
theorem LinearMap.pi_baseChange_injective_of_flat (f : ∀ i : κ, T →ₗ[R₀] S i)
    (hf : Function.Injective (LinearMap.pi f)) :
    Function.Injective (LinearMap.pi fun i ↦ (f i).baseChange B) := by
  classical
  cases nonempty_fintype κ
  have hcomp :
      ⇑(LinearMap.pi fun i ↦ (f i).baseChange B) =
        ⇑(TensorProduct.piRight R₀ R₀ B S) ∘ ⇑((LinearMap.pi f).lTensor B) := by
    funext y
    induction y with
    | tmul b t =>
      ext i
      simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [Function.comp_apply, map_add] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]
  rw [hcomp]
  exact (TensorProduct.piRight R₀ R₀ B S).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.pi f) hf)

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
`φ`-semilinear maps with `LinearMap.pi f` injective for `φ : R' →+* R`. If `(f i).baseChange B`
intertwines `β` with `β' i` and `Q.map φ` annihilates `β' i` for every `i`, then `Q` annihilates
`β`. -/
theorem Polynomial.eval₂_baseChange_eq_zero_of_jointly_injective {R' R : Type*}
    [Semiring R'] [Semiring R] [Algebra R₀ R'] [Algebra R₀ R]
    [Module R' T] [IsScalarTower R₀ R' T] [∀ i, Module R (S i)] [∀ i, IsScalarTower R₀ R (S i)]
    {φ : R' →+* R} (f : ∀ i : κ, T →ₗ[R₀] S i) (hinj : Function.Injective (LinearMap.pi f))
    (hφ : ∀ i a x, f i (a • x) = φ a • f i x)
    {β : Module.End B (B ⊗[R₀] T)} {β' : ∀ i, Module.End B (B ⊗[R₀] S i)}
    (hβ : ∀ i x, (f i).baseChange B (β x) = β' i ((f i).baseChange B x)) {Q : Polynomial R'}
    (hQ : ∀ i, Polynomial.eval₂
      ((Module.End.baseChangeHom R₀ B (S i)).toRingHom.comp (Algebra.lsmul R₀ R₀ (S i)).toRingHom)
      (β' i) (Q.map φ) = 0) :
    Polynomial.eval₂
      ((Module.End.baseChangeHom R₀ B T).toRingHom.comp (Algebra.lsmul R₀ R₀ T).toRingHom)
      β Q = 0 := by
  refine Polynomial.eval₂_eq_zero_of_jointly_injective
    (fun i ↦ ((f i).baseChange B).toAddMonoidHom)
    (fun _ hx ↦ LinearMap.eq_zero_of_baseChange_eq_zero_of_flat f hinj hx)
    hβ (fun i a y ↦ ?_) hQ
  induction y with
  | tmul b t =>
    simp only [LinearMap.toAddMonoidHom_coe, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Module.End.baseChangeHom_apply, LinearMap.baseChange_tmul,
      Algebra.lsmul_coe, hφ]
  | add y₁ y₂ hy₁ hy₂ =>
    simp only [LinearMap.toAddMonoidHom_coe, map_add] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]

end FlatBaseChange

section FlatBaseChangeGroup

variable {R₀ B T κ : Type*} {S : κ → Type*} [CommSemiring R₀] [Semiring B] [Algebra R₀ B]
  [Module.Flat R₀ B] [AddCommGroup T] [Module R₀ T] [Finite κ]
  [∀ i, AddCommMonoid (S i)] [∀ i, Module R₀ (S i)]

/-- Over a flat `R₀`-algebra `B` of a commutative semiring `R₀`, base change preserves kernel-form
joint injectivity of any finite family of `R₀`-linear maps `f i : T →ₗ[R₀] S i` out of an
`AddCommGroup` `R₀`-module `T`. -/
theorem LinearMap.baseChange_jointly_injective_of_flat (f : ∀ i : κ, T →ₗ[R₀] S i)
    (hinj : ∀ x : T, (∀ i, f i x = 0) → x = 0)
    {x : B ⊗[R₀] T} (hx : ∀ i : κ, (f i).baseChange B x = 0) : x = 0 :=
  LinearMap.eq_zero_of_baseChange_eq_zero_of_flat f
    (fun t₁ t₂ h ↦ sub_eq_zero.mp <| hinj (t₁ - t₂) fun i ↦ by
      have hi : f i t₁ = f i t₂ := by
        simpa only [LinearMap.pi_apply] using congrFun h i
      calc f i (t₁ - t₂) = f i t₁ + f i (-t₂) := by rw [sub_eq_add_neg, map_add]
        _ = f i t₂ + f i (-t₂) := by rw [hi]
        _ = 0 := by rw [← map_add, add_neg_cancel, map_zero])
    hx

end FlatBaseChangeGroup
