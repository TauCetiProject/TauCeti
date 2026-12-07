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
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Flat base change of jointly injective families and polynomial annihilation

Let `R₀` be a commutative semiring, `B` a flat `R₀`-algebra, and `T`, `S i` (`i : κ`, `κ` finite)
`R₀`-modules. This file shows that base change along `B` preserves injectivity of the product map
`LinearMap.pi f : T →ₗ[R₀] ∀ i, S i` and combines this with
`Polynomial.eval₂_eq_zero_of_trivial_common_kernel` to reflect polynomial annihilation of
base-changed endomorphisms:

* `TauCeti.pi_lTensor_injective_of_flat`: tensoring on the left with a flat `R₀`-module `M`
  preserves injectivity of `LinearMap.pi f` for any finite family `f : ∀ i : κ, T →ₗ[R₀] S i`.
* `TauCeti.pi_baseChange_injective_of_flat`: over a flat `R₀`-algebra `B`, if `LinearMap.pi f`
  is injective for a finite family `f : ∀ i : κ, T →ₗ[R₀] S i`, then
  `LinearMap.pi fun i ↦ (f i).baseChange B` is injective.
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
theorem TauCeti.pi_lTensor_injective_of_flat (f : ∀ i : κ, T →ₗ[R₀] S i)
    (hf : Function.Injective (LinearMap.pi f)) :
    Function.Injective (LinearMap.pi fun i ↦ (f i).lTensor M) :=
  (TensorProduct.pi_lTensor_injective_iff f).mpr
    (Module.Flat.lTensor_preserves_injective_linearMap _ hf)

end FlatLTensor

section FlatBaseChange

variable {R₀ B T κ : Type*} {S : κ → Type*} [CommSemiring R₀] [Semiring B] [Algebra R₀ B]
  [Module.Flat R₀ B] [AddCommMonoid T] [Module R₀ T] [Finite κ]
  [∀ i, AddCommMonoid (S i)] [∀ i, Module R₀ (S i)]

/-- Over a flat `R₀`-algebra `B`, base change preserves injectivity of `LinearMap.pi f` for any
finite family of `R₀`-linear maps `f i : T →ₗ[R₀] S i`. -/
theorem TauCeti.pi_baseChange_injective_of_flat (f : ∀ i : κ, T →ₗ[R₀] S i)
    (hf : Function.Injective (LinearMap.pi f)) :
    Function.Injective (LinearMap.pi fun i ↦ (f i).baseChange B) := by
  rw [TensorProduct.pi_baseChange_eq_pi_lTensor]
  exact TauCeti.pi_lTensor_injective_of_flat (M := B) f hf

/-- Over a flat `R₀`-algebra `B`, let `f i : T →ₗ[R₀] S i` (`i : κ`, `κ` finite) be a family of
`R₀`-linear maps with `LinearMap.pi f` injective that intertwine coefficient actions
`c' : R' →+* Module.End R₀ T` and `c i : R →+* Module.End R₀ (S i)` along `φ : R' →+* R`. If
`(f i).baseChange B` intertwines `β` with `β' i` and `Q.map φ` annihilates `β' i` for every `i`,
then `Q` annihilates `β`. -/
theorem Polynomial.eval₂_baseChange_eq_zero_of_jointly_injective {R' R : Type*}
    [Semiring R'] [Semiring R] {φ : R' →+* R}
    {c' : R' →+* Module.End R₀ T} {c : ∀ i, R →+* Module.End R₀ (S i)}
    (Q : Polynomial R') (f : ∀ i : κ, T →ₗ[R₀] S i) (hinj : Function.Injective (LinearMap.pi f))
    (hφ : ∀ i a x, f i (c' a x) = c i (φ a) (f i x))
    {β : Module.End B (B ⊗[R₀] T)} {β' : ∀ i, Module.End B (B ⊗[R₀] S i)}
    (hβ : ∀ i x, (f i).baseChange B (β x) = β' i ((f i).baseChange B x))
    (hQ : ∀ i, Polynomial.eval₂
      ((Module.End.baseChangeHom R₀ B (S i)).toRingHom.comp (c i))
      (β' i) (Q.map φ) = 0) :
    Polynomial.eval₂
      ((Module.End.baseChangeHom R₀ B T).toRingHom.comp c')
      β Q = 0 := by
  refine Q.eval₂_eq_zero_of_trivial_common_kernel (fun i ↦ (f i).baseChange B)
    (fun x hx ↦ (LinearMap.map_eq_zero_iff _
      (TauCeti.pi_baseChange_injective_of_flat f hinj)).mp
      (funext fun i ↦ by simpa [LinearMap.pi_apply] using hx i))
    (fun i ↦ LinearMap.ext (hβ i)) (fun i a ↦ ?_) hQ
  have hcomp : ((f i).comp (c' a)).baseChange B = ((c i (φ a)).comp (f i)).baseChange B :=
    congrArg (LinearMap.baseChange B) (LinearMap.ext (hφ i a))
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hcomp
  dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Module.End.baseChangeHom, AlgHom.ofLinearMap, LinearMap.baseChangeHom_apply]
  exact hcomp

end FlatBaseChange
