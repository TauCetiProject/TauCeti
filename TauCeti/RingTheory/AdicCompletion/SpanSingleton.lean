/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.Projective.Lift
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Successive approximation modulo the powers of an element

Let `r` be an element of a commutative ring `A` such that `A` is `(r)`-adically complete. This file
states facts about `(r)`-adically complete modules in terms of the elements `r ^ k • z`, without
quotients:

* a sequence `x k` with `x (k + 1) - x k ∈ r ^ k M` has a limit in a precomplete module
  (`IsPrecomplete.exists_forall_eq_add_pow_smul`);
* an element which is divisible by all powers of `r` in a Hausdorff module is zero
  (`IsHausdorff.eq_zero_of_forall_exists_eq_pow_smul`);
* a surjection from a finite module to a projective module is injective if its kernel is
  contained in `r M` for `r` in the Jacobson radical
  (`LinearMap.injective_of_surjective_of_forall_exists_eq_smul`);
* for a surjection `σ : A → A'` with kernel `(r)`, every finite projective `A'`-module is the
  reduction of a finite projective `A`-module (`TauCeti.exists_finite_projective_semilinear_lift`).

## References

* [Stacks Project, Tag 0D4A](https://stacks.math.columbia.edu/tag/0D4A) for lifts of finite
  projective modules.
-/

public section

namespace TauCeti

/-- Membership in the `k`-th power of a principal ideal times a module is divisibility by the
`k`-th power of the generator. -/
theorem mem_span_singleton_pow_smul_top_iff_exists {A M : Type*} [CommSemiring A]
    [AddCommMonoid M] [Module A M] {r : A} {k : ℕ} {x : M} :
    x ∈ (Ideal.span {r} ^ k • ⊤ : Submodule A M) ↔ ∃ z, x = r ^ k • z := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]
  exact exists_congr fun _ ↦ eq_comm

end TauCeti

open TauCeti

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {r : A}

/-- A sequence `x k` in an `(r)`-adically precomplete module with `x (k + 1) - x k ∈ r ^ k M` has a
limit `L`, that is, `L - x k ∈ r ^ k M` for all `k`. -/
theorem IsPrecomplete.exists_forall_eq_add_pow_smul [IsPrecomplete (Ideal.span {r}) M] {x : ℕ → M}
    (h : ∀ k, ∃ z, x (k + 1) = x k + r ^ k • z) : ∃ L, ∀ k, ∃ z, L = x k + r ^ k • z := by
  obtain ⟨L, hL⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem
    (I := Ideal.span {r}) (u := x) fun k ↦ by
      obtain ⟨z, hz⟩ := h k
      exact mem_span_singleton_pow_smul_top_iff_exists.mpr ⟨z, by rw [hz, add_sub_cancel_left]⟩
  refine ⟨L, fun k ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_span_singleton_pow_smul_top_iff_exists.mp (hL k)
  exact ⟨-z, by rw [smul_neg, ← hz]; abel⟩

/-- An element of an `(r)`-adically Hausdorff module which is divisible by all powers of `r` is
zero. -/
theorem IsHausdorff.eq_zero_of_forall_exists_eq_pow_smul [IsHausdorff (Ideal.span {r}) M] {x : M}
    (h : ∀ k, ∃ z, x = r ^ k • z) : x = 0 :=
  IsHausdorff.haus' (I := Ideal.span {r}) x fun k ↦
    SModEq.zero.mpr (mem_span_singleton_pow_smul_top_iff_exists.mpr (h k))

/-- A surjection from a finite module to a projective module is injective if every element of
the kernel is divisible by a fixed element of the Jacobson radical. -/
theorem LinearMap.injective_of_surjective_of_forall_exists_eq_smul {M' : Type*}
    [AddCommGroup M'] [Module A M'] [Module.Finite A M] [Module.Projective A M'] (φ : M →ₗ[A] M')
    (hr : Ideal.span {r} ≤ Ring.jacobson A) (hsurj : Function.Surjective φ)
    (h' : ∀ x, φ x = 0 → ∃ z, x = r • z) : Function.Injective φ := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property φ LinearMap.id hsurj
  replace hσ (y) : φ (σ y) = y := LinearMap.congr_fun hσ y
  -- Project to the kernel, a finite direct summand, and apply Nakayama again.
  have hker : LinearMap.ker φ = LinearMap.range (LinearMap.id - σ ∘ₗ φ) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply]
    refine ⟨fun hx ↦ ⟨x, by rw [hx, map_zero, sub_zero]⟩, ?_⟩
    rintro ⟨y, rfl⟩
    rw [map_sub, hσ, sub_self]
  refine LinearMap.ker_eq_bot.mp (Submodule.eq_bot_of_le_smul_of_le_jacobson _ _
    (by rw [hker]; exact Submodule.fg_range _) ?_ hr)
  intro x hx
  obtain ⟨z, rfl⟩ := h' x hx
  have hz : z - σ (φ z) ∈ LinearMap.ker φ := by rw [LinearMap.mem_ker, map_sub, hσ, sub_self]
  have hmem := Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton r)) hz
  rwa [smul_sub, ← map_smul, ← map_smul, LinearMap.mem_ker.mp hx, map_zero, sub_zero] at hmem

namespace TauCeti

universe u

/-- Let `σ : A → A'` be a surjection of commutative rings with kernel `(r)`, where `A` is
`(r)`-adically complete. Every finite projective `A'`-module `N` is the reduction of a finite
projective `A`-module `P`: there is a surjective semilinear map `P → N` with kernel `r P`. -/
theorem exists_finite_projective_semilinear_lift {A : Type u} {A' : Type*} [CommRing A]
    [CommRing A'] {r : A} (σ : A →+* A') (hσ : Function.Surjective σ)
    (hker : RingHom.ker σ = Ideal.span {r}) [IsAdicComplete (Ideal.span {r}) A] (N : Type*)
    [AddCommGroup N] [Module A' N] [Module.Finite A' N] [Module.Projective A' N] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P), Module.Finite A P ∧
      Module.Projective A P ∧ ∃ g : P →ₛₗ[σ] N, Function.Surjective g ∧
        ∀ x, g x = 0 → ∃ z, x = r • z := by
  let ε : A ⧸ Ideal.span {r} ≃+* A' :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hσ)
  let _ : Module (A ⧸ Ideal.span {r}) N := Module.compHom N ε.toRingHom
  let _ : Module A N := Module.compHom N σ
  have : IsScalarTower A (A ⧸ Ideal.span {r}) N := .of_algebraMap_smul fun _ _ ↦ rfl
  -- The module `N` is finite projective over `A ⧸ (r)`, by transport along the isomorphism `ε`.
  have : RingHomInvPair ε.toRingHom ε.symm.toRingHom := .of_ringEquiv ε
  have : RingHomInvPair ε.symm.toRingHom ε.toRingHom := .symm _ _
  let e : N ≃ₛₗ[ε.symm.toRingHom] N :=
    { AddEquiv.refl N with
      map_smul' a x := congrArg (· • x) (ε.apply_symm_apply a).symm }
  have : Module.Finite (A ⧸ Ideal.span {r}) N := .of_surjective e.toLinearMap e.surjective
  have : Module.Projective (A ⧸ Ideal.span {r}) N := .of_equiv e
  obtain ⟨P, _, _, hfin, hproj, g, hg, hker⟩ := exists_finite_projective_lift (Ideal.span {r}) N
  refine ⟨P, _, _, hfin, hproj, { g with map_smul' := g.map_smul }, hg, fun x hx ↦ ?_⟩
  have : x ∈ LinearMap.ker g := hx
  rw [hker, ← pow_one (Ideal.span {r}), mem_span_singleton_pow_smul_top_iff_exists] at this
  simpa using this

end TauCeti
