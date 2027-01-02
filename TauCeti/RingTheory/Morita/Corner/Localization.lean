/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
public import TauCeti.Algebra.Category.ModuleCat.Simple
public import TauCeti.RingTheory.Morita.Corner.Exact

/-!
# Serre localization at an idempotent

For any idempotent `e` in a ring `A`, the functor `M ↦ eM` exhibits the category of left
`eAe`-modules as the Serre quotient of left `A`-modules by the modules annihilated by `e`.
Equivalently, the kernel consists of the modules whose simple subquotients are all
annihilated by `e`. This description requires neither finite length nor projective covers.

The right adjoint in `IsIdempotentElem.cornerCoindAdjunction` is fully faithful.
Exactness of the corner functor then gives the localization by Mathlib's
`CategoryTheory.Abelian.isLocalization_isoModSerre_kernel_of_leftAdjoint`.
-/

public section

open CategoryTheory

universe v u

namespace IsIdempotentElem

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e)

/-- The corner of a module vanishes exactly when the idempotent kills every simple
quotient of every submodule. -/
theorem kernel_cornerFunctor_iff_forall_simple_subquotient (M : ModuleCat.{v} A) :
    he.cornerFunctor.kernel M ↔
      ∀ (S : ModuleCat.{v} A) [Simple S],
        (∃ (N : Submodule A M) (q : N →ₗ[A] S), Function.Surjective q) →
          ∀ x : S, e • x = 0 := by
  rw [he.kernel_cornerFunctor_iff]
  constructor
  · rintro h S _ ⟨N, q, hq⟩ y
    obtain ⟨x, rfl⟩ := hq y
    have hx : e • x = 0 := Subtype.ext (h x)
    rw [← q.map_smul, hx, map_zero]
  · intro h m
    by_contra hm
    -- The generator of the cyclic submodule survives in every simple quotient.
    let N := Submodule.span A {e • m}
    let x : N := ⟨e • m, Submodule.mem_span_singleton_self _⟩
    have hx : e • x = x := Subtype.ext ((mul_smul e e m).symm.trans (congrArg (· • m) he.eq))
    obtain ⟨S, hS, p, hp⟩ := ModuleCat.exists_epi_simple (ModuleCat.of A N) (by
      rwa [ModuleCat.isZero_of_iff_subsingleton, Submodule.subsingleton_iff_eq_bot,
        Submodule.span_singleton_eq_bot])
    let q : N →ₗ[A] S := p.hom
    have hq : Function.Surjective q := (ModuleCat.epi_iff_surjective p).mp hp
    have hqx : e • q x = 0 := h S ⟨N, q, hq⟩ (q x)
    rw [← q.map_smul, hx] at hqx
    have := IsSimpleModule.nontrivial A S
    apply LinearMap.ne_zero_of_surjective hq
    apply (Submodule.linearMap_eq_zero_iff_of_eq_span q (S := {e • m}) rfl).mpr
    rintro ⟨y, hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact hqx

/-- Taking the corner realizes the Serre quotient by the modules annihilated by `e`. -/
instance isLocalization_cornerFunctor :
    he.cornerFunctor.{max u v}.IsLocalization he.cornerFunctor.kernel.isoModSerre :=
  Abelian.isLocalization_isoModSerre_kernel_of_leftAdjoint he.cornerCoindAdjunction

end IsIdempotentElem
