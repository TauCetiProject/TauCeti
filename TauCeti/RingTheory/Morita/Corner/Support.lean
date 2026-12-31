/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.RingTheory.Morita.Corner.Localization
import TauCeti.Algebra.Category.ModuleCat.Simple

/-!
# Labelled support and the corner functor

For an idempotent `e` in a ring `A`, the functor `M ↦ eM` realizes the Serre quotient by
modules supported on the labels of the simples killed by `e`. This describes the localization
`IsIdempotentElem.isLocalization_cornerFunctor` in terms of simple subquotients, even for
modules of infinite length. The kernel formula holds in every module universe. The localization
uses a module universe containing `A`, as required by the coinduction construction.
-/

public section

open CategoryTheory TauCeti

universe u v w

namespace IsIdempotentElem

variable {A : Type u} [Ring A] {e : A} (he : IsIdempotentElem e) {I : Type w}

/-- The kernel of the corner functor consists of the modules supported on the simple labels
annihilated by the idempotent. -/
theorem kernel_cornerFunctor_eq_supportedOn (D : LabelledCovers.{u, v} A I) :
    he.cornerFunctor.kernel = D.supportedOn {i | ∀ x : D.L i, e • x = 0} := by
  ext M
  rw [he.kernel_cornerFunctor_iff, D.supportedOn_iff_forall_simple_subquotient]
  constructor
  · rintro h i ⟨N, q, hq⟩ y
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
    obtain ⟨i, ⟨a⟩⟩ := D.complete S
    let q : N →ₗ[A] D.L i := (p ≫ a.hom).hom
    have hq : Function.Surjective q := (ModuleCat.epi_iff_surjective (p ≫ a.hom)).mp inferInstance
    have hqx : e • q x = 0 := h i ⟨N, q, hq⟩ (q x)
    rw [← q.map_smul, hx] at hqx
    have := IsSimpleModule.nontrivial A (D.L i)
    apply LinearMap.ne_zero_of_surjective hq
    apply (Submodule.linearMap_eq_zero_iff_of_eq_span q (S := {e • m}) rfl).mpr
    rintro ⟨y, hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact hqx

/-- Taking the corner localizes at the morphisms that are isomorphisms modulo the Serre
class supported on the simple labels annihilated by `e`. -/
theorem isLocalization_cornerFunctor_supportedOn (D : LabelledCovers.{u, max u v} A I) :
    he.cornerFunctor.IsLocalization
      (D.supportedOn {i | ∀ x : D.L i, e • x = 0}).isoModSerre := by
  have h : (D.supportedOn {i | ∀ x : D.L i, e • x = 0}).isoModSerre =
      he.cornerFunctor.kernel.isoModSerre := by
    congr 1
    exact (he.kernel_cornerFunctor_eq_supportedOn D).symm
  rw [h]
  infer_instance

end IsIdempotentElem
