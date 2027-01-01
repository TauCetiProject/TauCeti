/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.RingTheory.Morita.Corner.Localization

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
  rw [he.kernel_cornerFunctor_iff_forall_simple_subquotient,
    D.supportedOn_iff_forall_simple_subquotient]
  constructor
  · exact fun h i ↦ h (D.L i)
  · rintro h S hS ⟨N, q, hq⟩ x
    obtain ⟨i, ⟨a⟩⟩ := D.complete S
    apply a.toLinearEquiv.injective
    rw [map_smul, map_zero]
    exact h i ⟨N, a.toLinearEquiv.toLinearMap.comp q,
      a.toLinearEquiv.surjective.comp hq⟩ (a.toLinearEquiv x)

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
