/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Finiteness.Bilinear
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite submodules and bilinear maps

The image `Submodule.map₂ f p q` of two finite submodules under a bilinear map is finite. This is
the instance form of Mathlib's `Submodule.FG.map₂`, in the style of `Module.Finite.map`.

In an algebra, a product `P * C * Q` of submodules with `P` and `Q` finitely generated is a finite
sum `∑ uᵢ C vⱼ` (`Submodule.FG.exists_finite_span_mul_mul_span_eq`).
-/

public section

namespace Module.Finite

/-- The image of two finite submodules under a bilinear map is finite. -/
instance map₂ {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid P] [Module R M] [Module R N] [Module R P] (f : M →ₗ[R] N →ₗ[R] P)
    (p : Submodule R M) (q : Submodule R N) [Module.Finite R p] [Module.Finite R q] :
    Module.Finite R (Submodule.map₂ f p q) :=
  Module.Finite.iff_fg.mpr (.map₂ f (Module.Finite.iff_fg.mp ‹_›) (Module.Finite.iff_fg.mp ‹_›))

end Module.Finite

/-- **A product `P * C * Q` with finitely generated outer factors is a finite sum `∑ uᵢ C vⱼ`.** If
`P` and `Q` are finitely generated submodules of an algebra, there are finite sets `u` and `v` such
that `P * C * Q` is spanned by the products `uᵢ x vⱼ` with `x ∈ C`. -/
theorem Submodule.FG.exists_finite_span_mul_mul_span_eq {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {P Q : Submodule R A} (hP : P.FG) (hQ : Q.FG) (C : Submodule R A) :
    ∃ u v : Set A, u.Finite ∧ v.Finite ∧ span R u * C * span R v = P * C * Q := by
  obtain ⟨u, hu, rfl⟩ := fg_def.mp hP
  obtain ⟨v, hv, rfl⟩ := fg_def.mp hQ
  exact ⟨u, v, hu, hv, rfl⟩
