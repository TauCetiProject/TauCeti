/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import TauCeti.RingTheory.TensorProduct.AlgEquiv
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.GaloisDescent.Span
import TauCeti.RepresentationTheory.OfAlgEquiv

/-!
# Galois descent of the fixed subalgebra of a semilinear action

Let `k` be a commutative ring, let `L` be a field that is a `k`-algebra, let `A` be an `L`-algebra,
not necessarily commutative, and let `act` be an action of `L ≃ₐ[k] L` on `A` by `k`-algebra
automorphisms that is semilinear over `L`: `act σ (a • x) = σ a • act σ x`. Let `S` be a
`k`-subalgebra of `A`. The scalar extension `L ⊗[k] S → A` of the inclusion sends `a ⊗ x` to
`a • x`. It is surjective when `S` contains the fixed points and the automorphism group of `L/k` is
finite (`span_invariants_eq_top`). It is injective when `act` fixes `S` pointwise and `k` is the
fixed field of `L ≃ₐ[k] L`, for instance when `L/k` is a finite or infinite Galois extension
(`liftBaseChange_injective_of_invariant`); here `L ≃ₐ[k] L` can be replaced by any group acting on
`L` with fixed field `k`. So over a finite Galois extension the fixed subalgebra `S` exhibits `A` as
its base change, and the map is an equivalence of `L`-algebras.

## Main definitions

* `MonoidHom.fixedSubalgebraBaseChangeEquiv`: over a finite Galois extension, `L ⊗[k] S ≃ₐ[L] A`.

## Main results

* `MonoidHom.liftEquiv_fixedSubalgebra_surjective` and
  `MonoidHom.liftEquiv_fixedSubalgebra_injective`: the scalar extension is surjective and
  injective.
* `MonoidHom.isBaseChange_fixedSubalgebra`: over a finite Galois extension, the inclusion
  `S → A` is a base change along `k → L`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

section CommRing

variable {k L A : Type*} [CommRing k] [Field L] [Algebra k L] [Ring A] [Algebra k A]
variable [Algebra L A] [IsScalarTower k L A]

/-- Let `A` be an `L`-algebra and let `act` be an action of `L ≃ₐ[k] L` on `A` by `k`-algebra
automorphisms that is semilinear over `L`, and let `S` be a `k`-subalgebra that contains the fixed
points of `act`. When the automorphism group of `L/k` is finite, the scalar extension
`L ⊗[k] S → A` of the inclusion is surjective. -/
theorem _root_.MonoidHom.liftEquiv_fixedSubalgebra_surjective [Finite (L ≃ₐ[k] L)]
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k A) (hS : ∀ x, (∀ σ, act σ x = x) → x ∈ S) :
    Function.Surjective (AlgHom.liftEquiv k L S A S.val) := by
  have htop := span_invariants_eq_top (L := L) (ρ := act.toRepresentation) fun σ a x ↦ by
    rw [MonoidHom.toRepresentation_apply, MonoidHom.toRepresentation_apply]
    exact hact σ a x
  refine (LinearMap.range_eq_top (f := (AlgHom.liftEquiv k L S A S.val).toLinearMap)).mp ?_
  rw [AlgHom.liftEquiv_toLinearMap, LinearMap.range_liftBaseChange, eq_top_iff, ← htop]
  refine Submodule.span_mono fun x hx ↦ ⟨⟨x, hS x fun σ ↦ ?_⟩, rfl⟩
  rw [← MonoidHom.toRepresentation_apply]
  exact (Representation.mem_invariants _ x).mp hx σ

end CommRing

variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [Ring A] [Algebra k A]
variable [Algebra L A] [IsScalarTower k L A]

/-- Let a group `G` act on `L` with fixed field `k`, for instance the group of automorphisms of a
Galois extension `L/k`, possibly infinite. Let `A` be an `L`-algebra, let `act` be an action of `G`
on `A` by `k`-algebra automorphisms that is semilinear over `L`, and let `S` be a `k`-subalgebra
whose elements `act` fixes. Then the scalar extension `L ⊗[k] S → A` of the inclusion is
injective. -/
theorem _root_.MonoidHom.liftEquiv_fixedSubalgebra_injective
    {G : Type*} [Group G] [MulSemiringAction G L] [Algebra.IsInvariant k L G]
    (act : G →* (A ≃ₐ[k] A)) (hact : ∀ σ (a : L) x, act σ (a • x) = (σ • a) • act σ x)
    (S : Subalgebra k A) (hS : ∀ x ∈ S, ∀ σ, act σ x = x) :
    Function.Injective (AlgHom.liftEquiv k L S A S.val) := by
  have h := liftBaseChange_injective_of_invariant (ρ := act.toRepresentation)
    (f := S.val.toLinearMap) Subtype.val_injective fun σ a x ↦ by
      rw [MonoidHom.toRepresentation_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val, hact,
        hS x x.property σ]
  rwa [← AlgHom.liftEquiv_toLinearMap] at h

variable [FiniteDimensional k L] [IsGalois k L]

/-- Let `A` be an `L`-algebra and let `act` be an action of `L ≃ₐ[k] L` on `A` by `k`-algebra
automorphisms that is semilinear over `L`, and let `S` be its fixed `k`-subalgebra. Over a finite
Galois extension `L/k`, the inclusion `S → A` exhibits `A` as the base change of `S` along
`k → L`. -/
theorem _root_.MonoidHom.isBaseChange_fixedSubalgebra
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k A) (hS : ∀ x, x ∈ S ↔ ∀ σ, act σ x = x) :
    IsBaseChange L S.val.toLinearMap :=
  IsBaseChange.iff_liftEquiv_bijective.mpr
    ⟨act.liftEquiv_fixedSubalgebra_injective (by simpa only [AlgEquiv.smul_def] using hact) S
        fun x hx ↦ (hS x).mp hx,
      act.liftEquiv_fixedSubalgebra_surjective hact S fun x hx ↦ (hS x).mpr hx⟩

/-- Let `A` be an `L`-algebra and let `act` be an action of `L ≃ₐ[k] L` on `A` by `k`-algebra
automorphisms that is semilinear over `L`, and let `S` be its fixed `k`-subalgebra. Over a finite
Galois extension `L/k`, the scalar extension of the inclusion is an equivalence
`L ⊗[k] S ≃ₐ[L] A`. -/
noncomputable def _root_.MonoidHom.fixedSubalgebraBaseChangeEquiv
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k A) (hS : ∀ x, x ∈ S ↔ ∀ σ, act σ x = x) :
    L ⊗[k] S ≃ₐ[L] A :=
  (act.isBaseChange_fixedSubalgebra hact S hS).algEquiv

/-- The equivalence sends `a ⊗ x` to `a • x`. -/
@[simp]
theorem _root_.MonoidHom.fixedSubalgebraBaseChangeEquiv_tmul
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k A) (hS : ∀ x, x ∈ S ↔ ∀ σ, act σ x = x) (a : L) (x : S) :
    act.fixedSubalgebraBaseChangeEquiv hact S hS (a ⊗ₜ[k] x) = a • (x : A) :=
  IsBaseChange.algEquiv_tmul _ a x

/-- The inverse equivalence sends a fixed element `x` to `1 ⊗ x`. -/
@[simp]
theorem _root_.MonoidHom.fixedSubalgebraBaseChangeEquiv_symm_apply
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k A) (hS : ∀ x, x ∈ S ↔ ∀ σ, act σ x = x) (x : S) :
    (act.fixedSubalgebraBaseChangeEquiv hact S hS).symm (x : A) = 1 ⊗ₜ[k] x :=
  IsBaseChange.algEquiv_symm_apply _ x

end TauCeti.GaloisDescent
