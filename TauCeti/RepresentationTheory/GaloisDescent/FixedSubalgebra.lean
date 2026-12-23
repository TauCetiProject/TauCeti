/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RepresentationTheory.GaloisDescent.Discrete
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Galois descent of the fixed subalgebra of a semilinear action

Let `L/k` be a field extension, let `A` be an `L`-algebra, and let `act` be an action of
`L ≃ₐ[k] L` on `A` by `k`-algebra automorphisms that is semilinear over `L`:
`act σ (a • x) = σ a • act σ x`. Let `S` be its fixed `k`-subalgebra. The scalar extension
`L ⊗[k] S → A` of the inclusion sends `a ⊗ x` to `a • x`. It is surjective when the automorphism
group of `L/k` is finite (`span_invariants_eq_top`), and injective when `L/k` is Galois,
possibly infinite (`liftBaseChange_injective_of_invariant_of_isGalois`). Over a finite Galois
extension it is an equivalence of `L`-algebras.

## Main declarations

* `MonoidHom.liftEquiv_fixedSubalgebra_surjective` and
  `MonoidHom.liftEquiv_fixedSubalgebra_injective`: the scalar extension is surjective and
  injective.
* `MonoidHom.fixedSubalgebraBaseChangeEquiv`: over a finite Galois extension, `L ⊗[k] S ≃ₐ[L] A`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]

/-- An action of `L ≃ₐ[k] L` on `A` by `k`-algebra automorphisms, as a `k`-linear
representation. -/
private noncomputable def actionRep (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A)) :
    Representation k (L ≃ₐ[k] L) A :=
  (AlgEquiv.toLinearMapHom k A).comp act

/-- `actionRep act σ` is `act σ`. -/
@[simp]
private theorem actionRep_apply (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A)) (σ : L ≃ₐ[k] L)
    (x : A) :
    actionRep act σ x = act σ x :=
  rfl

variable [Algebra L A] [IsScalarTower k L A]

/-- Let `A` be an `L`-algebra and let `act` be an action of `L ≃ₐ[k] L` on `A` by `k`-algebra
automorphisms that is semilinear over `L`, and let `S` be its fixed `k`-subalgebra. When the
automorphism group of `L/k` is finite, the scalar extension `L ⊗[k] S → A` of the inclusion is
surjective. -/
theorem _root_.MonoidHom.liftEquiv_fixedSubalgebra_surjective [Finite (L ≃ₐ[k] L)]
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k A) (hS : ∀ x, x ∈ S ↔ ∀ σ, act σ x = x) :
    Function.Surjective (AlgHom.liftEquiv k L S A S.val) := by
  have hrange : (LinearMap.range S.val.toLinearMap : Set A) = (actionRep act).invariants := by
    ext x
    simp [Representation.mem_invariants, hS]
  refine (LinearMap.range_eq_top (f := (AlgHom.liftEquiv k L S A S.val).toLinearMap)).mp ?_
  rw [AlgHom.liftEquiv_toLinearMap, LinearMap.range_liftBaseChange, hrange]
  exact span_invariants_eq_top fun σ a x ↦ by
    rw [actionRep_apply, actionRep_apply]
    exact hact σ a x

/-- Let `A` be an `L`-algebra and let `act` be an action of `L ≃ₐ[k] L` on `A` by `k`-algebra
automorphisms that is semilinear over `L`, and let `S` be its fixed `k`-subalgebra. For a Galois
extension `L/k`, possibly infinite, the scalar extension `L ⊗[k] S → A` of the inclusion is
injective. -/
theorem _root_.MonoidHom.liftEquiv_fixedSubalgebra_injective [IsGalois k L]
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k A) (hS : ∀ x, x ∈ S ↔ ∀ σ, act σ x = x) :
    Function.Injective (AlgHom.liftEquiv k L S A S.val) := by
  have h := liftBaseChange_injective_of_invariant_of_isGalois (ρ := actionRep act)
    (f := S.val.toLinearMap) Subtype.val_injective fun σ a x ↦ by
      rw [actionRep_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val, hact,
        (hS x).mp x.property σ]
  rwa [← AlgHom.liftEquiv_toLinearMap] at h

variable [FiniteDimensional k L] [IsGalois k L]

/-- Let `A` be an `L`-algebra and let `act` be an action of `L ≃ₐ[k] L` on `A` by `k`-algebra
automorphisms that is semilinear over `L`, and let `S` be its fixed `k`-subalgebra. Over a finite
Galois extension `L/k`, the scalar extension of the inclusion is an equivalence
`L ⊗[k] S ≃ₐ[L] A`. -/
noncomputable def _root_.MonoidHom.fixedSubalgebraBaseChangeEquiv
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k A) (hS : ∀ x, x ∈ S ↔ ∀ σ, act σ x = x) :
    L ⊗[k] S ≃ₐ[L] A :=
  AlgEquiv.ofBijective (AlgHom.liftEquiv k L S A S.val)
    ⟨act.liftEquiv_fixedSubalgebra_injective hact S hS,
      act.liftEquiv_fixedSubalgebra_surjective hact S hS⟩

/-- The equivalence sends `a ⊗ x` to `a • x`. -/
@[simp]
theorem _root_.MonoidHom.fixedSubalgebraBaseChangeEquiv_tmul
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k A) (hS : ∀ x, x ∈ S ↔ ∀ σ, act σ x = x) (a : L) (x : S) :
    act.fixedSubalgebraBaseChangeEquiv hact S hS (a ⊗ₜ[k] x) = a • (x : A) :=
  (AlgEquiv.ofBijective_apply _ _ _).trans (AlgHom.liftEquiv_tmul _ a x)

/-- The inverse equivalence sends a fixed element `x` to `1 ⊗ x`. -/
@[simp]
theorem _root_.MonoidHom.fixedSubalgebraBaseChangeEquiv_symm_apply
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k A) (hS : ∀ x, x ∈ S ↔ ∀ σ, act σ x = x) (x : S) :
    (act.fixedSubalgebraBaseChangeEquiv hact S hS).symm (x : A) = 1 ⊗ₜ[k] x := by
  apply (act.fixedSubalgebraBaseChangeEquiv hact S hS).injective
  simp

end TauCeti.GaloisDescent
