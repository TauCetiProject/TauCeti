/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RepresentationTheory.Equiv
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.Algebra.Module.Equiv.AutCongr
import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Automorphisms of a representation that preserve a bilinear form

Let `ρ` be a representation of a monoid on a module `V` and `Φ` a bilinear form on `V`. The
automorphisms of `ρ` that preserve `Φ` form a group, the intersection of the automorphism group of
`ρ` with the isometry group `LinearMap.isometryGroup` of `Φ`. No compatibility between `ρ` and `Φ`
is assumed. For example, the centralizer of a crossed cocycle for the dual group of a unitary group
is of this form (`TauCeti.Langlands.UnitaryCocycle.stabilizerEquivFormAut`).

## Main definitions

* `Representation.formAut ρ Φ`: the group of automorphisms of `ρ` that preserve `Φ`.
* `Representation.Equiv.formAutCongr`: an equivalence of representations that carries one form to
  another identifies these groups, by conjugation.
-/

public section

open LinearMap (BilinForm)

namespace Representation

variable {A G V W : Type*} [CommSemiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}
  {Φ : BilinForm A V} {Ψ : BilinForm A W}

/-- The linear automorphisms that commute with a representation, as a subgroup of all linear
automorphisms. -/
private def commutingAut (ρ : Representation A G V) : Subgroup (V ≃ₗ[A] V) where
  carrier := {e | ∀ g v, e (ρ g v) = ρ g (e v)}
  one_mem' _ _ := rfl
  mul_mem' h h' g v := by simp [h _ _, h' _ _]
  inv_mem' {e} h g v := e.injective (by simp [h _ _])

private theorem mem_commutingAut_iff {e : V ≃ₗ[A] V} :
    e ∈ commutingAut ρ ↔ ∀ g v, e (ρ g v) = ρ g (e v) :=
  Iff.rfl

private theorem map_commutingAut_autCongr (e : ρ.Equiv σ) :
    (commutingAut ρ).map (LinearEquiv.autCongr e.toLinearEquiv : _ →* _) = commutingAut σ := by
  have he (g : G) (v : V) : e.toLinearEquiv (ρ g v) = σ g (e.toLinearEquiv v) :=
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  refine Subgroup.map_equiv_eq_of_forall_mem_iff _ fun a ↦ ?_
  simp only [mem_commutingAut_iff, e.toLinearEquiv.surjective.forall,
    LinearEquiv.autCongr_apply_apply, LinearEquiv.symm_apply_apply, ← he,
    e.toLinearEquiv.injective.eq_iff]

/-- The group of automorphisms of a representation `ρ` that preserve a bilinear form `Φ`. -/
def formAut (ρ : Representation A G V) (Φ : BilinForm A V) : Subgroup (V ≃ₗ[A] V) :=
  commutingAut ρ ⊓ Φ.isometryGroup

@[simp]
theorem mem_formAut_iff {e : V ≃ₗ[A] V} :
    e ∈ ρ.formAut Φ ↔ (∀ g v, e (ρ g v) = ρ g (e v)) ∧ ∀ u v, Φ (e u) (e v) = Φ u v := by
  rw [formAut, Subgroup.mem_inf, mem_commutingAut_iff, LinearMap.mem_isometryGroup_iff]

namespace Equiv

/-- An equivalence of representations carrying `Φ` to `Ψ` identifies the groups of automorphisms
that preserve these forms, by conjugation. -/
def formAutCongr (e : ρ.Equiv σ) (he : ∀ u v, Ψ (e u) (e v) = Φ u v) :
    ρ.formAut Φ ≃* σ.formAut Ψ :=
  TauCeti.Subgroup.congrOfMapEq (LinearEquiv.autCongr e.toLinearEquiv) <| by
    rw [formAut, Subgroup.map_inf _ _ _ (LinearEquiv.autCongr e.toLinearEquiv).injective,
      map_commutingAut_autCongr, LinearMap.map_isometryGroup_autCongr e.toLinearEquiv he, formAut]

@[simp]
theorem coe_formAutCongr_apply (e : ρ.Equiv σ) (he : ∀ u v, Ψ (e u) (e v) = Φ u v)
    (a : ρ.formAut Φ) (w : W) :
    (e.formAutCongr he a : W ≃ₗ[A] W) w = e ((a : V ≃ₗ[A] V) (e.symm w)) := by
  rw [formAutCongr, TauCeti.Subgroup.coe_congrOfMapEq_apply, LinearEquiv.autCongr_apply_apply]
  exact congrArg (e <| (a : V ≃ₗ[A] V) ·) (congrFun (Equiv.coe_symm e) w)

end Equiv

end Representation
