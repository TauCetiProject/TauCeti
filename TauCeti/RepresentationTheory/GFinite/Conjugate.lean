/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Finite vectors for a conjugate subgroup

Let `ρ` be a representation of a group `G` and `K` a subgroup of `G`. If the translates of `v` by
`K` span a finite-dimensional space, then so do the translates of `ρ a v` by `a K a⁻¹`.

## Main statements

* `Representation.IsGFinite.apply_of_mul_eq`: the statement for any two homomorphisms to `G`, which
  can be a monoid, that `a` conjugates into each other.
* `Representation.IsGFinite.apply_conj_smul`: the statement for `K` and `a K a⁻¹`.
* `Representation.isGFinite_comp_conj_smul_subtype_iff`: the vector `ρ a v` is finite under
  `a K a⁻¹` if and only if `v` is finite under `K`.
-/

public section

open scoped Pointwise

namespace Representation

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- If `ψ b * a = a * φ (e b)` for all `b`, then `ρ a` carries the vectors that are finite under `φ`
to vectors that are finite under `ψ`. -/
theorem IsGFinite.apply_of_mul_eq {G A B : Type*} [Monoid G] [Monoid A] [Monoid B]
    {ρ : Representation k G V} {φ : A →* G} {ψ : B →* G} {v : V} (hv : IsGFinite (ρ.comp φ) v)
    {a : G} (e : B → A) (h : ∀ b, ψ b * a = a * φ (e b)) : IsGFinite (ρ.comp ψ) (ρ a v) := by
  rw [isGFinite_iff] at hv
  refine .of_forall_apply_mem
    (W := (Submodule.span k (Set.range fun x ↦ ρ.comp φ x v)).map (ρ a)) fun b ↦
      ⟨ρ.comp φ (e b) v, Submodule.subset_span ⟨e b, rfl⟩, ?_⟩
  simp only [MonoidHom.comp_apply, ← mul_apply_eq_comp, ← map_mul, h]

/-- If `v` is finite under the subgroup `K`, then `ρ a v` is finite under `a K a⁻¹`. -/
theorem IsGFinite.apply_conj_smul {G : Type*} [Group G] {ρ : Representation k G V} {K : Subgroup G}
    {v : V} (hv : IsGFinite (ρ.comp K.subtype) v) (a : G) :
    IsGFinite (ρ.comp (MulAut.conj a • K).subtype) (ρ a v) :=
  hv.apply_of_mul_eq (Subgroup.equivSMul (MulAut.conj a) K).symm fun u ↦ by
    simp [Subgroup.equivSMul_conj_symm_apply_coe, mul_assoc]

/-- The vector `ρ a v` is finite under the conjugate `a K a⁻¹` of a subgroup `K` if and only if `v`
is finite under `K`. -/
@[simp]
theorem isGFinite_comp_conj_smul_subtype_iff {G : Type*} [Group G] {ρ : Representation k G V}
    {K : Subgroup G} {a : G} {v : V} :
    IsGFinite (ρ.comp (MulAut.conj a • K).subtype) (ρ a v) ↔ IsGFinite (ρ.comp K.subtype) v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.apply_conj_smul a⟩
  have h' := h.apply_of_mul_eq (ψ := K.subtype) (a := a⁻¹) (Subgroup.equivSMul (MulAut.conj a) K)
    fun u ↦ by simp [mul_assoc]
  simpa [← mul_apply_eq_comp, ← map_mul] using h'

end Representation
