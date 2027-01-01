/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.RepresentationTheory.GFinite

/-!
# Translates of vectors that are finite under a subgroup

Let `ρ` be a representation of a group `G`, and let `K` be a subgroup of `G`. If the translates of a
vector `v` by `K` span a finite-dimensional space, then so do the translates of `ρ g v` by the
conjugate subgroup `g K g⁻¹`. For real reductive groups this compares the `K`-finite vectors for
different maximal compact subgroups.

## Main statements

* `Representation.IsGFinite.apply_of_semiconjBy`: the operator `ρ g` carries vectors that are finite
  under `j : H →* G` to vectors that are finite under `j' : H' →* G`, if `g` conjugates `j` to `j'`
  along a homomorphism `H' →* H`.
* `Representation.isGFinite_comp_conj_smul_subtype_iff`: the vector `ρ g v` is finite under
  `g K g⁻¹` if and only if `v` is finite under `K`.
-/

public section

open scoped Pointwise

namespace Representation

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- If `g * j (e u) = j' u * g` for all `u`, then `ρ g` carries vectors that are finite under the
action of `H` through `j` to vectors that are finite under the action of `H'` through `j'`. -/
theorem IsGFinite.apply_of_semiconjBy {G H H' : Type*} [Monoid G] [Monoid H] [Monoid H']
    {ρ : Representation k G V} {j : H →* G} {j' : H' →* G} (e : H' →* H) {g : G}
    (h : ∀ u, SemiconjBy g (j (e u)) (j' u)) {v : V} (hv : IsGFinite (ρ.comp j) v) :
    IsGFinite (ρ.comp j') (ρ g v) :=
  (hv.comp e).map <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (ρ g) fun u w ↦ by
    simpa [← mul_apply_eq_comp, ← map_mul] using congr(ρ $(h u) w)

/-- The vector `ρ g v` is finite under the conjugate `g K g⁻¹` of a subgroup `K` if and only if `v`
is finite under `K`. -/
@[simp]
theorem isGFinite_comp_conj_smul_subtype_iff {G : Type*} [Group G] {ρ : Representation k G V}
    {K : Subgroup G} {g : G} {v : V} :
    IsGFinite (ρ.comp (MulAut.conj g • K).subtype) (ρ g v) ↔ IsGFinite (ρ.comp K.subtype) v := by
  refine ⟨fun h ↦ ?_, .apply_of_semiconjBy (Subgroup.equivSMul (MulAut.conj g) K).symm.toMonoidHom
    fun u ↦ ?_⟩
  · simpa [← mul_apply_eq_comp, ← map_mul] using
      h.apply_of_semiconjBy (j' := K.subtype) (Subgroup.equivSMul (MulAut.conj g) K).toMonoidHom
        (g := g⁻¹) fun u ↦ by simp [SemiconjBy, mul_assoc]
  · have h := Subgroup.equivSMul_symm_apply_coe (MulAut.conj g) K u
    rw [MulAut.smul_def, MulAut.conj_inv_apply] at h
    simp [SemiconjBy, h, mul_assoc]

end Representation
