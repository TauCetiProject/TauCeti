/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Invariants in a subrepresentation

Let `ρ` be a representation of a monoid `G` on `V`, let `S` be a subrepresentation of `ρ`, and let
`f : H →* G` be a homomorphism from a group `H`, for instance the inclusion of a subgroup. The
vectors of `S` that are fixed by `H` can be described as a submodule of `V`, the intersection of `S`
with the `H`-invariants of `V`, or as the `H`-invariants of the representation on `S`. This file
identifies the two. An operator on one side acts by an element `a` of the monoid algebra of `G`
exactly when the corresponding operator on the other side does.

## Main definitions

* `Subrepresentation.infInvariantsEquiv`: the linear equivalence between the two descriptions.

## Main results

* `Subrepresentation.coe_infInvariantsEquiv`, `Subrepresentation.coe_infInvariantsEquiv_symm`: the
  equivalence does not change the underlying vector of `V`.
* `Subrepresentation.forall_infInvariantsEquiv_conj_apply_iff`: conjugation by the equivalence
  preserves and reflects the property that an operator acts by `a`.
-/

public section

open Representation

namespace Subrepresentation

variable {k G H V : Type*} [CommRing k] [Monoid G] [Group H] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} (S : Subrepresentation ρ) (f : H →* G)

/-- The vectors of a subrepresentation `S` of `V` that are invariant under `H` in `V`, as the
`H`-invariants of the representation on `S`. -/
noncomputable def infInvariantsEquiv :
    (S.toSubmodule ⊓ invariants (ρ.comp f) : Submodule k V) ≃ₗ[k]
      invariants (S.toRepresentation.comp f) where
  toFun x := ⟨⟨x.val, x.property.1⟩, (mem_invariants _ _).2 fun h ↦
    Subtype.ext ((mem_invariants _ _).1 x.property.2 h)⟩
  invFun x := ⟨x.val.val, x.val.property, (mem_invariants _ _).2 fun h ↦
    congrArg Subtype.val ((mem_invariants _ _).1 x.property h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `infInvariantsEquiv` does not change the underlying vector. -/
@[simp]
theorem coe_infInvariantsEquiv
    (x : (S.toSubmodule ⊓ invariants (ρ.comp f) : Submodule k V)) :
    ((S.infInvariantsEquiv f x).val : V) = x.val :=
  (rfl)

/-- The inverse of `infInvariantsEquiv` does not change the underlying vector. -/
@[simp]
theorem coe_infInvariantsEquiv_symm (x : invariants (S.toRepresentation.comp f)) :
    ((S.infInvariantsEquiv f).symm x).val = (x.val : V) :=
  (rfl)

/-- Let `a` be an element of the monoid algebra of `G`. An operator `T` on the vectors of `S`
invariant under `H` acts by `a` in `V` exactly when the operator that corresponds to it under
`infInvariantsEquiv`, on the `H`-invariants of the representation on `S`, acts by `a` in `S`. -/
theorem forall_infInvariantsEquiv_conj_apply_iff {a : MonoidAlgebra k G}
    {T : Module.End k (S.toSubmodule ⊓ invariants (ρ.comp f) : Submodule k V)} :
    (∀ y, ((S.infInvariantsEquiv f).conj T y).val = S.toRepresentation.asAlgebraHom a y.val) ↔
      ∀ x, (T x).val = ρ.asAlgebraHom a x.val := by
  rw [(S.infInvariantsEquiv f).surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Subtype.ext_iff,
    coe_infInvariantsEquiv, coe_toRepresentation_asAlgebraHom_apply, coe_infInvariantsEquiv]

end Subrepresentation
