/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The torsion of a representation by an ideal of the group algebra

For a representation `ρ` of a monoid `G` on `V` over a commutative ring `k` and an ideal `J` of the
group algebra `k[G]`, the `J`-torsion `V[J]` is the submodule of the vectors killed by every
element of `J`, acting through `ρ`. When `J` is two-sided, `V[J]` is stable under `k[G]` and is a
module over the quotient ring `k[G] ⧸ J`, on which the class of `s` acts as `s` acts on `V`.

This is the counterpart for ideals of `k[G]` of `Representation.torsionByIdeal`, which concerns
ideals of the coefficient ring `k`.

## Main definitions

* `Representation.groupAlgebraTorsion`: the `J`-torsion `V[J]`, a `k`-submodule of `V`.
* `Representation.groupAlgebraTorsionAction`: the action of `k[G] ⧸ J` on `V[J]`.
* `Representation.groupAlgebraTorsionModule`: `V[J]` as an object of `ModuleCat (k[G] ⧸ J)`.
-/

public section

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (J : Ideal (MonoidAlgebra k G))

/-- The `J`-torsion `V[J]` of a representation `ρ`, for an ideal `J` of `k[G]`: the vectors killed
by every element of `J`, acting through `ρ`. -/
noncomputable def groupAlgebraTorsion : Submodule k V :=
  ⨅ a ∈ J, LinearMap.ker (ρ.asAlgebraHom a)

/-- A vector lies in `V[J]` exactly when every element of `J` kills it. -/
theorem mem_groupAlgebraTorsion_iff {v : V} :
    v ∈ ρ.groupAlgebraTorsion J ↔ ∀ a ∈ J, ρ.asAlgebraHom a v = 0 := by
  simp [groupAlgebraTorsion]

variable [J.IsTwoSided]

/-- `V[J]` is stable under the action of `k[G]`, since `J` is a right ideal. -/
theorem asAlgebraHom_mem_groupAlgebraTorsion (s : MonoidAlgebra k G) {v : V}
    (hv : v ∈ ρ.groupAlgebraTorsion J) : ρ.asAlgebraHom s v ∈ ρ.groupAlgebraTorsion J := by
  rw [mem_groupAlgebraTorsion_iff] at hv ⊢
  intro a ha
  rw [← mul_apply_eq_comp, ← map_mul]
  exact hv _ (Ideal.mul_mem_right s _ ha)

/-- The action of `k[G] ⧸ J` on `V[J]`, induced by that of `k[G]`, for a two-sided ideal `J`. -/
noncomputable def groupAlgebraTorsionAction :
    MonoidAlgebra k G ⧸ J →+* Module.End k (ρ.groupAlgebraTorsion J) :=
  Ideal.Quotient.lift J
    { toFun s := (ρ.asAlgebraHom s).restrict fun _ ↦ ρ.asAlgebraHom_mem_groupAlgebraTorsion J s
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp }
    fun a ha ↦ by
      ext v
      simpa using (ρ.mem_groupAlgebraTorsion_iff J).1 v.prop a ha

/-- The class of `s ∈ k[G]` acts on `V[J]` as `s` acts on `V`. -/
@[simp]
theorem coe_groupAlgebraTorsionAction_mk_apply (s : MonoidAlgebra k G)
    (v : ρ.groupAlgebraTorsion J) :
    (ρ.groupAlgebraTorsionAction J (Ideal.Quotient.mk J s) v : V) = ρ.asAlgebraHom s v :=
  (rfl)

noncomputable instance : Module (MonoidAlgebra k G ⧸ J) (ρ.groupAlgebraTorsion J) :=
  Module.compHom _ (ρ.groupAlgebraTorsionAction J)

/-- The class of `s ∈ k[G]` acts on `V[J]` as `s` acts on `V`. -/
@[simp]
theorem coe_mk_smul_groupAlgebraTorsion (s : MonoidAlgebra k G) (v : ρ.groupAlgebraTorsion J) :
    ((Ideal.Quotient.mk J s • v : ρ.groupAlgebraTorsion J) : V) = ρ.asAlgebraHom s v :=
  (rfl)

instance : IsScalarTower k (MonoidAlgebra k G ⧸ J) (ρ.groupAlgebraTorsion J) where
  smul_assoc c a v := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    ext
    -- `c • [s]` is the class of `c • s`.
    rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, Ideal.Quotient.mkₐ_eq_mk]
    simp

/-- `V[J]` as an object of `ModuleCat (k[G] ⧸ J)`, for a two-sided ideal `J`;
`Representation.groupAlgebraTorsionModuleEquiv` identifies its elements with those of `V[J]`. -/
noncomputable def groupAlgebraTorsionModule : ModuleCat (MonoidAlgebra k G ⧸ J) :=
  ModuleCat.of _ (ρ.groupAlgebraTorsion J)

/-- The elements of `Representation.groupAlgebraTorsionModule` are those of `V[J]`. -/
noncomputable def groupAlgebraTorsionModuleEquiv :
    ρ.groupAlgebraTorsion J ≃ₗ[MonoidAlgebra k G ⧸ J] ρ.groupAlgebraTorsionModule J :=
  LinearEquiv.refl _ _

end Representation
