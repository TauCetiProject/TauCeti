/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Antipode
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.BaseChange
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map

/-!
# The antipode of a completed group algebra

For a topological group `Γ` and a commutative ring `R`, inversion `γ ↦ γ⁻¹` reverses products, so
it induces an anti-automorphism of the completed group algebra `R[[Γ]]`. It is the levelwise
antipode of the group algebras `R[Γ ⧸ U]` (`proj_unop_antipode`), and we record it as an
`R`-algebra isomorphism `antipode R Γ : R[[Γ]] ≃ₐ[R] R[[Γ]]ᵐᵒᵖ` sending each group element `γ` to
`γ⁻¹` (`antipode_of`). It is involutive (`antipode_unop_antipode`), and it commutes with the maps
induced by continuous group homomorphisms (`antipode_map`) and with changing the coefficients
(`antipode_mapRingHom`).

The antipode exchanges left and right modules over completed group algebras: it identifies
`R[[Γ]] ⧸ x R[[Γ]]` with `R[[Γ]] ⧸ R[[Γ]] x⋆`, where `x⋆` is the image of `x`
(`AlgEquiv.quotSpanSingletonOpEquiv`). This is how statements about cyclic left modules, such as
the criteria for membership in the canonical Ore set of Coates–Fukaya–Kato–Sujatha–Venjakob,
transfer to cyclic right modules.

## Main definitions

* `TauCeti.completedGroupAlgebra.antipode R Γ`: the anti-automorphism of `R[[Γ]]` induced by
  inversion.

## Main results

* `TauCeti.completedGroupAlgebra.proj_unop_antipode`: at each level the antipode is the antipode of
  the group algebra `R[Γ ⧸ U]`.
* `TauCeti.completedGroupAlgebra.antipode_of`: the antipode sends `γ` to `γ⁻¹`.
* `TauCeti.completedGroupAlgebra.antipode_unop_antipode`,
  `TauCeti.completedGroupAlgebra.antipode_symm_apply`: the antipode is involutive.
* `TauCeti.completedGroupAlgebra.antipode_map`,
  `TauCeti.completedGroupAlgebra.antipode_mapRingHom`: the antipode commutes with the maps induced
  by continuous group homomorphisms and with coefficient change.
-/

public section

namespace TauCeti.completedGroupAlgebra

open MulOpposite

universe u v w

variable (R : Type u) [CommRing R] (Γ : Type v) [Group Γ] [TopologicalSpace Γ]

/-- The antipode of `R[[Γ]]` read on the opposite ring: the lift of the levelwise antipodes of the
group algebras `R[Γ ⧸ U]`, which are compatible because the antipode commutes with
`MonoidAlgebra.mapDomain`. -/
private noncomputable def antipodeOp :
    (completedGroupAlgebra R Γ)ᵐᵒᵖ →ₐ[R] completedGroupAlgebra R Γ :=
  lift R Γ (fun U ↦ AlgHom.opComm ((HopfAlgebra.antipodeAlgHomOp R _).comp (proj R Γ U)))
    fun U V hUV x ↦ by
      simp only [AlgHom.opComm_apply_apply, AlgHom.comp_apply,
        HopfAlgebra.antipodeAlgHomOp_apply, unop_op]
      rw [← MonoidAlgebra.antipode_mapDomain, mapDomain_mapOfLE_proj]

/-- At each level `U`, `antipodeOp` is the antipode of `R[Γ ⧸ U]`. -/
private theorem proj_antipodeOp (U : OpenNormalSubgroup Γ) (x : (completedGroupAlgebra R Γ)ᵐᵒᵖ) :
    proj R Γ U (antipodeOp R Γ x) = HopfAlgebra.antipode R (proj R Γ U x.unop) := by
  simp only [antipodeOp, proj_lift, AlgHom.opComm_apply_apply, AlgHom.comp_apply,
    HopfAlgebra.antipodeAlgHomOp_apply, unop_op]

/-- `antipodeOp` is involutive. -/
private theorem antipodeOp_op_antipodeOp (x : (completedGroupAlgebra R Γ)ᵐᵒᵖ) :
    antipodeOp R Γ (op (antipodeOp R Γ x)) = x.unop :=
  ext fun U ↦ by rw [proj_antipodeOp, unop_op, proj_antipodeOp, MonoidAlgebra.antipode_antipode]

/-- **The antipode of a completed group algebra**: the `R`-algebra isomorphism
`R[[Γ]] ≃ₐ[R] R[[Γ]]ᵐᵒᵖ` induced by inversion, sending each group element `γ` to `γ⁻¹`
(`antipode_of`). At each level `U` it is the antipode of the group algebra `R[Γ ⧸ U]`
(`proj_unop_antipode`). -/
noncomputable def antipode : completedGroupAlgebra R Γ ≃ₐ[R] (completedGroupAlgebra R Γ)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (AlgHom.opComm.symm (antipodeOp R Γ)) (antipodeOp R Γ)
    (AlgHom.ext fun x ↦ unop_injective (antipodeOp_op_antipodeOp R Γ x))
    (AlgHom.ext fun x ↦ antipodeOp_op_antipodeOp R Γ (op x))

variable {R Γ}

/-- At each level `U`, the antipode of `R[[Γ]]` is the antipode of the group algebra
`R[Γ ⧸ U]`. -/
@[simp]
theorem proj_unop_antipode (U : OpenNormalSubgroup Γ) (x : completedGroupAlgebra R Γ) :
    proj R Γ U (antipode R Γ x).unop = HopfAlgebra.antipode R (proj R Γ U x) :=
  proj_antipodeOp R Γ U (op x)

/-- The antipode sends the group element `γ` to `γ⁻¹`. -/
@[simp]
theorem antipode_of (γ : Γ) : antipode R Γ (of R Γ γ) = op (of R Γ γ⁻¹) :=
  unop_injective <| ext fun U ↦ by
    simp [proj_of]

/-- The antipode is involutive. -/
@[simp]
theorem antipode_unop_antipode (x : completedGroupAlgebra R Γ) :
    antipode R Γ (antipode R Γ x).unop = op x :=
  unop_injective (antipodeOp_op_antipodeOp R Γ (op x))

/-- The inverse of the antipode is the antipode, read through `unop`. -/
@[simp]
theorem antipode_symm_apply (y : (completedGroupAlgebra R Γ)ᵐᵒᵖ) :
    (antipode R Γ).symm y = (antipode R Γ y.unop).unop :=
  (rfl)

/-- **The antipode commutes with induced maps**: for a continuous homomorphism `f : Γ →* Δ`, the
antipode of `map R f hf x` is the image of the antipode of `x`. -/
@[simp]
theorem antipode_map {Δ : Type w} [Group Δ] [TopologicalSpace Δ] (f : Γ →* Δ) (hf : Continuous f)
    (x : completedGroupAlgebra R Γ) :
    antipode R Δ (map R f hf x) = op (map R f hf (antipode R Γ x).unop) :=
  unop_injective <| ext fun V ↦ by
    simp only [proj_unop_antipode, unop_op, proj_map, MonoidAlgebra.antipode_mapDomain]

/-- **The antipode commutes with coefficient change**: for a ring homomorphism `φ : R →+* S`,
the antipode of `mapRingHom Γ φ x` is the image of the antipode of `x`. -/
@[simp]
theorem antipode_mapRingHom {S : Type w} [CommRing S] (φ : R →+* S)
    (x : completedGroupAlgebra R Γ) :
    antipode S Γ (mapRingHom Γ φ x) = op (mapRingHom Γ φ (antipode R Γ x).unop) :=
  unop_injective <| ext fun V ↦ by
    simp only [proj_unop_antipode, unop_op, proj_mapRingHom, MonoidAlgebra.antipode_mapRingHom]

end TauCeti.completedGroupAlgebra
