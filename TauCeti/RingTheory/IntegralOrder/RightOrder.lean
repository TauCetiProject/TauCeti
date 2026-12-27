/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.LeftOrder
import TauCeti.Algebra.Module.Lattice

/-!
# The right order of a lattice

Let `R` be a commutative ring and `E` an `R`-algebra, not necessarily commutative. The right order
of an `R`-submodule `M` of `E` is the `R`-subalgebra `O_r(M) = {x ∈ E | M * x ⊆ M}`, the largest
subalgebra of `E` over which `M` is a right module. It is the mirror image of the left order
`Submodule.leftOrder`: the left order of the image of `M` in the opposite algebra `Eᵐᵒᵖ` is the
opposite of `O_r(M)`, and conversely. Through this exchange, the right order of an `R`-lattice is an
`R`-order whenever `R` is noetherian with fraction field `F` and `E` is an `F`-algebra.

The two multiplier orders are the ones a lattice `I` in a noncommutative algebra is attached to:
`I` is a left `O_l(I)`-module and a right `O_r(I)`-module, and the right fractional ideals of an
order `O` are the lattices with `O ⊆ O_r(I)`.

## Main definitions

* `Submodule.rightOrder M`: the right order `{x ∈ E | M * x ⊆ M}` of an `R`-submodule `M` of `E`.

## Main results

* `Submodule.mem_rightOrder_iff`: `x ∈ O_r(M)` exactly when `m * x ∈ M` for all `m ∈ M`.
* `Submodule.le_rightOrder_iff`: `O_r(M)` is the largest subalgebra `Λ` with `M * Λ ≤ M`.
* `Subalgebra.rightOrder_toSubmodule`: the right order of a subalgebra, and in particular of an
  order, is itself.
* `Submodule.rightOrder_span_singleton_mul` and `Submodule.rightOrder_mul_span_singleton`:
  `O_r(u M) = O_r(M)` and `O_r(M u) = u⁻¹ O_r(M) u` for a unit `u`, the latter also in membership
  form `Submodule.mem_rightOrder_mul_span_singleton_iff`.
* `Submodule.toSubring_rightOrder`: over a ring, the right order has the same underlying subring
  as the multiplier ring of `M` for the right action of `E`.
* `Submodule.rightOrder_map`: an isomorphism of algebras carries right orders to right orders.
* `Submodule.leftOrder_map_op` and `Submodule.rightOrder_map_op`: passing to `Eᵐᵒᵖ` exchanges the
  left and right orders.
* `Submodule.rightOrder_isOrder`: over a noetherian `R`, the right order of an `R`-lattice is an
  `R`-order.

## References

* J. Voight, *Quaternion algebras*, Lemma 10.2.7.
-/

public section

open scoped Pointwise

namespace Submodule

section Basic

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

/-- The **right order** `O_r(M) = {x ∈ E | M * x ⊆ M}` of an `R`-submodule `M` of an `R`-algebra
`E`: the largest `R`-subalgebra of `E` over which `M` is a right module. -/
def rightOrder (M : Submodule R E) : Subalgebra R E where
  carrier := {x | ∀ m ∈ M, m * x ∈ M}
  mul_mem' {x y} hx hy m hm := by
    rw [← mul_assoc]
    exact hy _ (hx m hm)
  add_mem' {x y} hx hy m hm := by
    rw [mul_add]
    exact add_mem (hx m hm) (hy m hm)
  algebraMap_mem' r m hm := by
    rw [← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact smul_mem _ r hm

variable {M : Submodule R E}

/-- An element lies in the right order of `M` exactly when right multiplication by it preserves
`M`. -/
@[simp]
theorem mem_rightOrder_iff {x : E} : x ∈ M.rightOrder ↔ ∀ m ∈ M, m * x ∈ M :=
  Iff.rfl

/-- **Universal property of the right order.** A subalgebra `Λ` lies in the right order of `M`
exactly when `M * Λ ≤ M`, so `O_r(M)` is the largest subalgebra over which `M` is a right
module. -/
theorem le_rightOrder_iff {Λ : Subalgebra R E} :
    Λ ≤ M.rightOrder ↔ M * Subalgebra.toSubmodule Λ ≤ M := by
  rw [mul_le]
  exact ⟨fun h m hm x hx => mem_rightOrder_iff.1 (h hx) m hm, fun h x hx m hm => h m hm x hx⟩

/-- The right order of `M` acts on `M` with image `M`: `M O_r(M) = M`. -/
@[simp]
theorem mul_toSubmodule_rightOrder_self (M : Submodule R E) :
    M * Subalgebra.toSubmodule M.rightOrder = M :=
  le_antisymm (le_rightOrder_iff.1 le_rfl) fun m hm => by
    simpa using mul_mem_mul hm ((Subalgebra.mem_toSubmodule _).2 M.rightOrder.one_mem)

/-- **Right orders of products.** `O_r(N) ⊆ O_r(M N)`. -/
theorem rightOrder_le_rightOrder_mul (M N : Submodule R E) :
    N.rightOrder ≤ (M * N).rightOrder := by
  rw [le_rightOrder_iff, mul_assoc]
  exact mul_le_mul' le_rfl (le_rightOrder_iff.1 le_rfl)

/-- Left multiplication by a unit `u` does not change the right order: `O_r(u M) = O_r(M)`. -/
@[simp]
theorem rightOrder_span_singleton_mul (M : Submodule R E) (u : Eˣ) :
    (span R {(u : E)} * M).rightOrder = M.rightOrder := by
  ext x
  simp only [mem_rightOrder_iff, mem_span_singleton_mul, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun h m hm => ?_, fun h m hm => ⟨m * x, h m hm, (mul_assoc _ _ _).symm⟩⟩
  obtain ⟨z, hz, hzu⟩ := h m hm
  rw [mul_assoc, Units.mul_right_inj] at hzu
  exact hzu ▸ hz

/-- **Right orders are transported by algebra isomorphisms.** For an isomorphism `e` of
`R`-algebras, `O_r(e M) = e O_r(M)`. -/
@[simp]
theorem rightOrder_map {E' : Type*} [Semiring E'] [Algebra R E'] (M : Submodule R E)
    (e : E ≃ₐ[R] E') : (M.map e.toLinearMap).rightOrder = M.rightOrder.map (e : E →ₐ[R] E') := by
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  simp [Subalgebra.mem_map, e.injective.eq_iff, e.surjective.forall, ← map_mul]

/-- **Right orders under right multiplication by a unit.** `O_r(M u) = u⁻¹ O_r(M) u`: an element
`x` lies in `O_r(M u)` exactly when `u x u⁻¹` lies in `O_r(M)`. -/
theorem mem_rightOrder_mul_span_singleton_iff (M : Submodule R E) (u : Eˣ) {x : E} :
    x ∈ (M * span R {(u : E)}).rightOrder ↔ u * x * ↑u⁻¹ ∈ M.rightOrder := by
  simp only [mem_rightOrder_iff, mem_mul_span_singleton, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun h m hm => ?_, fun h m hm => ⟨_, h m hm, ?_⟩⟩
  · obtain ⟨z, hz, hzu⟩ := h m hm
    rw [← Units.eq_mul_inv_iff_mul_eq] at hzu
    simpa [hzu, mul_assoc] using hz
  · simp [mul_assoc]

/-- **Right orders under right multiplication by a unit, as an equation.**
`O_r(M u) = u⁻¹ O_r(M) u` is the image of `O_r(M)` under conjugation by `u⁻¹`. -/
theorem rightOrder_mul_span_singleton (M : Submodule R E) (u : Eˣ) :
    (M * span R {(u : E)}).rightOrder =
      M.rightOrder.map (MulSemiringAction.toAlgHom R E (ConjAct.toConjAct u⁻¹)) := by
  ext x
  simp only [mem_rightOrder_mul_span_singleton_iff, Subalgebra.mem_map,
    MulSemiringAction.toAlgHom_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct,
    inv_inv]
  exact ⟨fun h => ⟨_, h, by simp [mul_assoc]⟩, fun ⟨y, hy, hyx⟩ => by simpa [← hyx, mul_assoc]⟩

/-- **Passing to the opposite algebra exchanges multiplier orders.** The left order of the image
of `M` in `Eᵐᵒᵖ` is the opposite of the right order of `M`. -/
theorem leftOrder_map_op (M : Submodule R E) :
    (M.map (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ).toLinearMap).leftOrder =
      M.rightOrder.op := by
  ext x
  simp only [mem_leftOrder_iff, mem_map_equiv, Subalgebra.mem_op, mem_rightOrder_iff,
    MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_mul]
  exact MulOpposite.op_surjective.forall

/-- **Passing to the opposite algebra exchanges multiplier orders.** The right order of the image
of `M` in `Eᵐᵒᵖ` is the opposite of the left order of `M`. -/
theorem rightOrder_map_op (M : Submodule R E) :
    (M.map (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ).toLinearMap).rightOrder =
      M.leftOrder.op := by
  ext x
  simp only [mem_rightOrder_iff, mem_map_equiv, Subalgebra.mem_op, mem_leftOrder_iff,
    MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_mul]
  exact MulOpposite.op_surjective.forall

end Basic

section Ring

variable {R E : Type*} [CommRing R] [Ring E] [Algebra R E]

/-- Over a ring, the right order of `M` is the multiplier ring of the underlying additive subgroup
of `M` for the action of `Eᵐᵒᵖ` by right multiplication, with the `R`-algebra structure added. -/
@[simp]
theorem toSubring_rightOrder (M : Submodule R E) :
    M.rightOrder.toSubring = (M.toAddSubgroup.multiplierRing Eᵐᵒᵖ).unop :=
  SetLike.ext fun _ => by
    simp only [Subalgebra.mem_toSubring, mem_rightOrder_iff, Subring.mem_unop,
      AddSubgroup.mem_multiplierRing, Submodule.mem_toAddSubgroup, op_smul_eq_mul]

end Ring

section IsOrder

variable {R F E : Type*} [CommRing R] [IsNoetherianRing R] [Field F] [Ring E] [Algebra R F]
  [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- **The right order of a lattice is an order.** Over a noetherian ring `R` with fraction field
`F`, the right order of an `R`-lattice in an `F`-algebra `E` is an `R`-order in `E`. -/
theorem rightOrder_isOrder (M : Submodule R E) [M.IsFullLattice F] :
    TauCeti.IntegralOrder.IsOrder F M.rightOrder := by
  -- the image of `M` in `Eᵐᵒᵖ` is a lattice, whose left order is the opposite of `O_r(M)`
  have : (M.map (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ).toLinearMap).IsFullLattice F :=
    IsFullLattice.map M (MulOpposite.opLinearEquiv F)
  rw [← TauCeti.IntegralOrder.isOrder_op_iff, ← leftOrder_map_op]
  exact leftOrder_isOrder _

end IsOrder

end Submodule

namespace Subalgebra

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

/-- **The right order of an order is itself.** The right order of a subalgebra `Λ`, viewed as an
`R`-submodule, is `Λ`: products stay in `Λ`, and `x = 1 * x`. -/
@[simp]
theorem rightOrder_toSubmodule (Λ : Subalgebra R E) : (toSubmodule Λ).rightOrder = Λ :=
  le_antisymm (fun x hx => by simpa using Submodule.mem_rightOrder_iff.1 hx 1 Λ.one_mem)
    fun _ hx _ hm => Λ.mul_mem hm hx

end Subalgebra
