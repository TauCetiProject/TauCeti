/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.RingTheory.IntegralOrder.RightOrder

/-!
# Products of lattices, and principal and invertible lattices

Let `R` be a domain with fraction field `F` and `E` an `F`-algebra, not necessarily commutative,
for instance a quaternion algebra. The product `I J` of two `R`-lattices in `E` is the `R`-span of
the products of their elements (Mathlib's `Submodule.mul`); it is again a lattice, and its left and
right orders contain `O_l(I)` and `O_r(J)`.

A lattice `I` is *principal* when `I = O_l(I) u` for a unit `u` of `E`; then also `I = u O_r(I)`,
since `O_r(O_l(I) u) = u⁻¹ O_l(I) u`. A lattice `I` is *invertible* when some lattice `I'`
satisfies `I I' = O_l(I)` and `I' I = O_r(I)`. A principal lattice `I = O_l(I) u` is invertible,
with inverse `u⁻¹ O_l(I)`. Both notions are transported by isomorphisms of `F`-algebras, and
invertibility by passage to the opposite algebra, which exchanges left and right orders; together
these give invariance under anti-automorphisms such as quaternion conjugation.

These lattices are the fractional ideals of the arithmetic of a noncommutative order `O`: the
right fractional `O`-ideals are the lattices `I` with `O ≤ O_r(I)`, and the invertible ones with
`O_r(I) = O` represent the right ideal classes of `O`.

## Main definitions

* `Submodule.IsPrincipalLattice F I`: `I` is a full `R`-lattice with `I = O_l(I) u` for a unit `u`.
* `Submodule.IsInvertibleLattice F I`: `I` is a full `R`-lattice and some full `R`-lattice `I'`
  satisfies `I I' = O_l(I)` and `I' I = O_r(I)`.

## Main results

* `Submodule.IsFullLattice.mul`: the product of two full lattices is a full lattice.
* `Submodule.IsFullLattice.span_singleton_mul` and `Submodule.IsFullLattice.mul_span_singleton`:
  multiplying a full lattice on either side by a unit gives a full lattice.
* `Submodule.eq_span_singleton_mul_rightOrder`: if `I = O_l(I) u` then `I = u O_r(I)`, and
  `Submodule.isPrincipalLattice_iff_right` is the resulting right-handed characterisation.
* `Subalgebra.isPrincipalLattice_toSubmodule`: an order is a principal lattice.
* `Submodule.IsPrincipalLattice.isInvertibleLattice`: a principal lattice is invertible, the
  inverse of `I = O_l(I) u` being `u⁻¹ O_l(I)`
  (`Submodule.mul_span_singleton_inv_mul_leftOrder` and
  `Submodule.span_singleton_inv_mul_leftOrder_mul`).
* `Submodule.isInvertibleLattice_map_iff`: invertibility is invariant under isomorphisms of
  `F`-algebras.
* `Submodule.isInvertibleLattice_map_op_iff`: invertibility is invariant under passage to the
  opposite algebra.

## References

* J. Voight, *Quaternion algebras*, Definitions 16.2.1 and 16.5.1, Lemma 16.2.4 and
  Paragraph 16.2.5.
-/

public section

open scoped Pointwise

namespace Submodule

section Units

variable {R F E : Type*} [CommRing R] [CommRing F] [Ring E] [Algebra R F] [Algebra F E]
  [Algebra R E] [IsScalarTower R F E]

/-- Multiplying a full lattice on the left by a unit of `E` gives a full lattice. -/
instance IsFullLattice.span_singleton_mul (M : Submodule R E) [M.IsFullLattice F] (u : Eˣ) :
    (span R {(u : E)} * M).IsFullLattice F := by
  have : span R {(u : E)} * M =
      M.map ((u.mulLeftLinearEquiv F E : E →ₗ[F] E).restrictScalars R) := by
    ext x
    simp [mem_span_singleton_mul]
  rw [this]
  infer_instance

/-- Multiplying a full lattice on the right by a unit of `E` gives a full lattice. -/
instance IsFullLattice.mul_span_singleton (M : Submodule R E) [M.IsFullLattice F] (u : Eˣ) :
    (M * span R {(u : E)}).IsFullLattice F := by
  have : M * span R {(u : E)} =
      M.map ((u.mulRightLinearEquiv F : E →ₗ[F] E).restrictScalars R) := by
    ext x
    simp [mem_mul_span_singleton]
  rw [this]
  infer_instance

end Units

section FractionRing

variable {R F E : Type*} [CommRing R] [Field F] [Ring E] [Algebra R F] [IsFractionRing R F]
  [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- **Products of lattices are lattices.** Over a fraction field `F` of `R`, the product of two
full `R`-lattices in an `F`-algebra is a full `R`-lattice. -/
instance IsFullLattice.mul (M N : Submodule R E) [M.IsFullLattice F] [N.IsFullLattice F] :
    (M * N).IsFullLattice F where
  __ := IsLattice.of_fg F ((IsLattice.fg F M).mul (IsLattice.fg F N))
  span_eq_top := by
    -- `x = x * 1` lies in `span F M * span F N = span F (M * N)`
    refine eq_top_iff.2 fun x _ => span_mono (mul_subset_mul (M := M) (N := N)) ?_
    rw [← span_mul_span, IsFullLattice.span_eq_top, IsFullLattice.span_eq_top, ← mul_one x]
    exact mul_mem_mul mem_top mem_top

end FractionRing

section Principal

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

/-- If `I = O_l(I) u` for a unit `u`, then `I = u O_r(I)`: indeed `O_r(O u) = u⁻¹ O u` for a
subalgebra `O`. -/
theorem eq_span_singleton_mul_rightOrder {I : Submodule R E} {u : Eˣ}
    (h : I = Subalgebra.toSubmodule I.leftOrder * span R {(u : E)}) :
    I = span R {(u : E)} * Subalgebra.toSubmodule I.rightOrder := by
  conv_rhs => rw [h]
  conv_lhs => rw [h]
  ext y
  simp only [mem_span_singleton_mul, mem_mul_span_singleton, Subalgebra.mem_toSubmodule,
    mem_rightOrder_mul_span_singleton_iff, Subalgebra.rightOrder_toSubmodule]
  refine ⟨fun ⟨w, hw, hwy⟩ => ⟨↑u⁻¹ * w * u, by simpa [mul_assoc] using hw, ?_⟩,
    fun ⟨z, hz, hzy⟩ => ⟨u * z * ↑u⁻¹, hz, ?_⟩⟩
  · simp [← hwy, mul_assoc]
  · simp [← hzy, mul_assoc]

/-- If `I = u O_r(I)` for a unit `u`, then `I = O_l(I) u`: indeed `O_l(u O) = u O u⁻¹` for a
subalgebra `O`. -/
theorem eq_leftOrder_mul_span_singleton {I : Submodule R E} {u : Eˣ}
    (h : I = span R {(u : E)} * Subalgebra.toSubmodule I.rightOrder) :
    I = Subalgebra.toSubmodule I.leftOrder * span R {(u : E)} := by
  conv_rhs => rw [h]
  conv_lhs => rw [h]
  ext y
  simp only [mem_span_singleton_mul, mem_mul_span_singleton, Subalgebra.mem_toSubmodule,
    mem_leftOrder_span_singleton_mul_iff, Subalgebra.leftOrder_toSubmodule]
  refine ⟨fun ⟨w, hw, hwy⟩ => ⟨u * w * ↑u⁻¹, by simpa [mul_assoc] using hw, ?_⟩,
    fun ⟨z, hz, hzy⟩ => ⟨↑u⁻¹ * z * u, hz, ?_⟩⟩
  · simp [← hwy, mul_assoc]
  · simp [← hzy, mul_assoc]

/-- If `I = O_l(I) u`, then `u⁻¹ O_l(I)` is a right inverse of `I`: `I (u⁻¹ O_l(I)) = O_l(I)`. -/
theorem mul_span_singleton_inv_mul_leftOrder {I : Submodule R E} {u : Eˣ}
    (h : I = Subalgebra.toSubmodule I.leftOrder * span R {(u : E)}) :
    I * (span R {((u⁻¹ : Eˣ) : E)} * Subalgebra.toSubmodule I.leftOrder) =
      Subalgebra.toSubmodule I.leftOrder := by
  nth_rw 1 [h]
  rw [← mul_assoc, mul_assoc _ (span R {(u : E)}), ← spanSingleton_apply, ← spanSingleton_apply,
    ← map_mul, Units.mul_inv, map_one, mul_one]
  exact (Subalgebra.isIdempotentElem_toSubmodule _).eq

/-- If `I = O_l(I) u`, then `u⁻¹ O_l(I)` is a left inverse of `I`: `(u⁻¹ O_l(I)) I = O_r(I)`. -/
theorem span_singleton_inv_mul_leftOrder_mul {I : Submodule R E} {u : Eˣ}
    (h : I = Subalgebra.toSubmodule I.leftOrder * span R {(u : E)}) :
    span R {((u⁻¹ : Eˣ) : E)} * Subalgebra.toSubmodule I.leftOrder * I =
      Subalgebra.toSubmodule I.rightOrder := by
  rw [mul_assoc, toSubmodule_leftOrder_mul_self]
  conv_lhs => rw [eq_span_singleton_mul_rightOrder h, ← mul_assoc, ← spanSingleton_apply,
    ← spanSingleton_apply, ← map_mul, Units.inv_mul, map_one, one_mul]

end Principal

section Definitions

variable {R : Type*} (F : Type*) {E : Type*} [CommRing R] [CommRing F] [Ring E] [Algebra R F]
  [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- A full `R`-lattice `I` in `E` is **principal** if `I = O_l(I) u` for a unit `u` of `E`; then
also `I = u O_r(I)` (`Submodule.isPrincipalLattice_iff_right`). -/
def IsPrincipalLattice (I : Submodule R E) : Prop :=
  I.IsFullLattice F ∧ ∃ u : Eˣ, I = Subalgebra.toSubmodule I.leftOrder * span R {(u : E)}

/-- A full `R`-lattice `I` in `E` is **invertible** if some full `R`-lattice `I'` satisfies
`I I' = O_l(I)` and `I' I = O_r(I)`. -/
def IsInvertibleLattice (I : Submodule R E) : Prop :=
  I.IsFullLattice F ∧ ∃ I' : Submodule R E, I'.IsFullLattice F ∧
    I * I' = Subalgebra.toSubmodule I.leftOrder ∧ I' * I = Subalgebra.toSubmodule I.rightOrder

variable {F} {I : Submodule R E}

/-- A full lattice `I` is principal exactly when `I = O_l(I) u` for a unit `u` of `E`. -/
theorem isPrincipalLattice_iff : I.IsPrincipalLattice F ↔
    I.IsFullLattice F ∧ ∃ u : Eˣ, I = Subalgebra.toSubmodule I.leftOrder * span R {(u : E)} :=
  Iff.rfl

/-- **Principal lattices, right-handed.** A full lattice `I` is principal exactly when
`I = u O_r(I)` for a unit `u` of `E`. -/
theorem isPrincipalLattice_iff_right : I.IsPrincipalLattice F ↔
    I.IsFullLattice F ∧ ∃ u : Eˣ, I = span R {(u : E)} * Subalgebra.toSubmodule I.rightOrder :=
  and_congr_right fun _ => ⟨fun ⟨u, h⟩ => ⟨u, eq_span_singleton_mul_rightOrder h⟩,
    fun ⟨u, h⟩ => ⟨u, eq_leftOrder_mul_span_singleton h⟩⟩

/-- A full lattice `I` is invertible exactly when some full lattice `I'` satisfies `I I' = O_l(I)`
and `I' I = O_r(I)`. -/
theorem isInvertibleLattice_iff : I.IsInvertibleLattice F ↔
    I.IsFullLattice F ∧ ∃ I' : Submodule R E, I'.IsFullLattice F ∧
      I * I' = Subalgebra.toSubmodule I.leftOrder ∧ I' * I = Subalgebra.toSubmodule I.rightOrder :=
  Iff.rfl

/-- A principal lattice is a full lattice. -/
theorem IsPrincipalLattice.isFullLattice (h : I.IsPrincipalLattice F) : I.IsFullLattice F :=
  h.1

/-- An invertible lattice is a full lattice. -/
theorem IsInvertibleLattice.isFullLattice (h : I.IsInvertibleLattice F) : I.IsFullLattice F :=
  h.1

/-- **Principal lattices are invertible.** If `I = O_l(I) u`, then `u⁻¹ O_l(I)` is a full lattice
with `I (u⁻¹ O_l(I)) = O_l(I)` and `(u⁻¹ O_l(I)) I = O_r(I)`. -/
theorem IsPrincipalLattice.isInvertibleLattice (h : I.IsPrincipalLattice F) :
    I.IsInvertibleLattice F := by
  obtain ⟨hI, u, hu⟩ := h
  refine ⟨hI, span R {((u⁻¹ : Eˣ) : E)} * Subalgebra.toSubmodule I.leftOrder, ?_,
    mul_span_singleton_inv_mul_leftOrder hu, span_singleton_inv_mul_leftOrder_mul hu⟩
  -- `u⁻¹ O_l(I) = u⁻¹ I u⁻¹` is a full lattice
  have hl : Subalgebra.toSubmodule I.leftOrder = I * span R {((u⁻¹ : Eˣ) : E)} := by
    conv_rhs => rw [hu, mul_assoc, ← spanSingleton_apply, ← spanSingleton_apply, ← map_mul,
      Units.mul_inv, map_one, mul_one]
  rw [hl]
  infer_instance

/-- Multiplying a principal lattice on the right by a unit gives a principal lattice. -/
theorem IsPrincipalLattice.mul_span_singleton (h : I.IsPrincipalLattice F) (v : Eˣ) :
    (I * span R {(v : E)}).IsPrincipalLattice F := by
  obtain ⟨hI, u, hu⟩ := h
  refine ⟨inferInstance, u * v, ?_⟩
  rw [leftOrder_mul_span_singleton, Units.val_mul, ← Set.singleton_mul_singleton, ← span_mul_span,
    ← mul_assoc, ← hu]

/-- Multiplying a principal lattice on the left by a unit gives a principal lattice. -/
theorem IsPrincipalLattice.span_singleton_mul (h : I.IsPrincipalLattice F) (v : Eˣ) :
    (span R {(v : E)} * I).IsPrincipalLattice F := by
  obtain ⟨hI, u, hu⟩ := isPrincipalLattice_iff_right.1 h
  refine isPrincipalLattice_iff_right.2 ⟨inferInstance, v * u, ?_⟩
  rw [rightOrder_span_singleton_mul, Units.val_mul, ← Set.singleton_mul_singleton, ← span_mul_span,
    mul_assoc, ← hu]

end Definitions

section Map

variable {R F E E' : Type*} [CommRing R] [CommRing F] [Ring E] [Ring E'] [Algebra R F]
  [Algebra F E] [Algebra R E] [IsScalarTower R F E] [Algebra F E'] [Algebra R E']
  [IsScalarTower R F E'] {I : Submodule R E}

/-- **Invertibility is transported by algebra isomorphisms.** -/
theorem IsInvertibleLattice.map (h : I.IsInvertibleLattice F) (e : E ≃ₐ[F] E') :
    (I.map (e.restrictScalars R).toLinearMap).IsInvertibleLattice F := by
  obtain ⟨hI, I', hI', hl, hr⟩ := h
  have hmap (J : Submodule R E) [J.IsFullLattice F] :
      (J.map (e.restrictScalars R).toLinearMap).IsFullLattice F :=
    IsFullLattice.map J e.toLinearEquiv
  refine ⟨hmap I, I'.map (e.restrictScalars R).toLinearMap, hmap I', ?_, ?_⟩
  · rw [leftOrder_map, Subalgebra.map_toSubmodule, AlgEquiv.toAlgHom_toLinearMap, ← hl]
    exact (Submodule.map_mul I I' (e.restrictScalars R : E →ₐ[R] E')).symm
  · rw [rightOrder_map, Subalgebra.map_toSubmodule, AlgEquiv.toAlgHom_toLinearMap, ← hr]
    exact (Submodule.map_mul I' I (e.restrictScalars R : E →ₐ[R] E')).symm

/-- **Invertibility is invariant under algebra isomorphisms.** For an isomorphism `e : E ≃ₐ[F] E'`
of `F`-algebras, the image of `I` under `e` is an invertible lattice exactly when `I` is. -/
theorem isInvertibleLattice_map_iff (e : E ≃ₐ[F] E') :
    (I.map (e.restrictScalars R).toLinearMap).IsInvertibleLattice F ↔ I.IsInvertibleLattice F := by
  refine ⟨fun h => ?_, fun h => h.map e⟩
  convert h.map e.symm
  rw [← Submodule.map_comp]
  convert (Submodule.map_id I).symm
  ext
  simp

/-- **Invertibility is transported to the opposite algebra.** -/
theorem IsInvertibleLattice.map_op (h : I.IsInvertibleLattice F) :
    (I.map (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ).toLinearMap).IsInvertibleLattice F := by
  obtain ⟨hI, I', hI', hl, hr⟩ := h
  have hmap (J : Submodule R E) [J.IsFullLattice F] :
      (J.map (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ).toLinearMap).IsFullLattice F :=
    IsFullLattice.map J (MulOpposite.opLinearEquiv F)
  have hop (Λ : Subalgebra R E) : Subalgebra.toSubmodule Λ.op =
      (Subalgebra.toSubmodule Λ).map (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ).toLinearMap := by
    ext x
    simp [mem_map_equiv, MulOpposite.coe_opLinearEquiv_symm]
  refine ⟨hmap I, I'.map (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ).toLinearMap, hmap I', ?_, ?_⟩
  · rw [leftOrder_map_op, hop, ← hr, map_op_mul]
  · rw [rightOrder_map_op, hop, ← hl, map_op_mul]

/-- **Invertibility is invariant under passage to the opposite algebra.** The image of `I` in
`Eᵐᵒᵖ`, whose left and right orders are the opposites of the right and left orders of `I`, is an
invertible lattice exactly when `I` is. Combined with `Submodule.isInvertibleLattice_map_iff`, this
gives invariance under anti-isomorphisms `E ≃ₐ[F] E'ᵐᵒᵖ`, such as quaternion conjugation. -/
theorem isInvertibleLattice_map_op_iff :
    (I.map (MulOpposite.opLinearEquiv R : E ≃ₗ[R] Eᵐᵒᵖ).toLinearMap).IsInvertibleLattice F ↔
      I.IsInvertibleLattice F := by
  refine ⟨fun h => ?_, IsInvertibleLattice.map_op⟩
  -- pass to `Eᵐᵒᵖᵐᵒᵖ` and come back along `E ≃ₐ[F] Eᵐᵒᵖᵐᵒᵖ`
  convert h.map_op.map (AlgEquiv.opOp F E).symm
  ext x
  simp [mem_map_equiv, MulOpposite.coe_opLinearEquiv_symm]

end Map

end Submodule

namespace Subalgebra

variable {R F E : Type*} [CommRing R] [CommRing F] [Ring E] [Algebra R F] [Algebra F E]
  [Algebra R E] [IsScalarTower R F E]

/-- **Orders are principal lattices.** A subalgebra which is a full lattice, for instance an
order, is a principal lattice: `Λ = O_l(Λ) 1`. -/
theorem isPrincipalLattice_toSubmodule (Λ : Subalgebra R E) [(toSubmodule Λ).IsFullLattice F] :
    (toSubmodule Λ).IsPrincipalLattice F :=
  ⟨inferInstance, 1, by rw [leftOrder_toSubmodule, Units.val_one, ← Submodule.one_eq_span,
    mul_one]⟩

end Subalgebra
