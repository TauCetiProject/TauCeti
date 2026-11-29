/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.Algebra.Module.Quotient
public import TauCeti.Topology.Algebra.Module.Submodule
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Schur complements of block operators

A continuous linear map `M : E₁ × E₂ → F₁ × F₂` is a `2 × 2` block operator

`M (x₁, x₂) = (A x₁ + B x₂, C x₁ + D x₂)`,

written `((A.coprod B).prod (C.coprod D))`. When the block `A : E₁ ≃L[R] F₁` is invertible, the
equation `M x = y` can be solved for `x₁ = A⁻¹ (y₁ - B x₂)`, and what remains is an equation for
`x₂` alone, governed by the **Schur complement** `S = D - C A⁻¹ B : E₂ → F₂`
(`ContinuousLinearMap.schurComplement`):

`S x₂ = y₂ - C A⁻¹ y₁`

(`ContinuousLinearEquiv.coprod_prod_coprod_apply_eq_iff`). This is the reduction used when an
operator splits into a *fast* part, inverted directly, and a *slow* part, whose analysis is the
analysis of the Schur complement: Lyapunov–Schmidt reductions and the adiabatic limits of gauge
theory (for instance the reduction of the linearized Seiberg–Witten operator near a concentrating
vortex to an operator on the normal bundle of the limiting curve) all take this form.

Explicitly, `M` has the LDU factorization

`M = (1 0; C A⁻¹ 1) ∘ (A ⊕ S) ∘ (1 A⁻¹ B; 0 1)`

(`ContinuousLinearEquiv.coprod_prod_coprod_eq_comp` and the unitriangular shear form
`ContinuousLinearEquiv.coprod_prod_coprod_eq_schurLowerEquiv_comp_prodMap_comp_schurUpperEquiv`),
in which the outer factors are continuous linear equivalences. Consequently every invertibility
property of `M` is the corresponding property of `S`:

* `x` lies in the kernel of `M` exactly when `x₂` lies in the kernel of `S` and
  `x₁ = -A⁻¹ B x₂` (`ContinuousLinearEquiv.mem_ker_coprod_prod_coprod_iff`), giving a continuous
  linear equivalence `M.ker ≃L[R] S.ker` (`ContinuousLinearEquiv.kerCoprodProdCoprodEquiv`);
* `y` lies in the range of `M` exactly when `y₂ - C A⁻¹ y₁` lies in the range of `S`
  (`ContinuousLinearEquiv.mem_range_coprod_prod_coprod_iff`), giving a continuous linear
  equivalence `(F₁ × F₂) ⧸ M.range ≃L[R] F₂ ⧸ S.range`
  (`ContinuousLinearEquiv.cokerCoprodProdCoprodEquiv`);
* `M` is injective, surjective, or invertible exactly when `S` is
  (`ContinuousLinearEquiv.injective_coprod_prod_coprod_iff`,
  `ContinuousLinearEquiv.surjective_coprod_prod_coprod_iff`,
  `ContinuousLinearEquiv.isInvertible_coprod_prod_coprod_iff`).

Two Schur complements differ by an explicit expression in the differences of their blocks
(`ContinuousLinearEquiv.schurComplement_sub_schurComplement`), with the difference of the inverses
`A⁻¹ - A'⁻¹ = A'⁻¹ (A' - A) A⁻¹` written out. This is what controls the Schur complement of a
family of block operators by the variation of its blocks.

The Fredholm property and the index are transferred in
`TauCeti.Analysis.Fredholm.SchurComplement`, and quantitative bounds in
`TauCeti.Analysis.Normed.Operator.SchurComplement`.

This is the operator form of the matrix identity `Matrix.fromBlocks_eq_of_invertible₁₁`.

## References

* F. Zhang (ed.), *The Schur Complement and Its Applications*, Numerical Methods and
  Algorithms 4, Springer, 2005, Chapter 1.
-/

public section

open ContinuousLinearMap

namespace ContinuousLinearMap

section SchurComplement

variable {R E₁ E₂ F₁ F₂ : Type*} [Ring R]
  [TopologicalSpace E₁] [AddCommGroup E₁] [Module R E₁]
  [TopologicalSpace E₂] [AddCommGroup E₂] [Module R E₂]
  [TopologicalSpace F₁] [AddCommGroup F₁] [Module R F₁]
  [TopologicalSpace F₂] [AddCommGroup F₂] [Module R F₂] [IsTopologicalAddGroup F₂]

variable (A : E₁ →L[R] F₁) (B : E₂ →L[R] F₁) (C : E₁ →L[R] F₂) (D : E₂ →L[R] F₂)

/-- The **Schur complement** `D - C A⁻¹ B : E₂ → F₂` of the block `A` in the block operator
`(A B; C D) : E₁ × E₂ → F₁ × F₂`, using `ContinuousLinearMap.inverse` (which is `0` when `A` is
not invertible). -/
noncomputable def schurComplement : E₂ →L[R] F₂ :=
  D - C ∘L A.inverse ∘L B

/-- Defining formula for `ContinuousLinearMap.schurComplement`. -/
theorem schurComplement_def :
    A.schurComplement B C D = D - C ∘L A.inverse ∘L B :=
  (rfl)

/-- Pointwise formula for `ContinuousLinearMap.schurComplement`. -/
@[simp]
theorem schurComplement_apply (x : E₂) :
    A.schurComplement B C D x = D x - C (A.inverse (B x)) :=
  (rfl)

/-- The lower unitriangular shear equivalence `(y₁, y₂) ↦ (y₁, y₂ + C (A.inverse y₁))` used in
block row-elimination for the Schur complement. -/
noncomputable def schurLowerEquiv (A : E₁ →L[R] F₁) (C : E₁ →L[R] F₂) :
    (F₁ × F₂) ≃L[R] (F₁ × F₂) :=
  (ContinuousLinearEquiv.refl R F₁).skewProd (.refl R F₂) (C ∘L A.inverse)

/-- Pointwise formula for `ContinuousLinearMap.schurLowerEquiv`. -/
@[simp]
theorem schurLowerEquiv_apply (A : E₁ →L[R] F₁) (C : E₁ →L[R] F₂) (y : F₁ × F₂) :
    A.schurLowerEquiv C y = (y.1, y.2 + C (A.inverse y.1)) :=
  (rfl)

/-- Pointwise formula for `(ContinuousLinearMap.schurLowerEquiv).symm`. -/
@[simp]
theorem schurLowerEquiv_symm_apply (A : E₁ →L[R] F₁) (C : E₁ →L[R] F₂) (y : F₁ × F₂) :
    (A.schurLowerEquiv C).symm y = (y.1, y.2 - C (A.inverse y.1)) :=
  (rfl)

/-- When the bottom-left block vanishes, `schurLowerEquiv` is the identity equivalence. -/
@[simp]
theorem schurLowerEquiv_zero_right (A : E₁ →L[R] F₁) :
    A.schurLowerEquiv (0 : E₁ →L[R] F₂) = .refl R (F₁ × F₂) := by
  ext y <;> simp

section UpperShear

variable [IsTopologicalAddGroup E₁]

omit [IsTopologicalAddGroup F₂] in
/-- The upper unitriangular shear equivalence `(x₁, x₂) ↦ (x₁ + A.inverse (B x₂), x₂)` used in
block column-elimination for the Schur complement. -/
noncomputable def schurUpperEquiv (A : E₁ →L[R] F₁) (B : E₂ →L[R] F₁) :
    (E₁ × E₂) ≃L[R] (E₁ × E₂) :=
  ((ContinuousLinearEquiv.prodComm R E₁ E₂).trans
    ((ContinuousLinearEquiv.refl R E₂).skewProd (.refl R E₁) (A.inverse ∘L B))).trans
    (.prodComm R E₂ E₁)

omit [IsTopologicalAddGroup F₂] in
/-- Pointwise formula for `ContinuousLinearMap.schurUpperEquiv`. -/
@[simp]
theorem schurUpperEquiv_apply (A : E₁ →L[R] F₁) (B : E₂ →L[R] F₁) (x : E₁ × E₂) :
    A.schurUpperEquiv B x = (x.1 + A.inverse (B x.2), x.2) :=
  (rfl)

omit [IsTopologicalAddGroup F₂] in
/-- Pointwise formula for `(ContinuousLinearMap.schurUpperEquiv).symm`. -/
@[simp]
theorem schurUpperEquiv_symm_apply (A : E₁ →L[R] F₁) (B : E₂ →L[R] F₁) (x : E₁ × E₂) :
    (A.schurUpperEquiv B).symm x = (x.1 - A.inverse (B x.2), x.2) :=
  (rfl)

omit [IsTopologicalAddGroup F₂] in
/-- When the top-right block vanishes, `schurUpperEquiv` is the identity equivalence. -/
@[simp]
theorem schurUpperEquiv_zero_right (A : E₁ →L[R] F₁) :
    A.schurUpperEquiv (0 : E₂ →L[R] F₁) = .refl R (E₁ × E₂) := by
  ext x <;> simp

end UpperShear

end SchurComplement

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {R E₁ E₂ F₁ F₂ : Type*} [Ring R]
  [TopologicalSpace E₁] [AddCommGroup E₁] [Module R E₁]
  [TopologicalSpace E₂] [AddCommGroup E₂] [Module R E₂]
  [TopologicalSpace F₁] [AddCommGroup F₁] [Module R F₁]
  [TopologicalSpace F₂] [AddCommGroup F₂] [Module R F₂] [IsTopologicalAddGroup F₂]

variable (A : E₁ ≃L[R] F₁) (B : E₂ →L[R] F₁) (C : E₁ →L[R] F₂) (D : E₂ →L[R] F₂)

variable [ContinuousAdd F₁]

/-- **Solving a block system.** With `A` invertible, `M (x₁, x₂) = (y₁, y₂)` determines
`x₁ = A⁻¹ (y₁ - B x₂)`, and `x₂` solves the equation `S x₂ = y₂ - C A⁻¹ y₁` of the Schur
complement `S = D - C A⁻¹ B`. -/
theorem coprod_prod_coprod_apply_eq_iff {x : E₁ × E₂} {y : F₁ × F₂} :
    ((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) x = y ↔
      x.1 = A.symm (y.1 - B x.2) ∧
        ((A : E₁ →L[R] F₁).schurComplement B C D) x.2 = y.2 - C (A.symm y.1) := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  simp only [ContinuousLinearMap.prod_apply, coprod_apply, coe_coe, Prod.mk.injEq,
    schurComplement_apply, inverse_equiv]
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [A.symm.map_add, symm_apply_apply, C.map_add]
    abel
  · rintro ⟨rfl, h⟩
    refine ⟨by simp, ?_⟩
    rw [sub_eq_iff_eq_add.mp h.symm, A.symm.map_sub, C.map_sub]
    abel

/-- A point lies in the kernel of a block operator with invertible upper left block `A` exactly
when its second component `x₂` lies in the kernel of the Schur complement `D - C A⁻¹ B` and its
first component is `-A⁻¹ B x₂`. -/
theorem mem_ker_coprod_prod_coprod_iff {x : E₁ × E₂} :
    x ∈ (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).ker ↔
      x.1 = -A.symm (B x.2) ∧ x.2 ∈ ((A : E₁ →L[R] F₁).schurComplement B C D).ker := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  exact (coprod_prod_coprod_apply_eq_iff A B C D (y := 0)).trans (by simp)

/-- A block operator with invertible upper left block `A` is injective exactly when its Schur
complement `D - C A⁻¹ B` is. -/
theorem injective_coprod_prod_coprod_iff :
    Function.Injective (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)) ↔
      Function.Injective ((A : E₁ →L[R] F₁).schurComplement B C D) := by
  simp only [injective_iff_map_eq_zero]
  constructor
  · intro h z hz
    have hx := h (-A.symm (B z), z) ((mem_ker_coprod_prod_coprod_iff A B C D).2 ⟨rfl, hz⟩)
    exact congrArg Prod.snd hx
  · intro h x hx
    obtain ⟨h₁, h₂⟩ := (mem_ker_coprod_prod_coprod_iff A B C D).1 hx
    have hx₂ : x.2 = 0 := h _ h₂
    exact Prod.ext (by simp [h₁, hx₂]) hx₂

/-- A point `y` lies in the range of a block operator with invertible upper left block `A`
exactly when `y₂ - C A⁻¹ y₁` lies in the range of its Schur complement `D - C A⁻¹ B`. -/
theorem mem_range_coprod_prod_coprod_iff {y : F₁ × F₂} :
    y ∈ (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).range ↔
      y.2 - C (A.symm y.1) ∈ ((A : E₁ →L[R] F₁).schurComplement B C D).range := by
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.2, ((coprod_prod_coprod_apply_eq_iff A B C D).1 hx).2⟩
  · rintro ⟨x₂, hx₂⟩
    exact ⟨(A.symm (y.1 - B x₂), x₂), (coprod_prod_coprod_apply_eq_iff A B C D).2 ⟨rfl, hx₂⟩⟩

/-- A block operator with invertible upper left block `A` is surjective exactly when its Schur
complement `D - C A⁻¹ B` is. -/
theorem surjective_coprod_prod_coprod_iff :
    Function.Surjective (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)) ↔
      Function.Surjective ((A : E₁ →L[R] F₁).schurComplement B C D) := by
  constructor
  · intro h z
    obtain ⟨x₂, hx₂⟩ := (mem_range_coprod_prod_coprod_iff A B C D (y := (0, z))).1 (h _)
    exact ⟨x₂, by simpa using hx₂⟩
  · intro h y
    exact (mem_range_coprod_prod_coprod_iff A B C D).2 (h _)

/-- **Cokernel reduction for a block operator.** The row-elimination equivalence `schurLowerEquiv`
induces a continuous linear equivalence between the cokernel of a block operator with invertible
upper left block `A` and the cokernel of its Schur complement `D - C A⁻¹ B`. -/
noncomputable def cokerCoprodProdCoprodEquiv :
    ((F₁ × F₂) ⧸ (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).range) ≃L[R]
      (F₂ ⧸ ((A : E₁ →L[R] F₁).schurComplement B C D).range) :=
  let M := ((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)
  let S := (A : E₁ →L[R] F₁).schurComplement B C D
  let L := (A : E₁ →L[R] F₁).schurLowerEquiv C
  have hrange : M.range.map L.symm.toLinearMap = (A : E₁ →L[R] F₁).range.prod S.range := by
    ext y
    have htop : (A : E₁ →L[R] F₁).range = ⊤ := LinearMap.range_eq_top.mpr A.surjective
    simp only [Submodule.mem_map, Submodule.mem_prod, htop, Submodule.mem_top, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [L, S] using (mem_range_coprod_prod_coprod_iff A B C D).mp hz
    · intro hy
      refine ⟨L y, (mem_range_coprod_prod_coprod_iff A B C D).mpr ?_, L.symm_apply_apply y⟩
      simpa [L, S] using hy
  have htop : (A : E₁ →L[R] F₁).range = ⊤ := LinearMap.range_eq_top.mpr A.surjective
  haveI : Subsingleton (F₁ ⧸ (A : E₁ →L[R] F₁).range) := by
    rw [htop]
    infer_instance
  letI : Unique (F₁ ⧸ (A : E₁ →L[R] F₁).range) := uniqueOfSubsingleton 0
  (L.symm.quotientEquiv M.range ((A : E₁ →L[R] F₁).range.prod S.range) hrange).trans
    (((A : E₁ →L[R] F₁).range.quotientProdContEquiv S.range).trans
      (ContinuousLinearEquiv.uniqueProd R (F₂ ⧸ S.range) (F₁ ⧸ (A : E₁ →L[R] F₁).range)))

/-- On a quotient representative `y : F₁ × F₂`, `cokerCoprodProdCoprodEquiv` takes the class of
`y.2 - C (A.symm y.1)`. -/
theorem cokerCoprodProdCoprodEquiv_apply_mk (y : F₁ × F₂) :
    cokerCoprodProdCoprodEquiv A B C D (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (y.2 - C (A.symm y.1)) := by
  rw [cokerCoprodProdCoprodEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.quotientEquiv_mk,
    ContinuousLinearMap.schurLowerEquiv_symm_apply, ContinuousLinearMap.inverse_equiv,
    Submodule.quotientProdContEquiv_apply_mk, ContinuousLinearEquiv.uniqueProd_apply]
  simp only [ContinuousLinearEquiv.coe_coe]

/-- `(cokerCoprodProdCoprodEquiv A B C D).symm` sends the class of `y₀ : F₂` to the class of
`(0, y₀)`. -/
theorem cokerCoprodProdCoprodEquiv_symm_apply_mk (y₀ : F₂) :
    (cokerCoprodProdCoprodEquiv A B C D).symm (Submodule.Quotient.mk y₀) =
      Submodule.Quotient.mk (0, y₀) := by
  rw [cokerCoprodProdCoprodEquiv, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.uniqueProd_symm_apply]
  have htop : (A : E₁ →L[R] F₁).range = ⊤ := LinearMap.range_eq_top.mpr A.surjective
  have : Subsingleton (F₁ ⧸ (A : E₁ →L[R] F₁).range) := by
    rw [htop]
    infer_instance
  have hdef : ∀ z : F₁ ⧸ (A : E₁ →L[R] F₁).range,
      (z, Submodule.Quotient.mk (p := ((A : E₁ →L[R] F₁).schurComplement B C D).range) y₀) =
        (Submodule.Quotient.mk 0,
          Submodule.Quotient.mk (p := ((A : E₁ →L[R] F₁).schurComplement B C D).range) y₀) :=
    fun z ↦ congrArg (·, _) (Subsingleton.elim _ _)
  rw [hdef, Submodule.quotientProdContEquiv_symm_apply_mk,
    ContinuousLinearEquiv.symm_apply_eq, ContinuousLinearEquiv.quotientEquiv_mk,
    ContinuousLinearMap.schurLowerEquiv_symm_apply]
  simp [ContinuousLinearMap.inverse_equiv]

section KernelEquiv

variable [IsTopologicalAddGroup E₁]

/-- **Kernel reduction for a block operator.** The column-elimination equivalence `schurUpperEquiv`
induces a continuous linear equivalence between the kernel of a block operator with invertible upper
left block `A` and the kernel of its Schur complement `D - C A⁻¹ B`. -/
noncomputable def kerCoprodProdCoprodEquiv :
    (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).ker ≃L[R]
      ((A : E₁ →L[R] F₁).schurComplement B C D).ker :=
  let M := ((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)
  let S := (A : E₁ →L[R] F₁).schurComplement B C D
  let U := (A : E₁ →L[R] F₁).schurUpperEquiv B
  have hker : M.ker.map (U : (E₁ × E₂) →ₗ[R] E₁ × E₂) = (A : E₁ →L[R] F₁).ker.prod S.ker := by
    ext x
    have hbot : (A : E₁ →L[R] F₁).ker = ⊥ := LinearMap.ker_eq_bot.mpr A.injective
    simp only [Submodule.mem_map, Submodule.mem_prod, hbot, Submodule.mem_bot]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz₁, hz₂⟩ := (mem_ker_coprod_prod_coprod_iff A B C D).mp hz
      refine ⟨?_, ?_⟩
      · simp [U, hz₁]
      · simpa [U, S] using hz₂
    · rintro ⟨hx₁, hx₂⟩
      refine ⟨U.symm x, (mem_ker_coprod_prod_coprod_iff A B C D).mpr ?_, U.apply_symm_apply x⟩
      refine ⟨?_, ?_⟩
      · simp [U, hx₁]
      · simpa [U, S] using hx₂
  have hbot : (A : E₁ →L[R] F₁).ker = ⊥ := LinearMap.ker_eq_bot.mpr A.injective
  haveI : Subsingleton (A : E₁ →L[R] F₁).ker := by
    rw [hbot]
    infer_instance
  letI : Unique (A : E₁ →L[R] F₁).ker := uniqueOfSubsingleton 0
  (U.ofSubmodules M.ker ((A : E₁ →L[R] F₁).ker.prod S.ker) hker).trans
    (((A : E₁ →L[R] F₁).ker.prodContEquiv S.ker).trans
      (ContinuousLinearEquiv.uniqueProd R S.ker (A : E₁ →L[R] F₁).ker))

/-- `kerCoprodProdCoprodEquiv` projects a kernel vector to its second component. -/
theorem coe_kerCoprodProdCoprodEquiv_apply
    (x : (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).ker) :
    (kerCoprodProdCoprodEquiv A B C D x : E₂) = (x : E₁ × E₂).2 := by
  rw [kerCoprodProdCoprodEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.uniqueProd_apply,
    Submodule.coe_prodContEquiv_apply_snd, ContinuousLinearEquiv.ofSubmodules_apply,
    ContinuousLinearMap.schurUpperEquiv_apply]

/-- `(kerCoprodProdCoprodEquiv A B C D).symm` lifts `k` in the Schur kernel to
`(-A.symm (B k), k)`. -/
theorem coe_kerCoprodProdCoprodEquiv_symm_apply
    (k : ((A : E₁ →L[R] F₁).schurComplement B C D).ker) :
    ((kerCoprodProdCoprodEquiv A B C D).symm k : E₁ × E₂) = (-A.symm (B k), (k : E₂)) := by
  rw [kerCoprodProdCoprodEquiv, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.uniqueProd_symm_apply]
  have hbot : (A : E₁ →L[R] F₁).ker = ⊥ := LinearMap.ker_eq_bot.mpr A.injective
  have : Subsingleton (A : E₁ →L[R] F₁).ker := by
    rw [hbot]
    infer_instance
  have hdef : ∀ z : (A : E₁ →L[R] F₁).ker, (z : E₁) = 0 :=
    fun z ↦ congrArg Subtype.val (Subsingleton.elim _ 0)
  rw [ContinuousLinearEquiv.ofSubmodules_symm_apply, Submodule.coe_prodContEquiv_symm_apply,
    ContinuousLinearMap.schurUpperEquiv_symm_apply, ContinuousLinearMap.inverse_equiv]
  simp only [hdef, zero_sub, ContinuousLinearEquiv.coe_coe]

end KernelEquiv

section Factorization

section ContinuousAdd

variable [ContinuousAdd E₁]

/-- **LDU factorization** of a block operator whose upper left block `A` is invertible: it is
the composite of a lower unitriangular operator, the block-diagonal operator `A ⊕ S` with the
Schur complement `S = D - C A⁻¹ B`, and an upper unitriangular operator. -/
theorem coprod_prod_coprod_eq_comp :
    ((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) =
      ((ContinuousLinearMap.fst R F₁ F₂).prod
          ((C ∘L (A.symm : F₁ →L[R] E₁)).coprod (.id R F₂))) ∘L
        ((A : E₁ →L[R] F₁).prodMap ((A : E₁ →L[R] F₁).schurComplement B C D)) ∘L
          (((ContinuousLinearMap.id R E₁).coprod ((A.symm : F₁ →L[R] E₁) ∘L B)).prod
            (ContinuousLinearMap.snd R E₁ E₂)) := by
  ext x <;> simp [inverse_equiv]

end ContinuousAdd

variable [IsTopologicalAddGroup E₁]

/-- Explicit LDU factorization of a block operator with invertible upper left block `A` using
the named unitriangular shear equivalences `ContinuousLinearMap.schurLowerEquiv` and
`ContinuousLinearMap.schurUpperEquiv`. -/
theorem coprod_prod_coprod_eq_schurLowerEquiv_comp_prodMap_comp_schurUpperEquiv :
    ((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) =
      ((A : E₁ →L[R] F₁).schurLowerEquiv C : (F₁ × F₂) →L[R] F₁ × F₂) ∘L
        ((A : E₁ →L[R] F₁).prodMap ((A : E₁ →L[R] F₁).schurComplement B C D)) ∘L
          ((A : E₁ →L[R] F₁).schurUpperEquiv B : (E₁ × E₂) →L[R] E₁ × E₂) := by
  have hL :
      ((ContinuousLinearMap.fst R F₁ F₂).prod
          ((C ∘L (A.symm : F₁ →L[R] E₁)).coprod (.id R F₂))) =
        ((A : E₁ →L[R] F₁).schurLowerEquiv C : (F₁ × F₂) →L[R] F₁ × F₂) := by
    ext y <;> simp [schurLowerEquiv_apply, inverse_equiv, add_comm]
  have hU :
      (((ContinuousLinearMap.id R E₁).coprod ((A.symm : F₁ →L[R] E₁) ∘L B)).prod
          (ContinuousLinearMap.snd R E₁ E₂)) =
        ((A : E₁ →L[R] F₁).schurUpperEquiv B : (E₁ × E₂) →L[R] E₁ × E₂) := by
    ext x <;> simp [schurUpperEquiv_apply, inverse_equiv]
  rw [coprod_prod_coprod_eq_comp A B C D, hL, hU]

/-- A block operator with invertible upper left block `A` is invertible exactly when its Schur
complement `D - C A⁻¹ B` is. -/
theorem isInvertible_coprod_prod_coprod_iff :
    (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).IsInvertible ↔
      ((A : E₁ →L[R] F₁).schurComplement B C D).IsInvertible := by
  rw [coprod_prod_coprod_eq_schurLowerEquiv_comp_prodMap_comp_schurUpperEquiv,
    isInvertible_equiv_comp, isInvertible_comp_equiv, isInvertible_prodMap_iff]
  simp

end Factorization

section Difference

variable [IsTopologicalAddGroup F₁]

omit [ContinuousAdd F₁] in
/-- **The difference of two Schur complements.** For block operators `(A B; C D)` and
`(A' B'; C' D')` with invertible upper left blocks,

`(D - C A⁻¹ B) - (D' - C' A'⁻¹ B') =
  (D - D') - (C - C') A⁻¹ B + C' A'⁻¹ (A - A') A⁻¹ B - C' A'⁻¹ (B - B')`.

Each term on the right contains one difference of blocks, so the Schur complement varies with the
blocks as long as the inverse `A⁻¹` stays bounded. -/
theorem schurComplement_sub_schurComplement (A' : E₁ ≃L[R] F₁) (B' : E₂ →L[R] F₁)
    (C' : E₁ →L[R] F₂) (D' : E₂ →L[R] F₂) :
    (A : E₁ →L[R] F₁).schurComplement B C D - (A' : E₁ →L[R] F₁).schurComplement B' C' D' =
      D - D' - (C - C') ∘L (A.symm : F₁ →L[R] E₁) ∘L B +
        C' ∘L (A'.symm : F₁ →L[R] E₁) ∘L ((A : E₁ →L[R] F₁) - (A' : E₁ →L[R] F₁)) ∘L
          (A.symm : F₁ →L[R] E₁) ∘L B -
        C' ∘L (A'.symm : F₁ →L[R] E₁) ∘L (B - B') := by
  ext x
  simp only [sub_apply, add_apply, comp_apply, schurComplement_apply, inverse_equiv, coe_coe,
    map_sub, apply_symm_apply, symm_apply_apply]
  rw [C'.map_sub, C'.map_sub]
  abel

end Difference

end ContinuousLinearEquiv
