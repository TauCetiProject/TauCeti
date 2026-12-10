/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Shear
import Mathlib.Tactic.Abel

/-!
# Schur complements of block operators

A continuous linear map `M : E₁ × E₂ → F₁ × F₂` is a `2 × 2` block operator

`M (x₁, x₂) = (A x₁ + B x₂, C x₁ + D x₂)`,

written `((A.coprod B).prod (C.coprod D))`. When the block `A : E₁ ≃L[R] F₁` is invertible, the
equation `M x = y` can be solved for `x₁ = A⁻¹ (y₁ - B x₂)`, and what remains is an equation for
`x₂` alone, governed by the **Schur complement** `S = D - C A⁻¹ B : E₂ → F₂`
(`ContinuousLinearEquiv.schurComplement`):

`S x₂ = y₂ - C A⁻¹ y₁`

(`ContinuousLinearEquiv.coprod_prod_coprod_apply_eq_iff`). This is the reduction used when an
operator splits into a *fast* part, inverted directly, and a *slow* part, whose analysis is the
analysis of the Schur complement: Lyapunov–Schmidt reductions and the adiabatic limits of gauge
theory (for instance the reduction of the linearized Seiberg–Witten operator near a concentrating
vortex to an operator on the normal bundle of the limiting curve) all take this form.

Explicitly, `M` has the LDU factorization

`M = (1 0; C A⁻¹ 1) ∘ (A ⊕ S) ∘ (1 A⁻¹ B; 0 1)`

(`ContinuousLinearEquiv.coprod_prod_coprod_eq_comp`), in which the outer factors are the
continuous linear equivalences `L = ContinuousLinearEquiv.skewProd` of `C A⁻¹` and
`U = ContinuousLinearMap.shearEquiv` of `A⁻¹ B`, so that `M ∘ U⁻¹ = L ∘ (A ⊕ S)`
(`ContinuousLinearEquiv.coprod_prod_coprod_comp_shearEquiv_symm`). Consequently every
invertibility property of `M` is the corresponding property of `S`:

* `x` lies in the kernel of `M` exactly when `x₂` lies in the kernel of `S` and
  `x₁ = -A⁻¹ B x₂` (`ContinuousLinearEquiv.mem_ker_coprod_prod_coprod_iff`);
* `y` lies in the range of `M` exactly when `y₂ - C A⁻¹ y₁` lies in the range of `S`
  (`ContinuousLinearEquiv.mem_range_coprod_prod_coprod_iff`);
* `M` is injective, surjective, bijective, or invertible exactly when `S` is
  (`ContinuousLinearEquiv.injective_coprod_prod_coprod_iff`,
  `ContinuousLinearEquiv.surjective_coprod_prod_coprod_iff`,
  `ContinuousLinearEquiv.bijective_coprod_prod_coprod_iff`,
  `ContinuousLinearEquiv.isInvertible_coprod_prod_coprod_iff`).

In particular the kernel of `M` is that of `S`, through `x ↦ x₂`
(`ContinuousLinearEquiv.kerCoprodProdCoprodEquiv`), and the cokernel of `M` is that of `S`, through
`[y] ↦ [y₂ - C A⁻¹ y₁]` (`ContinuousLinearEquiv.cokerCoprodProdCoprodEquiv`). The determinant lines
of `M` and `S` are compared through these in
`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SchurComplement.DetLine`.

Two Schur complements differ by an explicit expression in the differences of their blocks
(`ContinuousLinearEquiv.schurComplement_sub_schurComplement`), with the difference of the inverses
`A⁻¹ - A'⁻¹ = A'⁻¹ (A' - A) A⁻¹` written out. This is what controls the Schur complement of a
family of block operators by the variation of its blocks.

The Fredholm property and the index are transferred in
`TauCeti.Analysis.Fredholm.SchurComplement`, and quantitative bounds in
`TauCeti.Analysis.Normed.Operator.SchurComplement`.

**Split operators.** An operator `T : P × E →L[R] F` on slow parameters `p ∈ P` and fast variables
`x ∈ E`, whose target is split by `Π_f : F →L[R] Y` and `Π_s : F →L[R] W` with invertible fast block
`Π_f ∘ T ∘ inr = A`, is such a block operator: with the fast variables first and read through
`y ↦ (Π_f y, Π_s y)`, it is `(A B; C D)` with `B = Π_f ∘ T ∘ inl`, `C = Π_s ∘ T ∘ inr` and
`D = Π_s ∘ T ∘ inl` (`ContinuousLinearMap.coprod_prod_coprod_eq_prod_comp_comp_prodComm`). So `T`
is invertible, injective or surjective exactly when its Schur complement is, when the splitting is
invertible, injective or bijective respectively
(`ContinuousLinearMap.isInvertible_iff_isInvertible_schurComplement`,
`ContinuousLinearMap.injective_iff_injective_schurComplement`,
`ContinuousLinearMap.surjective_iff_surjective_schurComplement`). For the linearization `T` of a
nonlinear map at a point of a fast graph, this Schur complement is the derivative of the reduced
section (`TauCeti.Analysis.Calculus.LyapunovSchmidt`).

This is the operator form of the matrix identity `Matrix.fromBlocks_eq_of_invertible₁₁`.

## References

* F. Zhang (ed.), *The Schur Complement and Its Applications*, Numerical Methods and
  Algorithms 4, Springer, 2005, Chapter 1.
-/

public section

open ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {R E₁ E₂ F₁ F₂ : Type*} [Ring R]
  [TopologicalSpace E₁] [AddCommGroup E₁] [Module R E₁]
  [TopologicalSpace E₂] [AddCommGroup E₂] [Module R E₂]
  [TopologicalSpace F₁] [AddCommGroup F₁] [Module R F₁]
  [TopologicalSpace F₂] [AddCommGroup F₂] [Module R F₂] [IsTopologicalAddGroup F₂]

variable (A : E₁ ≃L[R] F₁) (B : E₂ →L[R] F₁) (C : E₁ →L[R] F₂) (D : E₂ →L[R] F₂)

/-- The **Schur complement** `D - C A⁻¹ B : E₂ → F₂` of the invertible block `A` in the block
operator `(A B; C D) : E₁ × E₂ → F₁ × F₂`. -/
def schurComplement : E₂ →L[R] F₂ :=
  D - C ∘L (A.symm : F₁ →L[R] E₁) ∘L B

theorem schurComplement_def :
    A.schurComplement B C D = D - C ∘L (A.symm : F₁ →L[R] E₁) ∘L B :=
  (rfl)

@[simp]
theorem schurComplement_apply (x : E₂) :
    A.schurComplement B C D x = D x - C (A.symm (B x)) :=
  (rfl)

/-- The Schur complement written with the inverse `ContinuousLinearMap.inverse` of the block `A`
viewed as a continuous linear map. This is the form taken by the Schur complement of a family of
block operators whose upper left block is invertible at the points of interest. -/
theorem schurComplement_eq_sub_comp_inverse :
    A.schurComplement B C D = D - C ∘L (A : E₁ →L[R] F₁).inverse ∘L B := by
  rw [inverse_equiv, schurComplement_def]

variable [ContinuousAdd F₁]

/-- **Solving a block system.** With `A` invertible, `M (x₁, x₂) = (y₁, y₂)` determines
`x₁ = A⁻¹ (y₁ - B x₂)`, and `x₂` solves the equation `S x₂ = y₂ - C A⁻¹ y₁` of the Schur
complement `S = D - C A⁻¹ B`. -/
theorem coprod_prod_coprod_apply_eq_iff {x : E₁ × E₂} {y : F₁ × F₂} :
    ((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) x = y ↔
      x.1 = A.symm (y.1 - B x.2) ∧
        (A.schurComplement B C D) x.2 = y.2 - C (A.symm y.1) := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  simp only [ContinuousLinearMap.prod_apply, coprod_apply, coe_coe, Prod.mk.injEq,
    schurComplement_apply]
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
      x.1 = -A.symm (B x.2) ∧ x.2 ∈ (A.schurComplement B C D).ker := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  exact (coprod_prod_coprod_apply_eq_iff A B C D (y := 0)).trans (by simp)

/-- A block operator with invertible upper left block `A` is injective exactly when its Schur
complement `D - C A⁻¹ B` is. -/
theorem injective_coprod_prod_coprod_iff :
    Function.Injective (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)) ↔
      Function.Injective (A.schurComplement B C D) := by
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
      y.2 - C (A.symm y.1) ∈ (A.schurComplement B C D).range := by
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
      Function.Surjective (A.schurComplement B C D) := by
  constructor
  · intro h z
    obtain ⟨x₂, hx₂⟩ := (mem_range_coprod_prod_coprod_iff A B C D (y := (0, z))).1 (h _)
    exact ⟨x₂, by simpa using hx₂⟩
  · intro h y
    exact (mem_range_coprod_prod_coprod_iff A B C D).2 (h _)

/-- A block operator with invertible upper left block `A` is bijective exactly when its Schur
complement `D - C A⁻¹ B` is. -/
theorem bijective_coprod_prod_coprod_iff :
    Function.Bijective (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)) ↔
      Function.Bijective (A.schurComplement B C D) :=
  and_congr (injective_coprod_prod_coprod_iff A B C D) (surjective_coprod_prod_coprod_iff A B C D)

/-- The kernel of a block operator with invertible upper left block `A` is the kernel of its Schur
complement `S = D - C A⁻¹ B`, through the second component `x ↦ x₂`, with inverse
`x₂ ↦ (-A⁻¹ B x₂, x₂)`. -/
def kerCoprodProdCoprodEquiv :
    (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).ker ≃ₗ[R] (A.schurComplement B C D).ker where
  toFun x := ⟨(x : E₁ × E₂).2, ((mem_ker_coprod_prod_coprod_iff A B C D).1 x.property).2⟩
  invFun z := ⟨(-A.symm (B z), z), (mem_ker_coprod_prod_coprod_iff A B C D).2 ⟨rfl, z.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (Prod.ext
    ((mem_ker_coprod_prod_coprod_iff A B C D).1 x.property).1.symm rfl)
  right_inv _ := rfl

theorem coe_kerCoprodProdCoprodEquiv_apply
    (x : (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).ker) :
    (A.kerCoprodProdCoprodEquiv B C D x : E₂) = (x : E₁ × E₂).2 :=
  (rfl)

theorem coe_kerCoprodProdCoprodEquiv_symm_apply (z : (A.schurComplement B C D).ker) :
    ((A.kerCoprodProdCoprodEquiv B C D).symm z : E₁ × E₂) = (-A.symm (B z), (z : E₂)) :=
  (rfl)

/-- The cokernel of a block operator with invertible upper left block `A` is the cokernel of its
Schur complement `S = D - C A⁻¹ B`, through `[y] ↦ [y₂ - C A⁻¹ y₁]`, with inverse
`[y₂] ↦ [(0, y₂)]`. -/
def cokerCoprodProdCoprodEquiv :
    ((F₁ × F₂) ⧸ (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).range) ≃ₗ[R]
      F₂ ⧸ (A.schurComplement B C D).range :=
  .ofLinearMap
    (Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ
      (LinearMap.snd R F₁ F₂ -
        (C : E₁ →ₗ[R] F₂) ∘ₗ (A.symm : F₁ →ₗ[R] E₁) ∘ₗ LinearMap.fst R F₁ F₂))
      fun y hy ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact (mem_range_coprod_prod_coprod_iff A B C D).1 hy)
    (Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ LinearMap.inr R F₁ F₂) fun z hz ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.inr_apply, mem_range_coprod_prod_coprod_iff]
      simpa using hz)
    (Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]
      simp))
    (Submodule.linearMap_qext _ (LinearMap.ext fun y ↦ by
      refine (Submodule.Quotient.eq _).2 ((mem_range_coprod_prod_coprod_iff A B C D).2 ?_)
      simp))

theorem cokerCoprodProdCoprodEquiv_mk (y : F₁ × F₂) :
    A.cokerCoprodProdCoprodEquiv B C D (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (y.2 - C (A.symm y.1)) :=
  (rfl)

theorem cokerCoprodProdCoprodEquiv_symm_mk (z : F₂) :
    (A.cokerCoprodProdCoprodEquiv B C D).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (0, z) :=
  (rfl)

section Factorization

variable [ContinuousAdd E₂]

section ContinuousAdd

variable [ContinuousAdd E₁]

/-- **LDU factorization** of a block operator whose upper left block `A` is invertible: it is
the composite of a lower unitriangular operator, the block-diagonal operator `A ⊕ S` with the
Schur complement `S = D - C A⁻¹ B`, and an upper unitriangular operator. -/
theorem coprod_prod_coprod_eq_comp :
    ((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) =
      (((ContinuousLinearMap.id R F₁).coprod 0).prod
          ((C ∘L (A.symm : F₁ →L[R] E₁)).coprod (.id R F₂))) ∘L
        ((A : E₁ →L[R] F₁).prodMap (A.schurComplement B C D)) ∘L
          (((ContinuousLinearMap.id R E₁).coprod ((A.symm : F₁ →L[R] E₁) ∘L B)).prod
            ((0 : E₁ →L[R] E₂).coprod (.id R E₂))) := by
  ext x <;> simp

end ContinuousAdd

variable [IsTopologicalAddGroup E₁]

/-- The square `M ∘ U⁻¹ = L ∘ (A ⊕ S)` of the LDU factorization of the block operator
`M = (A B; C D)`, with the unitriangular factors `U`, the shear `(x₁, x₂) ↦ (x₁ + A⁻¹ B x₂, x₂)`,
and `L`, the skew product `(y₁, y₂) ↦ (y₁, y₂ + C A⁻¹ y₁)`, and the Schur complement
`S = D - C A⁻¹ B`. -/
theorem coprod_prod_coprod_comp_shearEquiv_symm :
    ((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) ∘L
        (((A.symm : F₁ →L[R] E₁) ∘L B).shearEquiv.symm : E₁ × E₂ →L[R] E₁ × E₂) =
      ((ContinuousLinearEquiv.refl R F₁).skewProd (.refl R F₂) (C ∘L (A.symm : F₁ →L[R] E₁)) :
          F₁ × F₂ →L[R] F₁ × F₂) ∘L
        (A : E₁ →L[R] F₁).prodMap (A.schurComplement B C D) := by
  rw [coprod_prod_coprod_eq_comp]
  ext x <;> simp

/-- The square `M ∘ U⁻¹ = L ∘ (A ⊕ S)` of
`ContinuousLinearEquiv.coprod_prod_coprod_comp_shearEquiv_symm`, for the underlying linear maps:
the form in which transport of determinant lines along squares (`LinearMap.detLineCongr`) is
stated. -/
-- Stated separately because applying `LinearMap.ext` to the continuous square in place gives a
-- proof whose type matches only after unfolding coercions, which breaks rewriting in the
-- statements that use it.
theorem coprod_prod_coprod_comp_shearEquiv_symm_toLinearMap :
    ((((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) : E₁ × E₂ →L[R] F₁ × F₂) :
        E₁ × E₂ →ₗ[R] F₁ × F₂) ∘ₗ
        (((A.symm : F₁ →L[R] E₁) ∘L B).shearEquiv.symm.toLinearEquiv.toLinearMap) =
      ((ContinuousLinearEquiv.refl R F₁).skewProd (.refl R F₂)
        (C ∘L (A.symm : F₁ →L[R] E₁))).toLinearEquiv.toLinearMap ∘ₗ
        ((A : E₁ →L[R] F₁) : E₁ →ₗ[R] F₁).prodMap
          ((A.schurComplement B C D : E₂ →L[R] F₂) : E₂ →ₗ[R] F₂) :=
  LinearMap.ext fun x ↦
    DFunLike.congr_fun (A.coprod_prod_coprod_comp_shearEquiv_symm B C D) x

/-- A block operator with invertible upper left block `A` is the block-diagonal operator `A ⊕ S`,
with the Schur complement `S = D - C A⁻¹ B`, up to continuous linear equivalences of its domain
and codomain: the unitriangular factors of
`ContinuousLinearEquiv.coprod_prod_coprod_comp_shearEquiv_symm`. -/
theorem exists_coprod_prod_coprod_eq_comp_prodMap_comp :
    ∃ (L : (F₁ × F₂) ≃L[R] F₁ × F₂) (U : (E₁ × E₂) ≃L[R] E₁ × E₂),
      ((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D) =
        (L : F₁ × F₂ →L[R] F₁ × F₂) ∘L
          ((A : E₁ →L[R] F₁).prodMap (A.schurComplement B C D)) ∘L
            (U : E₁ × E₂ →L[R] E₁ × E₂) := by
  refine ⟨(ContinuousLinearEquiv.refl R F₁).skewProd (.refl R F₂) (C ∘L (A.symm : F₁ →L[R] E₁)),
    ((A.symm : F₁ →L[R] E₁) ∘L B).shearEquiv, ?_⟩
  rw [← comp_assoc, ← coprod_prod_coprod_comp_shearEquiv_symm, comp_assoc,
    coe_symm_comp_coe, comp_id]

/-- A block operator with invertible upper left block `A` is invertible exactly when its Schur
complement `D - C A⁻¹ B` is. -/
theorem isInvertible_coprod_prod_coprod_iff :
    (((A : E₁ →L[R] F₁).coprod B).prod (C.coprod D)).IsInvertible ↔
      (A.schurComplement B C D).IsInvertible := by
  obtain ⟨L, U, h⟩ := exists_coprod_prod_coprod_eq_comp_prodMap_comp A B C D
  rw [h, isInvertible_equiv_comp, isInvertible_comp_equiv, isInvertible_prodMap_iff]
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
    A.schurComplement B C D - A'.schurComplement B' C' D' =
      D - D' - (C - C') ∘L (A.symm : F₁ →L[R] E₁) ∘L B +
        C' ∘L (A'.symm : F₁ →L[R] E₁) ∘L ((A : E₁ →L[R] F₁) - (A' : E₁ →L[R] F₁)) ∘L
          (A.symm : F₁ →L[R] E₁) ∘L B -
        C' ∘L (A'.symm : F₁ →L[R] E₁) ∘L (B - B') := by
  ext x
  simp only [sub_apply, add_apply, comp_apply, schurComplement_apply, coe_coe, map_sub,
    apply_symm_apply, symm_apply_apply]
  rw [C'.map_sub, C'.map_sub]
  abel

end Difference

end ContinuousLinearEquiv

namespace ContinuousLinearMap

/-! ### Split operators -/

section Split

variable {R P E F Y W : Type*} [Ring R]
  [TopologicalSpace P] [AddCommGroup P] [Module R P]
  [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F]
  [TopologicalSpace Y] [AddCommGroup Y] [Module R Y] [IsTopologicalAddGroup Y]
  [TopologicalSpace W] [AddCommGroup W] [Module R W] [IsTopologicalAddGroup W]
  {T : P × E →L[R] F} {πf : F →L[R] Y} {πs : F →L[R] W} {A : E ≃L[R] Y}

/-- **The linearization of a split problem is a block operator.** For `T : P × E →L[R] F` and
projections `Π_f : F →L[R] Y`, `Π_s : F →L[R] W`, with fast block `Π_f ∘ T ∘ inr = A`, the operator
`T`, with its fast variables put first and read through `y ↦ (Π_f y, Π_s y)`, is the block operator
`(A B; C D)` with `B = Π_f ∘ T ∘ inl`, `C = Π_s ∘ T ∘ inr` and `D = Π_s ∘ T ∘ inl`. -/
theorem coprod_prod_coprod_eq_prod_comp_comp_prodComm (hA : πf ∘L T ∘L inr R P E = A) :
    ((A : E →L[R] Y).coprod (πf ∘L T ∘L inl R P E)).prod
        ((πs ∘L T ∘L inr R P E).coprod (πs ∘L T ∘L inl R P E)) =
      πf.prod πs ∘L T ∘L (ContinuousLinearEquiv.prodComm R E P : E × P →L[R] P × E) := by
  rw [← hA]
  ext v <;> simp [← map_add]

/-- A split operator `T : P × E →L[R] F` with invertible fast block `Π_f ∘ T ∘ inr = A`, split by
an invertible `y ↦ (Π_f y, Π_s y)`, is invertible exactly when its Schur complement
`D - C A⁻¹ B` is. -/
theorem isInvertible_iff_isInvertible_schurComplement [ContinuousAdd P]
    [IsTopologicalAddGroup E] (hA : πf ∘L T ∘L inr R P E = A)
    (hΘ : (πf.prod πs).IsInvertible) :
    T.IsInvertible ↔ (A.schurComplement (πf ∘L T ∘L inl R P E) (πs ∘L T ∘L inr R P E)
      (πs ∘L T ∘L inl R P E)).IsInvertible := by
  obtain ⟨Θ, hΘ⟩ := hΘ
  rw [← ContinuousLinearEquiv.isInvertible_coprod_prod_coprod_iff,
    coprod_prod_coprod_eq_prod_comp_comp_prodComm hA, ← hΘ, isInvertible_equiv_comp,
    isInvertible_comp_equiv]

/-- A split operator `T : P × E →L[R] F` with invertible fast block `Π_f ∘ T ∘ inr = A`, split by
an injective `y ↦ (Π_f y, Π_s y)`, is injective exactly when its Schur complement `D - C A⁻¹ B`
is. -/
theorem injective_iff_injective_schurComplement (hA : πf ∘L T ∘L inr R P E = A)
    (hΘ : Function.Injective (πf.prod πs)) :
    Function.Injective T ↔ Function.Injective (A.schurComplement (πf ∘L T ∘L inl R P E)
      (πs ∘L T ∘L inr R P E) (πs ∘L T ∘L inl R P E)) := by
  rw [← ContinuousLinearEquiv.injective_coprod_prod_coprod_iff,
    coprod_prod_coprod_eq_prod_comp_comp_prodComm hA]
  simp only [coe_comp, ContinuousLinearEquiv.coe_coe]
  rw [hΘ.of_comp_iff, EquivLike.injective_comp]

/-- A split operator `T : P × E →L[R] F` with invertible fast block `Π_f ∘ T ∘ inr = A`, split by
a bijective `y ↦ (Π_f y, Π_s y)`, is surjective exactly when its Schur complement `D - C A⁻¹ B`
is. -/
theorem surjective_iff_surjective_schurComplement (hA : πf ∘L T ∘L inr R P E = A)
    (hΘ : Function.Bijective (πf.prod πs)) :
    Function.Surjective T ↔ Function.Surjective (A.schurComplement (πf ∘L T ∘L inl R P E)
      (πs ∘L T ∘L inr R P E) (πs ∘L T ∘L inl R P E)) := by
  rw [← ContinuousLinearEquiv.surjective_coprod_prod_coprod_iff,
    coprod_prod_coprod_eq_prod_comp_comp_prodComm hA]
  simp only [coe_comp, ContinuousLinearEquiv.coe_coe]
  rw [Function.Surjective.of_comp_iff' hΘ, EquivLike.surjective_comp]

end Split

end ContinuousLinearMap
