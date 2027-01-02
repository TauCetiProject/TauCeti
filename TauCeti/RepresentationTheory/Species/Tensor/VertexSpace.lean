/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Uncurry
public import TauCeti.RepresentationTheory.Species.Tensor.Ring
public import TauCeti.RingTheory.Idempotents.Module

/-!
# Vertex spaces of a module over the tensor ring of a species

Let `N` be a left module over the tensor ring of a species `S`. The vertex idempotent at `i`
cuts out the vertex space `S.vertexSpace N i`, a left vector space over the division ring `S.D i`.
An element of the arrow bimodule from `i` to `j` carries the vertex space at `i` into the one
at `j`, which gives a linear map `S.vertexArrow N i j` out of the balanced tensor product.
A linear map of modules restricts to all vertex spaces.

For finitely many vertices `N` is the sum of its vertex spaces. The modules whose vertex spaces
are all finite dimensional form the object property `S.finiteVertexSpaces`.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*, Proposition 7.3
(arXiv:1109.2107v1, Proposition 6.3).
-/

public noncomputable section

open CategoryTheory MulOpposite

universe u v w w'

namespace TauCeti.Species

open scoped Pointwise
open BalancedTensorProduct

attribute [local instance 100] BalancedTensorProduct.leftModule OppositeDual.homModule
  OppositeDual.homModule_smulCommClass

variable {ι : Type v} (S : Species.{u} ι)

section Module

variable (N : Type w) [AddCommGroup N] [Module S.TensorRing N]

/-- The vectors fixed by the vertex idempotent at `i`. -/
@[expose]
def vertexSpace (i : ι) : AddSubgroup N :=
  (S.coefficient i 1 • (⊤ : Submodule ℤ N)).toAddSubgroup

variable {N} in
/-- A vector lies in the vertex space when the vertex idempotent fixes it. -/
@[simp]
theorem mem_vertexSpace_iff {i : ι} {x : N} :
    x ∈ S.vertexSpace N i ↔ S.coefficient i 1 • x = x := by
  have he : IsIdempotentElem (S.coefficient i 1) := by
    rw [IsIdempotentElem, ← map_mul, one_mul]
  exact he.mem_smul_top_iff_smul_eq_self (S := ℤ)

variable {N} in
/-- The coefficients at a vertex take values in its vertex space. -/
theorem coefficient_smul_mem_vertexSpace (i : ι) (d : S.D i) (x : N) :
    S.coefficient i d • x ∈ S.vertexSpace N i := by
  rw [mem_vertexSpace_iff, ← mul_smul, ← map_mul, one_mul]

variable {N} in
/-- An arrow takes values in the vertex space of its target. -/
theorem arrow_smul_mem_vertexSpace (i j : ι) (m : S.M i j) (x : N) :
    S.arrow i j m • x ∈ S.vertexSpace N j := by
  rw [mem_vertexSpace_iff, ← mul_smul, coefficient_mul_arrow, one_smul]

instance (i : ι) : SMul (S.D i) (S.vertexSpace N i) where
  smul d x := ⟨S.coefficient i d • (x : N), S.coefficient_smul_mem_vertexSpace i d x.val⟩

/-- Scalars at a vertex act through the corresponding coefficients of the tensor ring. -/
@[simp]
theorem coe_smul_vertexSpace (i : ι) (d : S.D i) (x : S.vertexSpace N i) :
    (↑(d • x) : N) = S.coefficient i d • (x : N) := (rfl)

/-- A vertex space is a left vector space over the vertex division ring. -/
instance (i : ι) : Module (S.D i) (S.vertexSpace N i) where
  one_smul x := Subtype.ext ((S.mem_vertexSpace_iff).mp x.property)
  mul_smul a b x := Subtype.ext (by simp only [coe_smul_vertexSpace, map_mul, mul_smul])
  smul_zero a := Subtype.ext (by simp)
  smul_add a x y := Subtype.ext (by simp)
  add_smul a b x := Subtype.ext (by simp [add_smul])
  zero_smul x := Subtype.ext (by simp)

variable {N} in
/-- On its own vertex space the coefficient product acts through the coordinate at the vertex. -/
theorem base_smul_coe_vertexSpace (i : ι) (s : ∀ i, S.D i) (x : S.vertexSpace N i) :
    S.base s • (x : N) = ↑(s i • x) := by
  rw [coe_smul_vertexSpace]
  conv_lhs =>
    rw [← (S.mem_vertexSpace_iff).mp x.property, ← mul_smul, base_mul_coefficient, mul_one]

variable {N} in
/-- Coefficients at another vertex kill the vertex space. -/
theorem coefficient_smul_coe_vertexSpace_of_ne {i k : ι} (h : k ≠ i) (d : S.D k)
    (x : S.vertexSpace N i) : S.coefficient k d • (x : N) = 0 := by
  rw [← (S.mem_vertexSpace_iff).mp x.property, ← mul_smul, coefficient_mul_coefficient_of_ne S h,
    zero_smul]

variable {N} in
/-- Arrows with another source kill the vertex space. -/
theorem arrow_smul_coe_vertexSpace_of_ne {i j k : ι} (h : k ≠ i) (m : S.M k j)
    (x : S.vertexSpace N i) : S.arrow k j m • (x : N) = 0 := by
  rw [← (S.mem_vertexSpace_iff).mp x.property, ← mul_smul, arrow_mul_coefficient_of_ne S h.symm,
    zero_smul]

variable {N} in
/-- For finitely many vertices a vector is the sum of its components in the vertex spaces. -/
theorem sum_coefficient_one_smul [Fintype ι] (x : N) : ∑ i, (S.coefficient i 1 • x) = x := by
  exact sum_smul_eq_self_of_sum_eq_one S.sum_coefficient_one x

/-- The structure map of an arrow on vertex spaces, out of the balanced tensor product. -/
def vertexArrow (i j : ι) :
    BalancedTensorProduct ℤ (S.D i) (S.M i j) (S.vertexSpace N i) →ₗ[S.D j]
      S.vertexSpace N j :=
  uncurryEquiv ℤ (S.D i) (S.D j) (S.M i j) (S.vertexSpace N i) (S.vertexSpace N j)
    { toFun x :=
        { toFun m := ⟨S.arrow i j m • (x : N), S.arrow_smul_mem_vertexSpace i j m x.val⟩
          map_add' m m' := Subtype.ext (by simp [add_smul])
          map_smul' d m := Subtype.ext (by
            simp only [RingHom.id_apply, coe_smul_vertexSpace, ← mul_smul,
              coefficient_mul_arrow]) }
      map_add' x y := LinearMap.ext fun m ↦ Subtype.ext (by simp)
      map_smul' d x := LinearMap.ext fun m ↦ Subtype.ext (by
        simp [← mul_smul]) }

/-- On a pure tensor the structure map is the action of the arrow. -/
@[simp]
theorem coe_vertexArrow_tmul (i j : ι) (m : S.M i j) (x : S.vertexSpace N i) :
    (S.vertexArrow N i j (tmul ℤ (S.D i) m x) : N) = S.arrow i j m • (x : N) := by
  rw [vertexArrow, uncurryEquiv_tmul]
  rfl

end Module

section Map

variable {N : Type w} [AddCommGroup N] [Module S.TensorRing N]
  {N' : Type w'} [AddCommGroup N'] [Module S.TensorRing N']

/-- A linear map over the tensor ring restricts to a linear map on each vertex space. -/
def vertexSpaceMap (f : N →ₗ[S.TensorRing] N') (i : ι) :
    S.vertexSpace N i →ₗ[S.D i] S.vertexSpace N' i where
  toFun := smulTopMap ℤ (S.coefficient i 1) f
  map_add' := map_add _
  map_smul' d x := Subtype.ext <|
    (coe_smulTopMap_apply (S := ℤ) (S.coefficient i 1) f (d • x : S.vertexSpace N i)).trans <|
      (congrArg f (S.coe_smul_vertexSpace N i d x)).trans <|
        (f.map_smul _ _).trans <| (congrArg (S.coefficient i d • ·)
          (coe_smulTopMap_apply (S := ℤ) (S.coefficient i 1) f x).symm).trans <|
            (S.coe_smul_vertexSpace N' i d (smulTopMap ℤ (S.coefficient i 1) f x)).symm

/-- The restriction to a vertex space has the same values. -/
@[simp]
theorem coe_vertexSpaceMap_apply (f : N →ₗ[S.TensorRing] N') (i : ι) (x : S.vertexSpace N i) :
    (S.vertexSpaceMap f i x : N') = f x :=
  coe_smulTopMap_apply (S := ℤ) _ f _

/-- A surjection of modules is surjective on vertex spaces. -/
theorem vertexSpaceMap_surjective {f : N →ₗ[S.TensorRing] N'} (hf : Function.Surjective f)
    (i : ι) : Function.Surjective (S.vertexSpaceMap f i) := by
  intro y
  obtain ⟨x, hx⟩ := hf y
  refine ⟨⟨S.coefficient i 1 • x, S.coefficient_smul_mem_vertexSpace i 1 x⟩, Subtype.ext ?_⟩
  rw [coe_vertexSpaceMap_apply, map_smul, hx, (S.mem_vertexSpace_iff).mp y.property]

/-- An isomorphism of modules restricts to an isomorphism on each vertex space. -/
def vertexSpaceCongr (e : N ≃ₗ[S.TensorRing] N') (i : ι) :
    S.vertexSpace N i ≃ₗ[S.D i] S.vertexSpace N' i :=
  LinearEquiv.ofLinearMap (S.vertexSpaceMap e.toLinearMap i) (S.vertexSpaceMap e.symm.toLinearMap i)
    (LinearMap.ext fun x ↦ Subtype.ext (by simp)) (LinearMap.ext fun x ↦ Subtype.ext (by simp))

/-- The restriction of an isomorphism to a vertex space has the same values. -/
@[simp]
theorem coe_vertexSpaceCongr_apply (e : N ≃ₗ[S.TensorRing] N') (i : ι)
    (x : S.vertexSpace N i) : (S.vertexSpaceCongr e i x : N') = e x :=
  S.coe_vertexSpaceMap_apply e.toLinearMap i x

end Map

/-- The modules over the tensor ring all of whose vertex spaces are finite dimensional. -/
def finiteVertexSpaces : ObjectProperty (ModuleCat.{w} S.TensorRing) :=
  fun N ↦ ∀ i, Module.Finite (S.D i) (S.vertexSpace N i)

/-- Membership in `finiteVertexSpaces` is finite dimensionality at each vertex. -/
theorem finiteVertexSpaces_iff (N : ModuleCat.{w} S.TensorRing) :
    S.finiteVertexSpaces N ↔ ∀ i, Module.Finite (S.D i) (S.vertexSpace N i) := Iff.rfl

instance : (finiteVertexSpaces.{u, v, w} S).IsClosedUnderIsomorphisms where
  of_iso e h i := have := h i; Module.Finite.equiv (S.vertexSpaceCongr e.toLinearEquiv i)

end TauCeti.Species
