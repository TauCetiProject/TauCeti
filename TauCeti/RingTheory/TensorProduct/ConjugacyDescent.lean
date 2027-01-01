/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.RepresentationTheory.BaseChange.NoetherDeuring

/-!
# Descent of simultaneous conjugacy in a finite-dimensional algebra

Let `A` be a finite-dimensional algebra over a field `K`, and let `a, b : ι → A` be two families
of elements. If a unit of `L ⊗[K] A` conjugates `1 ⊗ a i` to `1 ⊗ b i` for all `i`, where `L` is
a nonzero commutative `K`-algebra, then a unit of `A` conjugates `a i` to `b i` for all `i`
(`TauCeti.exists_units_forall_mul_eq_mul_of_baseChange`). There is no restriction on the cardinality
of `K` or of `ι`.

The proof makes `A` a representation of the monoid `FreeMonoid ι × Aᵐᵒᵖ`, in which the generator
`i` acts by left multiplication by `a i` and `Aᵐᵒᵖ` acts by right multiplication. An equivalence
between the representations of `a` and of `b` is left multiplication by a unit `u` with
`u * a i = b i * u`. So the statement is the Noether–Deuring theorem for representations of a
monoid, `Representation.nonempty_equiv_of_nonempty_equiv_baseChange`. For one matrix it is
`Matrix.exists_gl_mul_eq_mul_of_map`.

## References

* C. W. Curtis, I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  Theorem 29.7 (Noether–Deuring).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A]

/-- The algebra `A` as a representation of `FreeMonoid ι × Aᵐᵒᵖ`: the generator `i` acts by left
multiplication by `a i`, and `Aᵐᵒᵖ` by right multiplication. -/
private def mulLeftRightRep (a : ι → A) : Representation K (FreeMonoid ι × Aᵐᵒᵖ) A where
  toFun p := LinearMap.mulLeftRight K (FreeMonoid.lift a p.1, p.2.unop)
  map_one' := by ext; simp
  map_mul' p q := by ext; simp [mul_assoc]

private theorem mulLeftRightRep_apply (a : ι → A) (p : FreeMonoid ι × Aᵐᵒᵖ) (v : A) :
    mulLeftRightRep (K := K) a p v = FreeMonoid.lift a p.1 * v * p.2.unop := by
  simp [mulLeftRightRep]

private theorem baseChange_mulLeftRightRep_apply (L : Type*) [CommRing L] [Algebra K L]
    (a : ι → A) (p : FreeMonoid ι × Aᵐᵒᵖ) (z : L ⊗[K] A) :
    Representation.baseChange L (mulLeftRightRep (K := K) a) p z =
      (1 ⊗ₜ FreeMonoid.lift a p.1) * z * (1 ⊗ₜ p.2.unop) := by
  induction z with
  | add x y hx hy => rw [map_add, hx, hy, mul_add, add_mul]
  | tmul c x => simp [mulLeftRightRep_apply]

/-- **Simultaneous conjugacy descends.** Let `A` be a finite-dimensional algebra over a field `K`
and `L` a nonzero commutative `K`-algebra. If a unit of `L ⊗[K] A` intertwines the families
`1 ⊗ a i` and `1 ⊗ b i`, then a unit of `A` intertwines `a` and `b`. -/
theorem exists_units_forall_mul_eq_mul_of_baseChange [FiniteDimensional K A] (L : Type*)
    [CommRing L] [Nontrivial L] [Algebra K L] {a b : ι → A}
    (h : ∃ u : (L ⊗[K] A)ˣ, ∀ i, u.val * ((1 : L) ⊗ₜ[K] a i) = ((1 : L) ⊗ₜ[K] b i) * u.val) :
    ∃ u : Aˣ, ∀ i, u.val * a i = b i * u.val := by
  obtain ⟨u, hu⟩ := h
  have hu' (w : FreeMonoid ι) : u.val * ((1 : L) ⊗ₜ[K] FreeMonoid.lift a w) =
      ((1 : L) ⊗ₜ[K] FreeMonoid.lift b w) * u.val := by
    have hmul (x y : A) : (1 : L) ⊗ₜ[K] (x * y) = (1 ⊗ₜ x) * (1 ⊗ₜ y) := by simp
    induction w using FreeMonoid.inductionOn' with
    | one => simp [← Algebra.TensorProduct.one_def]
    | of_mul i w ih =>
      rw [map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, hmul, hmul,
        ← mul_assoc, hu, mul_assoc, ih, mul_assoc]
  -- Left multiplication by `u` is an equivalence of the representations after base change.
  let e : (L ⊗[K] A) ≃ₗ[L] (L ⊗[K] A) := LinearEquiv.ofBijective (LinearMap.mulLeft L u.val)
    ⟨u.isUnit.mul_right_injective, fun y ↦ ⟨↑u⁻¹ * y, by simp⟩⟩
  have he (z : L ⊗[K] A) : e z = u.val * z := rfl
  obtain ⟨φ⟩ := Representation.nonempty_equiv_of_nonempty_equiv_baseChange (L := L)
    (mulLeftRightRep (K := K) a) (mulLeftRightRep b) ⟨.mk e fun p ↦ LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        baseChange_mulLeftRightRep_apply, he, ← mul_assoc, hu']⟩
  -- The equivalence `φ` over `K` is left multiplication by `φ 1`, which is a unit.
  have hφ (i : ι) (v x : A) : φ (a i * v * x) = b i * φ v * x := by
    simpa [mulLeftRightRep_apply] using Representation.IntertwiningMap.isIntertwining _ _
      φ.toIntertwiningMap (FreeMonoid.of i, MulOpposite.op x) v
  have hφ1 (x : A) : φ x = φ 1 * x := by
    simpa [mulLeftRightRep_apply] using Representation.IntertwiningMap.isIntertwining _ _
      φ.toIntertwiningMap (1, MulOpposite.op x) 1
  obtain ⟨y, hy⟩ := φ.toLinearEquiv.surjective 1
  have : IsArtinianRing A := .of_finite K A
  refine ⟨.mkOfMulEqOne _ y ((hφ1 y).symm.trans hy), fun i ↦ ?_⟩
  rw [Units.val_mkOfMulEqOne, ← hφ1]
  simpa using hφ i 1 1

end TauCeti
