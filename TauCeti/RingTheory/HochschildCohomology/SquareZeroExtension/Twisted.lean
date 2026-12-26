/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.RingTheory.HochschildCohomology.Bimodule
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.RingTheory.HochschildCohomology.Normalized.Basic

/-!
# Square-zero extensions twisted by a Hochschild `2`-cochain

Let `A` be an algebra over a commutative ring `R` and `M` an `A`-bimodule, written as a left
`A`-module and a left `Aᵐᵒᵖ`-module whose actions commute. A Hochschild `2`-cochain
`f : A × A → M` twists the multiplication of the trivial square-zero extension `A ⊕ M` to

`(a, m) (a', m') = (a a', a m' + m a' + f(a, a'))`.

This file constructs the resulting `R`-module with multiplication `TauCeti.TwistedSqZeroExt f`,
written `A ⊕_f M` below. The multiplication is associative exactly when `f` is a Hochschild
`2`-cocycle. For a cocycle, `A ⊕_f M` is an `R`-algebra with unit `(1, -f(1, 1))`; its projection
to `A` is a surjective algebra homomorphism whose kernel `0 × M` has square zero and carries the
given bimodule structure, and `a ↦ (a, 0)` is an `R`-linear section of the projection.

Two cocycles `f` and `f'` give algebras that are isomorphic compatibly with the projections to `A`
and the inclusions of `M` exactly when `f - f'` is a Hochschild coboundary, the isomorphisms being
the shears `(a, m) ↦ (a, m + g(a))` with `δg = f - f'`. The projection of `A ⊕_f M` has an algebra
section exactly when `f` is a coboundary.

For `M = A` the same formula is the multiplication `TauCeti.infinitesimalDeformationMul` on
`A[ε]`, which is considered there as a multiplication over the dual numbers.

## Main definitions

* `TauCeti.TwistedSqZeroExt`: the module `A ⊕ M` with the multiplication twisted by a
  `2`-cochain, a ring and an `R`-algebra when the cochain is a cocycle.
* `TauCeti.TwistedSqZeroExt.inl`, `TauCeti.TwistedSqZeroExt.inr`: the linear maps `a ↦ (a, 0)` and
  `m ↦ (0, m)`.
* `TauCeti.TwistedSqZeroExt.fstHom`: the projection to `A` as an algebra homomorphism.
* `TauCeti.TwistedSqZeroExt.equivTrivSqZeroExt`: the zero cocycle gives `TrivSqZeroExt A M`.
* `TauCeti.TwistedSqZeroExt.shearEquiv`: the isomorphism `(a, m) ↦ (a, m + g(a))`.
* `TauCeti.TwistedSqZeroExt.map`: functoriality in the algebra and the bimodule.

## Main results

* `TauCeti.TwistedSqZeroExt.mul_assoc_iff`: the multiplication is associative exactly when the
  cochain is a cocycle.
* `TauCeti.TwistedSqZeroExt.shear_mul_iff`: the shear by `g` is multiplicative exactly when the
  cochains differ by the coboundary of `g`.
* `TauCeti.TwistedSqZeroExt.exists_algEquiv_iff`: isomorphisms over `A` and under `M` exist
  exactly when the cocycles differ by a coboundary.
* `TauCeti.TwistedSqZeroExt.exists_section_iff`: the projection has an algebra section exactly
  when the cocycle is a coboundary.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §5.5.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.3.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

variable {R A M : Type*} [CommSemiring R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- The square-zero extension `A ⊕_f M` of `A` by the bimodule `M` twisted by the Hochschild
`2`-cochain `f`: pairs `(a, m)` with the multiplication
`(a, m) (a', m') = (a a', a m' + m a' + f(a, a'))`. -/
@[ext]
structure TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[R] M) where
  /-- The component in the algebra `A`. -/
  fst : A
  /-- The component in the bimodule `M`. -/
  snd : M

namespace TwistedSqZeroExt

section Module

variable (f : (Fin 2 → A) →ₘₗ[R] M)

/-- The elements of `A ⊕_f M` are the pairs of an element of `A` and an element of `M`. -/
def equivProd : TwistedSqZeroExt f ≃ A × M where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩

@[simp]
theorem equivProd_apply (x : TwistedSqZeroExt f) : equivProd f x = (x.fst, x.snd) :=
  (rfl)

@[simp]
theorem equivProd_symm_apply (x : A × M) : (equivProd f).symm x = ⟨x.1, x.2⟩ :=
  (rfl)

instance instAddCommGroup : AddCommGroup (TwistedSqZeroExt f) :=
  (equivProd f).addCommGroup

instance instModule : Module R (TwistedSqZeroExt f) :=
  AddEquiv.module R { equivProd f with map_add' := by intros; rfl }

variable {f}

@[simp] theorem fst_zero : (0 : TwistedSqZeroExt f).fst = 0 := (rfl)

@[simp] theorem snd_zero : (0 : TwistedSqZeroExt f).snd = 0 := (rfl)

@[simp] theorem fst_add (x y : TwistedSqZeroExt f) : (x + y).fst = x.fst + y.fst := (rfl)

@[simp] theorem snd_add (x y : TwistedSqZeroExt f) : (x + y).snd = x.snd + y.snd := (rfl)

@[simp] theorem fst_neg (x : TwistedSqZeroExt f) : (-x).fst = -x.fst := (rfl)

@[simp] theorem snd_neg (x : TwistedSqZeroExt f) : (-x).snd = -x.snd := (rfl)

@[simp] theorem fst_sub (x y : TwistedSqZeroExt f) : (x - y).fst = x.fst - y.fst := (rfl)

@[simp] theorem snd_sub (x y : TwistedSqZeroExt f) : (x - y).snd = x.snd - y.snd := (rfl)

@[simp] theorem fst_smul (r : R) (x : TwistedSqZeroExt f) : (r • x).fst = r • x.fst := (rfl)

@[simp] theorem snd_smul (r : R) (x : TwistedSqZeroExt f) : (r • x).snd = r • x.snd := (rfl)

variable (f)

/-- The `R`-linear map `a ↦ (a, 0)` from `A` to `A ⊕_f M`, a section of the projection. -/
def inl : A →ₗ[R] TwistedSqZeroExt f where
  toFun a := ⟨a, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- The `R`-linear inclusion `m ↦ (0, m)` of `M` in `A ⊕_f M`. -/
def inr : M →ₗ[R] TwistedSqZeroExt f where
  toFun m := ⟨0, m⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem fst_inl (a : A) : (inl f a).fst = a := (rfl)

@[simp] theorem snd_inl (a : A) : (inl f a).snd = 0 := (rfl)

@[simp] theorem fst_inr (m : M) : (inr f m).fst = 0 := (rfl)

@[simp] theorem snd_inr (m : M) : (inr f m).snd = m := (rfl)

theorem inr_injective : Function.Injective (inr f) :=
  fun m n h ↦ by simpa using congrArg snd h

variable {f} in
/-- Every element of `A ⊕_f M` is the sum of its two components. -/
theorem inl_fst_add_inr_snd (x : TwistedSqZeroExt f) : inl f x.fst + inr f x.snd = x := by
  ext <;> simp

end Module

section Mul

variable [Module A M] [Module Aᵐᵒᵖ M] {f : (Fin 2 → A) →ₘₗ[R] M}

instance instMul : Mul (TwistedSqZeroExt f) where
  mul x y := ⟨x.fst * y.fst, x.fst • y.snd + op y.fst • x.snd + f ![x.fst, y.fst]⟩

@[simp]
theorem fst_mul (x y : TwistedSqZeroExt f) : (x * y).fst = x.fst * y.fst :=
  (rfl)

@[simp]
theorem snd_mul (x y : TwistedSqZeroExt f) :
    (x * y).snd = x.fst • y.snd + op y.fst • x.snd + f ![x.fst, y.fst] :=
  (rfl)

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (TwistedSqZeroExt f) where
  __ := (inferInstance : AddCommGroup (TwistedSqZeroExt f))
  left_distrib x y z := by
    ext
    · simp [mul_add]
    · simp only [snd_mul, fst_add, snd_add, smul_add, op_add, add_smul,
        f.map_vecCons_add_right]
      abel
  right_distrib x y z := by
    ext
    · simp [add_mul]
    · simp only [snd_mul, fst_add, snd_add, smul_add, add_smul, f.map_vecCons_add_left]
      abel
  zero_mul x := by
    ext
    · simp
    · simp [f.map_coord_zero (m := ![0, x.fst]) 0 rfl]
  mul_zero x := by
    ext
    · simp
    · simp [f.map_coord_zero (m := ![x.fst, 0]) 1 rfl]

/-- The product of two elements of the section `a ↦ (a, 0)`: the cochain `f` measures the failure
of the section to be multiplicative. -/
theorem inl_mul_inl (a b : A) : inl f a * inl f b = inl f (a * b) + inr f (f ![a, b]) := by
  ext <;> simp

/-- The kernel of the projection has square zero. -/
theorem inr_mul_inr (m n : M) : inr f m * inr f n = 0 := by
  ext
  · simp
  · simp [f.map_coord_zero (m := ![0, 0]) 0 rfl]

/-- The left multiplication of `A ⊕_f M` on the kernel `M` of the projection is the left action
of `A`. -/
@[simp]
theorem mul_inr (x : TwistedSqZeroExt f) (m : M) : x * inr f m = inr f (x.fst • m) := by
  ext
  · simp
  · simp [f.map_coord_zero (m := ![x.fst, 0]) 1 rfl]

/-- The right multiplication of `A ⊕_f M` on the kernel `M` of the projection is the right action
of `A`. -/
@[simp]
theorem inr_mul (m : M) (x : TwistedSqZeroExt f) : inr f m * x = inr f (op x.fst • m) := by
  ext
  · simp
  · simp [f.map_coord_zero (m := ![0, x.fst]) 0 rfl]

section Scalar

variable [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

instance instIsScalarTower : IsScalarTower R (TwistedSqZeroExt f) (TwistedSqZeroExt f) where
  smul_assoc r x y := by
    ext
    · simp
    · simp only [smul_eq_mul, snd_mul, fst_smul, snd_smul, smul_add, smul_assoc,
        f.map_vecCons_smul_left, RingHom.id_apply, smul_algebra_smul_comm r (op y.fst)]

instance instSMulCommClass : SMulCommClass R (TwistedSqZeroExt f) (TwistedSqZeroExt f) where
  smul_comm r x y := by
    ext
    · simp
    · simp only [smul_eq_mul, snd_mul, fst_smul, snd_smul, smul_add, op_smul, smul_assoc,
        f.map_vecCons_smul_right, RingHom.id_apply, smul_algebra_smul_comm r x.fst]

/-- **The twisted multiplication is associative exactly when the cochain is a Hochschild
`2`-cocycle.** -/
theorem mul_assoc_iff [SMulCommClass A Aᵐᵒᵖ M] :
    (∀ x y z : TwistedSqZeroExt f, x * y * z = x * (y * z)) ↔
      f ∈ hochschildBimoduleCocycles R A M 2 := by
  rw [mem_hochschildBimoduleCocycles_two_iff]
  refine ⟨fun h a b c ↦ ?_, fun h x y z ↦ ?_⟩
  · have h₂ := congrArg snd (h (inl f a) (inl f b) (inl f c))
    simp only [snd_mul, fst_mul, fst_inl, snd_inl, smul_zero, zero_add] at h₂
    rw [← neg_eq_zero]
    refine Eq.trans ?_ (sub_eq_zero.2 h₂)
    abel
  · ext
    · simp [mul_assoc]
    · have h₃ := h x.fst y.fst z.fst
      simp only [snd_mul, fst_mul, smul_add, mul_smul, op_mul]
      rw [smul_comm x.fst (op z.fst) y.snd, ← sub_eq_zero, ← neg_eq_zero]
      refine Eq.trans ?_ h₃
      abel

/-- For a linear map `g : A → M`, the shear `(a, m) ↦ (a, m + g(a))` from `A ⊕_f M` to `A ⊕_{f'} M`
is multiplicative exactly when `f - f'` is the Hochschild coboundary of `g`. -/
theorem shear_mul_iff {f' : (Fin 2 → A) →ₘₗ[R] M} (g : A →ₗ[R] M) :
    (∀ x y : TwistedSqZeroExt f,
      (⟨(x * y).fst, (x * y).snd + g (x * y).fst⟩ : TwistedSqZeroExt f') =
        ⟨x.fst, x.snd + g x.fst⟩ * ⟨y.fst, y.snd + g y.fst⟩) ↔
      f - f' = hochschildBimoduleCoboundary R A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 g) := by
  refine ⟨fun h ↦ MultilinearMap.ext_vecCons fun a b ↦ ?_, fun h x y ↦ ?_⟩
  · -- Compare the second components of the images of `(a, 0) (b, 0)`.
    have h₂ := congrArg snd (h (inl f a) (inl f b))
    simp only [snd_mul, fst_mul, fst_inl, snd_inl, smul_zero, zero_add] at h₂
    simp only [sub_apply, hochschildBimoduleCoboundary_ofSubsingleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, eq_sub_of_add_eq h₂]
    abel
  · ext
    · simp
    · have h₂ : f ![x.fst, y.fst] = f' ![x.fst, y.fst] +
          (x.fst • g y.fst - g (x.fst * y.fst) + op y.fst • g x.fst) := by
        rw [← sub_eq_iff_eq_add', ← sub_apply, h, hochschildBimoduleCoboundary_ofSubsingleton]
        simp
      simp only [snd_mul, fst_mul, h₂, smul_add]
      abel

end Scalar

end Mul

variable [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

section One

variable (φ : hochschildBimoduleCocycles R A M 2)

/-- The unit of the square-zero extension twisted by a Hochschild `2`-cocycle `φ` is
`(1, -φ(1, 1))`. -/
instance instOne : One (TwistedSqZeroExt φ.val) where
  one := ⟨1, -φ.val ![1, 1]⟩

variable {φ}

@[simp] theorem fst_one : (1 : TwistedSqZeroExt φ.val).fst = 1 := (rfl)

@[simp] theorem snd_one : (1 : TwistedSqZeroExt φ.val).snd = -φ.val ![1, 1] := (rfl)

/-- The element `(1, 0)` is the unit exactly when the cocycle vanishes at `(1, 1)`, in particular
for a normalized cocycle. -/
theorem inl_one_eq_one_iff : inl φ.val 1 = 1 ↔ φ.val ![1, 1] = 0 := by
  simp [TwistedSqZeroExt.ext_iff, eq_comm]

end One

variable [SMulCommClass A Aᵐᵒᵖ M]

section Algebra

variable (φ : hochschildBimoduleCocycles R A M 2)

/-- For a Hochschild `2`-cocycle `φ`, the twisted square-zero extension is a ring. -/
instance instRing : Ring (TwistedSqZeroExt φ.val) where
  __ := (inferInstance : NonUnitalNonAssocRing (TwistedSqZeroExt φ.val))
  __ := (inferInstance : One (TwistedSqZeroExt φ.val))
  mul_assoc := mul_assoc_iff.2 φ.property
  one_mul x := by
    ext
    · simp
    · rw [snd_mul, fst_one, snd_one,
        apply_one_left_eq_op_smul_of_mem_hochschildBimoduleCocycles_two φ.property x.fst, one_smul,
        smul_neg, neg_add_cancel_right]
  mul_one x := by
    ext
    · simp
    · rw [snd_mul, fst_one, snd_one,
        apply_one_right_eq_smul_of_mem_hochschildBimoduleCocycles_two φ.property x.fst, op_one,
        one_smul, smul_neg, add_right_comm, neg_add_cancel, zero_add]

instance instAlgebra : Algebra R (TwistedSqZeroExt φ.val) :=
  .ofModule smul_mul_assoc mul_smul_comm

variable {φ}

@[simp]
theorem fst_algebraMap (r : R) :
    (algebraMap R (TwistedSqZeroExt φ.val) r).fst = algebraMap R A r := by
  simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem snd_algebraMap (r : R) :
    (algebraMap R (TwistedSqZeroExt φ.val) r).snd = -(r • φ.val ![1, 1]) := by
  simp [Algebra.algebraMap_eq_smul_one]

variable (φ)

/-- The projection `(a, m) ↦ a` of the twisted square-zero extension, as an algebra
homomorphism. -/
def fstHom : TwistedSqZeroExt φ.val →ₐ[R] A where
  toFun := fst
  map_one' := fst_one
  map_mul' := fst_mul
  map_zero' := fst_zero
  map_add' := fst_add
  commutes' := fst_algebraMap

@[simp]
theorem fstHom_apply (x : TwistedSqZeroExt φ.val) : fstHom φ x = x.fst :=
  (rfl)

/-- The map `a ↦ (a, 0)` is a section of the projection. -/
theorem fstHom_inl (a : A) : fstHom φ (inl φ.val a) = a := by
  simp

theorem fstHom_surjective : Function.Surjective (fstHom φ) :=
  fun a ↦ ⟨inl φ.val a, fstHom_inl φ a⟩

/-- The sequence `M → A ⊕_φ M → A` is exact. -/
theorem exact_inr_fstHom : Function.Exact (inr φ.val) (fstHom φ) := fun x ↦
  ⟨fun h ↦ ⟨x.snd, by ext <;> simp_all⟩, by rintro ⟨m, rfl⟩; simp⟩

variable {φ}

/-- The square-zero extension twisted by the zero cocycle is the trivial square-zero extension. The
cocycle is a variable with the hypothesis that it vanishes, so that the type of the twisted
extension is not affected by rewriting the coercion of zero. -/
def equivTrivSqZeroExt (h : φ.val = 0) : TwistedSqZeroExt φ.val ≃ₐ[R] TrivSqZeroExt A M where
  toFun x := .inl x.fst + .inr x.snd
  invFun x := ⟨x.fst, x.snd⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by ext <;> simp [h]
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

@[simp]
theorem fst_equivTrivSqZeroExt (h : φ.val = 0) (x : TwistedSqZeroExt φ.val) :
    (equivTrivSqZeroExt h x).fst = x.fst := by
  simp [equivTrivSqZeroExt]

@[simp]
theorem snd_equivTrivSqZeroExt (h : φ.val = 0) (x : TwistedSqZeroExt φ.val) :
    (equivTrivSqZeroExt h x).snd = x.snd := by
  simp [equivTrivSqZeroExt]

@[simp]
theorem fst_equivTrivSqZeroExt_symm (h : φ.val = 0) (x : TrivSqZeroExt A M) :
    ((equivTrivSqZeroExt h).symm x).fst = x.fst :=
  (rfl)

@[simp]
theorem snd_equivTrivSqZeroExt_symm (h : φ.val = 0) (x : TrivSqZeroExt A M) :
    ((equivTrivSqZeroExt h).symm x).snd = x.snd :=
  (rfl)

end Algebra

section Shear

variable {φ ψ : hochschildBimoduleCocycles R A M 2}

/-- For cocycles `φ` and `ψ` with `φ - ψ = δg`, the shear `(a, m) ↦ (a, m + g(a))` is an
isomorphism `A ⊕_φ M ≃ A ⊕_ψ M` of algebras. -/
def shearEquiv (g : A →ₗ[R] M)
    (h : φ.val - ψ.val = hochschildBimoduleCoboundary R A M 1
      (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 g)) :
    TwistedSqZeroExt φ.val ≃ₐ[R] TwistedSqZeroExt ψ.val :=
  { toFun x := ⟨x.fst, x.snd + g x.fst⟩
    invFun x := ⟨x.fst, x.snd - g x.fst⟩
    left_inv x := by ext <;> simp
    right_inv x := by ext <;> simp
    map_mul' := (shear_mul_iff g).2 h
    map_add' x y := by
      ext
      · simp
      · simp only [fst_add, snd_add, map_add]
        abel
    map_smul' r x := by ext <;> simp }

variable (g : A →ₗ[R] M)
  (h : φ.val - ψ.val = hochschildBimoduleCoboundary R A M 1
    (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 g))

@[simp]
theorem fst_shearEquiv (x : TwistedSqZeroExt φ.val) : (shearEquiv g h x).fst = x.fst :=
  (rfl)

@[simp]
theorem snd_shearEquiv (x : TwistedSqZeroExt φ.val) :
    (shearEquiv g h x).snd = x.snd + g x.fst :=
  (rfl)

@[simp]
theorem fst_shearEquiv_symm (x : TwistedSqZeroExt ψ.val) :
    ((shearEquiv g h).symm x).fst = x.fst :=
  (rfl)

@[simp]
theorem snd_shearEquiv_symm (x : TwistedSqZeroExt ψ.val) :
    ((shearEquiv g h).symm x).snd = x.snd - g x.fst :=
  (rfl)

@[simp]
theorem shearEquiv_inr (m : M) : shearEquiv g h (inr φ.val m) = inr ψ.val m := by
  ext <;> simp

/-- An algebra homomorphism `A ⊕_φ M → A ⊕_ψ M` over `A` and under `M` is the shear
`(a, m) ↦ (a, m + g(a))` of a linear map `g` with `δg = φ - ψ`. -/
theorem exists_eq_shear (F : TwistedSqZeroExt φ.val →ₐ[R] TwistedSqZeroExt ψ.val)
    (hfst : ∀ x, (F x).fst = x.fst) (hinr : ∀ m, F (inr φ.val m) = inr ψ.val m) :
    ∃ g : A →ₗ[R] M, (∀ x, F x = ⟨x.fst, x.snd + g x.fst⟩) ∧
      φ.val - ψ.val = hochschildBimoduleCoboundary R A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id R) A M 0 g) := by
  let g : A →ₗ[R] M :=
    { toFun a := (F (inl φ.val a)).snd
      map_add' _ _ := by simp
      map_smul' _ _ := by simp }
  have hF (x) : F x = ⟨x.fst, x.snd + g x.fst⟩ := by
    ext
    · exact hfst x
    · conv_lhs => rw [← inl_fst_add_inr_snd x, map_add, hinr, snd_add, snd_inr, add_comm]
      rfl
  exact ⟨g, hF, (shear_mul_iff g).1 fun x y ↦ by rw [← hF, ← hF, ← hF, map_mul]⟩

/-- **The twisted extensions of two cocycles are isomorphic, compatibly with the projections to `A`
and the inclusions of `M`, exactly when the cocycles differ by a Hochschild coboundary.** -/
theorem exists_algEquiv_iff :
    (∃ F : TwistedSqZeroExt φ.val ≃ₐ[R] TwistedSqZeroExt ψ.val,
        (∀ x, (F x).fst = x.fst) ∧ ∀ m, F (inr φ.val m) = inr ψ.val m) ↔
      φ.val - ψ.val ∈ hochschildBimoduleCoboundaries R A M 2 := by
  rw [mem_hochschildBimoduleCoboundaries_succ_iff]
  constructor
  · rintro ⟨F, hfst, hinr⟩
    obtain ⟨g, -, hg⟩ := exists_eq_shear F.toAlgHom hfst hinr
    exact ⟨_, hg.symm⟩
  · rintro ⟨χ, hχ⟩
    obtain ⟨g, rfl⟩ := (MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1)).surjective χ
    exact ⟨shearEquiv g hχ.symm, fst_shearEquiv g _, shearEquiv_inr g _⟩

/-- **The projection of `A ⊕_φ M` has an algebra section exactly when `φ` is a Hochschild
coboundary.** -/
theorem exists_section_iff :
    (∃ s : A →ₐ[R] TwistedSqZeroExt φ.val, ∀ a, (s a).fst = a) ↔
      φ.val ∈ hochschildBimoduleCoboundaries R A M 2 := by
  have hφ : φ.val - (0 : hochschildBimoduleCocycles R A M 2).val = φ.val := sub_zero _
  refine Iff.trans ?_ ((exists_algEquiv_iff (φ := φ) (ψ := 0)).trans (by rw [hφ]))
  constructor
  · rintro ⟨s, hs⟩
    -- The section `a ↦ (a, γ(a))` exhibits `φ` as the coboundary of `-γ`.
    let γ : A →ₗ[R] M :=
      { toFun a := (s a).snd
        map_add' _ _ := by simp
        map_smul' _ _ := by simp }
    have hγ (a b : A) : γ (a * b) = a • γ b + op b • γ a + φ.val ![a, b] := by
      have h := congrArg snd (map_mul s a b)
      rwa [snd_mul, hs, hs] at h
    refine ⟨shearEquiv (-γ) (hφ.trans (MultilinearMap.ext_vecCons fun a b ↦ ?_)),
      fst_shearEquiv _ _, shearEquiv_inr _ _⟩
    simp only [hochschildBimoduleCoboundary_ofSubsingleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, LinearMap.neg_apply, hγ, smul_neg]
    abel
  · rintro ⟨F, hF, -⟩
    refine ⟨(F.symm.toAlgHom.comp (equivTrivSqZeroExt (φ := 0) rfl).symm.toAlgHom).comp
      (TrivSqZeroExt.inlAlgHom R A M),
      fun a ↦ ?_⟩
    rw [← hF]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
      fst_equivTrivSqZeroExt_symm]
    exact TrivSqZeroExt.fst_inl M a

end Shear

section Map

variable {B N : Type*} [Ring B] [Algebra R B] [AddCommGroup N] [Module R N] [Module B N]
  [Module Bᵐᵒᵖ N] [IsScalarTower R B N] [IsScalarTower R Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
  {φ : hochschildBimoduleCocycles R A M 2} {ψ : hochschildBimoduleCocycles R B N 2}

/-- The algebra homomorphism `(a, m) ↦ (u(a), h(m))` from `A ⊕_φ M` to `B ⊕_ψ N` given by an
algebra homomorphism `u : A → B` and a linear map `h : M → N` which intertwines the actions
through `u` and carries `φ` to the restriction of `ψ` along `u`. For `u` the identity this is the
functoriality in the bimodule, with `ψ = h ∘ φ`; for `h` the identity it is the naturality in the
algebra, with `φ = ψ ∘ (u × u)`. -/
def map (u : A →ₐ[R] B) (h : M →ₗ[R] N) (hl : ∀ (a : A) (m : M), h (a • m) = u a • h m)
    (hr : ∀ (a : A) (m : M), h (op a • m) = op (u a) • h m)
    (hφ : ∀ a b : A, h (φ.val ![a, b]) = ψ.val ![u a, u b]) :
    TwistedSqZeroExt φ.val →ₐ[R] TwistedSqZeroExt ψ.val :=
  .ofLinearMap
    { toFun x := ⟨u x.fst, h x.snd⟩
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
    (by ext <;> simp [hφ])
    fun x y ↦ by ext <;> simp [hl, hr, hφ]

variable (u : A →ₐ[R] B) (h : M →ₗ[R] N) (hl : ∀ (a : A) (m : M), h (a • m) = u a • h m)
  (hr : ∀ (a : A) (m : M), h (op a • m) = op (u a) • h m)
  (hφ : ∀ a b : A, h (φ.val ![a, b]) = ψ.val ![u a, u b])

@[simp]
theorem fst_map (x : TwistedSqZeroExt φ.val) : (map u h hl hr hφ x).fst = u x.fst :=
  (rfl)

@[simp]
theorem snd_map (x : TwistedSqZeroExt φ.val) : (map u h hl hr hφ x).snd = h x.snd :=
  (rfl)

@[simp]
theorem map_inr (m : M) : map u h hl hr hφ (inr φ.val m) = inr ψ.val (h m) := by
  ext <;> simp

@[simp]
theorem map_inl (a : A) : map u h hl hr hφ (inl φ.val a) = inl ψ.val (u a) := by
  ext <;> simp

/-- The identities induce the identity. The hypotheses are arguments, so that any proof of them
can be used. -/
@[simp]
theorem map_id (hl : ∀ (a : A) (m : M), LinearMap.id (R := R) (a • m) = AlgHom.id R A a • m)
    (hr : ∀ (a : A) (m : M), LinearMap.id (R := R) (op a • m) = op (AlgHom.id R A a) • m)
    (hφ : ∀ a b : A, LinearMap.id (R := R) (φ.val ![a, b]) =
      φ.val ![AlgHom.id R A a, AlgHom.id R A b]) :
    map (AlgHom.id R A) LinearMap.id hl hr hφ = AlgHom.id R (TwistedSqZeroExt φ.val) := by
  ext <;> simp

/-- The homomorphisms of twisted square-zero extensions compose. The hypotheses on the composite
are arguments, so that any proof of them can be used. -/
theorem map_comp_map {C P : Type*} [Ring C] [Algebra R C] [AddCommGroup P] [Module R P]
    [Module C P] [Module Cᵐᵒᵖ P] [IsScalarTower R C P] [IsScalarTower R Cᵐᵒᵖ P]
    [SMulCommClass C Cᵐᵒᵖ P] {χ : hochschildBimoduleCocycles R C P 2} (v : B →ₐ[R] C)
    (k : N →ₗ[R] P) (kl : ∀ (b : B) (n : N), k (b • n) = v b • k n)
    (kr : ∀ (b : B) (n : N), k (op b • n) = op (v b) • k n)
    (kψ : ∀ a b : B, k (ψ.val ![a, b]) = χ.val ![v a, v b])
    (cl : ∀ (a : A) (m : M), (k ∘ₗ h) (a • m) = v.comp u a • (k ∘ₗ h) m)
    (cr : ∀ (a : A) (m : M), (k ∘ₗ h) (op a • m) = op (v.comp u a) • (k ∘ₗ h) m)
    (cφ : ∀ a b : A, (k ∘ₗ h) (φ.val ![a, b]) = χ.val ![v.comp u a, v.comp u b]) :
    (map v k kl kr kψ).comp (map u h hl hr hφ) = map (v.comp u) (k ∘ₗ h) cl cr cφ := by
  ext <;> simp

end Map

end TwistedSqZeroExt

end TauCeti
