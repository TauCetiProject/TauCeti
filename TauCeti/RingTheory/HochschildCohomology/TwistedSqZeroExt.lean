/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.Bimodule
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.RingTheory.HochschildCohomology.Normalized

/-!
# Twisted square-zero extensions

Let `A` be an algebra over a commutative semiring `k`, `M` an `A`-bimodule (a left `A`-module
and a left `Aᵐᵒᵖ`-module, the right action of `a` being `op a • m`) and `f` a Hochschild
`2`-cochain, a `k`-bilinear map `A × A → M`. The **twisted square-zero extension** `A ⊕_f M` is
the `k`-module `A × M` with the multiplication

`(a, m) (a', m') = (a a', a m' + m a' + f(a, a'))`.

For `f = 0` this is Mathlib's `TrivSqZeroExt A M`. In general the multiplication is associative
exactly when `f` is a Hochschild cocycle (`TauCeti.TwistedSqZeroExt.mul_assoc_iff`); `A ⊕_f M`
is then a `k`-algebra with unit `(1, -f(1, 1))`, the first projection is a surjective
`k`-algebra map with the `k`-linear section `a ↦ (a, 0)`, and its kernel `0 × M` has square zero
and carries the given bimodule structure. These are the extensions classified by `HH²(A, M)`:
the algebra maps between `A ⊕_f M` and `A ⊕_{f'} M` compatible with the projections and the
inclusions of `M` are the shears `(a, m) ↦ (a, m + g a)`, and such a shear is multiplicative
exactly when `f - f' = δg`. Hence `A ⊕_f M ≅ A ⊕_{f'} M` over `A` and under `M` exactly when
`f - f'` is a coboundary, and the projection of `A ⊕_f M` has a `k`-algebra section exactly when
the class of `f` in `HH²(A, M)` vanishes.

## Main definitions

* `TauCeti.TwistedSqZeroExt f`: the twisted square-zero extension `A ⊕_f M` of a `2`-cochain `f`,
  with the multiplication above and the element `(1, -f(1, 1))` as `1`.
* `TauCeti.TwistedSqZeroExt.semiring`, `TauCeti.TwistedSqZeroExt.ring`,
  `TauCeti.TwistedSqZeroExt.algebra`: for a cocycle `f`, `A ⊕_f M` is a `k`-algebra.
* `TauCeti.TwistedSqZeroExt.fstHom`: the projection `A ⊕_f M → A` as a `k`-algebra map.
* `TauCeti.TwistedSqZeroExt.inlLinearMap`, `TauCeti.TwistedSqZeroExt.inrHom`: the `k`-linear maps
  `a ↦ (a, 0)` and `m ↦ (0, m)`.
* `TauCeti.TwistedSqZeroExt.algEquivTrivSqZeroExt`: `A ⊕_0 M ≃ TrivSqZeroExt A M`.
* `TauCeti.TwistedSqZeroExt.shearAlgEquiv`: for `f - f' = δg`, the isomorphism
  `(a, m) ↦ (a, m + g a)` from `A ⊕_f M` to `A ⊕_{f'} M`.

## Main results

* `TauCeti.TwistedSqZeroExt.mul_assoc_iff`: the multiplication of `A ⊕_f M` is associative if
  and only if `f` is a Hochschild `2`-cocycle.
* `TauCeti.TwistedSqZeroExt.range_inrHom`, `TauCeti.TwistedSqZeroExt.inr_mul_inr`,
  `TauCeti.TwistedSqZeroExt.mul_inr`, `TauCeti.TwistedSqZeroExt.inr_mul`: `M` is the kernel of
  the projection, an ideal of square zero on which `A ⊕_f M` acts through `A`.
* `TauCeti.TwistedSqZeroExt.exists_algEquiv_iff_sub_mem_hochschildBimoduleCoboundaries`:
  `A ⊕_f M ≅ A ⊕_{f'} M` compatibly with the projections and the inclusions of `M` if and only if
  `f - f'` is a Hochschild coboundary.
* `TauCeti.TwistedSqZeroExt.exists_section_iff_mem_hochschildBimoduleCoboundaries` and
  `TauCeti.TwistedSqZeroExt.exists_section_iff_mk_eq_zero`: the projection `A ⊕_f M → A` has a
  `k`-algebra section if and only if `f` is a coboundary, that is, `[f] = 0` in `HH²(A, M)`.

## References

* G. Hochschild, *On the cohomology groups of an associative algebra*, Annals of Mathematics 46
  (1945), 58--67, §6.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §5.5.
* C. A. Weibel, *An introduction to homological algebra*, §9.3.
-/

public section

open MulOpposite

namespace TauCeti

/-- The **twisted square-zero extension** `A ⊕_f M` of a `k`-algebra `A` by an `A`-bimodule `M`
along a Hochschild `2`-cochain `f`: the pairs `(a, m)`, multiplied by
`(a, m) (a', m') = (a a', a m' + m a' + f(a, a'))`. It is a `k`-algebra when `f` is a cocycle
(`TauCeti.TwistedSqZeroExt.algebra`), and for `f = 0` it is `TrivSqZeroExt A M`. -/
@[ext]
structure TwistedSqZeroExt {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [AddCommMonoid M] [Module k M] (f : (Fin 2 → A) →ₘₗ[k] M) where
  /-- The component of an element of `A ⊕_f M` in the algebra `A`. -/
  fst : A
  /-- The component of an element of `A ⊕_f M` in the bimodule `M`. -/
  snd : M

namespace TwistedSqZeroExt

section Additive

variable {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommMonoid M]
  [Module k M] {f : (Fin 2 → A) →ₘₗ[k] M}

variable (f) in
/-- The underlying set of `A ⊕_f M` is `A × M`. -/
def equivProd : TwistedSqZeroExt f ≃ A × M where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivProd_apply (x : TwistedSqZeroExt f) : equivProd f x = (x.fst, x.snd) :=
  (rfl)

@[simp] theorem equivProd_symm_apply (x : A × M) : (equivProd f).symm x = ⟨x.1, x.2⟩ :=
  (rfl)

instance : AddCommMonoid (TwistedSqZeroExt f) :=
  (equivProd f).addCommMonoid

instance : Module k (TwistedSqZeroExt f) :=
  (equivProd f).addEquiv.module k

@[simp] theorem fst_zero : (0 : TwistedSqZeroExt f).fst = 0 := (rfl)

@[simp] theorem snd_zero : (0 : TwistedSqZeroExt f).snd = 0 := (rfl)

@[simp] theorem fst_add (x y : TwistedSqZeroExt f) : (x + y).fst = x.fst + y.fst := (rfl)

@[simp] theorem snd_add (x y : TwistedSqZeroExt f) : (x + y).snd = x.snd + y.snd := (rfl)

@[simp] theorem fst_smul (r : k) (x : TwistedSqZeroExt f) : (r • x).fst = r • x.fst := (rfl)

@[simp] theorem snd_smul (r : k) (x : TwistedSqZeroExt f) : (r • x).snd = r • x.snd := (rfl)

/-- The element `(a, 0)` of `A ⊕_f M`. -/
def inl (a : A) : TwistedSqZeroExt f := ⟨a, 0⟩

/-- The element `(0, m)` of `A ⊕_f M`. -/
def inr (m : M) : TwistedSqZeroExt f := ⟨0, m⟩

@[simp] theorem fst_inl (a : A) : (inl a : TwistedSqZeroExt f).fst = a := (rfl)

@[simp] theorem snd_inl (a : A) : (inl a : TwistedSqZeroExt f).snd = 0 := (rfl)

@[simp] theorem fst_inr (m : M) : (inr m : TwistedSqZeroExt f).fst = 0 := (rfl)

@[simp] theorem snd_inr (m : M) : (inr m : TwistedSqZeroExt f).snd = m := (rfl)

/-- Every element is `(a, 0) + (0, m)`. -/
theorem inl_fst_add_inr_snd (x : TwistedSqZeroExt f) : inl x.fst + inr x.snd = x := by
  ext <;> simp

theorem inr_injective : Function.Injective (inr : M → TwistedSqZeroExt f) :=
  fun _ _ h ↦ congrArg snd h

@[simp] theorem inl_zero : (inl 0 : TwistedSqZeroExt f) = 0 := (rfl)

@[simp] theorem inr_zero : (inr 0 : TwistedSqZeroExt f) = 0 := (rfl)

@[simp] theorem inl_add (a b : A) : (inl (a + b) : TwistedSqZeroExt f) = inl a + inl b := by
  ext <;> simp

@[simp] theorem inr_add (m m' : M) : (inr (m + m') : TwistedSqZeroExt f) = inr m + inr m' := by
  ext <;> simp

@[simp] theorem inl_smul (r : k) (a : A) : (inl (r • a) : TwistedSqZeroExt f) = r • inl a := by
  ext <;> simp

@[simp] theorem inr_smul (r : k) (m : M) : (inr (r • m) : TwistedSqZeroExt f) = r • inr m := by
  ext <;> simp

variable (f) in
/-- The `k`-linear map `a ↦ (a, 0)`, a section of the projection `A ⊕_f M → A`
(`TauCeti.TwistedSqZeroExt.fstHom_comp_inlLinearMap`). It is multiplicative only up to `f`:
`(a, 0) (b, 0) = (a b, f(a, b))` (`TauCeti.TwistedSqZeroExt.inl_mul_inl`). -/
def inlLinearMap : A →ₗ[k] TwistedSqZeroExt f where
  toFun := inl
  map_add' := inl_add
  map_smul' := inl_smul

variable (f) in
/-- The `k`-linear inclusion `m ↦ (0, m)` of the bimodule into `A ⊕_f M`. -/
def inrHom : M →ₗ[k] TwistedSqZeroExt f where
  toFun := inr
  map_add' := inr_add
  map_smul' := inr_smul

variable (f) in
/-- The `k`-linear projection `(a, m) ↦ m`. -/
def sndHom : TwistedSqZeroExt f →ₗ[k] M where
  toFun := snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem inlLinearMap_apply (a : A) : inlLinearMap f a = inl a := (rfl)

@[simp] theorem inrHom_apply (m : M) : inrHom f m = inr m := (rfl)

@[simp] theorem sndHom_apply (x : TwistedSqZeroExt f) : sndHom f x = x.snd := (rfl)

end Additive

section AdditiveGroup

variable {k A M : Type*} [CommSemiring k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  {f : (Fin 2 → A) →ₘₗ[k] M}

instance : AddCommGroup (TwistedSqZeroExt f) :=
  (equivProd f).addCommGroup

@[simp] theorem fst_neg (x : TwistedSqZeroExt f) : (-x).fst = -x.fst := (rfl)

@[simp] theorem snd_neg (x : TwistedSqZeroExt f) : (-x).snd = -x.snd := (rfl)

@[simp] theorem fst_sub (x y : TwistedSqZeroExt f) : (x - y).fst = x.fst - y.fst := (rfl)

@[simp] theorem snd_sub (x y : TwistedSqZeroExt f) : (x - y).snd = x.snd - y.snd := (rfl)

end AdditiveGroup

section LinearShear

variable {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommGroup M]
  [Module k M]

/-- The linear shear `(a, m) ↦ (a, m + g a)` between two twisted extensions. -/
def shearLinearEquiv {f f' : (Fin 2 → A) →ₘₗ[k] M} (g : A →ₗ[k] M) :
    TwistedSqZeroExt f ≃ₗ[k] TwistedSqZeroExt f' where
  toFun x := ⟨x.fst, x.snd + g x.fst⟩
  invFun x := ⟨x.fst, x.snd - g x.fst⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp [add_add_add_comm]
  map_smul' r x := by ext <;> simp

@[simp] theorem shearLinearEquiv_apply {f f' : (Fin 2 → A) →ₘₗ[k] M} (g : A →ₗ[k] M)
    (x : TwistedSqZeroExt f) :
    (shearLinearEquiv (f' := f') g) x = ⟨x.fst, x.snd + g x.fst⟩ := (rfl)

@[simp] theorem shearLinearEquiv_symm_apply {f f' : (Fin 2 → A) →ₘₗ[k] M} (g : A →ₗ[k] M)
    (x : TwistedSqZeroExt f') :
    (shearLinearEquiv (f := f) g).symm x = ⟨x.fst, x.snd - g x.fst⟩ := (rfl)

end LinearShear

section Mul

variable {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommMonoid M]
  [Module k M] [Module A M] [Module Aᵐᵒᵖ M] {f : (Fin 2 → A) →ₘₗ[k] M}

/-- The twisted multiplication `(a, m) (a', m') = (a a', a m' + m a' + f(a, a'))`. -/
instance : Mul (TwistedSqZeroExt f) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst • y.snd + op y.fst • x.snd + f ![x.fst, y.fst]⟩⟩

@[simp] theorem fst_mul (x y : TwistedSqZeroExt f) : (x * y).fst = x.fst * y.fst := (rfl)

@[simp] theorem snd_mul (x y : TwistedSqZeroExt f) :
    (x * y).snd = x.fst • y.snd + op y.fst • x.snd + f ![x.fst, y.fst] := (rfl)

/-- The product of two elements `(a, 0)` and `(b, 0)` is `(a b, f(a, b))`. -/
theorem inl_mul_inl (a b : A) :
    (inl a * inl b : TwistedSqZeroExt f) = inl (a * b) + inr (f ![a, b]) := by
  ext <;> simp

/-- The bimodule `M` is an ideal of square zero. -/
theorem inr_mul_inr (m m' : M) : (inr m * inr m' : TwistedSqZeroExt f) = 0 := by
  ext <;> simp

/-- Left multiplication on `M` is the left action of the first component. -/
@[simp] theorem mul_inr (x : TwistedSqZeroExt f) (m : M) : x * inr m = inr (x.fst • m) := by
  ext <;> simp

/-- Right multiplication on `M` is the right action of the first component. -/
@[simp] theorem inr_mul (m : M) (x : TwistedSqZeroExt f) : inr m * x = inr (op x.fst • m) := by
  ext <;> simp

end Mul

section One

variable {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommGroup M]
  [Module k M] {f : (Fin 2 → A) →ₘₗ[k] M}

/-- The element `(1, -f(1, 1))`, the unit of `A ⊕_f M` when `f` is a cocycle. -/
instance : One (TwistedSqZeroExt f) := ⟨⟨1, -f ![1, 1]⟩⟩

@[simp] theorem fst_one : (1 : TwistedSqZeroExt f).fst = 1 := (rfl)

@[simp] theorem snd_one : (1 : TwistedSqZeroExt f).snd = -f ![1, 1] := (rfl)

/-- For a normalised cochain, `f(1, 1) = 0`, the unit is `(1, 0)`. -/
theorem one_eq_inl_one (h : f ![1, 1] = 0) : (1 : TwistedSqZeroExt f) = inl 1 := by
  ext <;> simp [h]

variable [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]

/-- **The twisted multiplication is associative exactly when the twist is a cocycle.** The
difference of the two bracketings of `(a, m) (b, n) (c, p)` is `(0, (δf)(a, b, c))`. -/
theorem mul_assoc_iff [SMulCommClass A Aᵐᵒᵖ M] :
    (∀ x y z : TwistedSqZeroExt f, x * y * z = x * (y * z)) ↔
      f ∈ hochschildBimoduleCocycles k A M 2 := by
  rw [mem_hochschildBimoduleCocycles_two_iff]
  refine ⟨fun h a b c ↦ ?_, fun h x y z ↦ ?_⟩
  · have habc := congrArg snd (h (inl a) (inl b) (inl c))
    simp only [snd_mul, fst_mul, fst_inl, snd_inl, smul_zero, add_zero, zero_add] at habc
    linear_combination (norm := abel) -habc
  · ext
    · simp [mul_assoc]
    · simp only [snd_mul, fst_mul, smul_add, op_mul, mul_smul, smul_comm x.fst (op z.fst)]
      linear_combination (norm := abel) -h x.fst y.fst z.fst

end One

section Algebra

variable {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommGroup M]
  [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- For a Hochschild `2`-cocycle `f`, the twisted square-zero extension `A ⊕_f M` is a semiring,
with unit `(1, -f(1, 1))`. -/
instance semiring (f : hochschildBimoduleCocycles k A M 2) :
    Semiring (TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M)) where
  mul_assoc := mul_assoc_iff.2 f.property
  one_mul x := by
    ext <;> simp [apply_one_left_eq_op_smul_of_mem_hochschildBimoduleCocycles_two f.property x.fst]
  mul_one x := by
    ext <;> simp [apply_one_right_eq_smul_of_mem_hochschildBimoduleCocycles_two f.property x.fst]
  left_distrib x y z := by
    ext
    · simp [mul_add]
    · simp only [snd_mul, snd_add, fst_add, smul_add, add_smul, op_add,
        MultilinearMap.map_vecCons_add_right]
      abel
  right_distrib x y z := by
    ext
    · simp [add_mul]
    · simp only [snd_mul, snd_add, fst_add, smul_add, add_smul,
        MultilinearMap.map_vecCons_add_left]
      abel
  zero_mul x := by
    ext <;> simp
  mul_zero x := by
    ext <;> simp

/-- For a Hochschild `2`-cocycle `f`, the twisted square-zero extension `A ⊕_f M` is a
`k`-algebra. -/
instance algebra (f : hochschildBimoduleCocycles k A M 2) :
    Algebra k (TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M)) :=
  Algebra.ofModule
    (fun r x y ↦ by
      ext
      · simp
      · simp [smul_add, smul_comm (op y.fst) r, MultilinearMap.map_vecCons_smul_left])
    (fun r x y ↦ by
      ext
      · simp
      · simp [smul_add, smul_comm x.fst r, MultilinearMap.map_vecCons_smul_right])

variable {f : hochschildBimoduleCocycles k A M 2}

@[simp] theorem fst_algebraMap (r : k) :
    (algebraMap k (TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M)) r).fst = algebraMap k A r := by
  simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem snd_algebraMap (r : k) :
    (algebraMap k (TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M)) r).snd =
      -(r • (f : (Fin 2 → A) →ₘₗ[k] M) ![1, 1]) := by
  simp [Algebra.algebraMap_eq_smul_one]

variable (f) in
/-- The projection `A ⊕_f M → A`, `(a, m) ↦ a`, as a `k`-algebra map. -/
def fstHom : TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M) →ₐ[k] A where
  toFun := fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' := fst_algebraMap

@[simp] theorem fstHom_apply (x : TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M)) :
    fstHom f x = x.fst := (rfl)

/-- The map `a ↦ (a, 0)` is a `k`-linear section of the projection. -/
theorem fstHom_comp_inlLinearMap :
    (fstHom f).toLinearMap ∘ₗ inlLinearMap (f : (Fin 2 → A) →ₘₗ[k] M) = LinearMap.id :=
  (rfl)

theorem fstHom_surjective : Function.Surjective (fstHom f) :=
  fun a ↦ ⟨inl a, rfl⟩

/-- The kernel of the projection is the image of the bimodule `M`. -/
theorem range_inrHom :
    LinearMap.range (inrHom (f : (Fin 2 → A) →ₘₗ[k] M)) =
      LinearMap.ker (fstHom f).toLinearMap := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x.snd, ?_⟩⟩
  · rintro ⟨m, rfl⟩
    simp [LinearMap.mem_ker]
  · ext
    · simpa using (LinearMap.mem_ker.1 hx).symm
    · simp

end Algebra

section Ring

variable {k A M : Type*} [CommSemiring k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- For a Hochschild `2`-cocycle `f` of a ring `A`, the twisted square-zero extension `A ⊕_f M`
is a ring. -/
instance ring (f : hochschildBimoduleCocycles k A M 2) :
    Ring (TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M)) :=
  { TwistedSqZeroExt.semiring f, (inferInstance : AddCommGroup (TwistedSqZeroExt _)) with }

end Ring

section TrivSqZeroExt

variable {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommGroup M]
  [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

variable (k A M) in
/-- The twisted square-zero extension along the zero cocycle is the trivial square-zero
extension `TrivSqZeroExt A M`. -/
def algEquivTrivSqZeroExt :
    TwistedSqZeroExt ((0 : hochschildBimoduleCocycles k A M 2) : (Fin 2 → A) →ₘₗ[k] M) ≃ₐ[k]
      TrivSqZeroExt A M where
  toFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd
  invFun x := ⟨x.fst, x.snd⟩
  left_inv x := by ext <;> simp
  right_inv x := TrivSqZeroExt.inl_fst_add_inr_snd_eq x
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp [add_add_add_comm]
  commutes' r := by
    ext <;> simp [Algebra.algebraMap_eq_smul_one]

-- Apply projection rules before simplifying the coerced zero cocycle in the indexed type.
@[simp↓] theorem fst_algEquivTrivSqZeroExt
    (x : TwistedSqZeroExt ((0 : hochschildBimoduleCocycles k A M 2) : (Fin 2 → A) →ₘₗ[k] M)) :
    (algEquivTrivSqZeroExt k A M x).fst = x.fst := by
  simp [algEquivTrivSqZeroExt]

@[simp↓] theorem snd_algEquivTrivSqZeroExt
    (x : TwistedSqZeroExt ((0 : hochschildBimoduleCocycles k A M 2) : (Fin 2 → A) →ₘₗ[k] M)) :
    (algEquivTrivSqZeroExt k A M x).snd = x.snd := by
  simp [algEquivTrivSqZeroExt]

@[simp↓] theorem fst_algEquivTrivSqZeroExt_symm (x : TrivSqZeroExt A M) :
    ((algEquivTrivSqZeroExt k A M).symm x).fst = x.fst := (rfl)

@[simp↓] theorem snd_algEquivTrivSqZeroExt_symm (x : TrivSqZeroExt A M) :
    ((algEquivTrivSqZeroExt k A M).symm x).snd = x.snd := (rfl)

end TrivSqZeroExt

section Shear

variable {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommGroup M]
  [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {f f' : (Fin 2 → A) →ₘₗ[k] M}

/-- The shear `(a, m) ↦ (a, m + g a)` from `A ⊕_f M` to `A ⊕_{f'} M` is multiplicative if and
only if `f - f' = δg`. -/
theorem shear_mul_iff (g : A →ₗ[k] M) :
    (∀ x y : TwistedSqZeroExt f,
      (⟨(x * y).fst, (x * y).snd + g (x * y).fst⟩ :
        TwistedSqZeroExt f') =
        ⟨x.fst, x.snd + g x.fst⟩ * ⟨y.fst, y.snd + g y.fst⟩) ↔
      f - f' =
        hochschildBimoduleCoboundary k A M 1
          (MultilinearMap.ofSubsingleton (RingHom.id k) A M 0 g) := by
  refine ⟨fun h ↦ MultilinearMap.ext_vecCons₂ fun a b ↦ ?_, fun h x y ↦ ?_⟩
  · have hab := congrArg snd (h (inl a) (inl b))
    simp only [snd_mul, fst_mul, fst_inl, snd_inl, smul_zero, add_zero, zero_add] at hab
    rw [sub_apply, hochschildBimoduleCoboundary_ofSubsingleton_vecCons]
    linear_combination (norm := abel) hab
  · have hxy := DFunLike.congr_fun h ![x.fst, y.fst]
    rw [sub_apply, hochschildBimoduleCoboundary_ofSubsingleton_vecCons] at hxy
    ext
    · simp
    · simp only [snd_mul, fst_mul, smul_add]
      linear_combination (norm := abel) hxy

end Shear

section Classification

variable {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [AddCommGroup M]
  [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] {f f' : hochschildBimoduleCocycles k A M 2}

/-- **Shears.** For cocycles with `f - f' = δg`, the map `(a, m) ↦ (a, m + g a)` is a
`k`-algebra isomorphism `A ⊕_f M ≃ A ⊕_{f'} M`, compatible with the projections to `A` and the
inclusions of `M`. -/
def shearAlgEquiv (g : A →ₗ[k] M)
    (h : (f : (Fin 2 → A) →ₘₗ[k] M) - f' =
      hochschildBimoduleCoboundary k A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id k) A M 0 g)) :
    TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M) ≃ₐ[k]
      TwistedSqZeroExt (f' : (Fin 2 → A) →ₘₗ[k] M) :=
  AlgEquiv.ofLinearEquiv (shearLinearEquiv g)
    (by
      ext
      · simp
      · have h1 := congr($h ![1, 1])
        simp only [sub_apply, hochschildBimoduleCoboundary_ofSubsingleton_vecCons,
          one_smul, mul_one, op_one] at h1
        simp only [shearLinearEquiv_apply, snd_one, fst_one]
        linear_combination (norm := abel) -h1)
    fun x y ↦ by simpa using (shear_mul_iff g).2 h x y

@[simp] theorem fst_shearAlgEquiv (g : A →ₗ[k] M)
    (h : (f : (Fin 2 → A) →ₘₗ[k] M) - f' =
      hochschildBimoduleCoboundary k A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id k) A M 0 g))
    (x : TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M)) :
    (shearAlgEquiv g h x).fst = x.fst := (rfl)

@[simp] theorem snd_shearAlgEquiv (g : A →ₗ[k] M)
    (h : (f : (Fin 2 → A) →ₘₗ[k] M) - f' =
      hochschildBimoduleCoboundary k A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id k) A M 0 g))
    (x : TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M)) :
    (shearAlgEquiv g h x).snd = x.snd + g x.fst := (rfl)

@[simp] theorem fst_shearAlgEquiv_symm (g : A →ₗ[k] M)
    (h : (f : (Fin 2 → A) →ₘₗ[k] M) - f' =
      hochschildBimoduleCoboundary k A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id k) A M 0 g))
    (x : TwistedSqZeroExt (f' : (Fin 2 → A) →ₘₗ[k] M)) :
    ((shearAlgEquiv g h).symm x).fst = x.fst := (rfl)

@[simp] theorem snd_shearAlgEquiv_symm (g : A →ₗ[k] M)
    (h : (f : (Fin 2 → A) →ₘₗ[k] M) - f' =
      hochschildBimoduleCoboundary k A M 1
        (MultilinearMap.ofSubsingleton (RingHom.id k) A M 0 g))
    (x : TwistedSqZeroExt (f' : (Fin 2 → A) →ₘₗ[k] M)) :
    ((shearAlgEquiv g h).symm x).snd = x.snd - g x.fst := (rfl)

/-- A `k`-algebra map `A ⊕_f M → A ⊕_{f'} M` compatible with the projections and the inclusions
of `M` is a shear, so `f - f'` is a coboundary. -/
theorem sub_mem_hochschildBimoduleCoboundaries_of_algHom
    (e : TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M) →ₐ[k]
      TwistedSqZeroExt (f' : (Fin 2 → A) →ₘₗ[k] M))
    (he₁ : ∀ x, (e x).fst = x.fst) (he₂ : ∀ m, e (inr m) = inr m) :
    (f : (Fin 2 → A) →ₘₗ[k] M) - f' ∈ hochschildBimoduleCoboundaries k A M 2 := by
  set g : A →ₗ[k] M := sndHom _ ∘ₗ e.toLinearMap ∘ₗ inlLinearMap _
  have he : ∀ x, e x = ⟨x.fst, x.snd + g x.fst⟩ := fun x ↦ by
    conv_lhs => rw [← inl_fst_add_inr_snd x]
    ext
    · simp [he₁]
    · simp [he₂, g, add_comm]
  refine mem_hochschildBimoduleCoboundaries_succ_iff.2
    ⟨MultilinearMap.ofSubsingleton (RingHom.id k) A M 0 g,
      ((shear_mul_iff g).1 fun x y ↦ ?_).symm⟩
  rw [← he, ← he, ← he, map_mul]

/-- **Classification up to isomorphism.** The extensions `A ⊕_f M` and `A ⊕_{f'} M` are
isomorphic as `k`-algebras compatibly with the projections to `A` and the inclusions of `M` if
and only if `f - f'` is a Hochschild coboundary. -/
theorem exists_algEquiv_iff_sub_mem_hochschildBimoduleCoboundaries :
    (∃ e : TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M) ≃ₐ[k]
        TwistedSqZeroExt (f' : (Fin 2 → A) →ₘₗ[k] M),
      (∀ x, (e x).fst = x.fst) ∧ ∀ m, e (inr m) = inr m) ↔
      (f : (Fin 2 → A) →ₘₗ[k] M) - f' ∈ hochschildBimoduleCoboundaries k A M 2 := by
  refine ⟨fun ⟨e, he₁, he₂⟩ ↦ sub_mem_hochschildBimoduleCoboundaries_of_algHom e.toAlgHom he₁ he₂,
    fun h ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := mem_hochschildBimoduleCoboundaries_succ_iff.1 h
  obtain ⟨g, rfl⟩ := (MultilinearMap.ofSubsingleton (RingHom.id k) A M (0 : Fin 1)).surjective φ
  exact ⟨shearAlgEquiv g hφ.symm, fun _ ↦ rfl, fun m ↦ by ext <;> simp⟩

/-- **Splitting.** The projection `A ⊕_f M → A` has a `k`-algebra section if and only if `f` is a
Hochschild coboundary. -/
theorem exists_section_iff_mem_hochschildBimoduleCoboundaries :
    (∃ s : A →ₐ[k] TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M), ∀ a, (s a).fst = a) ↔
      (f : (Fin 2 → A) →ₘₗ[k] M) ∈ hochschildBimoduleCoboundaries k A M 2 := by
  constructor
  · rintro ⟨s, hs⟩
    -- A section is `a ↦ (a, h a)`, and its multiplicativity says `f = δ(-h)`.
    refine mem_hochschildBimoduleCoboundaries_succ_iff.2
      ⟨MultilinearMap.ofSubsingleton (RingHom.id k) A M 0 (-(sndHom _ ∘ₗ s.toLinearMap)),
        MultilinearMap.ext_vecCons₂ fun a b ↦ ?_⟩
    have hab := congrArg snd (map_mul s a b)
    simp only [snd_mul, hs] at hab
    rw [hochschildBimoduleCoboundary_ofSubsingleton_vecCons]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, sndHom_apply, AlgHom.toLinearMap_apply,
      smul_neg]
    linear_combination (norm := abel) hab
  · intro hf
    -- Transport the section `inl` of `TrivSqZeroExt A M` along a shear.
    have h : (f : (Fin 2 → A) →ₘₗ[k] M) - ((0 : hochschildBimoduleCocycles k A M 2) : _) ∈
        hochschildBimoduleCoboundaries k A M 2 := by
      rwa [ZeroMemClass.coe_zero, sub_zero]
    obtain ⟨e, he₁, -⟩ := exists_algEquiv_iff_sub_mem_hochschildBimoduleCoboundaries.2 h
    refine ⟨(e.symm.toAlgHom.comp (algEquivTrivSqZeroExt k A M).symm.toAlgHom).comp
      (TrivSqZeroExt.inlAlgHom k A M), fun a ↦ ?_⟩
    have := he₁ (e.symm ((algEquivTrivSqZeroExt k A M).symm (TrivSqZeroExt.inl a)))
    rw [AlgEquiv.apply_symm_apply, fst_algEquivTrivSqZeroExt_symm,
      TrivSqZeroExt.fst_inl] at this
    simpa using this.symm

end Classification

section Cohomology

variable {k A M : Type*} [CommRing k] [Semiring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- **Splitting, cohomologically.** The projection `A ⊕_f M → A` has a `k`-algebra section if and
only if the class of `f` in `HH²(A, M)` is zero. -/
theorem exists_section_iff_mk_eq_zero {f : hochschildBimoduleCocycles k A M 2} :
    (∃ s : A →ₐ[k] TwistedSqZeroExt (f : (Fin 2 → A) →ₘₗ[k] M), ∀ a, (s a).fst = a) ↔
      hochschildBimoduleCohomology.mk k A M 2 f = 0 := by
  rw [hochschildBimoduleCohomology.mk_eq_zero_iff,
    exists_section_iff_mem_hochschildBimoduleCoboundaries]

end Cohomology

end TwistedSqZeroExt

end TauCeti
