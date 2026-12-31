/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.PiTensorProduct.Assoc
public import TauCeti.LinearAlgebra.PiTensorProduct.BaseChange
public import TauCeti.LinearAlgebra.PiTensorProduct.Option
public import TauCeti.LinearAlgebra.PiTensorProduct.Pi
public import TauCeti.LinearAlgebra.PiTensorProduct.Sigma
public import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul

/-!
# Algebra equivalences for indexed tensor products

The linear equivalences for reindexing, removing an empty index set, collapsing a singleton index
type, and splitting off one factor preserve the algebra structures on indexed tensor products.
Their algebra versions allow algebraic properties stable under binary tensor products to be proved
by induction on a finite index type.

These constructions upgrade Mathlib's `PiTensorProduct.reindex`, `PiTensorProduct.isEmptyEquiv`,
and `PiTensorProduct.subsingletonEquiv`, as well as `PiTensorProduct.optionEquiv`. Reindexing along
permutations gives the action of `Equiv.Perm ι` on a tensor power by algebra automorphisms
(`PiTensorProduct.permAlgEquiv`).

Applying algebra equivalences factorwise gives `PiTensorProduct.congrAlgEquiv`, the algebra
version of Mathlib's `PiTensorProduct.congr`, compatible with `PiTensorProduct.mapAlgHom` and
`PiTensorProduct.reindexAlgEquiv`; `PiTensorProduct.productMap` and `PiTensorProduct.mulAlgHom` are
likewise invariant under `PiTensorProduct.reindexAlgEquiv` and `PiTensorProduct.permAlgEquiv`;
for an arbitrary family of factor maps out of the reindexed factors,
`PiTensorProduct.productMap_reindexAlgEquiv'` transports the family back along the reindexing. On
tensor powers of a single commutative algebra, `PiTensorProduct.fiberwiseMul` commutes with
reindexing along a commuting square of index maps (`PiTensorProduct.reindex_fiberwiseMul`, bundled
as `PiTensorProduct.reindexAlgEquiv_comp_fiberwiseMul`).

For finite index types, the tensor product of the products `∀ j, A i j` of algebras is the product
over `p : Π i, κ i` of the algebras `⨂[R] i, A i (p i)` (`PiTensorProduct.piAlgEquiv`). This is the
algebra version of `PiTensorProduct.piLinearEquiv`. In particular, the tensor product of the split
algebras `κ i → R` is the split algebra of functions on `Π i, κ i`
(`PiTensorProduct.piScalarAlgEquiv`). On a tensor power of `κ → R`, permuting the factors becomes
precomposition on functions on `ι → κ`.

A finite tensor product of commutative algebras commutes with base change: for a commutative
`R`-algebra `T`, `T ⊗[R] ⨂[R] i, A i ≃ₐ[T] ⨂[T] i, T ⊗[R] A i`
(`PiTensorProduct.baseChangeAlgEquiv`), compatibly with permutations of the factors of a tensor
power. Its underlying linear equivalence is the base change `PiTensorProduct.baseChangeEquiv` of
modules (`PiTensorProduct.baseChangeAlgEquiv_toLinearEquiv`). Its inverse is built from the
coproduct property `PiTensorProduct.productMap`.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

variable {R : Type*} [CommSemiring R]

/-- Reindexing an indexed tensor product of algebras as an algebra equivalence. -/
noncomputable def reindexAlgEquiv {ι κ : Type*} (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (e : ι ≃ κ) :
    (⨂[R] i, A i) ≃ₐ[R] ⨂[R] j, A (e.symm j) :=
  AlgEquiv.ofLinearEquiv (reindex R A e) <|
    LinearMap.map_mul_iff _ |>.mpr <| by
      ext a b
      simp [tprod_mul_tprod, reindex_tprod, Pi.mul_def]

/-- The underlying linear equivalence of algebra reindexing is tensor reindexing. -/
@[simp]
theorem reindexAlgEquiv_toLinearEquiv {ι κ : Type*} (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (e : ι ≃ κ) :
    (reindexAlgEquiv (R := R) A e).toLinearEquiv = reindex R A e := (rfl)

/-- Reindexing preserves the labels of the entries of a pure tensor. -/
@[simp]
theorem reindexAlgEquiv_tprod {ι κ : Type*} (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (e : ι ≃ κ) (a : ∀ i, A i) :
    reindexAlgEquiv A e (tprod R a) = tprod R (fun j ↦ a (e.symm j)) := by
  simp [reindexAlgEquiv, reindex_tprod]

/-- Reattaching the original index labels recovers the original pure tensor. -/
@[simp]
theorem reindexAlgEquiv_symm_tprod {ι κ : Type*} (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (e : ι ≃ κ) (a : ∀ i, A i) :
    (reindexAlgEquiv (R := R) A e).symm (tprod R (fun j ↦ a (e.symm j))) = tprod R a := by
  rw [AlgEquiv.symm_apply_eq, reindexAlgEquiv_tprod]

/-- Reindexing along `e` moves the factor inclusion at `i` to the factor inclusion at `e i`. It is
a pre-simp lemma since `singleAlgHom_apply` would otherwise rewrite the factor inclusion first. -/
@[simp↓]
theorem reindexAlgEquiv_singleAlgHom {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {A : Type*}
    [Semiring A] [Algebra R A] (e : ι ≃ κ) (i : ι) (a : A) :
    reindexAlgEquiv (R := R) (fun _ ↦ A) e (singleAlgHom i a) = singleAlgHom (e i) a := by
  rw [singleAlgHom_apply, singleAlgHom_apply, reindexAlgEquiv_tprod, MonoidHom.mulSingle_apply,
    MonoidHom.mulSingle_apply]
  have := Pi.mulSingle_comp_equiv e.symm i a
  rw [Equiv.symm_symm] at this
  exact congrArg (tprod R) this

section Congr

variable {ι : Type*} {A B : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
  [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]

/-- The tensor product of a family of algebra equivalences `A i ≃ₐ[R] B i`, as an algebra
equivalence. This upgrades Mathlib's `PiTensorProduct.congr`. -/
noncomputable def congrAlgEquiv (e : ∀ i, A i ≃ₐ[R] B i) : (⨂[R] i, A i) ≃ₐ[R] ⨂[R] i, B i :=
  AlgEquiv.ofLinearEquiv (congr fun i ↦ (e i).toLinearEquiv) <|
    LinearMap.map_mul_iff _ |>.mpr <| by
      ext a b
      simp [tprod_mul_tprod, congr_tprod, Pi.mul_def]

/-- The underlying linear equivalence of `PiTensorProduct.congrAlgEquiv` is
`PiTensorProduct.congr`. -/
@[simp]
theorem congrAlgEquiv_toLinearEquiv (e : ∀ i, A i ≃ₐ[R] B i) :
    (congrAlgEquiv e).toLinearEquiv = congr fun i ↦ (e i).toLinearEquiv := (rfl)

/-- `PiTensorProduct.congrAlgEquiv e` applies `e i` to the factor in slot `i` of a pure tensor. -/
@[simp]
theorem congrAlgEquiv_tprod (e : ∀ i, A i ≃ₐ[R] B i) (a : ∀ i, A i) :
    congrAlgEquiv e (tprod R a) = tprod R fun i ↦ e i (a i) :=
  congr_tprod _ a

/-- `PiTensorProduct.congrAlgEquiv e` sends `a` in the slot `i` to `e i a` in the slot `i`. It is
a pre-simp lemma since `singleAlgHom_apply` would otherwise rewrite the factor inclusion first. -/
@[simp↓]
theorem congrAlgEquiv_singleAlgHom [DecidableEq ι] (e : ∀ i, A i ≃ₐ[R] B i) (i : ι) (a : A i) :
    congrAlgEquiv e (singleAlgHom i a) = singleAlgHom i (e i a) := by
  rw [singleAlgHom_apply, congrAlgEquiv_tprod, singleAlgHom_apply]
  congr 1
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne h]

/-- The underlying algebra homomorphism of `PiTensorProduct.congrAlgEquiv` is
`PiTensorProduct.mapAlgHom`. -/
@[simp]
theorem congrAlgEquiv_toAlgHom (f : ∀ i, A i ≃ₐ[R] B i) :
    (congrAlgEquiv f).toAlgHom = mapAlgHom fun i ↦ (f i).toAlgHom :=
  AlgHom.toLinearMap_injective <| ext <| MultilinearMap.ext fun a ↦ by simp

variable (R A) in
/-- `PiTensorProduct.congrAlgEquiv` of the identity equivalences is `AlgEquiv.refl`. -/
@[simp]
theorem congrAlgEquiv_refl :
    congrAlgEquiv (fun i ↦ AlgEquiv.refl (A₁ := A i) (R := R)) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective <| by simp

/-- `PiTensorProduct.congrAlgEquiv` respects slotwise transitivity of algebra equivalences. -/
theorem congrAlgEquiv_trans {C : ι → Type*} [∀ i, Semiring (C i)] [∀ i, Algebra R (C i)]
    (f : ∀ i, A i ≃ₐ[R] B i) (g : ∀ i, B i ≃ₐ[R] C i) :
    congrAlgEquiv (fun i ↦ (f i).trans (g i)) = (congrAlgEquiv f).trans (congrAlgEquiv g) :=
  AlgEquiv.toLinearMap_injective <| ext <| MultilinearMap.ext fun a ↦ by simp

/-- The inverse of `PiTensorProduct.congrAlgEquiv` is `congrAlgEquiv` of the slotwise inverses. -/
@[simp]
theorem congrAlgEquiv_symm (f : ∀ i, A i ≃ₐ[R] B i) :
    (congrAlgEquiv f).symm = congrAlgEquiv fun i ↦ (f i).symm :=
  AlgEquiv.ext fun y ↦ (AlgEquiv.symm_apply_eq _).2 <| by
    simp [← AlgEquiv.trans_apply, ← congrAlgEquiv_trans]

/-- Reindexing an indexed tensor product commutes with applying a family of algebra maps in the
slots. -/
theorem reindexAlgEquiv_mapAlgHom {κ : Type*} (e : ι ≃ κ) (f : ∀ i, A i →ₐ[R] B i)
    (x : ⨂[R] i, A i) :
    reindexAlgEquiv B e (mapAlgHom f x) =
      mapAlgHom (fun j ↦ f (e.symm j)) (reindexAlgEquiv A e x) := by
  induction x using PiTensorProduct.induction_on <;> simp [*]

/-- Reindexing followed by slotwise algebra equivalences equals slotwise algebra equivalences
followed by reindexing. -/
theorem reindexAlgEquiv_trans_congrAlgEquiv {κ : Type*} (e : ι ≃ κ) (f : ∀ i, A i ≃ₐ[R] B i) :
    (reindexAlgEquiv (R := R) A e).trans (congrAlgEquiv fun j ↦ f (e.symm j)) =
      (congrAlgEquiv f).trans (reindexAlgEquiv (R := R) B e) :=
  AlgEquiv.toLinearMap_injective <| ext <| MultilinearMap.ext fun a ↦ by simp

end Congr

section Perm

variable {ι : Type*} (A : Type*) [Semiring A] [Algebra R A]

/-- The permutations of `ι` act on the tensor power `⨂[R] _ : ι, A` by algebra automorphisms:
`σ` moves the factor in slot `i` to slot `σ i`. This is `PiTensorProduct.reindexAlgEquiv` along
`σ`, made multiplicative in `σ`. -/
noncomputable def permAlgEquiv : Equiv.Perm ι →* (⨂[R] _ : ι, A) ≃ₐ[R] ⨂[R] _ : ι, A where
  toFun σ := reindexAlgEquiv (fun _ ↦ A) σ
  map_one' := AlgEquiv.ext fun x ↦ by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r x => simp [Equiv.Perm.one_def]
    | add x y hx hy => simp only [map_add, hx, hy]
  map_mul' σ τ := AlgEquiv.ext fun x ↦ by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r x => simp [Equiv.Perm.mul_def]
    | add x y hx hy => simp only [map_add, hx, hy]

variable {A}

/-- The underlying linear equivalence of a permutation of the factors is tensor reindexing. -/
@[simp]
theorem permAlgEquiv_toLinearEquiv (σ : Equiv.Perm ι) :
    (permAlgEquiv (R := R) A σ).toLinearEquiv = reindex R (fun _ ↦ A) σ := (rfl)

/-- A permutation `σ` sends the pure tensor `⨂ₜ xᵢ` to the pure tensor with `x (σ⁻¹ j)` in
slot `j`. -/
@[simp]
theorem permAlgEquiv_tprod (σ : Equiv.Perm ι) (x : ι → A) :
    permAlgEquiv (R := R) A σ (tprod R x) = tprod R (x ∘ σ.symm) :=
  reindexAlgEquiv_tprod (fun _ ↦ A) σ x

/-- A permutation `σ` moves the factor inclusion at `i` to the factor inclusion at `σ i`. -/
@[simp↓]
theorem permAlgEquiv_singleAlgHom [DecidableEq ι] (σ : Equiv.Perm ι) (i : ι) (a : A) :
    permAlgEquiv (R := R) A σ (singleAlgHom i a) = singleAlgHom (σ i) a :=
  reindexAlgEquiv_singleAlgHom σ i a

/-- Permuting the factors of a tensor power commutes with applying the same algebra equivalence
to every factor. -/
theorem congrAlgEquiv_permAlgEquiv {B : Type*} [Semiring B] [Algebra R B] (e : A ≃ₐ[R] B)
    (σ : Equiv.Perm ι) (x : ⨂[R] _ : ι, A) :
    congrAlgEquiv (fun _ ↦ e) (permAlgEquiv A σ x) =
      permAlgEquiv B σ (congrAlgEquiv (fun _ ↦ e) x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x => simp [Function.comp_def]
  | add x y hx hy => simp only [map_add, hx, hy]

end Perm

section ProductMap

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {A : σ → Type*}
  [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
  {S : Type*} [CommSemiring S] [Algebra R S]

/-- `PiTensorProduct.productMap` is invariant under `PiTensorProduct.reindexAlgEquiv`. -/
@[simp]
theorem productMap_reindexAlgEquiv (e : σ ≃ τ) (f : ∀ i, A i →ₐ[R] S) (x : ⨂[R] i, A i) :
    productMap (fun j ↦ f (e.symm j)) (reindexAlgEquiv (R := R) A e x) = productMap f x := by
  rw [← AlgEquiv.toLinearEquiv_apply, reindexAlgEquiv_toLinearEquiv, productMap_reindex]

/-- Precomposing `PiTensorProduct.productMap` with `PiTensorProduct.reindexAlgEquiv` reindexes the
family of factor maps. -/
@[simp]
theorem productMap_comp_reindexAlgEquiv (e : σ ≃ τ) (f : ∀ i, A i →ₐ[R] S) :
    (productMap (fun j ↦ f (e.symm j))).comp (reindexAlgEquiv (R := R) A e).toAlgHom =
      productMap f :=
  AlgHom.ext <| productMap_reindexAlgEquiv e f

/-- `PiTensorProduct.productMap g` after `PiTensorProduct.reindexAlgEquiv` along `e`, for any family
`g` of factor maps out of the reindexed factors: it is the product map of `g` transported back
along `e` by `Equiv.piCongrLeft'`. Its simp priority is low, so that `simp` uses the cast-free
`PiTensorProduct.productMap_reindexAlgEquiv` when the factor maps have the form `f (e.symm j)`. -/
@[simp low]
theorem productMap_reindexAlgEquiv' (e : σ ≃ τ) (g : ∀ j, A (e.symm j) →ₐ[R] S)
    (x : ⨂[R] i, A i) :
    productMap g (reindexAlgEquiv (R := R) A e x) =
      productMap ((e.piCongrLeft' fun i ↦ A i →ₐ[R] S).symm g) x := by
  rw [← AlgEquiv.toLinearEquiv_apply, reindexAlgEquiv_toLinearEquiv, productMap_reindex']

/-- Precomposing `PiTensorProduct.productMap g` with `PiTensorProduct.reindexAlgEquiv` along `e`,
for any family `g` of factor maps out of the reindexed factors, transports `g` back along `e` by
`Equiv.piCongrLeft'`. This is the bundled form of `PiTensorProduct.productMap_reindexAlgEquiv'`. -/
@[simp low]
theorem productMap_comp_reindexAlgEquiv' (e : σ ≃ τ) (g : ∀ j, A (e.symm j) →ₐ[R] S) :
    (productMap g).comp (reindexAlgEquiv (R := R) A e).toAlgHom =
      productMap ((e.piCongrLeft' fun i ↦ A i →ₐ[R] S).symm g) :=
  AlgHom.ext <| productMap_reindexAlgEquiv' e g

end ProductMap

section MulAlgHom

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {B : Type*} [CommSemiring B] [Algebra R B]

/-- `PiTensorProduct.mulAlgHom` is invariant under `PiTensorProduct.reindexAlgEquiv`. -/
@[simp]
theorem mulAlgHom_reindexAlgEquiv (e : σ ≃ τ) (x : ⨂[R] _ : σ, B) :
    mulAlgHom (R := R) (reindexAlgEquiv (R := R) (fun _ ↦ B) e x) = mulAlgHom (R := R) x := by
  rw [mulAlgHom_def, mulAlgHom_def]
  exact productMap_reindexAlgEquiv e (fun _ ↦ AlgHom.id R B) x

/-- Precomposing `PiTensorProduct.mulAlgHom` with `PiTensorProduct.reindexAlgEquiv` recovers
`PiTensorProduct.mulAlgHom`. -/
@[simp]
theorem mulAlgHom_comp_reindexAlgEquiv (e : σ ≃ τ) :
    (mulAlgHom (R := R) (σ := τ) (B := B)).comp (reindexAlgEquiv (R := R) (fun _ ↦ B) e).toAlgHom =
      mulAlgHom (R := R) (σ := σ) (B := B) := by
  rw [mulAlgHom_def, mulAlgHom_def]
  exact productMap_comp_reindexAlgEquiv e (fun _ ↦ AlgHom.id R B)

/-- `PiTensorProduct.mulAlgHom` is invariant under permuting the factors of a finite tensor power
by `PiTensorProduct.permAlgEquiv`. -/
@[simp]
theorem mulAlgHom_permAlgEquiv (π : Equiv.Perm σ) (x : ⨂[R] _ : σ, B) :
    mulAlgHom (R := R) (permAlgEquiv (R := R) B π x) = mulAlgHom (R := R) x := by
  rw [← AlgEquiv.toLinearEquiv_apply, permAlgEquiv_toLinearEquiv, mulAlgHom_reindex]

end MulAlgHom

section FiberwiseMul

variable {σ τ σ' τ' : Type*} [Fintype σ] [DecidableEq τ] [Fintype σ'] [DecidableEq τ']
  {B : Type*} [CommSemiring B] [Algebra R B]

/-- For tensor powers of a commutative `R`-algebra `B`, `PiTensorProduct.fiberwiseMul` is natural
in the index map: reindexing along bijections of the source and target carries multiplication
along `f` to multiplication along `f'` when the square `eτ ∘ f = f' ∘ eσ` commutes. This is the
bundled form of `PiTensorProduct.reindex_fiberwiseMul`. -/
theorem reindexAlgEquiv_comp_fiberwiseMul (eσ : σ ≃ σ') (eτ : τ ≃ τ') {f : σ → τ}
    {f' : σ' → τ'} (h : eτ ∘ f = f' ∘ eσ) :
    (reindexAlgEquiv (R := R) (fun _ ↦ B) eτ).toAlgHom.comp (fiberwiseMul (A := fun _ ↦ B) f) =
      (fiberwiseMul (A := fun _ ↦ B) f').comp (reindexAlgEquiv (fun _ ↦ B) eσ).toAlgHom := by
  classical
  -- Both composites send the factor inclusion at `i` to the factor inclusion at `eτ (f i)`.
  refine algHom_ext fun i ↦ AlgHom.ext fun a ↦ ?_
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, fiberwiseMul_singleAlgHom,
    reindexAlgEquiv_singleAlgHom]
  exact congrArg (singleAlgHom · a) (congr_fun h i)

/-- For tensor powers of a commutative `R`-algebra `B`, `PiTensorProduct.fiberwiseMul` is natural
in the index map: reindexing along bijections of the source and target carries multiplication
along `f` to multiplication along `f'` when the square `eτ ∘ f = f' ∘ eσ` commutes. -/
theorem reindex_fiberwiseMul (eσ : σ ≃ σ') (eτ : τ ≃ τ') {f : σ → τ} {f' : σ' → τ'}
    (h : eτ ∘ f = f' ∘ eσ) (x : ⨂[R] _ : σ, B) :
    reindex R (fun _ ↦ B) eτ (fiberwiseMul (R := R) (A := fun _ ↦ B) f x) =
      fiberwiseMul (A := fun _ ↦ B) f' (reindex R (fun _ ↦ B) eσ x) := by
  simpa only [← reindexAlgEquiv_toLinearEquiv, AlgEquiv.toLinearEquiv_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom] using DFunLike.congr_fun (reindexAlgEquiv_comp_fiberwiseMul eσ eτ h) x

end FiberwiseMul

/-- The tensor product over an empty family of algebras is the base algebra. -/
noncomputable def isEmptyAlgEquiv (ι : Type*) [IsEmpty ι] (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] : (⨂[R] i, A i) ≃ₐ[R] R :=
  AlgEquiv.ofLinearEquiv (isEmptyEquiv ι) <|
    LinearMap.map_mul_iff _ |>.mpr <| by
      ext a b
      simp [tprod_mul_tprod, isEmptyEquiv_apply_tprod]

/-- The empty-family algebra equivalence has the usual empty-family linear equivalence. -/
@[simp]
theorem isEmptyAlgEquiv_toLinearEquiv (ι : Type*) [IsEmpty ι] (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    (isEmptyAlgEquiv (R := R) ι A).toLinearEquiv = isEmptyEquiv ι := (rfl)

/-- An empty pure tensor is the multiplicative unit. -/
@[simp]
theorem isEmptyAlgEquiv_tprod (ι : Type*) [IsEmpty ι] (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (a : ∀ i, A i) :
    isEmptyAlgEquiv ι A (tprod R a) = 1 := by
  simp [isEmptyAlgEquiv, isEmptyEquiv_apply_tprod]

/-- The inverse empty-family equivalence sends a scalar to that scalar times the empty tensor. -/
@[simp]
theorem isEmptyAlgEquiv_symm_apply (ι : Type*) [IsEmpty ι] (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (r : R) :
    (isEmptyAlgEquiv (R := R) ι A).symm r = r • 1 := by
  apply (isEmptyAlgEquiv (R := R) ι A).injective
  simp

/-- The tensor product over a subsingleton index type with element `i₀` is isomorphic as an
algebra to `A i₀`. -/
noncomputable def subsingletonAlgEquiv {ι : Type*} [Subsingleton ι] (i₀ : ι) (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] : (⨂[R] i, A i) ≃ₐ[R] A i₀ :=
  AlgEquiv.ofLinearEquiv (subsingletonEquiv i₀) <|
    LinearMap.map_mul_iff _ |>.mpr <| by
      ext a b
      simp [tprod_mul_tprod, subsingletonEquiv_apply_tprod, Pi.mul_def]

/-- The subsingleton algebra equivalence has `PiTensorProduct.subsingletonEquiv` as its underlying
linear equivalence. -/
@[simp]
theorem subsingletonAlgEquiv_toLinearEquiv {ι : Type*} [Subsingleton ι] (i₀ : ι) (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    (subsingletonAlgEquiv (R := R) i₀ A).toLinearEquiv = subsingletonEquiv i₀ := (rfl)

/-- Evaluating `PiTensorProduct.subsingletonAlgEquiv` on a pure tensor reads off its entry at
`i₀`. -/
@[simp]
theorem subsingletonAlgEquiv_tprod {ι : Type*} [Subsingleton ι] (i₀ : ι) (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (a : ∀ i, A i) :
    subsingletonAlgEquiv (R := R) i₀ A (tprod R a) = a i₀ := by
  simp [subsingletonAlgEquiv, subsingletonEquiv_apply_tprod]

/-- `PiTensorProduct.subsingletonAlgEquiv` is left inverse to the factor inclusion at `i₀`. It is
a pre-simp lemma since `singleAlgHom_apply` would otherwise rewrite the factor inclusion first. -/
@[simp↓]
theorem subsingletonAlgEquiv_singleAlgHom {ι : Type*} [Subsingleton ι] [DecidableEq ι] (i₀ : ι)
    (A : ι → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (a : A i₀) :
    subsingletonAlgEquiv (R := R) i₀ A (singleAlgHom i₀ a) = a := by
  rw [singleAlgHom_apply, subsingletonAlgEquiv_tprod, MonoidHom.mulSingle_apply,
    Pi.mulSingle_eq_same]

/-- The inverse of `PiTensorProduct.subsingletonAlgEquiv` is the factor inclusion
`PiTensorProduct.singleAlgHom i₀`, sending `a` to the pure tensor `tprod R (Pi.mulSingle i₀ a)`.

This is an explicit rewrite rule rather than a `simp` lemma because
`subsingletonAlgEquiv_symm_apply'` is the `simp` normal form for constant families, mirroring
`PiTensorProduct.subsingletonEquiv_symm_apply`. -/
theorem subsingletonAlgEquiv_symm_apply {ι : Type*} [Subsingleton ι] [DecidableEq ι] (i₀ : ι)
    (A : ι → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (a : A i₀) :
    (subsingletonAlgEquiv (R := R) i₀ A).symm a = singleAlgHom i₀ a := by
  rw [AlgEquiv.symm_apply_eq, subsingletonAlgEquiv_singleAlgHom]

/-- For a constant family, the inverse of `PiTensorProduct.subsingletonAlgEquiv` sends `b` to the
constant pure tensor with entry `b`. -/
@[simp]
theorem subsingletonAlgEquiv_symm_apply' {ι : Type*} [Subsingleton ι] (i₀ : ι) {B : Type*}
    [Semiring B] [Algebra R B] (b : B) :
    (subsingletonAlgEquiv (R := R) i₀ (fun _ ↦ B)).symm b = tprod R fun _ ↦ b := by
  rw [AlgEquiv.symm_apply_eq, subsingletonAlgEquiv_tprod]

/-- Splitting off the factor at `none` of an indexed tensor product of algebras. -/
noncomputable def optionAlgEquiv {ι : Type*} (A : Option ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    (⨂[R] i, A i) ≃ₐ[R] (⨂[R] i, A (some i)) ⊗[R] A none :=
  AlgEquiv.ofLinearEquiv (optionEquiv A) <|
    LinearMap.map_mul_iff _ |>.mpr <| by
      ext a b
      simp [tprod_mul_tprod, optionEquiv_tprod, Algebra.TensorProduct.tmul_mul_tmul, Pi.mul_def]

/-- The underlying linear equivalence splits off the same factor at `none`. -/
@[simp]
theorem optionAlgEquiv_toLinearEquiv {ι : Type*} (A : Option ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    (optionAlgEquiv (R := R) A).toLinearEquiv = optionEquiv A := (rfl)

/-- Splitting off a factor of a pure tensor separates the `some` entries from the `none` entry. -/
@[simp]
theorem optionAlgEquiv_tprod {ι : Type*} (A : Option ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (a : ∀ i, A i) :
    optionAlgEquiv (R := R) A (tprod R a) = tprod R (fun i ↦ a (some i)) ⊗ₜ a none := by
  simp [optionAlgEquiv]

/-- Reattaching the separated factor recovers the original pure tensor. -/
@[simp]
theorem optionAlgEquiv_symm_tmul {ι : Type*} (A : Option ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (a : ∀ i, A i) :
    (optionAlgEquiv (R := R) A).symm (tprod R (fun i ↦ a (some i)) ⊗ₜ a none) = tprod R a := by
  rw [AlgEquiv.symm_apply_eq, optionAlgEquiv_tprod]

section Sigma

variable {ι : Type*} [Finite ι] {κ : ι → Type*} (A : ∀ i, κ i → Type*)
  [∀ i j, Semiring (A i j)] [∀ i j, Algebra R (A i j)]

/-- Flatten an iterated indexed tensor product of `R`-algebras over a dependent sum, upgrading
`PiTensorProduct.sigmaEquiv` to an `R`-algebra equivalence. Only the outer index `ι` must be
finite, and the algebras need not be commutative. -/
noncomputable def sigmaAlgEquiv :
    (⨂[R] i : ι, ⨂[R] j : κ i, A i j) ≃ₐ[R] (⨂[R] p : Σ i, κ i, A p.1 p.2) :=
  AlgEquiv.ofLinearEquiv (sigmaEquiv (R := R) (M := A))
    (LinearMap.map_mul_iff _ |>.mpr <| ext_sigma_tprod fun m ↦ ext_sigma_tprod fun n ↦ by
      simp [tprod_mul_tprod, Pi.mul_def])

/-- The underlying linear equivalence of `PiTensorProduct.sigmaAlgEquiv` is
`PiTensorProduct.sigmaEquiv`. -/
@[simp]
theorem sigmaAlgEquiv_toLinearEquiv :
    (sigmaAlgEquiv (R := R) A).toLinearEquiv = sigmaEquiv (R := R) (M := A) := (rfl)

/-- Flattening a tensor of fibrewise pure tensors via `PiTensorProduct.sigmaAlgEquiv` produces the
corresponding pure tensor on the dependent sum. -/
@[simp]
theorem sigmaAlgEquiv_tprod (m : ∀ i j, A i j) :
    sigmaAlgEquiv (R := R) A (tprod R fun i ↦ tprod R (m i)) =
      tprod R (fun p : Σ i, κ i ↦ m p.1 p.2) := by
  rw [← AlgEquiv.toLinearEquiv_apply, sigmaAlgEquiv_toLinearEquiv, sigmaEquiv_tprod]

/-- The inverse of `PiTensorProduct.sigmaAlgEquiv` forms one inner pure tensor in each outer
coordinate. -/
@[simp]
theorem sigmaAlgEquiv_symm_tprod (m : ∀ p : Σ i, κ i, A p.1 p.2) :
    (sigmaAlgEquiv (R := R) A).symm (tprod R m) = tprod R (fun i ↦ tprod R fun j ↦ m ⟨i, j⟩) := by
  rw [AlgEquiv.symm_apply_eq, sigmaAlgEquiv_tprod]

end Sigma

section Prod

variable {ι κ : Type*} [Finite ι] (A : Type*) [Semiring A] [Algebra R A]

/-- Flatten an iterated tensor power of an `R`-algebra along a finite outer index to the tensor
power indexed by the product, upgrading `PiTensorProduct.prodEquiv` to an `R`-algebra equivalence.
The inner index can be arbitrary, and `A` need not be commutative. -/
noncomputable def prodAlgEquiv : (⨂[R] _ : ι, ⨂[R] _ : κ, A) ≃ₐ[R] (⨂[R] _ : ι × κ, A) :=
  (sigmaAlgEquiv (R := R) (fun (_ : ι) (_ : κ) ↦ A)).trans
    (reindexAlgEquiv (R := R) (fun _ ↦ A) (Equiv.sigmaEquivProd ι κ))

/-- The underlying linear equivalence of `PiTensorProduct.prodAlgEquiv` is
`PiTensorProduct.prodEquiv`. -/
@[simp]
theorem prodAlgEquiv_toLinearEquiv :
    (prodAlgEquiv (R := R) (ι := ι) (κ := κ) A).toLinearEquiv =
      prodEquiv (R := R) (M := A) (ι := ι) (κ := κ) := by
  rw [prodAlgEquiv, AlgEquiv.toLinearEquiv_trans, sigmaAlgEquiv_toLinearEquiv,
    reindexAlgEquiv_toLinearEquiv, prodEquiv_def]

/-- Flattening a tensor of pure tensors via `PiTensorProduct.prodAlgEquiv` concatenates the two
index coordinates. -/
@[simp]
theorem prodAlgEquiv_tprod (m : ι → κ → A) :
    prodAlgEquiv (R := R) A (tprod R fun i ↦ tprod R (m i)) =
      tprod R (fun p : ι × κ ↦ m p.1 p.2) := by
  simp [prodAlgEquiv]

/-- The inverse of `PiTensorProduct.prodAlgEquiv` forms the inner pure tensor in each outer
coordinate. -/
@[simp]
theorem prodAlgEquiv_symm_tprod (m : ι × κ → A) :
    (prodAlgEquiv (R := R) (ι := ι) (κ := κ) A).symm (tprod R m) =
      tprod R (fun i ↦ tprod R fun j ↦ m (i, j)) := by
  rw [AlgEquiv.symm_apply_eq, prodAlgEquiv_tprod]

end Prod

section Pi

variable {ι : Type*} [Finite ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
  {A : ∀ i, κ i → Type*} [∀ i j, Semiring (A i j)] [∀ i j, Algebra R (A i j)]

variable (R A) in
/-- For finite index types, a tensor product of finite products of algebras is the product of the
tensor products: the component at `p` of the pure tensor `⨂ₜ fᵢ` is `⨂ₜ fᵢ (p i)`. -/
noncomputable def piAlgEquiv : (⨂[R] i, ∀ j, A i j) ≃ₐ[R] ∀ p : ∀ i, κ i, ⨂[R] i, A i (p i) :=
  AlgEquiv.ofLinearEquiv (piLinearEquiv R A) <|
    LinearMap.map_mul_iff _ |>.mpr <| by
      ext f g p
      simp [tprod_mul_tprod, piLinearEquiv_tprod, Pi.mul_def]

/-- The component at `p` of `PiTensorProduct.piAlgEquiv` sends `⨂ₜ fᵢ` to `⨂ₜ fᵢ (p i)`. -/
@[simp]
theorem piAlgEquiv_tprod (f : ∀ i j, A i j) (p : ∀ i, κ i) :
    piAlgEquiv R A (tprod R f) p = tprod R fun i ↦ f i (p i) := by
  rw [piAlgEquiv, AlgEquiv.ofLinearEquiv_apply, piLinearEquiv_tprod]

section Single

variable [∀ i, DecidableEq (κ i)] [DecidableEq (∀ i, κ i)]

/-- `PiTensorProduct.piAlgEquiv` sends a pure tensor of families that are zero outside `p i` to the
family that is zero outside `p`. -/
@[simp]
theorem piAlgEquiv_tprod_single (p : ∀ i, κ i) (x : ∀ i, A i (p i)) :
    piAlgEquiv R A (tprod R fun i ↦ Pi.single (p i) (x i)) = Pi.single p (tprod R x) := by
  rw [piAlgEquiv, AlgEquiv.ofLinearEquiv_apply, piLinearEquiv_tprod_single]

/-- The inverse of `PiTensorProduct.piAlgEquiv` sends a pure tensor in the component `p` to the pure
tensor of the families that are zero outside `p i`. -/
@[simp]
theorem piAlgEquiv_symm_single_tprod (p : ∀ i, κ i) (x : ∀ i, A i (p i)) :
    (piAlgEquiv R A).symm (Pi.single p (tprod R x)) = tprod R fun i ↦ Pi.single (p i) (x i) := by
  rw [AlgEquiv.symm_apply_eq, piAlgEquiv_tprod_single]

end Single

/-- The component at `p` of `PiTensorProduct.piAlgEquiv` is the tensor product of the evaluations
at `p i`. -/
theorem piAlgEquiv_apply (x : ⨂[R] i, ∀ j, A i j) (p : ∀ i, κ i) :
    piAlgEquiv R A x p = mapAlgHom (fun i ↦ Pi.evalAlgHom R (A i) (p i)) x := by
  rw [piAlgEquiv, AlgEquiv.ofLinearEquiv_apply, piLinearEquiv_apply, ← AlgHom.toLinearMap_apply,
    mapAlgHom_toLinearMap]
  -- As a linear map, the evaluation at `p i` is the projection by definition.
  rfl

end Pi

section PiScalar

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Finite (κ i)]

variable (R κ) in
/-- For finite index types, the tensor product of the function algebras `κ i → R` is the algebra
of functions on the product `Π i, κ i`: the pure tensor `⨂ₜ fᵢ` is the function
`p ↦ ∏ i, fᵢ (p i)`. In particular, a tensor power of a split algebra `κ → R` is split. -/
noncomputable def piScalarAlgEquiv : (⨂[R] i, (κ i → R)) ≃ₐ[R] ((Π i, κ i) → R) :=
  (piAlgEquiv R fun _ _ ↦ R).trans (AlgEquiv.piCongrRight fun _ ↦ constantBaseRingEquiv ι R)

/-- `PiTensorProduct.piScalarAlgEquiv` sends `⨂ₜ fᵢ` to `p ↦ ∏ i, fᵢ (p i)`. -/
@[simp]
theorem piScalarAlgEquiv_tprod (f : Π i, κ i → R) :
    piScalarAlgEquiv R κ (tprod R f) = fun p ↦ ∏ i, f i (p i) := by
  ext p
  simp [piScalarAlgEquiv]

/-- `PiTensorProduct.piScalarAlgEquiv` sends the function `f` placed in slot `i` to
`p ↦ f (p i)`. It is a pre-simp lemma since `singleAlgHom_apply` would otherwise rewrite the
factor inclusion first. -/
@[simp↓]
theorem piScalarAlgEquiv_singleAlgHom [DecidableEq ι] (i : ι) (f : κ i → R) :
    piScalarAlgEquiv R κ (singleAlgHom i f) = fun p ↦ f (p i) := by
  ext p
  simp only [singleAlgHom_apply, piScalarAlgEquiv_tprod, MonoidHom.mulSingle_apply,
    Pi.apply_mulSingle (fun j (g : κ j → R) ↦ g (p j)) (fun _ ↦ rfl),
    Fintype.prod_pi_mulSingle']

/-- Permuting the tensor factors of a tensor power of a function algebra by `σ` becomes
precomposition with `σ` on functions on `ι → κ`. -/
theorem piScalarAlgEquiv_permAlgEquiv {κ : Type*} [Finite κ] (σ : Equiv.Perm ι)
    (x : ⨂[R] _ : ι, (κ → R)) :
    piScalarAlgEquiv R (fun _ ↦ κ) (permAlgEquiv (κ → R) σ x) =
      fun p ↦ piScalarAlgEquiv R (fun _ ↦ κ) x (p ∘ σ) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    ext p
    simp only [map_smul, permAlgEquiv_tprod, piScalarAlgEquiv_tprod, Pi.smul_apply,
      Function.comp_apply]
    congr 1
    exact (Equiv.prod_comp σ fun i ↦ f (σ.symm i) (p i)).symm.trans (by simp)
  | add x y hx hy =>
    ext p
    simp only [map_add, Pi.add_apply, hx, hy]

end PiScalar

section BaseChange

variable (T : Type*) [CommSemiring T] [Algebra R T] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A : ι → Type*) [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)]

/-- Base change of a finite tensor product of commutative algebras: for a commutative
`R`-algebra `T`, the `T`-algebra `T ⊗[R] ⨂[R] i, A i` is the tensor product over `T` of the base
changes `T ⊗[R] A i`. It sends `t ⊗ ⨂ₜ aᵢ` to `t • ⨂ₜ (1 ⊗ aᵢ)`
(`PiTensorProduct.baseChangeAlgEquiv_tmul_tprod`). -/
noncomputable def baseChangeAlgEquiv : T ⊗[R] (⨂[R] i, A i) ≃ₐ[T] ⨂[T] i, T ⊗[R] A i :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId T _)
      (productMap fun i ↦ ((singleAlgHom (R := T) (A := fun i ↦ T ⊗[R] A i) i).restrictScalars
        R).comp Algebra.TensorProduct.includeRight) fun _ _ ↦ .all _ _)
    (productMap fun i ↦ Algebra.TensorProduct.map (AlgHom.id T T) (singleAlgHom i))
    (algHom_ext fun i ↦ Algebra.TensorProduct.ext' fun t a ↦ by
      simp only [AlgHom.comp_apply, productMap_singleAlgHom, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
        AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]
      -- `t ⊗ a = t • (1 ⊗ a)` returns to the slot `i` it came from.
      rw [← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one])
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (algHom_ext fun i ↦ AlgHom.ext fun a ↦ by
      simp [-singleAlgHom_apply, Algebra.TensorProduct.lift_tmul]))

variable {T A}

/-- `PiTensorProduct.baseChangeAlgEquiv` sends `t ⊗ ⨂ₜ aᵢ` to `t • ⨂ₜ (1 ⊗ aᵢ)`. -/
@[simp]
theorem baseChangeAlgEquiv_tmul_tprod (t : T) (a : ∀ i, A i) :
    baseChangeAlgEquiv T A (t ⊗ₜ tprod R a) = t • tprod T fun i ↦ (1 : T) ⊗ₜ[R] a i := by
  rw [baseChangeAlgEquiv, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul,
    productMap_tprod, Algebra.ofId_apply, ← Algebra.smul_def, tprod_eq_prod_singleAlgHom (R := T)]
  rfl

/-- The underlying linear equivalence of the base change of algebras is the base change
`PiTensorProduct.baseChangeEquiv` of modules. -/
@[simp]
theorem baseChangeAlgEquiv_toLinearEquiv :
    (baseChangeAlgEquiv T A).toLinearEquiv = baseChangeEquiv R T A := by
  refine LinearEquiv.toLinearMap_injective ?_
  ext a
  simp

/-- `PiTensorProduct.baseChangeAlgEquiv` sends `1 ⊗ a`, for `a` in the slot `i`, to `1 ⊗ a` in
the slot `i`. It is a pre-simp lemma since `singleAlgHom_apply` would otherwise rewrite the factor
inclusion first. -/
@[simp↓]
theorem baseChangeAlgEquiv_one_tmul_singleAlgHom (i : ι) (a : A i) :
    baseChangeAlgEquiv T A (1 ⊗ₜ[R] singleAlgHom i a) = singleAlgHom i ((1 : T) ⊗ₜ[R] a) := by
  rw [baseChangeAlgEquiv, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul, productMap_singleAlgHom]
  rfl

/-- The inverse of `PiTensorProduct.baseChangeAlgEquiv` sends `t ⊗ a` in the slot `i` to
`t ⊗ a`, with `a` in the slot `i`. It is a pre-simp lemma since `singleAlgHom_apply` would
otherwise rewrite the factor inclusion first. -/
@[simp↓]
theorem baseChangeAlgEquiv_symm_singleAlgHom (i : ι) (t : T) (a : A i) :
    (baseChangeAlgEquiv T A).symm (singleAlgHom (A := fun i ↦ T ⊗[R] A i) i (t ⊗ₜ[R] a)) =
      t ⊗ₜ[R] singleAlgHom i a := by
  rw [baseChangeAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, productMap_singleAlgHom,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- Base change of tensor powers commutes with permuting the factors: on
`T ⊗[R] ⨂[R] _ : ι, B` a permutation `σ` acts through the right factor. -/
theorem baseChangeAlgEquiv_map_permAlgEquiv {B : Type*} [CommSemiring B] [Algebra R B]
    (σ : Equiv.Perm ι) (x : T ⊗[R] (⨂[R] _ : ι, B)) :
    baseChangeAlgEquiv T (fun _ ↦ B)
        (Algebra.TensorProduct.map (AlgHom.id T T) (permAlgEquiv B σ).toAlgHom x) =
      permAlgEquiv (T ⊗[R] B) σ (baseChangeAlgEquiv T (fun _ ↦ B) x) := by
  suffices h : (baseChangeAlgEquiv (R := R) T fun _ : ι ↦ B).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id T T) (permAlgEquiv B σ).toAlgHom) =
      (permAlgEquiv (T ⊗[R] B) σ).toAlgHom.comp (baseChangeAlgEquiv T fun _ ↦ B).toAlgHom from
    DFunLike.congr_fun h x
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    (algHom_ext fun i ↦ AlgHom.ext fun b ↦ ?_)
  simp [-singleAlgHom_apply]

end BaseChange

end PiTensorProduct
