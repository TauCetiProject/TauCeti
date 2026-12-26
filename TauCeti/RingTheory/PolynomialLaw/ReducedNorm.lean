/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.RingTheory.PolynomialLaw.Determinant
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.LinearAlgebra.Matrix.Determinant.Splitting
import TauCeti.LinearAlgebra.Matrix.Kronecker.MulLeftMulRight
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The reduced norm as a polynomial law

Let `A` be a commutative ring and `R` an `A`-algebra which becomes a matrix algebra after a
faithfully flat extension of scalars, as every Azumaya algebra of constant rank `d ^ 2` does. The
determinant of `d × d` matrices then descends to a polynomial law `N : R →ₚₗ[A] A`, the *reduced
norm* of `R`. Being a polynomial law, it has a value on `S ⊗[A] R` for every commutative `A`-algebra
`S`, nonreduced ones included, and these values are compatible with change of `S`.

This file characterizes the reduced norm by its values on matrix splittings
(`PolynomialLaw.IsReducedNormLaw`), and proves that a faithfully flat splitting gives exactly one
such law (`PolynomialLaw.existsUnique_isReducedNormLaw`).

## Main declarations

* `PolynomialLaw.IsReducedNormLaw`: a law `N : R →ₚₗ[A] A` is a reduced norm of degree `d` if it is
  the determinant in every splitting `B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B` over a faithfully
  flat `A`-algebra `B`.
* `PolynomialLaw.existsUnique_isReducedNormLaw`: if `R` has a faithfully flat splitting of degree
  `d`, there is exactly one reduced norm law of degree `d` on `R`.
* `PolynomialLaw.IsReducedNormLaw.rid_toFun_eq_det`: the reduced norm is the determinant in every
  splitting over every commutative `A`-algebra, flat or not.
* `PolynomialLaw.IsReducedNormLaw.isMultiplicative`,
  `PolynomialLaw.IsReducedNormLaw.isHomogeneousOfDegree`: the reduced norm is multiplicative and
  homogeneous of degree `d`.
* `PolynomialLaw.IsReducedNormLaw.toDeterminant`: the reduced norm law as a `d`-dimensional
  determinant (`TauCeti.Determinant`).
* `PolynomialLaw.IsReducedNormLaw.norm_eq_ground_pow`: on a free algebra the regular norm is the
  `d`-th power of the reduced norm.
* `PolynomialLaw.IsReducedNormLaw.isUnit_ground_iff`: an element is a unit
  exactly when its reduced norm is.
* `PolynomialLaw.isReducedNormLaw_det`: on a matrix algebra the reduced norm is the determinant law.
* `PolynomialLaw.IsReducedNormLaw.comp_algEquiv`, `PolynomialLaw.IsReducedNormLaw.comp_op`:
  transport along algebra isomorphisms and to the opposite algebra.
* `PolynomialLaw.IsReducedNormLaw.rid_toFun_baseChange`: compatibility with extension of scalars.

## Implementation notes

The existence of a faithfully flat splitting is a hypothesis of the theorems. It cannot be dropped:
on an algebra without one, every law satisfies `PolynomialLaw.IsReducedNormLaw`. For `d = 0` it says
that `R` is zero, and the reduced norm is then the constant law `1`.

The determinant read in a splitting does not depend on the splitting, and for a splitting over a
faithfully flat `S`-algebra it descends to `S`
(`AlgEquiv.exists_algebraMap_eq_det_apply`).

## References

* A. Grothendieck, *Le groupe de Brauer I : algèbres d'Azumaya et interprétations diverses*,
  Séminaire Bourbaki 290, 1964/65, Théorème 5.10 and §5.13, pp. 212–213.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct (rid)
open TauCeti.Algebra.TensorProduct (baseChangeTowerAlgEquiv)

universe u

namespace PolynomialLaw

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R] {d : ℕ}

/-- A polynomial law `N : R →ₚₗ[A] A` is a **reduced norm law** of degree `d` if, for every
faithfully flat commutative `A`-algebra `B` and every splitting
`e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B`, the value of `N` at `x : B ⊗[A] R` is the determinant
of the matrix `e x`. -/
def IsReducedNormLaw (d : ℕ) (N : R →ₚₗ[A] A) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (x : B ⊗[A] R),
    rid A B B (N.toFun' B x) = (e x).det

/-- Unfolding `PolynomialLaw.IsReducedNormLaw`. -/
theorem isReducedNormLaw_iff {N : R →ₚₗ[A] A} :
    N.IsReducedNormLaw d ↔ ∀ (B : Type u) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
      (e : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B) (x : B ⊗[A] R),
      rid A B B (N.toFun' B x) = (e x).det :=
  Iff.rfl

/-- `s : S` is the reduced norm of `x : S ⊗[A] R`: it maps to the determinant of `x` in every
splitting over an `S`-algebra. -/
private def IsNormValue {S : Type u} [CommSemiring S] [Algebra A S] (d : ℕ) (x : S ⊗[A] R)
    (s : S) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra A T] (ψ : S →ₐ[A] T)
    (e : T ⊗[A] R ≃ₐ[T] Matrix (Fin d) (Fin d) T),
    ψ s = (e (Algebra.TensorProduct.map ψ (AlgHom.id A R) x)).det

private theorem IsNormValue.map {S S' : Type u} [CommSemiring S] [Algebra A S] [CommSemiring S']
    [Algebra A S'] {x : S ⊗[A] R} {s : S} (h : IsNormValue d x s) (φ : S →ₐ[A] S') :
    IsNormValue d (Algebra.TensorProduct.map φ (AlgHom.id A R) x) (φ s) := by
  intro T _ _ ψ e
  simpa only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id] using
    h T (ψ.comp φ) e

variable {C : Type u} [CommRing C] [Algebra A C] [Module.FaithfullyFlat A C]

/-- **The reduced norm is the determinant in every splitting.** Let `N` be a reduced norm law of
degree `d` on an `A`-algebra `R` which has some faithfully flat splitting. For every commutative
`A`-algebra `S`, not necessarily flat, and every `S`-algebra isomorphism
`e : S ⊗[A] R ≃ₐ[S] Matrix m m S`, the value of `N` at `x : S ⊗[A] R` is `(e x).det`. -/
theorem IsReducedNormLaw.rid_toFun_eq_det {N : R →ₚₗ[A] A} (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) {S : Type*} [CommRing S] [Algebra A S]
    {m : Type*} [Fintype m] [DecidableEq m] (e : S ⊗[A] R ≃ₐ[S] Matrix m m S) (x : S ⊗[A] R) :
    rid A A S (N.toFun S x) = (e x).det := by
  obtain ⟨eC⟩ := hC
  cases subsingleton_or_nontrivial A
  · have := (algebraMap A S).codomain_trivial
    exact Subsingleton.elim _ _
  -- lift `x` to a polynomial ring `P`, and compare over `P ⊗[A] C`, faithfully flat over `A`
  obtain ⟨n, θ, p, rfl⟩ := exists_lift x
  let P := MvPolynomial (Fin n) A
  have : Module.FaithfullyFlat A (P ⊗[A] C) := .trans A P (P ⊗[A] C)
  obtain ⟨e₁, -⟩ := eC.exists_apply_map_eq_map_apply
    (Algebra.TensorProduct.includeRight : C →ₐ[A] P ⊗[A] C)
  have hs : (Algebra.TensorProduct.includeLeft : P →ₐ[A] P ⊗[A] C) (rid A A P (N.toFun P p)) =
      (e₁ (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : P →ₐ[A] P ⊗[A] C)
        (AlgHom.id A R) p)).det := by
    rw [map_rid_toFun, AlgHom.rTensor_toLinearMap_apply, ← hN _ e₁, toFun'_eq_toFun,
      Algebra.TensorProduct.coe_rid A A (P ⊗[A] C),
      Algebra.TensorProduct.coe_rid A (P ⊗[A] C) (P ⊗[A] C)]
  rw [AlgHom.rTensor_toLinearMap_apply,
    ← e₁.apply_eq_det_apply_map_of_includeLeft_eq_det hs θ e, map_rid_toFun,
    AlgHom.rTensor_toLinearMap_apply]

/-- If `R` has a faithfully flat splitting of degree `d`, the reduced norm `N a` of an element
`a : R` is the determinant of the image of `a` in every splitting of `R`. -/
theorem IsReducedNormLaw.algebraMap_ground {N : R →ₚₗ[A] A} (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) {S : Type*} [CommRing S] [Algebra A S]
    {m : Type*} [Fintype m] [DecidableEq m] (e : S ⊗[A] R ≃ₐ[S] Matrix m m S) (a : R) :
    algebraMap A S (N.ground a) = (e (1 ⊗ₜ a)).det := by
  rw [← hN.rid_toFun_eq_det hC e, rid_toFun_one_tmul]

/-- Over any `S`, a faithfully flat splitting `C` of `R` gives a splitting over `S ⊗[A] C`, into
which `S` embeds. -/
private theorem existsUnique_isNormValue (e : C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)
    (S : Type u) [CommSemiring S] [Algebra A S] (x : S ⊗[A] R) :
    ∃! s : S, IsNormValue d x s := by
  let : CommRing S := (algebraMap A S).commSemiringToCommRing
  obtain ⟨e₁, -⟩ := e.exists_apply_map_eq_map_apply
    (Algebra.TensorProduct.includeRight : C →ₐ[A] S ⊗[A] C)
  obtain ⟨s, hs⟩ := e₁.exists_algebraMap_eq_det_apply (S := S) x
  have hι : IsScalarTower.toAlgHom A S (S ⊗[A] C) = Algebra.TensorProduct.includeLeft := by
    ext
    simp
  rw [← IsScalarTower.toAlgHom_apply A, hι] at hs
  refine ⟨s, fun T _ _ ψ e' ↦ e₁.apply_eq_det_apply_map_of_includeLeft_eq_det hs ψ e',
    fun t ht ↦ ?_⟩
  apply FaithfulSMul.algebraMap_injective S (S ⊗[A] C)
  simp only [← IsScalarTower.toAlgHom_apply A, hι, hs]
  exact ht _ Algebra.TensorProduct.includeLeft e₁

/-- **Existence and uniqueness of the reduced norm.** If the `A`-algebra `R` is split by a
faithfully flat commutative `A`-algebra `C`, that is `C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C`, then
there is exactly one reduced norm law of degree `d` on `R`. -/
theorem existsUnique_isReducedNormLaw
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) :
    ∃! N : R →ₚₗ[A] A, N.IsReducedNormLaw d := by
  choose f hf huniq using existsUnique_isNormValue (R := R) hC.some
  refine ⟨⟨fun S _ _ x ↦ (rid A S S).symm (f S x), fun {S _ _ S' _ _} φ ↦ funext fun x ↦ ?_⟩,
    fun B _ _ _ e' x ↦ ?_, fun N hN ↦ ?_⟩
  · have h := huniq S' _ _ ((hf S x).map φ)
    rw [Function.comp_apply, Function.comp_apply, AlgHom.rTensor_toLinearMap_apply R, ← h]
    simp
  · simpa using hf B x B (AlgHom.id A B) e'
  · ext S _ _ x
    rw [AlgEquiv.eq_symm_apply]
    refine huniq S x _ fun T _ _ ψ e' ↦ ?_
    rw [← hN.rid_toFun_eq_det hC e', ← AlgHom.rTensor_toLinearMap_apply, ← map_rid_toFun,
      toFun'_eq_toFun, Algebra.TensorProduct.coe_rid A S S, Algebra.TensorProduct.coe_rid A A S]

namespace IsReducedNormLaw

variable {N : R →ₚₗ[A] A}

/-- After the faithfully flat extension `S → S ⊗[A] C`, the reduced norm on `S ⊗[A] R` is the
determinant of a homomorphism of `S`-algebras to matrices, once its values in `S ⊗[A] A` are read in
`S ⊗[A] C`. -/
private theorem exists_algHom_det (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) (S : Type*) [CommRing S]
    [Algebra A S] :
    ∃ (ι : S ⊗[A] A →ₐ[S] S ⊗[A] C) (f : S ⊗[A] R →ₐ[S] Matrix (Fin d) (Fin d) (S ⊗[A] C)),
      Function.Injective ι ∧ ∀ x, ι (N.toFun S x) = (f x).det := by
  obtain ⟨e, -⟩ := hC.some.exists_apply_map_eq_map_apply
    (Algebra.TensorProduct.includeRight : C →ₐ[A] S ⊗[A] C)
  refine ⟨(Algebra.ofId S (S ⊗[A] C)).comp (Algebra.TensorProduct.rid A S S).toAlgHom,
    (e.toAlgHom.restrictScalars S).comp
      (Algebra.TensorProduct.map (Algebra.ofId S (S ⊗[A] C)) (AlgHom.id A R)),
    -- The composite above acts as algebraMap after rid, since ofId acts as algebraMap.
    (FaithfulSMul.algebraMap_injective S (S ⊗[A] C)).comp
      (Algebra.TensorProduct.rid A S S).injective, fun x ↦ ?_⟩
  have h := map_rid_toFun N (IsScalarTower.toAlgHom A S (S ⊗[A] C)) x
  rw [hN.rid_toFun_eq_det hC e, ← TensorProduct.AlgebraTensorModule.rTensor_linearMap_apply,
    IsScalarTower.toAlgHom_apply] at h
  have hof : (Algebra.TensorProduct.map (Algebra.ofId S (S ⊗[A] C)) (AlgHom.id A R)).toLinearMap =
      TensorProduct.AlgebraTensorModule.rTensor A R (Algebra.linearMap S (S ⊗[A] C)) := by
    ext r
    simp
  -- the unitors `rid A A S` and `rid A S S` are the same function
  rw [← hof, AlgHom.toLinearMap_apply, Algebra.TensorProduct.coe_rid A A S,
    ← Algebra.TensorProduct.coe_rid A S S] at h
  simpa using h

/-- A reduced norm law of degree `d`, on an algebra with a faithfully flat splitting of degree `d`,
is multiplicative. -/
theorem isMultiplicative (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) : N.IsMultiplicative where
  toFun'_one S _ _ := by
    let : CommRing S := (algebraMap A S).commSemiringToCommRing
    obtain ⟨ι, f, hι, hf⟩ := hN.exists_algHom_det hC S
    apply hι
    simp [toFun'_eq_toFun, hf]
  toFun'_mul {S _ _} x y := by
    let : CommRing S := (algebraMap A S).commSemiringToCommRing
    obtain ⟨ι, f, hι, hf⟩ := hN.exists_algHom_det hC S
    apply hι
    simp [toFun'_eq_toFun, hf]

/-- A reduced norm law of degree `d`, on an algebra with a faithfully flat splitting of degree `d`,
is homogeneous of degree `d`. -/
theorem isHomogeneousOfDegree (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) : N.IsHomogeneousOfDegree d :=
  isHomogeneousOfDegree_iff.mpr fun S _ _ s x ↦ by
    let : CommRing S := (algebraMap A S).commSemiringToCommRing
    obtain ⟨ι, f, hι, hf⟩ := hN.exists_algHom_det hC S
    apply hι
    simp [toFun'_eq_toFun, hf, Matrix.det_smul_of_tower]

/-- A reduced norm law of degree `d`, on an algebra with a faithfully flat splitting of degree `d`,
as a `d`-dimensional determinant. -/
def toDeterminant (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) : TauCeti.Determinant A R d where
  toLaw := N
  isHomogeneousOfDegree := hN.isHomogeneousOfDegree hC
  isMultiplicative := hN.isMultiplicative hC

/-- The law underlying `PolynomialLaw.IsReducedNormLaw.toDeterminant` is the reduced norm law. -/
@[simp]
theorem toLaw_toDeterminant (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) : (hN.toDeterminant hC).toLaw = N :=
  (rfl)

/-- The value of `PolynomialLaw.IsReducedNormLaw.toDeterminant` at `a : R` is the ground value of
the reduced norm law. -/
@[simp]
theorem toDeterminant_apply (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) (a : R) :
    hN.toDeterminant hC a = N.ground a := by
  rw [← TauCeti.Determinant.ground_toLaw, toLaw_toDeterminant]

/-- **The regular norm is a power of the reduced norm**: on a free `A`-algebra with a faithfully
flat splitting of degree `d`, the determinant of left multiplication by `a` is `N a ^ d`. -/
theorem norm_eq_ground_pow {R : Type*} [Ring R] [Algebra A R] [Module.Free A R] {N : R →ₚₗ[A] A}
    (hN : N.IsReducedNormLaw d) (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) (a : R) :
    Algebra.norm A a = N.ground a ^ d := by
  obtain ⟨e⟩ := hC
  apply FaithfulSMul.algebraMap_injective A C
  rw [← TauCeti.Algebra.norm_baseChange_tmul, ← Algebra.norm_eq_of_algEquiv e,
    Matrix.algebraNorm_eq_det_pow, Fintype.card_fin, map_pow, hN.algebraMap_ground ⟨e⟩ e]

/-- On an `A`-algebra with a faithfully flat splitting of degree `d`, an element is a
unit exactly when its reduced norm is a unit of `A`. -/
theorem isUnit_ground_iff {R : Type*} [Ring R] [Algebra A R]
    {N : R →ₚₗ[A] A} (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) {a : R} :
    IsUnit (N.ground a) ↔ IsUnit a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e⟩ := hC
    apply (Algebra.lmul_isUnit_iff (R := A)).mp
    apply (LinearMap.isUnit_baseChange_iff (R := A) (M := R) (A := C)).mp
    rw [Algebra.baseChange_lmul, Algebra.lmul_isUnit_iff, ← MulEquiv.isUnit_map e,
      Matrix.isUnit_iff_isUnit_det, ← hN.algebraMap_ground ⟨e⟩ e]
    exact h.map (algebraMap A C)
  · simpa using (hN.toDeterminant hC).isUnit_apply h

/-- The reduced norm law is transported to a reduced norm law by algebra isomorphisms. -/
theorem comp_algEquiv (hN : N.IsReducedNormLaw d) {R' : Type*} [Semiring R'] [Algebra A R']
    (f : R' ≃ₐ[A] R) : (N.comp f.toLinearMap.toPolynomialLaw).IsReducedNormLaw d := by
  intro B _ _ _ e x
  have h := hN B ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := B) (A₁ := B)) f).symm.trans e)
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := B) (A₁ := B)) f x)
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
  rw [← h, comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun']
  have hf : f.toLinearMap.baseChange B =
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := B) (A₁ := B)) f).toLinearMap := by
    ext r
    simp
  rw [hf, AlgEquiv.toLinearMap_apply]

/-- The reduced norm law of `R`, read on the opposite algebra, is a reduced norm law: `R` and `Rᵐᵒᵖ`
have the same reduced norm. -/
theorem comp_op (hN : N.IsReducedNormLaw d) :
    IsReducedNormLaw d
      (N.comp (MulOpposite.opLinearEquiv A : R ≃ₗ[A] Rᵐᵒᵖ).symm.toLinearMap.toPolynomialLaw) := by
  intro B _ _ _ e x
  let τ := TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv A B R
  -- transposing a splitting of the opposite algebra gives a splitting of the algebra
  let e' : B ⊗[A] R ≃ₐ[B] Matrix (Fin d) (Fin d) B :=
    AlgEquiv.op.symm ((τ.symm.trans e).trans (Matrix.transposeAlgEquiv (Fin d) B B))
  have hx : (MulOpposite.opLinearEquiv A : R ≃ₗ[A] Rᵐᵒᵖ).symm.toLinearMap.baseChange B x =
      (τ x).unop := by
    induction x using TensorProduct.inductionOn with
    | tmul b r => simp [τ]
    | add x y hx hy => simp only [map_add, hx, hy, MulOpposite.unop_add]
  have he : e' (τ x).unop = (e x).transpose := by
    simp [e']
  rw [comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun', hx, hN B e', he,
    Matrix.det_transpose]

/-- **The reduced norm commutes with extension of scalars.** Let `R` have a faithfully flat
splitting of degree `d`, let `N` be a reduced norm law of degree `d` on `R` and `N'` one on the
`A'`-algebra `A' ⊗[A] R`. For every commutative `A'`-algebra `S`, the values of `N'` on
`S ⊗[A'] (A' ⊗[A] R)` are those of `N` on `S ⊗[A] R`. -/
theorem rid_toFun_baseChange (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) {A' : Type u} [CommRing A']
    [Algebra A A'] {N' : A' ⊗[A] R →ₚₗ[A'] A'} (hN' : N'.IsReducedNormLaw d)
    {S : Type*} [CommRing S] [Algebra A S] [Algebra A' S] [IsScalarTower A A' S]
    (x : S ⊗[A'] (A' ⊗[A] R)) :
    rid A' A' S (N'.toFun S x) =
      rid A A S (N.toFun S (baseChangeTowerAlgEquiv A A' R S x)) := by
  -- compare both sides over `D = S ⊗[A] C`, which contains `S` and splits both algebras
  let D := S ⊗[A] C
  let ι : S →ₐ[A'] D := Algebra.TensorProduct.includeLeft
  obtain ⟨eD, -⟩ := hC.some.exists_apply_map_eq_map_apply
    (Algebra.TensorProduct.includeRight : C →ₐ[A] D)
  obtain ⟨e', -⟩ := hC.some.exists_apply_map_eq_map_apply
    (Algebra.TensorProduct.includeRight : C →ₐ[A] A' ⊗[A] C)
  have htower (y : S ⊗[A'] (A' ⊗[A] R)) : baseChangeTowerAlgEquiv A A' R D
      (ι.toLinearMap.rTensor _ y) = (ι.restrictScalars A).toLinearMap.rTensor R
        (baseChangeTowerAlgEquiv A A' R S y) := by
    simp only [← AlgEquiv.toLinearEquiv_apply,
      TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_toLinearEquiv]
    exact TensorProduct.AlgebraTensorModule.cancelBaseChange_rTensor (R := A) (P := R)
      ι.toLinearMap y
  apply FaithfulSMul.algebraMap_injective S D
  have hι : ⇑(algebraMap S D) = ι := by
    funext s
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.algebraMap_self_apply]
  rw [hι]
  calc ι (rid A' A' S (N'.toFun S x))
      = (eD (baseChangeTowerAlgEquiv A A' R D (ι.toLinearMap.rTensor _ x))).det := by
        rw [map_rid_toFun, hN'.rid_toFun_eq_det
          ⟨(baseChangeTowerAlgEquiv A A' R (A' ⊗[A] C)).trans e'⟩
          ((baseChangeTowerAlgEquiv A A' R D).trans eD), AlgEquiv.trans_apply]
    _ = ι (rid A A S (N.toFun S (baseChangeTowerAlgEquiv A A' R S x))) := by
        rw [htower, ← AlgHom.restrictScalars_apply A ι, map_rid_toFun,
          hN.rid_toFun_eq_det hC eD]

end IsReducedNormLaw

/-- On a matrix algebra the determinant law is a reduced norm law. -/
theorem isReducedNormLaw_det {n : Type*} [Fintype n] [DecidableEq n] :
    (det n A).IsReducedNormLaw (Fintype.card n) := by
  intro B _ _ _ e x
  have h := (TauCeti.Algebra.matrixBaseChangeAlgEquiv A B n).map_det_apply_eq_det_apply_map
    e (AlgHom.id A B) x
  rw [toFun'_eq_toFun, det_toFun]
  simpa [Algebra.TensorProduct.map_id] using h

end PolynomialLaw
