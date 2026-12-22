/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.PolynomialLaw.MatrixDet
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.LinearAlgebra.Matrix.Determinant.AlgebraEndomorphism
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
* `PolynomialLaw.isReducedNormLaw_det`: on a matrix algebra the reduced norm is the determinant law.
* `PolynomialLaw.IsReducedNormLaw.comp_algEquiv`, `PolynomialLaw.IsReducedNormLaw.comp_op`:
  transport along algebra isomorphisms and to the opposite algebra.
* `PolynomialLaw.IsReducedNormLaw.rid_toFun_baseChange`: compatibility with extension of scalars.

## Implementation notes

The existence of a faithfully flat splitting is a hypothesis of the theorems. It cannot be dropped:
on an algebra without one, every law satisfies `PolynomialLaw.IsReducedNormLaw`. For `d = 0` it says
that `R` is zero, and the reduced norm is then the constant law `1`.

Two splittings over the same ring differ by an automorphism of a matrix algebra, which preserves
the determinant (`TauCeti.det_apply_matrix`). So the determinant read in a splitting over `D` does
not depend on the splitting, and for `D` faithfully flat over `S` its two images in `D ⊗[S] D`
agree, whence it comes from `S`.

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

section Splitting

variable {A R : Type*} [CommRing A] [Ring R] [Algebra A R] {n : Type*} [Fintype n]

/-- A matrix splitting over `C` can be extended along an algebra map `φ : C →ₐ[A] T`. -/
private theorem exists_splitting_map {C T : Type*} [CommRing C] [Algebra A C] [CommRing T]
    [Algebra A T] (e : C ⊗[A] R ≃ₐ[C] Matrix n n C) (φ : C →ₐ[A] T) :
    ∃ e' : T ⊗[A] R ≃ₐ[T] Matrix n n T, ∀ x,
      e' (Algebra.TensorProduct.map φ (AlgHom.id A R) x) = (e x).map φ := by
  classical
  let := φ.toAlgebra
  have : IsScalarTower A C T := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  refine ⟨((baseChangeTowerAlgEquiv A C R T).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := T) (A₁ := T)) e)).trans
      (TauCeti.Algebra.matrixBaseChangeAlgEquiv C T n), fun x ↦ ?_⟩
  have hφ : IsScalarTower.toAlgHom A C T = φ := AlgHom.ext fun _ ↦ rfl
  have hx := Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_rTensor A C R T x
  rw [hφ] at hx
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hx, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, TauCeti.Algebra.matrixBaseChangeAlgEquiv_tmul, map_one]
  exact _root_.one_smul T _

variable [DecidableEq n]

/-- The determinants read in two splittings correspond under any algebra map between their base
rings. -/
private theorem map_det_splitting {S T : Type*} [CommRing S] [Algebra A S] [CommRing T]
    [Algebra A T] (e : S ⊗[A] R ≃ₐ[S] Matrix n n S) (e' : T ⊗[A] R ≃ₐ[T] Matrix n n T)
    (φ : S →ₐ[A] T) (x : S ⊗[A] R) :
    φ (e x).det = (e' (Algebra.TensorProduct.map φ (AlgHom.id A R) x)).det := by
  obtain ⟨e₁, he₁⟩ := exists_splitting_map e φ
  have h := TauCeti.det_apply_matrix (e₁.symm.trans e')
    (e₁ (Algebra.TensorProduct.map φ (AlgHom.id A R) x))
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
  rw [h, he₁, AlgHom.map_det, AlgHom.mapMatrix_apply]

/-- The determinant read in a splitting over a faithfully flat `S`-algebra comes from `S`. -/
private theorem exists_algebraMap_eq_det {S D : Type*} [CommRing S] [Algebra A S] [CommRing D]
    [Algebra S D] [Algebra A D] [IsScalarTower A S D] [Module.FaithfullyFlat S D]
    (e : D ⊗[A] R ≃ₐ[D] Matrix n n D) (x : S ⊗[A] R) :
    ∃ s : S, algebraMap S D s =
      (e (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S D) (AlgHom.id A R) x)).det := by
  let p₁ : D →ₐ[A] D ⊗[S] D := Algebra.TensorProduct.includeLeft
  let p₂ : D →ₐ[A] D ⊗[S] D :=
    (Algebra.TensorProduct.includeRight : D →ₐ[S] D ⊗[S] D).restrictScalars A
  obtain ⟨e', -⟩ := exists_splitting_map e p₁
  have hp : p₁.comp (IsScalarTower.toAlgHom A S D) = p₂.comp (IsScalarTower.toAlgHom A S D) := by
    ext s
    simp [p₁, p₂, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  refine ((Algebra.IsEffective.of_faithfullyFlat S D) _).mp ?_
  rw [Algebra.TensorProduct.includeLeftSubRight_apply, sub_eq_zero]
  refine (map_det_splitting e e' p₁ _).trans (Eq.trans ?_ (map_det_splitting e e' p₂ _).symm)
  simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hp]

end Splitting

variable {A : Type u} [CommRing A] {R : Type*} [Ring R] [Algebra A R] {d : ℕ}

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
`e : S ⊗[A] R ≃ₐ[S] Matrix (Fin d) (Fin d) S`, the value of `N` at `x : S ⊗[A] R` is `(e x).det`. -/
theorem IsReducedNormLaw.rid_toFun_eq_det {N : R →ₚₗ[A] A} (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) {S : Type*} [CommRing S] [Algebra A S]
    (e : S ⊗[A] R ≃ₐ[S] Matrix (Fin d) (Fin d) S) (x : S ⊗[A] R) :
    rid A A S (N.toFun S x) = (e x).det := by
  obtain ⟨eC⟩ := hC
  cases subsingleton_or_nontrivial A
  · have := (algebraMap A S).codomain_trivial
    exact Subsingleton.elim _ _
  -- lift `x` to a polynomial ring `P`, and compare over `P ⊗[A] C`, faithfully flat over `A`
  obtain ⟨n, θ, p, rfl⟩ := exists_lift x
  let P := MvPolynomial (Fin n) A
  let κ : P →ₐ[A] P ⊗[A] C := Algebra.TensorProduct.includeLeft
  let ι : S →ₐ[A] S ⊗[A] C := Algebra.TensorProduct.includeLeft
  let Θ : P ⊗[A] C →ₐ[A] S ⊗[A] C := Algebra.TensorProduct.map θ (AlgHom.id A C)
  have hΘ : Θ.comp κ = ι.comp θ := by
    ext i
    simp [Θ, κ, ι]
  obtain ⟨e₁, -⟩ := exists_splitting_map eC
    (Algebra.TensorProduct.includeRight : C →ₐ[A] P ⊗[A] C)
  obtain ⟨e₂, -⟩ := exists_splitting_map e ι
  have : Module.FaithfullyFlat A (P ⊗[A] C) := .trans A P (P ⊗[A] C)
  have key (y : (P ⊗[A] C) ⊗[A] R) : rid A A (P ⊗[A] C) (N.toFun (P ⊗[A] C) y) = (e₁ y).det := by
    rw [← hN _ e₁ y, toFun'_eq_toFun]
    rfl
  apply FaithfulSMul.algebraMap_injective S (S ⊗[A] C)
  calc ι (rid A A S (N.toFun S (θ.toLinearMap.rTensor R p)))
      = Θ (κ (rid A A P (N.toFun P p))) := by
        rw [← map_rid_toFun]
        exact (DFunLike.congr_fun hΘ _).symm
    _ = (e₂ (Algebra.TensorProduct.map (ι.comp θ) (AlgHom.id A R) p)).det := by
      rw [map_rid_toFun, key, map_det_splitting e₁ e₂ Θ, AlgHom.rTensor_toLinearMap_apply, ← hΘ]
      simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
    _ = ι (e (θ.toLinearMap.rTensor R p)).det := by
      rw [map_det_splitting e e₂ ι, AlgHom.rTensor_toLinearMap_apply]
      simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

/-- The reduced norm `N a` of an element `a : R` is the determinant of the image of `a` in every
splitting of `R`. -/
theorem IsReducedNormLaw.algebraMap_ground {N : R →ₚₗ[A] A} (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) {S : Type*} [CommRing S] [Algebra A S]
    (e : S ⊗[A] R ≃ₐ[S] Matrix (Fin d) (Fin d) S) (a : R) :
    algebraMap A S (N.ground a) = (e (1 ⊗ₜ a)).det := by
  rw [← hN.rid_toFun_eq_det hC e, rid_toFun_one_tmul]

/-- Over any `S`, a faithfully flat splitting `C` of `R` gives a splitting over `S ⊗[A] C`, into
which `S` embeds. -/
private theorem existsUnique_isNormValue (e : C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)
    (S : Type u) [CommSemiring S] [Algebra A S] (x : S ⊗[A] R) :
    ∃! s : S, IsNormValue d x s := by
  let : CommRing S := (algebraMap A S).commSemiringToCommRing
  obtain ⟨e₁, -⟩ := exists_splitting_map e
    (Algebra.TensorProduct.includeRight : C →ₐ[A] S ⊗[A] C)
  obtain ⟨s, hs⟩ := exists_algebraMap_eq_det (S := S) e₁ x
  refine ⟨s, fun T _ _ ψ e' ↦ ?_, fun t ht ↦ ?_⟩
  · -- compare the splittings over `T` and `S ⊗[A] C` in `T ⊗[A] C`, which contains `T`
    let ι : T →ₐ[A] T ⊗[A] C := Algebra.TensorProduct.includeLeft
    let θ : S ⊗[A] C →ₐ[A] T ⊗[A] C := Algebra.TensorProduct.map ψ (AlgHom.id A C)
    obtain ⟨e₂, -⟩ := exists_splitting_map e' ι
    have hθ : θ.comp (IsScalarTower.toAlgHom A S (S ⊗[A] C)) = ι.comp ψ := by
      ext s
      simp [θ, ι]
    apply FaithfulSMul.algebraMap_injective T (T ⊗[A] C)
    calc ι (ψ s) = θ (algebraMap S (S ⊗[A] C) s) := (DFunLike.congr_fun hθ s).symm
      _ = _ := by
        rw [hs, map_det_splitting e₁ e₂ θ]
        simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hθ]
      _ = _ := (map_det_splitting e' e₂ ι _).symm
  · apply FaithfulSMul.algebraMap_injective S (S ⊗[A] C)
    rw [hs]
    exact ht _ (IsScalarTower.toAlgHom A S (S ⊗[A] C)) e₁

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
      toFun'_eq_toFun]
    rfl

namespace IsReducedNormLaw

variable {N : R →ₚₗ[A] A}

/-- After the faithfully flat extension `S → S ⊗[A] C`, the reduced norm on `S ⊗[A] R` is the
determinant of a homomorphism of `S`-algebras to matrices. -/
private theorem exists_algHom_det (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) (S : Type*) [CommRing S]
    [Algebra A S] :
    ∃ f : S ⊗[A] R →ₐ[S] Matrix (Fin d) (Fin d) (S ⊗[A] C), ∀ x,
      algebraMap S (S ⊗[A] C) (rid A A S (N.toFun S x)) = (f x).det := by
  obtain ⟨e, -⟩ := exists_splitting_map hC.some
    (Algebra.TensorProduct.includeRight : C →ₐ[A] S ⊗[A] C)
  refine ⟨(e.toAlgHom.restrictScalars S).comp
    (Algebra.TensorProduct.map (Algebra.ofId S (S ⊗[A] C)) (AlgHom.id A R)), fun x ↦ ?_⟩
  have h := map_rid_toFun N (Algebra.TensorProduct.includeLeft : S →ₐ[A] S ⊗[A] C) x
  rw [hN.rid_toFun_eq_det hC e, AlgHom.rTensor_toLinearMap_apply] at h
  exact h

/-- A reduced norm law is multiplicative. -/
theorem isMultiplicative (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) : N.IsMultiplicative where
  toFun'_one S _ _ := by
    let : CommRing S := (algebraMap A S).commSemiringToCommRing
    obtain ⟨f, hf⟩ := hN.exists_algHom_det hC S
    apply (rid A A S).injective
    apply FaithfulSMul.algebraMap_injective S (S ⊗[A] C)
    rw [toFun'_eq_toFun, hf, map_one, Matrix.det_one, map_one, map_one]
  toFun'_mul {S _ _} x y := by
    let : CommRing S := (algebraMap A S).commSemiringToCommRing
    obtain ⟨f, hf⟩ := hN.exists_algHom_det hC S
    apply (rid A A S).injective
    apply FaithfulSMul.algebraMap_injective S (S ⊗[A] C)
    rw [toFun'_eq_toFun, hf, map_mul, map_mul, map_mul, hf, hf, Matrix.det_mul]

/-- A reduced norm law of degree `d` is homogeneous of degree `d`. -/
theorem isHomogeneousOfDegree (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) : N.IsHomogeneousOfDegree d :=
  isHomogeneousOfDegree_iff.mpr fun S _ _ s x ↦ by
    let : CommRing S := (algebraMap A S).commSemiringToCommRing
    obtain ⟨f, hf⟩ := hN.exists_algHom_det hC S
    apply (rid A A S).injective
    apply FaithfulSMul.algebraMap_injective S (S ⊗[A] C)
    have hs (y : S ⊗[A] A) : rid A A S (s ^ d • y) = s ^ d * rid A A S y :=
      map_smul (rid A S S) (s ^ d) y
    rw [toFun'_eq_toFun, hf, map_smul, hs, map_mul, map_pow, hf,
      ← algebraMap_smul (S ⊗[A] C) s, Matrix.det_smul, Fintype.card_fin]

/-- The reduced norm of a scalar `a` is `a ^ d`. -/
theorem ground_algebraMap (hN : N.IsReducedNormLaw d)
    (hC : Nonempty (C ⊗[A] R ≃ₐ[C] Matrix (Fin d) (Fin d) C)) (a : A) :
    N.ground (algebraMap A R a) = a ^ d := by
  rw [Algebra.algebraMap_eq_smul_one, (hN.isHomogeneousOfDegree hC).ground_smul,
    (hN.isMultiplicative hC).ground_one, smul_eq_mul, mul_one]

/-- The reduced norm law is transported to a reduced norm law by algebra isomorphisms. -/
theorem comp_algEquiv (hN : N.IsReducedNormLaw d) {R' : Type*} [Ring R'] [Algebra A R']
    (f : R' ≃ₐ[A] R) : (N.comp f.toLinearMap.toPolynomialLaw).IsReducedNormLaw d := by
  intro B _ _ _ e x
  have h := hN B ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := B) (A₁ := B)) f).symm.trans e)
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := B) (A₁ := B)) f x)
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
  rw [← h, comp_toFun', Function.comp_apply]
  exact congrArg (fun y ↦ rid A B B (N.toFun' B y)) (f.toAlgHom.toPolynomialLaw_toFun' B x)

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

/-- **The reduced norm commutes with extension of scalars.** Let `N` be a reduced norm law of
degree `d` on `R` and `N'` one on the `A'`-algebra `A' ⊗[A] R`. For every commutative
`A'`-algebra `S`, the values of `N'` on `S ⊗[A'] (A' ⊗[A] R)` are those of `N` on `S ⊗[A] R`. -/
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
  have : IsScalarTower A A' D := .of_algebraMap_eq fun a ↦ by
    rw [← ι.commutes, ← IsScalarTower.algebraMap_apply A A' S]
    rfl
  obtain ⟨eD, -⟩ := exists_splitting_map hC.some
    (Algebra.TensorProduct.includeRight : C →ₐ[A] D)
  obtain ⟨e', -⟩ := exists_splitting_map hC.some
    (Algebra.TensorProduct.includeRight : C →ₐ[A] A' ⊗[A] C)
  have htower (y : S ⊗[A'] (A' ⊗[A] R)) : baseChangeTowerAlgEquiv A A' R D
      (ι.toLinearMap.rTensor _ y) = (ι.restrictScalars A).toLinearMap.rTensor R
        (baseChangeTowerAlgEquiv A A' R S y) := by
    induction y using TensorProduct.inductionOn with
    | tmul s z =>
      induction z using TensorProduct.inductionOn with
      | tmul a r => simp
      | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
    | add y z hy hz => simp only [map_add, hy, hz]
  apply FaithfulSMul.algebraMap_injective S D
  calc ι (rid A' A' S (N'.toFun S x))
      = (eD (baseChangeTowerAlgEquiv A A' R D (ι.toLinearMap.rTensor _ x))).det := by
        rw [map_rid_toFun, hN'.rid_toFun_eq_det
          ⟨(baseChangeTowerAlgEquiv A A' R (A' ⊗[A] C)).trans e'⟩
          ((baseChangeTowerAlgEquiv A A' R D).trans eD), AlgEquiv.trans_apply]
    _ = ι.restrictScalars A (rid A A S (N.toFun S (baseChangeTowerAlgEquiv A A' R S x))) := by
        rw [htower, map_rid_toFun, hN.rid_toFun_eq_det hC eD]

end IsReducedNormLaw

/-- On a matrix algebra the determinant law is a reduced norm law. -/
theorem isReducedNormLaw_det : (det (Fin d) A).IsReducedNormLaw d := by
  intro B _ _ _ e x
  have h := TauCeti.det_apply_matrix
    ((TauCeti.Algebra.matrixBaseChangeAlgEquiv A B (Fin d)).symm.trans e)
    (TauCeti.Algebra.matrixBaseChangeAlgEquiv A B (Fin d) x)
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
  rw [toFun'_eq_toFun, det_toFun, h]
  simp

end PolynomialLaw
