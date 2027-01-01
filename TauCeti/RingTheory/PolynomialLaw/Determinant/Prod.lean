/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.Mul
public import TauCeti.RingTheory.PolynomialLaw.Determinant.BaseChange
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Comap
public import TauCeti.RingTheory.PolynomialLaw.Prod
public import TauCeti.RingTheory.Spectrum.Prime.Idempotent
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.PolynomialLaw.BaseChange.Degree
import TauCeti.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Determinants on a product algebra

The two multiplicative restrictions of a determinant on a product have complementary
degrees. Over a connected spectrum the degrees are fixed. In general they are fixed
on the clopen pieces given by the scalar coefficients of the first restriction.

For dimension zero the index type is `Fin 1`, so both degrees are zero everywhere.
For `A = k × k` with `k` a field, take the dimension-one determinant given by the
algebra map `((a,b),(c,d)) ↦ (a,d)` from `A × A` to `A`. With `e = (1,0)` the
first restriction on a scalar variable `T` has value `e*T + (1-e)`. Thus the two
nonempty clopens have degree pairs `(1,0)` and `(0,1)`.

## References

* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, Lemma 2.2(iii).
-/

public section

noncomputable section

open scoped TensorProduct Polynomial
open PolynomialLaw Polynomial

namespace TauCeti.Determinant

universe u

variable {A : Type u} [CommSemiring A] {B C : Type*} [Semiring B] [Semiring C]
  [Algebra A B] [Algebra A C] {d : ℕ}

private theorem toFun_tmul_one_eq_prodFst_mul_prodSnd
    (D : Determinant A (B × C) d) {S : Type*} [CommSemiring S] [Algebra A S] (t : S) :
    D.toLaw.toFun S (t ⊗ₜ 1) =
      D.toLaw.prodFst.toFun S (t ⊗ₜ 1) * D.toLaw.prodSnd.toFun S (t ⊗ₜ 1) := by
  conv_lhs =>
    rw [D.toLaw.eq_prodFst_comp_mul_prodSnd_comp D.isMultiplicative.toFun_mul]
  simp only [mul_toFun, toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
    LinearMap.baseChange_eq_lTensor, AlgHom.lTensor_toLinearMap_apply,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [_root_.map_one (AlgHom.fst A B C), _root_.map_one (AlgHom.snd A B C)]

/-- Scalar coefficients of the two restrictions annihilate each other unless their indices
add to the dimension. -/
theorem scalarCoeff_prodFst_mul_scalarCoeff_prodSnd_eq_zero_of_add_ne
    (D : Determinant A (B × C) d) {i j : ℕ} (h : i + j ≠ d) :
    D.toLaw.prodFst.scalarCoeff i * D.toLaw.prodSnd.scalarCoeff j = 0 := by
  let e := D.toLaw.prodFst.scalarCoeff i
  let f := D.toLaw.prodSnd.scalarCoeff j
  have h₁ := D.isMultiplicative.prodFst.one_tmul_scalarCoeff_mul_toFun_tmul_one i (X : A[X])
  have h₂ := D.isMultiplicative.prodSnd.one_tmul_scalarCoeff_mul_toFun_tmul_one j (X : A[X])
  have hmul : (X ^ (i + j)) ⊗ₜ[A] (e * f) = (X ^ d) ⊗ₜ[A] (e * f) := calc
    _ = ((X ^ i) ⊗ₜ[A] e) * ((X ^ j) ⊗ₜ[A] f) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, pow_add]
    _ = (1 ⊗ₜ[A] (e * f)) * D.toLaw.toFun A[X] (X ⊗ₜ 1) := by
      rw [← h₁, ← h₂, toFun_tmul_one_eq_prodFst_mul_prodSnd]
      have hef : (1 : A[X]) ⊗ₜ[A] (e * f) =
          (1 ⊗ₜ[A] e) * (1 ⊗ₜ[A] f) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hef]
      dsimp only [e, f]
      ac_rfl
    _ = _ := by
      rw [D.toFun_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hc := congrArg
    (fun z : A[X] ⊗[A] A ↦ (Algebra.TensorProduct.rid A A A[X] z).coeff (i + j)) hmul
  simp only [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, Polynomial.algebraMap_eq,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
  simpa [h] using hc

/-- Scalar coefficients of the first restriction vanish above the dimension. -/
theorem scalarCoeff_prodFst_eq_zero_of_lt (D : Determinant A (B × C) d) {i : ℕ} (h : d < i) :
    D.toLaw.prodFst.scalarCoeff i = 0 := by
  let e := D.toLaw.prodFst.scalarCoeff i
  calc
    e = e * 1 := (mul_one e).symm
    _ = e * D.toLaw.prodSnd.scalarCoeff.sum (fun _ a ↦ a) := by
      rw [D.isMultiplicative.prodSnd.sum_scalarCoeff_eq_one]
    _ = 0 := by
      rw [Finsupp.mul_sum]
      exact Finset.sum_eq_zero fun j _ ↦
        D.scalarCoeff_prodFst_mul_scalarCoeff_prodSnd_eq_zero_of_add_ne (by omega)

/-- The first restriction's scalar coefficients from zero to the determinant's dimension
form a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_scalarCoeff_prodFst (D : Determinant A (B × C) d) :
    CompleteOrthogonalIdempotents (fun i : Fin (d + 1) ↦ D.toLaw.prodFst.scalarCoeff i) :=
  D.isMultiplicative.prodFst.completeOrthogonalIdempotents_scalarCoeff
    fun _ hi ↦ D.scalarCoeff_prodFst_eq_zero_of_lt (by omega)

/-- On the diagonal of total dimension, the complementary indices give equal idempotents. -/
theorem scalarCoeff_prodFst_eq_scalarCoeff_prodSnd_of_add_eq
    (D : Determinant A (B × C) d) {i j : ℕ} (h : i + j = d) :
    D.toLaw.prodFst.scalarCoeff i = D.toLaw.prodSnd.scalarCoeff j := by
  let e := D.toLaw.prodFst.scalarCoeff i
  let f := D.toLaw.prodSnd.scalarCoeff j
  have he : e = e * f := calc
    e = e * D.toLaw.prodSnd.scalarCoeff.sum (fun _ a ↦ a) := by
      rw [D.isMultiplicative.prodSnd.sum_scalarCoeff_eq_one, mul_one]
    _ = e * f := by
      rw [Finsupp.mul_sum]
      exact Finsupp.sum_eq_single j
        (fun k _ hk ↦
          D.scalarCoeff_prodFst_mul_scalarCoeff_prodSnd_eq_zero_of_add_ne (by omega))
        (fun _ ↦ mul_zero e)
  have hf : f = e * f := calc
    f = D.toLaw.prodFst.scalarCoeff.sum (fun _ a ↦ a) * f := by
      rw [D.isMultiplicative.prodFst.sum_scalarCoeff_eq_one, one_mul]
    _ = e * f := by
      rw [Finsupp.sum_mul]
      exact Finsupp.sum_eq_single i
        (fun k _ hk ↦
          D.scalarCoeff_prodFst_mul_scalarCoeff_prodSnd_eq_zero_of_add_ne (by omega))
        (fun _ ↦ zero_mul f)
  exact he.trans hf.symm

/-- Recover the first factor of a product determinant from its underlying law. -/
theorem toLaw_eq_prodFst_of_eq_mul_comap {i j : ℕ}
    (D : Determinant A (B × C) d) (D₁ : Determinant A B i) (D₂ : Determinant A C j)
    (h : D.toLaw = ((D₁.comap (AlgHom.fst A B C)).mul (D₂.comap (AlgHom.snd A B C))).toLaw) :
    D₁.toLaw = D.toLaw.prodFst := by
  rw [h, toLaw_mul, toLaw_comap, toLaw_comap,
    prodFst_comp_mul_comp_of_ground_one _ D₂.isMultiplicative.ground_one]

/-- Recover the second factor of a product determinant from its underlying law. -/
theorem toLaw_eq_prodSnd_of_eq_mul_comap {i j : ℕ}
    (D : Determinant A (B × C) d) (D₁ : Determinant A B i) (D₂ : Determinant A C j)
    (h : D.toLaw = ((D₁.comap (AlgHom.fst A B C)).mul (D₂.comap (AlgHom.snd A B C))).toLaw) :
    D₂.toLaw = D.toLaw.prodSnd := by
  rw [h, toLaw_mul, toLaw_comap, toLaw_comap,
    prodSnd_comp_mul_comp_of_ground_one D₁.isMultiplicative.ground_one]

/-- Over a nontrivial commutative semiring, a factorization as an equality of laws forces
the factor dimensions to add to the dimension of the original determinant. -/
theorem add_eq_of_toLaw_eq_mul_comap [Nontrivial A] {i j : ℕ}
    (D : Determinant A (B × C) d) (D₁ : Determinant A B i) (D₂ : Determinant A C j)
    (h : D.toLaw = ((D₁.comap (AlgHom.fst A B C)).mul (D₂.comap (AlgHom.snd A B C))).toLaw) :
    i + j = d :=
  D.isMultiplicative.eq_of_isHomogeneousOfDegree
    (h ▸ ((D₁.comap (AlgHom.fst A B C)).mul
      (D₂.comap (AlgHom.snd A B C))).isHomogeneousOfDegree) D.isHomogeneousOfDegree

section BaseChange

variable (S : Type*) [CommSemiring S] [Algebra A S]

/-- After scalar extension and the product comparison, the law is the product of the
pullbacks of its scalar-extended restrictions. -/
theorem toLaw_baseChange_comap_eq_mul_comp (D : Determinant A (B × C) d) :
    ((D.baseChange S).comap (Algebra.TensorProduct.prodRight A S S B C).symm.toAlgHom).toLaw =
      (D.toLaw.prodFst.baseChangeScalar S).comp
          (AlgHom.fst S (S ⊗[A] B) (S ⊗[A] C)).toLinearMap.toPolynomialLaw *
        (D.toLaw.prodSnd.baseChangeScalar S).comp
          (AlgHom.snd S (S ⊗[A] B) (S ⊗[A] C)).toLinearMap.toPolynomialLaw := by
  let e := Algebra.TensorProduct.prodRight A S S B C
  have hfst : ((AlgHom.fst A B C).toLinearMap.baseChange S).comp e.symm.toAlgHom.toLinearMap =
      (AlgHom.fst S (S ⊗[A] B) (S ⊗[A] C)).toLinearMap := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, LinearMap.baseChange_eq_lTensor,
      AlgHom.lTensor_toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.fst_apply]
    simpa only [e, AlgEquiv.toAlgHom_apply] using
      Algebra.TensorProduct.map_fst_prodRight_symm (A := A) z
  have hsnd : ((AlgHom.snd A B C).toLinearMap.baseChange S).comp e.symm.toAlgHom.toLinearMap =
      (AlgHom.snd S (S ⊗[A] B) (S ⊗[A] C)).toLinearMap := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, LinearMap.baseChange_eq_lTensor,
      AlgHom.lTensor_toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.snd_apply]
    simpa only [e, AlgEquiv.toAlgHom_apply] using
      Algebra.TensorProduct.map_snd_prodRight_symm (A := A) z
  have he := congrArg (fun f : (B × C) →ₚₗ[A] A ↦ f.baseChangeScalar S)
    (D.toLaw.eq_prodFst_comp_mul_prodSnd_comp D.isMultiplicative.toFun_mul)
  rw [baseChangeScalar_mul, baseChangeScalar_comp_toPolynomialLaw,
    baseChangeScalar_comp_toPolynomialLaw] at he
  rw [toLaw_comap, toLaw_baseChange, he, PolynomialLaw.mul_comp]
  rw [← PolynomialLaw.comp_assoc, ← PolynomialLaw.comp_assoc,
    ← LinearMap.toPolynomialLaw_comp, ← LinearMap.toPolynomialLaw_comp, hfst, hsnd]

/-- When the first scalar coefficient of index `i` becomes one after base change,
the scalar-extended product determinant factors uniquely with dimensions `i`
and `d - i`. The identity is one of polynomial laws. -/
theorem existsUnique_toLaw_baseChange_eq_mul_comap (D : Determinant A (B × C) d)
    (i : Fin (d + 1)) (h : algebraMap A S (D.toLaw.prodFst.scalarCoeff i) = 1) :
    ∃! F : Determinant S (S ⊗[A] B) i.val × Determinant S (S ⊗[A] C) (d - i.val),
      ((D.baseChange S).comap (Algebra.TensorProduct.prodRight A S S B C).symm.toAlgHom).toLaw =
        ((F.1.comap (AlgHom.fst S _ _)).mul (F.2.comap (AlgHom.snd S _ _))).toLaw := by
  have hsum : i.val + (d - i.val) = d := by have hi := i.isLt; omega
  have h₂ : algebraMap A S (D.toLaw.prodSnd.scalarCoeff (d - i.val)) = 1 := by
    rwa [← D.scalarCoeff_prodFst_eq_scalarCoeff_prodSnd_of_add_eq hsum]
  let F : Determinant S (S ⊗[A] B) i.val :=
    ⟨D.toLaw.prodFst.baseChangeScalar S,
      D.isMultiplicative.prodFst.isHomogeneousOfDegree_baseChangeScalar S h,
      D.isMultiplicative.prodFst.baseChangeScalar S⟩
  let G : Determinant S (S ⊗[A] C) (d - i.val) :=
    ⟨D.toLaw.prodSnd.baseChangeScalar S,
      D.isMultiplicative.prodSnd.isHomogeneousOfDegree_baseChangeScalar S h₂,
      D.isMultiplicative.prodSnd.baseChangeScalar S⟩
  have hFG :
      ((D.baseChange S).comap (Algebra.TensorProduct.prodRight A S S B C).symm.toAlgHom).toLaw =
        ((F.comap (AlgHom.fst S _ _)).mul (G.comap (AlgHom.snd S _ _))).toLaw := by
    simpa only [toLaw_mul, toLaw_comap] using D.toLaw_baseChange_comap_eq_mul_comp S
  refine ⟨(F, G), hFG, fun P hP ↦ ?_⟩
  let D' := (D.baseChange S).comap (Algebra.TensorProduct.prodRight A S S B C).symm.toAlgHom
  exact Prod.ext
    (Determinant.ext ((D'.toLaw_eq_prodFst_of_eq_mul_comap _ _ hP).trans
      (D'.toLaw_eq_prodFst_of_eq_mul_comap _ _ hFG).symm))
    (Determinant.ext ((D'.toLaw_eq_prodSnd_of_eq_mul_comap _ _ hP).trans
      (D'.toLaw_eq_prodSnd_of_eq_mul_comap _ _ hFG).symm))

end BaseChange

end TauCeti.Determinant

namespace TauCeti.Determinant

variable {A : Type u} [CommRing A] {B C : Type*} [Semiring B] [Semiring C]
  [Algebra A B] [Algebra A C] {d : ℕ}

/-- On a connected spectrum a determinant on a product algebra has a unique factorization
into homogeneous determinants, with each factor carrying its dimension. -/
theorem existsUnique_toLaw_eq_mul_comap [Nontrivial A] [PreconnectedSpace (PrimeSpectrum A)]
    (D : Determinant A (B × C) d) :
    ∃! F : (Σ i, Determinant A B i) × (Σ j, Determinant A C j),
      D.toLaw =
        ((F.1.2.comap (AlgHom.fst A B C)).mul (F.2.2.comap (AlgHom.snd A B C))).toLaw := by
  obtain ⟨i, hi⟩ := D.isMultiplicative.prodFst.exists_isHomogeneousOfDegree
    (fun _ he ↦ he.eq_zero_or_eq_one_of_preconnectedSpace)
  obtain ⟨j, hj⟩ := D.isMultiplicative.prodSnd.exists_isHomogeneousOfDegree
    (fun _ he ↦ he.eq_zero_or_eq_one_of_preconnectedSpace)
  let F : Determinant A B i := ⟨D.toLaw.prodFst, hi, D.isMultiplicative.prodFst⟩
  let G : Determinant A C j := ⟨D.toLaw.prodSnd, hj, D.isMultiplicative.prodSnd⟩
  refine ⟨(⟨i, F⟩, ⟨j, G⟩), ?_, fun P h ↦ ?_⟩
  · simpa only [toLaw_mul, toLaw_comap] using
      (D.toLaw.eq_prodFst_comp_mul_prodSnd_comp D.isMultiplicative.toFun_mul)
  · exact Prod.ext
      (sigma_eq_of_toLaw_eq P.1 ⟨i, F⟩ (D.toLaw_eq_prodFst_of_eq_mul_comap _ _ h))
      (sigma_eq_of_toLaw_eq P.2 ⟨j, G⟩ (D.toLaw_eq_prodSnd_of_eq_mul_comap _ _ h))

open PrimeSpectrum

/-- The clopen piece on which the first factor has degree `i`. -/
def prodDegreeClopen (D : Determinant A (B × C) d) (i : Fin (d + 1)) :
    TopologicalSpace.Clopens (PrimeSpectrum A) :=
  isIdempotentElemEquivClopens
    ⟨D.toLaw.prodFst.scalarCoeff i,
      D.isMultiplicative.prodFst.orthogonalIdempotents_scalarCoeff.idem i⟩

/-- The clopen piece of index `i` is the basic open of the corresponding scalar coefficient. -/
@[simp]
theorem coe_prodDegreeClopen (D : Determinant A (B × C) d) (i : Fin (d + 1)) :
    (D.prodDegreeClopen i : Set (PrimeSpectrum A)) = basicOpen (D.toLaw.prodFst.scalarCoeff i) :=
  coe_isIdempotentElemEquivClopens_apply _

/-- The first factor degree is locally constant, with the scalar coefficient clopens as fibers. -/
def prodFstDegree (D : Determinant A (B × C) d) :
    LocallyConstant (PrimeSpectrum A) (Fin (d + 1)) :=
  PrimeSpectrum.ofCompleteOrthogonalIdempotents D.completeOrthogonalIdempotents_scalarCoeff_prodFst

/-- The fibers of the first degree function are precisely the specified clopen pieces. -/
theorem prodFstDegree_apply_eq_iff_mem_prodDegreeClopen (D : Determinant A (B × C) d)
    (p : PrimeSpectrum A)
    (i : Fin (d + 1)) : D.prodFstDegree p = i ↔ p ∈ D.prodDegreeClopen i := by
  rw [← SetLike.mem_coe, D.coe_prodDegreeClopen]
  exact PrimeSpectrum.ofCompleteOrthogonalIdempotents_apply_eq_iff _ p i

/-- Each prime belongs to exactly one clopen piece of the first factor's degree. -/
theorem existsUnique_mem_prodDegreeClopen (D : Determinant A (B × C) d)
    (p : PrimeSpectrum A) : ∃! i : Fin (d + 1), p ∈ D.prodDegreeClopen i :=
  ⟨D.prodFstDegree p, (D.prodFstDegree_apply_eq_iff_mem_prodDegreeClopen p _).mp rfl,
    fun _ hi ↦ ((D.prodFstDegree_apply_eq_iff_mem_prodDegreeClopen p _).mpr hi).symm⟩

/-- The degree of the second factor is the complementary locally constant function. -/
def prodSndDegree (D : Determinant A (B × C) d) : LocallyConstant (PrimeSpectrum A) ℕ :=
  D.prodFstDegree.map fun i ↦ d - i.val

/-- The second factor has complementary degree at each prime. -/
@[simp]
theorem prodSndDegree_apply (D : Determinant A (B × C) d) (p : PrimeSpectrum A) :
    D.prodSndDegree p = d - (D.prodFstDegree p).val :=
  (rfl)

/-- At each prime the two locally constant factor degrees add to the dimension. -/
theorem prodFstDegree_add_prodSndDegree (D : Determinant A (B × C) d) (p : PrimeSpectrum A) :
    (D.prodFstDegree p).val + D.prodSndDegree p = d := by
  rw [prodSndDegree_apply]
  have hi := (D.prodFstDegree p).isLt
  omega

/-- The base ring of the degree-`i` piece, obtained by imposing that its idempotent be one. -/
abbrev ProdDegreeRing (D : Determinant A (B × C) d) (i : Fin (d + 1)) :=
  A ⧸ Ideal.span {1 - D.toLaw.prodFst.scalarCoeff i}

/-- The degree idempotent becomes one in the ring of its clopen piece. -/
theorem algebraMap_scalarCoeff_prodDegreeRing (D : Determinant A (B × C) d) (i : Fin (d + 1)) :
    algebraMap A (D.ProdDegreeRing i) (D.toLaw.prodFst.scalarCoeff i) = 1 := by
  have hz : algebraMap A (D.ProdDegreeRing i) (1 - D.toLaw.prodFst.scalarCoeff i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_sub, _root_.map_one, sub_eq_zero] at hz
  exact hz.symm

/-- On each fixed-degree clopen piece the determinant admits the unique homogeneous
factorization of the complementary dimensions. -/
theorem existsUnique_toLaw_prodDegreeRing_eq_mul_comap (D : Determinant A (B × C) d)
    (i : Fin (d + 1)) :
    ∃! F : Determinant (D.ProdDegreeRing i) (D.ProdDegreeRing i ⊗[A] B) i.val ×
        Determinant (D.ProdDegreeRing i) (D.ProdDegreeRing i ⊗[A] C) (d - i.val),
      ((D.baseChange (D.ProdDegreeRing i)).comap
        (Algebra.TensorProduct.prodRight A (D.ProdDegreeRing i)
          (D.ProdDegreeRing i) B C).symm.toAlgHom).toLaw =
        ((F.1.comap (AlgHom.fst _ _ _)).mul (F.2.comap (AlgHom.snd _ _ _))).toLaw :=
  D.existsUnique_toLaw_baseChange_eq_mul_comap _ i (D.algebraMap_scalarCoeff_prodDegreeRing i)

/-- The quotient defining a degree piece has spectrum mapping onto the specified clopen. -/
theorem range_comap_prodDegreeRing (D : Determinant A (B × C) d) (i : Fin (d + 1)) :
    Set.range (PrimeSpectrum.comap (algebraMap A (D.ProdDegreeRing i))) =
      (D.prodDegreeClopen i : Set (PrimeSpectrum A)) := by
  rw [D.coe_prodDegreeClopen]
  unfold ProdDegreeRing
  rw [Ideal.Quotient.algebraMap_eq, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, PrimeSpectrum.zeroLocus_span,
    PrimeSpectrum.basicOpen_eq_zeroLocus_of_isIdempotentElem _
      (D.isMultiplicative.prodFst.orthogonalIdempotents_scalarCoeff.idem i)]

/-- On a nonempty degree piece the factorization is unique even when the dimensions are
included as part of the unknown factors. -/
theorem existsUnique_toLaw_prodDegreeRing_eq_mul_comap_of_nonempty
    (D : Determinant A (B × C) d) (i : Fin (d + 1))
    (h : (D.prodDegreeClopen i : Set (PrimeSpectrum A)).Nonempty) :
    ∃! F : (Σ j, Determinant (D.ProdDegreeRing i) (D.ProdDegreeRing i ⊗[A] B) j) ×
        (Σ k, Determinant (D.ProdDegreeRing i) (D.ProdDegreeRing i ⊗[A] C) k),
      ((D.baseChange (D.ProdDegreeRing i)).comap
        (Algebra.TensorProduct.prodRight A (D.ProdDegreeRing i)
          (D.ProdDegreeRing i) B C).symm.toAlgHom).toLaw =
        ((F.1.2.comap (AlgHom.fst _ _ _)).mul (F.2.2.comap (AlgHom.snd _ _ _))).toLaw := by
  rw [← D.range_comap_prodDegreeRing] at h
  obtain ⟨_, q, rfl⟩ := h
  let : Nontrivial (D.ProdDegreeRing i) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨q⟩
  obtain ⟨F, hF, _⟩ := D.existsUnique_toLaw_prodDegreeRing_eq_mul_comap i
  refine ⟨(⟨i.val, F.1⟩, ⟨d - i.val, F.2⟩), hF, fun G hG ↦ ?_⟩
  let D' := (D.baseChange (D.ProdDegreeRing i)).comap
    (Algebra.TensorProduct.prodRight A (D.ProdDegreeRing i) (D.ProdDegreeRing i) B C).symm.toAlgHom
  exact Prod.ext
    (sigma_eq_of_toLaw_eq G.1 ⟨i.val, F.1⟩
      ((D'.toLaw_eq_prodFst_of_eq_mul_comap _ _ hG).trans
        (D'.toLaw_eq_prodFst_of_eq_mul_comap _ _ hF).symm))
    (sigma_eq_of_toLaw_eq G.2 ⟨d - i.val, F.2⟩
      ((D'.toLaw_eq_prodSnd_of_eq_mul_comap _ _ hG).trans
        (D'.toLaw_eq_prodSnd_of_eq_mul_comap _ _ hF).symm))

end TauCeti.Determinant
