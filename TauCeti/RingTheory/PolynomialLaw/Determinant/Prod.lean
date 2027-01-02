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
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.PolynomialLaw.BaseChange.Degree
import TauCeti.RingTheory.TensorProduct.Maps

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

/-- Scalar coefficients of the two restrictions annihilate each other unless their indices
add to the dimension. -/
theorem scalarCoeff_compInl_mul_scalarCoeff_compInr_eq_zero_of_add_ne
    (D : Determinant A (B × C) d) {i j : ℕ} (h : i + j ≠ d) :
    D.toLaw.compInl.scalarCoeff i * D.toLaw.compInr.scalarCoeff j = 0 := by
  let e := D.toLaw.compInl.scalarCoeff i
  let f := D.toLaw.compInr.scalarCoeff j
  have h₁ := D.isMultiplicative.compInl.one_tmul_scalarCoeff_mul_toFun_tmul_one i (X : A[X])
  have h₂ := D.isMultiplicative.compInr.one_tmul_scalarCoeff_mul_toFun_tmul_one j (X : A[X])
  have heval :
      D.toLaw.toFun A[X] (X ⊗ₜ 1) =
        D.toLaw.compInl.toFun A[X] (X ⊗ₜ 1) * D.toLaw.compInr.toFun A[X] (X ⊗ₜ 1) := by
    conv_lhs =>
      rw [D.toLaw.eq_compInl_comp_mul_compInr_comp D.isMultiplicative.toFun_mul]
    simp only [mul_toFun, toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
      LinearMap.baseChange_eq_lTensor, AlgHom.lTensor_toLinearMap_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rw [_root_.map_one (AlgHom.fst A B C), _root_.map_one (AlgHom.snd A B C)]
  have hmul : (X ^ (i + j)) ⊗ₜ[A] (e * f) = (X ^ d) ⊗ₜ[A] (e * f) := calc
    _ = ((X ^ i) ⊗ₜ[A] e) * ((X ^ j) ⊗ₜ[A] f) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, pow_add]
    _ = (1 ⊗ₜ[A] (e * f)) * D.toLaw.toFun A[X] (X ⊗ₜ 1) := by
      rw [← h₁, ← h₂, heval]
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
theorem scalarCoeff_compInl_eq_zero_of_lt (D : Determinant A (B × C) d) {i : ℕ} (h : d < i) :
    D.toLaw.compInl.scalarCoeff i = 0 := by
  let e := D.toLaw.compInl.scalarCoeff i
  calc
    e = e * 1 := (mul_one e).symm
    _ = e * D.toLaw.compInr.scalarCoeff.sum (fun _ a ↦ a) := by
      rw [D.isMultiplicative.compInr.sum_scalarCoeff_eq_one]
    _ = 0 := by
      rw [Finsupp.mul_sum]
      exact Finset.sum_eq_zero fun j _ ↦
        D.scalarCoeff_compInl_mul_scalarCoeff_compInr_eq_zero_of_add_ne (by omega)

/-- Scalar coefficients of the second restriction vanish above the dimension. -/
theorem scalarCoeff_compInr_eq_zero_of_lt (D : Determinant A (B × C) d) {j : ℕ} (h : d < j) :
    D.toLaw.compInr.scalarCoeff j = 0 := by
  have hz : D.toLaw.compInl.scalarCoeff.sum (fun _ a ↦ a) * D.toLaw.compInr.scalarCoeff j = 0 := by
    rw [Finsupp.sum_mul]
    exact Finset.sum_eq_zero fun i _ ↦
      D.scalarCoeff_compInl_mul_scalarCoeff_compInr_eq_zero_of_add_ne (by omega)
  rwa [D.isMultiplicative.compInl.sum_scalarCoeff_eq_one, one_mul] at hz

/-- The first restriction's scalar coefficients from zero to the determinant's dimension
form a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_scalarCoeff_compInl (D : Determinant A (B × C) d) :
    CompleteOrthogonalIdempotents (fun i : Fin (d + 1) ↦ D.toLaw.compInl.scalarCoeff i) :=
  D.isMultiplicative.compInl.completeOrthogonalIdempotents_scalarCoeff
    fun _ hi ↦ D.scalarCoeff_compInl_eq_zero_of_lt (by omega)

/-- On the diagonal of total dimension, the complementary indices give equal idempotents. -/
theorem scalarCoeff_compInl_eq_scalarCoeff_compInr_of_add_eq
    (D : Determinant A (B × C) d) {i j : ℕ} (h : i + j = d) :
    D.toLaw.compInl.scalarCoeff i = D.toLaw.compInr.scalarCoeff j := by
  let e := D.toLaw.compInl.scalarCoeff i
  let f := D.toLaw.compInr.scalarCoeff j
  have he : e = e * f := calc
    e = e * D.toLaw.compInr.scalarCoeff.sum (fun _ a ↦ a) := by
      rw [D.isMultiplicative.compInr.sum_scalarCoeff_eq_one, mul_one]
    _ = e * f := by
      rw [Finsupp.mul_sum]
      exact Finsupp.sum_eq_single j
        (fun k _ hk ↦
          D.scalarCoeff_compInl_mul_scalarCoeff_compInr_eq_zero_of_add_ne (by omega))
        (fun _ ↦ mul_zero e)
  have hf : f = e * f := calc
    f = D.toLaw.compInl.scalarCoeff.sum (fun _ a ↦ a) * f := by
      rw [D.isMultiplicative.compInl.sum_scalarCoeff_eq_one, one_mul]
    _ = e * f := by
      rw [Finsupp.sum_mul]
      exact Finsupp.sum_eq_single i
        (fun k _ hk ↦
          D.scalarCoeff_compInl_mul_scalarCoeff_compInr_eq_zero_of_add_ne (by omega))
        (fun _ ↦ zero_mul f)
  exact he.trans hf.symm

/-- If the law of `D` is the product of the pulled-back laws of `D₁` and `D₂`,
the law of `D₁` is the first restriction of the law of `D`. -/
theorem toLaw_eq_compInl_of_toLaw_eq_mul_comap {i j : ℕ}
    (D : Determinant A (B × C) d) (D₁ : Determinant A B i) (D₂ : Determinant A C j)
    (h : D.toLaw = ((D₁.comap (AlgHom.fst A B C)).mul (D₂.comap (AlgHom.snd A B C))).toLaw) :
    D₁.toLaw = D.toLaw.compInl := by
  rw [h, toLaw_mul, toLaw_comap, toLaw_comap,
    compInl_comp_mul_comp_of_ground_one _ D₂.isMultiplicative.ground_one]

/-- If the law of `D` is the product of the pulled-back laws of `D₁` and `D₂`,
the law of `D₂` is the second restriction of the law of `D`. -/
theorem toLaw_eq_compInr_of_toLaw_eq_mul_comap {i j : ℕ}
    (D : Determinant A (B × C) d) (D₁ : Determinant A B i) (D₂ : Determinant A C j)
    (h : D.toLaw = ((D₁.comap (AlgHom.fst A B C)).mul (D₂.comap (AlgHom.snd A B C))).toLaw) :
    D₂.toLaw = D.toLaw.compInr := by
  rw [h, toLaw_mul, toLaw_comap, toLaw_comap,
    compInr_comp_mul_comp_of_ground_one D₁.isMultiplicative.ground_one]

/-- Equality of product determinant laws forces equality of the pair of factor laws,
even when the two factorizations have different degree indices. -/
private theorem prodMk_toLaw_eq_of_mul_comap_toLaw_eq {i j k l : ℕ}
    (F₁ : Determinant A B i) (F₂ : Determinant A C j)
    (G₁ : Determinant A B k) (G₂ : Determinant A C l)
    (h : ((F₁.comap (AlgHom.fst A B C)).mul (F₂.comap (AlgHom.snd A B C))).toLaw =
      ((G₁.comap (AlgHom.fst A B C)).mul (G₂.comap (AlgHom.snd A B C))).toLaw) :
    (F₁.toLaw, F₂.toLaw) = (G₁.toLaw, G₂.toLaw) := by
  let D := (G₁.comap (AlgHom.fst A B C)).mul (G₂.comap (AlgHom.snd A B C))
  exact Prod.ext
    ((D.toLaw_eq_compInl_of_toLaw_eq_mul_comap F₁ F₂ h.symm).trans
      (D.toLaw_eq_compInl_of_toLaw_eq_mul_comap G₁ G₂ rfl).symm)
    ((D.toLaw_eq_compInr_of_toLaw_eq_mul_comap F₁ F₂ h.symm).trans
      (D.toLaw_eq_compInr_of_toLaw_eq_mul_comap G₁ G₂ rfl).symm)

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
      (D.toLaw.compInl.baseChangeScalar S).comp
          (AlgHom.fst S (S ⊗[A] B) (S ⊗[A] C)).toLinearMap.toPolynomialLaw *
        (D.toLaw.compInr.baseChangeScalar S).comp
          (AlgHom.snd S (S ⊗[A] B) (S ⊗[A] C)).toLinearMap.toPolynomialLaw := by
  let e := Algebra.TensorProduct.prodRight A S S B C
  have hfst : ((AlgHom.fst A B C).toLinearMap.baseChange S).comp e.symm.toAlgHom.toLinearMap =
      (AlgHom.fst S (S ⊗[A] B) (S ⊗[A] C)).toLinearMap := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, LinearMap.baseChange_eq_lTensor,
      AlgHom.lTensor_toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.fst_apply]
    simpa only [e, AlgEquiv.toAlgHom_apply] using
      Algebra.TensorProduct.map_fst_prodRight_symm (R := A) z
  have hsnd : ((AlgHom.snd A B C).toLinearMap.baseChange S).comp e.symm.toAlgHom.toLinearMap =
      (AlgHom.snd S (S ⊗[A] B) (S ⊗[A] C)).toLinearMap := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, LinearMap.baseChange_eq_lTensor,
      AlgHom.lTensor_toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.snd_apply]
    simpa only [e, AlgEquiv.toAlgHom_apply] using
      Algebra.TensorProduct.map_snd_prodRight_symm (R := A) z
  have he := congrArg (fun f : (B × C) →ₚₗ[A] A ↦ f.baseChangeScalar S)
    (D.toLaw.eq_compInl_comp_mul_compInr_comp D.isMultiplicative.toFun_mul)
  simp only [baseChangeScalar_mul, baseChangeScalar_comp,
    LinearMap.toPolynomialLaw_baseChange] at he
  rw [toLaw_comap, toLaw_baseChange, he, PolynomialLaw.mul_comp]
  rw [← PolynomialLaw.comp_assoc, ← PolynomialLaw.comp_assoc,
    ← LinearMap.toPolynomialLaw_comp, ← LinearMap.toPolynomialLaw_comp, hfst, hsnd]

/-- For `i : Fin (d + 1)`, if scalar extension sends the first restriction's coefficient at `i`
to one, there is a unique pair of determinants of dimensions `i` and `d - i` whose laws
multiply after pullback to the extended law after the product comparison. The factor laws are
identified by
`toLaw_baseChange_comap_eq_mul_comp` together with uniqueness. -/
theorem existsUnique_toLaw_baseChange_eq_mul_comap (D : Determinant A (B × C) d)
    (i : Fin (d + 1)) (h : algebraMap A S (D.toLaw.compInl.scalarCoeff i) = 1) :
    ∃! F : Determinant S (S ⊗[A] B) i.val × Determinant S (S ⊗[A] C) (d - i.val),
      ((D.baseChange S).comap (Algebra.TensorProduct.prodRight A S S B C).symm.toAlgHom).toLaw =
        ((F.1.comap (AlgHom.fst S _ _)).mul (F.2.comap (AlgHom.snd S _ _))).toLaw := by
  have hsum : i.val + (d - i.val) = d := by have hi := i.isLt; omega
  have h₂ : algebraMap A S (D.toLaw.compInr.scalarCoeff (d - i.val)) = 1 := by
    rwa [← D.scalarCoeff_compInl_eq_scalarCoeff_compInr_of_add_eq hsum]
  let F : Determinant S (S ⊗[A] B) i.val :=
    ⟨D.toLaw.compInl.baseChangeScalar S,
      D.isMultiplicative.compInl.isHomogeneousOfDegree_baseChangeScalar S h,
      D.isMultiplicative.compInl.baseChangeScalar S⟩
  let G : Determinant S (S ⊗[A] C) (d - i.val) :=
    ⟨D.toLaw.compInr.baseChangeScalar S,
      D.isMultiplicative.compInr.isHomogeneousOfDegree_baseChangeScalar S h₂,
      D.isMultiplicative.compInr.baseChangeScalar S⟩
  have hFG :
      ((D.baseChange S).comap (Algebra.TensorProduct.prodRight A S S B C).symm.toAlgHom).toLaw =
        ((F.comap (AlgHom.fst S _ _)).mul (G.comap (AlgHom.snd S _ _))).toLaw := by
    simpa only [toLaw_mul, toLaw_comap] using D.toLaw_baseChange_comap_eq_mul_comp S
  refine ⟨(F, G), hFG, fun P hP ↦ ?_⟩
  have h' := prodMk_toLaw_eq_of_mul_comap_toLaw_eq P.1 P.2 F G (hP.symm.trans hFG)
  exact Prod.ext (Determinant.ext (congrArg Prod.fst h'))
    (Determinant.ext (congrArg Prod.snd h'))

end BaseChange

end TauCeti.Determinant

namespace TauCeti.Determinant

variable {A : Type u} [CommRing A] {B C : Type*} [Semiring B] [Semiring C]
  [Algebra A B] [Algebra A C] {d : ℕ}

/-- Over a nontrivial base ring with preconnected spectrum, there is a unique pair of
dimension-indexed determinants whose pulled-back laws multiply to the original law.
See `toLaw_eq_compInl_of_toLaw_eq_mul_comap` and `toLaw_eq_compInr_of_toLaw_eq_mul_comap`
for their laws, and `add_eq_of_toLaw_eq_mul_comap` for the sum of their dimensions. -/
theorem existsUnique_toLaw_eq_mul_comap [Nontrivial A] [PreconnectedSpace (PrimeSpectrum A)]
    (D : Determinant A (B × C) d) :
    ∃! F : (Σ i, Determinant A B i) × (Σ j, Determinant A C j),
      D.toLaw =
        ((F.1.2.comap (AlgHom.fst A B C)).mul (F.2.2.comap (AlgHom.snd A B C))).toLaw := by
  obtain ⟨i, hi⟩ := D.isMultiplicative.compInl.exists_isHomogeneousOfDegree
    (fun _ he ↦ he.eq_zero_or_eq_one_of_preconnectedSpace)
  obtain ⟨j, hj⟩ := D.isMultiplicative.compInr.exists_isHomogeneousOfDegree
    (fun _ he ↦ he.eq_zero_or_eq_one_of_preconnectedSpace)
  let F : Determinant A B i := ⟨D.toLaw.compInl, hi, D.isMultiplicative.compInl⟩
  let G : Determinant A C j := ⟨D.toLaw.compInr, hj, D.isMultiplicative.compInr⟩
  have hFG :
      D.toLaw = ((F.comap (AlgHom.fst A B C)).mul (G.comap (AlgHom.snd A B C))).toLaw := by
    simpa only [toLaw_mul, toLaw_comap] using
      (D.toLaw.eq_compInl_comp_mul_compInr_comp D.isMultiplicative.toFun_mul)
  refine ⟨(⟨i, F⟩, ⟨j, G⟩), hFG, fun P hP ↦ ?_⟩
  have h := prodMk_toLaw_eq_of_mul_comap_toLaw_eq P.1.2 P.2.2 F G (hP.symm.trans hFG)
  exact Prod.ext (sigma_eq_of_toLaw_eq P.1 ⟨i, F⟩ (congrArg Prod.fst h))
    (sigma_eq_of_toLaw_eq P.2 ⟨j, G⟩ (congrArg Prod.snd h))

open PrimeSpectrum

/-- The first factor degree is locally constant, with the scalar coefficient clopens as fibers. -/
def prodInlDegree (D : Determinant A (B × C) d) :
    LocallyConstant (PrimeSpectrum A) (Fin (d + 1)) :=
  PrimeSpectrum.ofCompleteOrthogonalIdempotents D.completeOrthogonalIdempotents_scalarCoeff_compInl

/-- The scalar coefficient at `i` of the first restriction is the fibre idempotent
of the first degree function at `i : Fin (d + 1)`. -/
theorem scalarCoeff_compInl_eq_fiberIdempotent (D : Determinant A (B × C) d)
    (i : Fin (d + 1)) :
    D.toLaw.compInl.scalarCoeff i = fiberIdempotent D.prodInlDegree.isLocallyConstant i := by
  apply (eq_fiberIdempotent_iff _
    (D.isMultiplicative.compInl.orthogonalIdempotents_scalarCoeff.idem i)).2
  ext q
  exact (ofCompleteOrthogonalIdempotents_apply_eq_iff
    D.completeOrthogonalIdempotents_scalarCoeff_compInl q i).symm

/-- The degree of the second factor is the complementary locally constant function. -/
def prodInrDegree (D : Determinant A (B × C) d) : LocallyConstant (PrimeSpectrum A) ℕ :=
  D.prodInlDegree.map fun i ↦ d - i.val

/-- The second factor has complementary degree at each prime. -/
@[simp]
theorem prodInrDegree_apply (D : Determinant A (B × C) d) (p : PrimeSpectrum A) :
    D.prodInrDegree p = d - (D.prodInlDegree p).val :=
  (rfl)

/-- At each prime the two locally constant factor degrees add to the dimension. -/
theorem prodInlDegree_add_prodInrDegree (D : Determinant A (B × C) d) (p : PrimeSpectrum A) :
    (D.prodInlDegree p).val + D.prodInrDegree p = d := by
  rw [prodInrDegree_apply]
  have hi := (D.prodInlDegree p).isLt
  omega

/-- The scalar coefficient at any index of the second restriction is the fibre idempotent
of the second degree function at that index. -/
theorem scalarCoeff_compInr_eq_fiberIdempotent (D : Determinant A (B × C) d) (j : ℕ) :
    D.toLaw.compInr.scalarCoeff j = fiberIdempotent D.prodInrDegree.isLocallyConstant j := by
  by_cases hj : j ≤ d
  · let i : Fin (d + 1) := ⟨d - j, by omega⟩
    have hi : i.val + j = d := by
      dsimp only [i]
      omega
    rw [← D.scalarCoeff_compInl_eq_scalarCoeff_compInr_of_add_eq hi,
      D.scalarCoeff_compInl_eq_fiberIdempotent]
    apply (eq_fiberIdempotent_iff _ (isIdempotentElem_fiberIdempotent _ _)).2
    ext p
    simp only [SetLike.mem_coe, mem_basicOpen_fiberIdempotent, Set.mem_preimage,
      Set.mem_singleton_iff, LocallyConstant.toFun_eq_coe]
    have hsum := D.prodInlDegree_add_prodInrDegree p
    constructor
    · intro hp
      rw [hp] at hsum
      omega
    · intro hp
      apply Fin.ext
      omega
  · rw [D.scalarCoeff_compInr_eq_zero_of_lt (by omega), eq_comm, fiberIdempotent_eq_zero_iff]
    rintro ⟨p, hp⟩
    rw [LocallyConstant.toFun_eq_coe] at hp
    have hsum := D.prodInlDegree_add_prodInrDegree p
    omega

/-- On the degree-`i` clopen piece, there is a unique pair of determinants of dimensions
`i` and `d - i` whose pulled-back laws multiply to the extended law after the product
comparison. This also holds on an empty piece. The factor laws are identified by
`toLaw_baseChange_comap_eq_mul_comp` together with uniqueness. -/
theorem existsUnique_toLaw_prodInlDegree_fiberRing_eq_mul_comap (D : Determinant A (B × C) d)
    (i : Fin (d + 1)) :
    ∃! F : Determinant (D.prodInlDegree.fiberRing i) (D.prodInlDegree.fiberRing i ⊗[A] B) i.val ×
        Determinant (D.prodInlDegree.fiberRing i) (D.prodInlDegree.fiberRing i ⊗[A] C) (d - i.val),
      ((D.baseChange (D.prodInlDegree.fiberRing i)).comap
        (Algebra.TensorProduct.prodRight A (D.prodInlDegree.fiberRing i)
          (D.prodInlDegree.fiberRing i) B C).symm.toAlgHom).toLaw =
        ((F.1.comap (AlgHom.fst _ _ _)).mul (F.2.comap (AlgHom.snd _ _ _))).toLaw := by
  refine D.existsUnique_toLaw_baseChange_eq_mul_comap (D.prodInlDegree.fiberRing i) i ?_
  rw [D.scalarCoeff_compInl_eq_fiberIdempotent i]
  rw [Ideal.Quotient.algebraMap_eq]
  exact TauCeti.Ideal.Quotient.mk_span_singleton_one_sub_self _

/-- On a nonempty degree-`i` clopen piece, there is a unique pair of dimension-indexed
determinants whose pulled-back laws multiply to the extended law after the product comparison.
The fixed-dimension theorem `existsUnique_toLaw_prodInlDegree_fiberRing_eq_mul_comap` gives the
indices. The factor laws are identified by `toLaw_baseChange_comap_eq_mul_comp` and uniqueness. -/
theorem existsUnique_toLaw_prodInlDegree_fiberRing_eq_mul_comap_of_nonempty
    (D : Determinant A (B × C) d) (i : Fin (d + 1))
    (h : (D.prodInlDegree.fiberClopens i : Set (PrimeSpectrum A)).Nonempty) :
    ∃! F : (Σ j, Determinant (D.prodInlDegree.fiberRing i) (D.prodInlDegree.fiberRing i ⊗[A] B) j) ×
        (Σ k, Determinant (D.prodInlDegree.fiberRing i) (D.prodInlDegree.fiberRing i ⊗[A] C) k),
      ((D.baseChange (D.prodInlDegree.fiberRing i)).comap
        (Algebra.TensorProduct.prodRight A (D.prodInlDegree.fiberRing i)
          (D.prodInlDegree.fiberRing i) B C).symm.toAlgHom).toLaw =
        ((F.1.2.comap (AlgHom.fst _ _ _)).mul (F.2.2.comap (AlgHom.snd _ _ _))).toLaw := by
  rw [LocallyConstant.coe_fiberClopens, ← D.prodInlDegree.range_comap_fiberRing i] at h
  obtain ⟨_, q, rfl⟩ := h
  let : Nontrivial (D.prodInlDegree.fiberRing i) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨q⟩
  obtain ⟨F, hF, _⟩ := D.existsUnique_toLaw_prodInlDegree_fiberRing_eq_mul_comap i
  refine ⟨(⟨i.val, F.1⟩, ⟨d - i.val, F.2⟩), hF, fun G hG ↦ ?_⟩
  have h' := prodMk_toLaw_eq_of_mul_comap_toLaw_eq G.1.2 G.2.2 F.1 F.2 (hG.symm.trans hF)
  exact Prod.ext (sigma_eq_of_toLaw_eq G.1 ⟨i.val, F.1⟩ (congrArg Prod.fst h'))
    (sigma_eq_of_toLaw_eq G.2 ⟨d - i.val, F.2⟩ (congrArg Prod.snd h'))

end TauCeti.Determinant
