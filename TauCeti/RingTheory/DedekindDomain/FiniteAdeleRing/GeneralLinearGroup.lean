/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# Matrices over the finite adeles, place by place

Let `R` be a Dedekind domain with fraction field `K` and finite adele ring `𝔸ᶠ = 𝔸ᶠ[R, K]`, and
let `ι` be a finite index type of size `n`. A matrix over `𝔸ᶠ` has a component in
`M_n(K_v)` at every finite place `v`, obtained by applying the projection
`IsDedekindDomain.FiniteAdeleRing.proj K v` to its entries, and it is determined by these
components. This file places a matrix of `M_n(K_v)`, or of `GL_n(K_v)`, at the single place `v`:
`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL K v g` is the element of `GL_n(𝔸ᶠ)` with
component `g` at `v` and `1` at every other place. It is the matrix counterpart of Mathlib's
`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion`, which does the same for `n = 1`, and it is a
continuous injective group homomorphism onto the elements of `GL_n(𝔸ᶠ)` trivial away from `v`.

These are the local factors from which elements of adelic groups supported at finitely many places
are built, such as the embedding of `GL_n(E_w)` in the finite adelic unitary group of a CM field
`E` at a split place `w` (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`). Elements of
`GL_n(𝔸ᶠ)` whose components commute at every place commute
(`IsDedekindDomain.FiniteAdeleRing.commute_of_forall_commute_map_proj`), in particular elements
trivial at complementary sets of places
(`IsDedekindDomain.FiniteAdeleRing.commute_of_forall_map_proj_eq_one_or`).

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionMatrix K v`: the multiplicative map
  `M_n(K_v) → M_n(𝔸ᶠ)` placing a matrix at `v`, with the identity matrix at the other places.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL K v`: the induced group homomorphism
  `GL_n(K_v) → GL_n(𝔸ᶠ)`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.matrix_ext`,
  `IsDedekindDomain.FiniteAdeleRing.generalLinearGroup_ext`: matrices over `𝔸ᶠ`, and elements of
  `GL_n(𝔸ᶠ)`, are determined by their components.
* `IsDedekindDomain.FiniteAdeleRing.map_proj_ofAdicCompletionGL_self`,
  `IsDedekindDomain.FiniteAdeleRing.map_proj_ofAdicCompletionGL_of_ne`: the components of
  `ofAdicCompletionGL K v g`.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionMatrix_apply_mem_integralAdeles`: if `A` has
  integral entries, so has `ofAdicCompletionMatrix K v A`.
* `IsDedekindDomain.FiniteAdeleRing.det_ofAdicCompletionMatrix`,
  `IsDedekindDomain.FiniteAdeleRing.det_ofAdicCompletionGL`: the determinant of the matrix placed at
  `v` is the determinant placed at `v`.
* `IsDedekindDomain.FiniteAdeleRing.range_ofAdicCompletionGL`: its range is the set of elements
  of `GL_n(𝔸ᶠ)` whose components away from `v` are `1`.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL_injective`,
  `IsDedekindDomain.FiniteAdeleRing.continuous_ofAdicCompletionGL`: it is injective and
  continuous.
* `IsDedekindDomain.FiniteAdeleRing.commute_of_forall_commute_map_proj`: two elements of
  `GL_n(𝔸ᶠ)` commute when their components commute at every place.
* `IsDedekindDomain.FiniteAdeleRing.commute_of_forall_map_proj_eq_one_or`: two elements of
  `GL_n(𝔸ᶠ)` commute when at every place one of them has component `1`.
* `IsDedekindDomain.FiniteAdeleRing.polynomial_ext`: polynomials over `𝔸ᶠ` are determined by
  their components; `IsDedekindDomain.FiniteAdeleRing.indicatorOne_smul_eq_iff`: two of them agree
  after multiplication by the indicator of `S` exactly when their components agree on `S`.
* `IsDedekindDomain.FiniteAdeleRing.mapMatrix_proj_aeval`: the component of `q(B)` at `v` is the
  value of the component of `q` at the component of `B`.

## References

* A. Weil, *Basic Number Theory*, Chapter IV, §1.
* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  §5.1.
-/

public section
noncomputable section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-! ### Components of matrices over the finite adeles -/

/-- **Matrices over the finite adeles are determined by their components**: two matrices whose
images under the projection to `K_v` agree at every finite place `v` are equal. -/
theorem matrix_ext {m n : Type*} {X Y : Matrix m n (FiniteAdeleRing R K)}
    (h : ∀ v : HeightOneSpectrum R, X.map (proj K v) = Y.map (proj K v)) : X = Y :=
  Matrix.ext fun i j ↦ FiniteAdeleRing.ext K fun v ↦ by
    simpa using congr_fun₂ (h v) i j

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An element of `GL_n(𝔸ᶠ)` is determined by its components at the finite places. -/
theorem generalLinearGroup_ext {g h : GL ι (FiniteAdeleRing R K)}
    (H : ∀ v : HeightOneSpectrum R, Matrix.GeneralLinearGroup.map (proj K v).toRingHom g =
      Matrix.GeneralLinearGroup.map (proj K v).toRingHom h) : g = h := by
  refine Units.ext <| Matrix.ext fun i j ↦ ext K fun v ↦ ?_
  simpa using congrArg (fun x : GL ι (v.adicCompletion K) ↦ x.val i j) (H v)

/-- The component at `v` of an entry of `M ∈ GL_n(𝔸ᶠ)` is the entry of the component of `M`. -/
theorem apply_eq_map_proj_apply (M : GL ι (FiniteAdeleRing R K)) (v : HeightOneSpectrum R)
    (i j : ι) :
    ((M : Matrix ι ι (FiniteAdeleRing R K)) i j) v =
      (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) M :
        Matrix ι ι (v.adicCompletion K)) i j := by
  simp only [GeneralLinearGroup.map_apply, RingHom.coe_coe, proj_apply]

/-- Two elements of `GL_n(𝔸ᶠ)` **commute when their components commute at every place**. -/
theorem commute_of_forall_commute_map_proj {x y : GL ι (FiniteAdeleRing R K)}
    (h : ∀ v : HeightOneSpectrum R,
      Commute (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) x)
        (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) y)) : Commute x y :=
  generalLinearGroup_ext fun v ↦ by
    -- `generalLinearGroup_ext` reads components through `(proj K v).toRingHom`, which factors
    -- through `ContinuousAlgHom.toAlgHom`; no rewrite lemma (not even `AlgHom.toRingHom_eq_coe`)
    -- turns it into the `RingHomClass` coercion used here, but the two are definitionally equal.
    change GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) (x * y) =
      GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) (y * x)
    rw [map_mul, map_mul]
    exact (h v).eq

/-- Two elements of `GL_n(𝔸ᶠ)` **commute when at every place one of them has component `1`**,
for instance two elements trivial away from two different places. -/
theorem commute_of_forall_map_proj_eq_one_or {x y : GL ι (FiniteAdeleRing R K)}
    (h : ∀ v : HeightOneSpectrum R,
      GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) x = 1 ∨
        GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) y = 1) : Commute x y :=
  commute_of_forall_commute_map_proj fun v ↦ by
    rcases h v with hv | hv
    · rw [hv]
      exact Commute.one_left _
    · rw [hv]
      exact Commute.one_right _

/-! ### Matrices placed at a single place -/

omit [Fintype ι] in
/-- The component at a place `u` of the matrix `(A - 1).map (single K v) + 1`. -/
private theorem map_proj_sub_one_map_single_add_one (u v : HeightOneSpectrum R)
    (A : Matrix ι ι (v.adicCompletion K)) :
    ((A - 1).map (single K v) + 1).map (proj K u) = (A - 1).map (proj K u ∘ single K v) + 1 := by
  rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_map]

omit [Fintype ι] in
/-- The component at `v` of the matrix `(A - 1).map (single K v) + 1` is `A`. -/
private theorem map_proj_sub_one_map_single_add_one_self (v : HeightOneSpectrum R)
    (A : Matrix ι ι (v.adicCompletion K)) :
    ((A - 1).map (single K v) + 1).map (proj K v) = A := by
  rw [map_proj_sub_one_map_single_add_one, (leftInverse_proj_single v).comp_eq_id, Matrix.map_id,
    sub_add_cancel]

omit [Fintype ι] in
/-- The component at `u ≠ v` of the matrix `(A - 1).map (single K v) + 1` is `1`. -/
private theorem map_proj_sub_one_map_single_add_one_of_ne {u v : HeightOneSpectrum R}
    (h : u ≠ v) (A : Matrix ι ι (v.adicCompletion K)) :
    ((A - 1).map (single K v) + 1).map (proj K u) = 1 := by
  rw [map_proj_sub_one_map_single_add_one, add_eq_right]
  ext i j
  simp [single_apply_of_ne h]

variable (K) in
/-- The matrix over the finite adeles with **component `A` at the place `v`** and the identity
matrix at every other place, as a multiplicative map `M_n(K_v) → M_n(𝔸ᶠ)`. Its entries are
`single K v (A i j - δ i j) + δ i j`. -/
def ofAdicCompletionMatrix (v : HeightOneSpectrum R) :
    Matrix ι ι (v.adicCompletion K) →* Matrix ι ι (FiniteAdeleRing R K) where
  toFun A := (A - 1).map (single K v) + 1
  map_one' := by simp
  map_mul' A B := matrix_ext fun u ↦ by
    rw [← RingHom.coe_coe (proj K u), Matrix.map_mul, RingHom.coe_coe]
    rcases eq_or_ne u v with rfl | hu
    · simp only [map_proj_sub_one_map_single_add_one_self]
    · simp only [map_proj_sub_one_map_single_add_one_of_ne hu, one_mul]

/-- The entries of `ofAdicCompletionMatrix K v A` are `single K v (A i j - δ i j) + δ i j`. -/
theorem ofAdicCompletionMatrix_apply (v : HeightOneSpectrum R)
    (A : Matrix ι ι (v.adicCompletion K)) :
    ofAdicCompletionMatrix K v A = (A - 1).map (single K v) + 1 :=
  (rfl)

/-- The component of `ofAdicCompletionMatrix K v A` at `v` is `A`. -/
@[simp]
theorem map_proj_ofAdicCompletionMatrix_self (v : HeightOneSpectrum R)
    (A : Matrix ι ι (v.adicCompletion K)) :
    (ofAdicCompletionMatrix K v A).map (proj K v) = A :=
  map_proj_sub_one_map_single_add_one_self v A

/-- The component of `ofAdicCompletionMatrix K v A` at a place `u ≠ v` is the identity matrix. -/
@[simp]
theorem map_proj_ofAdicCompletionMatrix_of_ne {u v : HeightOneSpectrum R} (h : u ≠ v)
    (A : Matrix ι ι (v.adicCompletion K)) :
    (ofAdicCompletionMatrix K v A).map (proj K u) = 1 :=
  map_proj_sub_one_map_single_add_one_of_ne h A

/-- If the matrix `A` over `K_v` has integral entries, so has the matrix over the finite adeles with
component `A` at `v` and the identity matrix elsewhere. -/
theorem ofAdicCompletionMatrix_apply_mem_integralAdeles {v : HeightOneSpectrum R}
    {A : Matrix ι ι (v.adicCompletion K)} (hA : ∀ i j, A i j ∈ v.adicCompletionIntegers K)
    (i j : ι) : ofAdicCompletionMatrix K v A i j ∈ integralAdeles R K := by
  refine mem_integralAdeles.2 fun u ↦ ?_
  rw [← proj_apply, ← Matrix.map_apply (f := proj K u)]
  obtain rfl | hu := eq_or_ne u v
  · rw [map_proj_ofAdicCompletionMatrix_self]
    exact hA i j
  · rw [map_proj_ofAdicCompletionMatrix_of_ne hu, Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]

/-- The determinant of the matrix over the finite adeles with component `A` at `v` and the identity
matrix elsewhere is the finite adele with component `det A` at `v` and `1` elsewhere. -/
@[simp]
theorem det_ofAdicCompletionMatrix (v : HeightOneSpectrum R)
    (A : Matrix ι ι (v.adicCompletion K)) :
    (ofAdicCompletionMatrix K v A).det = ofAdicCompletion K v A.det := by
  refine ext K fun u ↦ ?_
  have hdet : (ofAdicCompletionMatrix K v A).det u =
      ((ofAdicCompletionMatrix K v A).map (proj K u)).det := by
    simpa only [RingHom.mapMatrix_apply, RingHom.coe_coe, proj_apply] using
      RingHom.map_det (proj K u : FiniteAdeleRing R K →+* u.adicCompletion K)
        (ofAdicCompletionMatrix K v A)
  rw [hdet]
  obtain rfl | hu := eq_or_ne u v
  · rw [map_proj_ofAdicCompletionMatrix_self, ofAdicCompletion_apply_self]
  · rw [map_proj_ofAdicCompletionMatrix_of_ne hu, Matrix.det_one, ofAdicCompletion_apply_of_ne K hu]

variable (K) in
/-- The element of `GL_n(𝔸ᶠ)` with **component `g` at the place `v`** and `1` at every other
place, as a group homomorphism `GL_n(K_v) → GL_n(𝔸ᶠ)`: the units of
`ofAdicCompletionMatrix K v`. -/
def ofAdicCompletionGL (v : HeightOneSpectrum R) :
    GL ι (v.adicCompletion K) →* GL ι (FiniteAdeleRing R K) :=
  Units.map (ofAdicCompletionMatrix K v)

/-- The matrix underlying `ofAdicCompletionGL K v g` is `ofAdicCompletionMatrix K v g`. -/
@[simp]
theorem coe_ofAdicCompletionGL (v : HeightOneSpectrum R) (g : GL ι (v.adicCompletion K)) :
    (ofAdicCompletionGL K v g : Matrix ι ι (FiniteAdeleRing R K)) =
      ofAdicCompletionMatrix K v g :=
  (rfl)

/-- The component of `ofAdicCompletionGL K v g` at `v` is `g`. -/
@[simp]
theorem map_proj_ofAdicCompletionGL_self (v : HeightOneSpectrum R)
    (g : GL ι (v.adicCompletion K)) :
    GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) (ofAdicCompletionGL K v g) = g :=
  GeneralLinearGroup.ext fun i j ↦ by
    simpa using congr_fun₂ (map_proj_ofAdicCompletionMatrix_self (K := K) v g.val) i j

/-- The component of `ofAdicCompletionGL K v g` at a place `u ≠ v` is `1`. -/
@[simp]
theorem map_proj_ofAdicCompletionGL_of_ne {u v : HeightOneSpectrum R} (h : u ≠ v)
    (g : GL ι (v.adicCompletion K)) :
    GeneralLinearGroup.map (proj K u : _ →+* u.adicCompletion K) (ofAdicCompletionGL K v g) = 1 :=
  GeneralLinearGroup.ext fun i j ↦ by
    simpa using congr_fun₂ (map_proj_ofAdicCompletionMatrix_of_ne (K := K) h g.val) i j

/-- The determinant of the element of `GL_n(𝔸ᶠ)` with component `g` at `v` and `1` elsewhere is
the finite idele with component `det g` at `v` and `1` elsewhere. -/
@[simp]
theorem det_ofAdicCompletionGL (v : HeightOneSpectrum R) (g : GL ι (v.adicCompletion K)) :
    GeneralLinearGroup.det (ofAdicCompletionGL K v g) =
      unitsOfAdicCompletion K v (GeneralLinearGroup.det g) :=
  Units.ext <| by simp

/-- The projection to the component at `v` is a left inverse of `ofAdicCompletionGL K v`. -/
theorem leftInverse_map_proj_ofAdicCompletionGL (v : HeightOneSpectrum R) :
    Function.LeftInverse (GeneralLinearGroup.map (n := ι) (proj K v : _ →+* v.adicCompletion K))
      (ofAdicCompletionGL K v) :=
  map_proj_ofAdicCompletionGL_self v

/-- `ofAdicCompletionGL K v` is injective. -/
theorem ofAdicCompletionGL_injective (v : HeightOneSpectrum R) :
    Function.Injective (ofAdicCompletionGL (ι := ι) K v) :=
  (leftInverse_map_proj_ofAdicCompletionGL v).injective

/-- **The range of `ofAdicCompletionGL K v`** is the set of elements of `GL_n(𝔸ᶠ)` whose
component at every place other than `v` is `1`. -/
theorem range_ofAdicCompletionGL (v : HeightOneSpectrum R) :
    Set.range (ofAdicCompletionGL (ι := ι) K v) =
      {x | ∀ u ≠ v, GeneralLinearGroup.map (proj K u : _ →+* u.adicCompletion K) x = 1} := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) x,
    generalLinearGroup_ext fun u ↦ ?_⟩⟩
  · rintro ⟨g, rfl⟩ u hu
    exact map_proj_ofAdicCompletionGL_of_ne hu g
  · -- As in `commute_of_forall_commute_map_proj`: pass from `(proj K u).toRingHom` to the
    -- definitionally equal `RingHomClass` coercion, for which no rewrite lemma exists.
    change GeneralLinearGroup.map (proj K u : FiniteAdeleRing R K →+* u.adicCompletion K) _ =
      GeneralLinearGroup.map (proj K u : _ →+* u.adicCompletion K) x
    rcases eq_or_ne u v with rfl | hu
    · exact map_proj_ofAdicCompletionGL_self u _
    · rw [map_proj_ofAdicCompletionGL_of_ne hu, hx u hu]

/-- `ofAdicCompletionMatrix K v` is continuous. -/
@[fun_prop]
theorem continuous_ofAdicCompletionMatrix (v : HeightOneSpectrum R) :
    Continuous (ofAdicCompletionMatrix (ι := ι) K v) :=
  ((continuous_id.sub continuous_const).matrix_map (single K v).continuous).add continuous_const

/-- `ofAdicCompletionGL K v` is continuous. -/
@[fun_prop]
theorem continuous_ofAdicCompletionGL (v : HeightOneSpectrum R) :
    Continuous (ofAdicCompletionGL (ι := ι) K v) :=
  Continuous.units_map _ (continuous_ofAdicCompletionMatrix v)


/-! ### Polynomials and polynomial values of matrices, place by place -/

open Polynomial

/-- **Polynomials over the finite adeles are determined by their components**: two polynomials
whose images under the projection to `K_v` agree at every finite place `v` are equal. -/
theorem polynomial_ext {p q : 𝔸ᶠ[R, K][X]}
    (h : ∀ v, p.map (proj K v).toRingHom = q.map (proj K v).toRingHom) : p = q :=
  AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ext K fun v ↦ by
    simpa using congrArg (fun p ↦ p.coeff k) (h v))

open Classical in
/-- At a place `v`, multiplying a polynomial by the indicator of `S` keeps it when `v ∈ S` and
kills it otherwise. -/
theorem map_proj_indicatorOne_smul (S : Set (HeightOneSpectrum R)) (p : 𝔸ᶠ[R, K][X])
    (v : HeightOneSpectrum R) :
    (indicatorOne (K := K) S • p).map (proj K v).toRingHom =
      if v ∈ S then p.map (proj K v).toRingHom else 0 := by
  rw [Polynomial.map_smul]
  by_cases hv : v ∈ S <;> simp [hv]

open Classical in
/-- At a place `v`, multiplying a matrix by the indicator of `S` keeps it when `v ∈ S` and kills
it otherwise. -/
theorem mapMatrix_proj_indicatorOne_smul (S : Set (HeightOneSpectrum R))
    (M : Matrix ι ι 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    (proj K v).toRingHom.mapMatrix (indicatorOne (K := K) S • M) =
      if v ∈ S then (proj K v).toRingHom.mapMatrix M else 0 := by
  ext i j
  by_cases hv : v ∈ S <;> simp [hv]

/-- Two polynomials over the finite adeles satisfy `indicatorOne S • p = indicatorOne S • q`
exactly when they have the same image at every place of `S`. -/
theorem indicatorOne_smul_eq_iff {S : Set (HeightOneSpectrum R)} {p q : 𝔸ᶠ[R, K][X]} :
    indicatorOne (K := K) S • p = indicatorOne (K := K) S • q ↔
      ∀ v ∈ S, p.map (proj K v).toRingHom = q.map (proj K v).toRingHom := by
  classical
  refine ⟨fun h v hv ↦ ?_, fun h ↦ polynomial_ext fun v ↦ ?_⟩
  · simpa only [map_proj_indicatorOne_smul, hv, ↓reduceIte] using
      congrArg (Polynomial.map (proj K v).toRingHom) h
  · simp only [map_proj_indicatorOne_smul]
    split_ifs with hv
    exacts [h v hv, rfl]

/-- The scalar matrices commute with taking components at a place. -/
theorem algebraMap_comp_proj_eq (v : HeightOneSpectrum R) :
    (algebraMap (v.adicCompletion K) (Matrix ι ι (v.adicCompletion K))).comp (proj K v).toRingHom =
      (proj K v).toRingHom.mapMatrix.comp (algebraMap 𝔸ᶠ[R, K] (Matrix ι ι 𝔸ᶠ[R, K])) := by
  ext x i j
  by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]

/-- The component at `v` of the value `q(B)` of a polynomial at a matrix over the finite adeles is
the value of the component of `q` at the component of `B`. -/
theorem mapMatrix_proj_aeval (v : HeightOneSpectrum R) (B : Matrix ι ι 𝔸ᶠ[R, K])
    (q : 𝔸ᶠ[R, K][X]) :
    (proj K v).toRingHom.mapMatrix (aeval B q) =
      aeval ((proj K v).toRingHom.mapMatrix B) (q.map (proj K v).toRingHom) :=
  map_aeval_eq_aeval_map (algebraMap_comp_proj_eq v) q B

end IsDedekindDomain.FiniteAdeleRing
