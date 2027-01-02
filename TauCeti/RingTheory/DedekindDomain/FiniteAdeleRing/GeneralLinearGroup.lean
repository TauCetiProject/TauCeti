/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Algebra.Basic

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
For a finite set `S` of finite places,
`IsDedekindDomain.FiniteAdeleRing.extendByOneGL hS : GL_n(K_S) → GL_n(𝔸ᶠ)`, with
`K_S = ∏_{v ∈ S} K_v`, does the same at all places of `S` at once: `extendByOneGL hS g` has
component `g_v` at `v ∈ S` and `1` away from `S`. It is the matrix counterpart of
`IsDedekindDomain.FiniteAdeleRing.extendByOneUnits`.

These are the local factors from which elements of adelic groups supported at finitely many places
are built, such as the embedding of `GL_n(E_w)` in the finite adelic unitary group of a CM field
`E` at a split place `w` (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`). Elements of
`GL_n(𝔸ᶠ)` whose components commute at every place commute
(`IsDedekindDomain.FiniteAdeleRing.commute_of_forall_commute_map_proj`), in particular elements
trivial at complementary sets of places
(`IsDedekindDomain.FiniteAdeleRing.commute_of_forall_map_proj_eq_one_or`).

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.adelicFrameChange x`: the group homomorphism
  `GL_n(K) → GL_n(𝔸ᶠ)`, `y ↦ x⁻¹ y x`, expressing a rational matrix in the adelic frame `x`.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionMatrix K v`: the multiplicative map
  `M_n(K_v) → M_n(𝔸ᶠ)` placing a matrix at `v`, with the identity matrix at the other places.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL K v`: the induced group homomorphism
  `GL_n(K_v) → GL_n(𝔸ᶠ)`.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionUpperTriangular K v`: its restriction to the
  upper triangular subgroups.
* `IsDedekindDomain.FiniteAdeleRing.extendByOneGL hS`: the group homomorphism
  `GL_n(K_S) → GL_n(𝔸ᶠ)` extending by `1` away from a finite set `S` of places.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.matrix_ext`,
  `IsDedekindDomain.FiniteAdeleRing.generalLinearGroup_ext`: matrices over `𝔸ᶠ`, and elements of
  `GL_n(𝔸ᶠ)`, are determined by their components.
* `IsDedekindDomain.FiniteAdeleRing.mulVec_apply_apply`: the component at `u` of `M z` is
  computed from the components of `M` and `z` at `u`.
* `IsDedekindDomain.FiniteAdeleRing.map_proj_map_algebraMap`: the component at `v` of a rational
  matrix in `GL_n(𝔸ᶠ)` is its entrywise image in `GL_n(K_v)`.
* `IsDedekindDomain.FiniteAdeleRing.map_proj_ofAdicCompletionGL_self`,
  `IsDedekindDomain.FiniteAdeleRing.map_proj_ofAdicCompletionGL_of_ne`: the components of
  `ofAdicCompletionGL K v g`.
* `IsDedekindDomain.FiniteAdeleRing.comap_ofAdicCompletionGL_iInf`: the preimage under
  `ofAdicCompletionGL K v` of a product `∏_w U_w` of local subgroups is `U_v`.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionMatrix_apply_mem_integralAdeles`: if `A` has
  integral entries, so has `ofAdicCompletionMatrix K v A`.
* `IsDedekindDomain.FiniteAdeleRing.det_ofAdicCompletionMatrix`,
  `IsDedekindDomain.FiniteAdeleRing.det_ofAdicCompletionGL`: the determinant of the matrix placed at
  `v` is the determinant placed at `v`.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL_scalar`: a scalar matrix placed at `v` is
  the scalar matrix of the finite idele placed at `v`.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL_mem_upperTriangularGroup_iff`: the matrix
  placed at `v` is upper triangular exactly if the given matrix is.
* `IsDedekindDomain.FiniteAdeleRing.diag_ofAdicCompletionUpperTriangular`: the diagonal of an upper
  triangular matrix placed at `v`.
* `IsDedekindDomain.FiniteAdeleRing.inverseTranspose_ofAdicCompletionGL`: the inverse transpose of
  a matrix placed at `v` is its inverse transpose placed at `v`.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL_mem_upperUnitriangularGroup_iff`: the matrix
  `ofAdicCompletionGL K v g` is upper unitriangular exactly when `g` is.
* `IsDedekindDomain.FiniteAdeleRing.range_ofAdicCompletionGL`: its range is the set of elements
  of `GL_n(𝔸ᶠ)` whose components away from `v` are `1`.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL_injective`,
  `IsDedekindDomain.FiniteAdeleRing.continuous_ofAdicCompletionGL`: it is injective and
  continuous.
* `IsDedekindDomain.FiniteAdeleRing.commute_of_forall_commute_map_proj`: two elements of
  `GL_n(𝔸ᶠ)` commute when their components commute at every place.
* `IsDedekindDomain.FiniteAdeleRing.commute_of_forall_map_proj_eq_one_or`: two elements of
  `GL_n(𝔸ᶠ)` commute when at every place one of them has component `1`.
* `IsDedekindDomain.FiniteAdeleRing.matrix_ext_mapMatrix`: matrices over `𝔸ᶠ` are determined by
  their components, in the `RingHom.mapMatrix` form.
* `IsDedekindDomain.FiniteAdeleRing.mapMatrix_proj_indicatorOne_smul`,
  `IsDedekindDomain.FiniteAdeleRing.mapMatrix_proj_one_add_indicatorOne_smul`: the components of
  `1_S • M` and of `1 + 1_S • (M - 1)`.
* `IsDedekindDomain.FiniteAdeleRing.map_restrictAt_extendByOneGL`,
  `IsDedekindDomain.FiniteAdeleRing.map_proj_extendByOneGL_of_mem`,
  `IsDedekindDomain.FiniteAdeleRing.map_proj_extendByOneGL_of_notMem`: the components of
  `extendByOneGL hS g`: `g` at `S`, `g_v` at `v ∈ S` and `1` away from `S`.
* `IsDedekindDomain.FiniteAdeleRing.continuous_extendByOneGL`: `extendByOneGL hS` is continuous.
* `IsDedekindDomain.FiniteAdeleRing.det_extendByOneGL`: its determinant is
  `extendByOneUnits hS (det g)`.
* `IsDedekindDomain.FiniteAdeleRing.map_proj_cutGL_indicatorOne_of_mem`,
  `IsDedekindDomain.FiniteAdeleRing.map_proj_cutGL_indicatorOne_of_notMem`: the cut of `x` along
  the indicator of `S` has the components of `x` at `S` and `1` away from `S`.
* `IsDedekindDomain.FiniteAdeleRing.cutGL_indicatorOne_eq_extendByOneGL`: the cut of `x` along the
  indicator of a finite set `S` is `extendByOneGL` of the restriction of `x` to `S`.
* `IsDedekindDomain.FiniteAdeleRing.det_cutGL_indicatorOne`: its determinant is `extendByOneUnits`
  of the determinant of that restriction.
* `IsDedekindDomain.FiniteAdeleRing.map_restrictAt_eq_one`: an element with component `1` at every
  place of `S` restricts to `1` at `S`.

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

/-- The component at `u` of `M z`, for a matrix `M` and a vector `z` over the finite adeles, is
the product of their components at `u`. -/
@[simp]
theorem mulVec_apply_apply {m n : Type*} [Fintype n] (M : Matrix m n (FiniteAdeleRing R K))
    (z : n → FiniteAdeleRing R K) (i : m) (u : HeightOneSpectrum R) :
    (M *ᵥ z) i u = (M.map (proj K u) *ᵥ fun j ↦ z j u) i := by
  simpa [Function.comp_def] using
    RingHom.map_mulVec (proj K u : FiniteAdeleRing R K →+* u.adicCompletion K) M z i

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

/-- The local component at `v` of a rational matrix `γ ∈ GL_ι(K)`, viewed in `GL_ι(𝔸_{K,f})` through
the diagonal embedding, is the entrywise image of `γ` in `GL_ι(K_v)`. -/
@[simp]
theorem map_proj_map_algebraMap (γ : GL ι K) (v : HeightOneSpectrum R) :
    Matrix.GeneralLinearGroup.map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K)
        (Matrix.GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) γ) =
      Matrix.GeneralLinearGroup.map (algebraMap K (v.adicCompletion K)) γ :=
  Matrix.GeneralLinearGroup.map_algHom_map_algebraMap (proj K v).toAlgHom γ

/-- The homomorphism expressing a rational matrix in the adelic frame `x`. -/
def adelicFrameChange (x : GL ι (FiniteAdeleRing R K)) : GL ι K →* GL ι (FiniteAdeleRing R K) :=
  (MulAut.conj x⁻¹).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)))

/-- Expressing a rational matrix in the adelic frame `x` conjugates its image by `x⁻¹`. -/
@[simp]
theorem adelicFrameChange_apply (x : GL ι (FiniteAdeleRing R K)) (y : GL ι K) :
    adelicFrameChange x y =
      x⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) y * x := by
  simp only [adelicFrameChange, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    inv_inv]

/-- Two elements of `GL_n(𝔸ᶠ)` **commute when their components commute at every place**. -/
theorem commute_of_forall_commute_map_proj {x y : GL ι (FiniteAdeleRing R K)}
    (h : ∀ v : HeightOneSpectrum R,
      Commute (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) x)
        (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) y)) : Commute x y :=
  generalLinearGroup_ext fun v ↦ by
    rw [AlgHom.toRingHom_eq_coe, ContinuousAlgHom.toAlgHom_toRingHom, map_mul, map_mul]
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

/-- Off the diagonal, the entries of the matrix placed at `v` are the entries of `A` placed at
`v`. -/
theorem ofAdicCompletionMatrix_apply_of_ne (v : HeightOneSpectrum R)
    (A : Matrix ι ι (v.adicCompletion K)) {i j : ι} (h : i ≠ j) :
    ofAdicCompletionMatrix K v A i j = single K v (A i j) := by
  simp [ofAdicCompletionMatrix_apply, h]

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

/-- The matrix with component `g` at `v` and `1` at every other place is upper unitriangular exactly
when `g` is. -/
@[simp high]
theorem ofAdicCompletionGL_mem_upperUnitriangularGroup_iff {m : Type*} [Fintype m] [LinearOrder m]
    (v : HeightOneSpectrum R) {g : GL m (v.adicCompletion K)} :
    ofAdicCompletionGL K v g ∈ TauCeti.upperUnitriangularGroup m (FiniteAdeleRing R K) ↔
      g ∈ TauCeti.upperUnitriangularGroup m (v.adicCompletion K) := by
  simp only [TauCeti.UpperUnitriangularGroup.mem_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (isUpperUnitriangular_iff _).2 ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩⟩
  · simpa using h.map (proj K v)
  · rw [coe_ofAdicCompletionGL, ofAdicCompletionMatrix_apply_of_ne v _ hij.ne',
      h.isUpperTriangular hij, map_zero]
  · simp [ofAdicCompletionMatrix_apply, h.apply_diag i]

/-- **The local factors of a product are its factors**: for subgroups `U_v ≤ GL_n(K_v)`, a matrix
at a single place `v`, extended by the identity, lies in `∏_w U_w` exactly when it lies
in `U_v`. -/
theorem comap_ofAdicCompletionGL_iInf (U : ∀ v : HeightOneSpectrum R,
    Subgroup (GL ι (v.adicCompletion K))) (v : HeightOneSpectrum R) :
    (⨅ w, (U w).comap (GeneralLinearGroup.map (proj K w : _ →+* w.adicCompletion K))).comap
      (ofAdicCompletionGL K v) = U v := by
  ext g
  simp only [Subgroup.mem_comap, Subgroup.mem_iInf]
  refine ⟨fun h ↦ by simpa using h v, fun h w ↦ ?_⟩
  obtain rfl | hw := eq_or_ne w v
  · simpa using h
  · rw [map_proj_ofAdicCompletionGL_of_ne hw]
    exact one_mem _

/-- The projection at `v` of a product of local subgroups is the entire factor at `v`. -/
theorem map_proj_iInf (U : ∀ v : HeightOneSpectrum R,
    Subgroup (GL ι (v.adicCompletion K))) (v : HeightOneSpectrum R) :
    (⨅ w, (U w).comap (GeneralLinearGroup.map (proj K w : _ →+* w.adicCompletion K))).map
      (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K)) = U v := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr (iInf_le _ v)) fun g hg ↦ ?_
  refine Subgroup.mem_map.mpr ⟨ofAdicCompletionGL K v g, ?_, map_proj_ofAdicCompletionGL_self v g⟩
  rwa [← Subgroup.mem_comap, comap_ofAdicCompletionGL_iInf]

/-- The determinant of the element of `GL_n(𝔸ᶠ)` with component `g` at `v` and `1` elsewhere is
the finite idele with component `det g` at `v` and `1` elsewhere. -/
@[simp]
theorem det_ofAdicCompletionGL (v : HeightOneSpectrum R) (g : GL ι (v.adicCompletion K)) :
    GeneralLinearGroup.det (ofAdicCompletionGL K v g) =
      unitsOfAdicCompletion K v (GeneralLinearGroup.det g) :=
  Units.ext <| by simp

/-- The scalar matrix `u` placed at `v` is the scalar matrix of the finite idele `u` placed at
`v`. -/
@[simp]
theorem ofAdicCompletionGL_scalar (v : HeightOneSpectrum R) (u : (v.adicCompletion K)ˣ) :
    ofAdicCompletionGL K v (GeneralLinearGroup.scalar ι u) =
      GeneralLinearGroup.scalar ι (unitsOfAdicCompletion K v u) := by
  refine Units.ext (matrix_ext fun w ↦ ?_)
  rw [coe_ofAdicCompletionGL, GeneralLinearGroup.coe_scalar, GeneralLinearGroup.coe_scalar,
    scalar_apply, scalar_apply, diagonal_map (map_zero _)]
  obtain rfl | hw := eq_or_ne w v
  · rw [map_proj_ofAdicCompletionMatrix_self]
    simp
  · rw [map_proj_ofAdicCompletionMatrix_of_ne hw, ← diagonal_one]
    simp [ofAdicCompletion_apply_of_ne K hw]

section UpperTriangular

open TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (v : HeightOneSpectrum R)

/-- A matrix over the completion at `v`, extended by the identity matrix at the other places, is
upper triangular exactly if the matrix is. -/
-- Not a simp lemma: `UpperTriangularGroup.mem_iff` already rewrites the left-hand side.
theorem ofAdicCompletionGL_mem_upperTriangularGroup_iff {g : GL ι (v.adicCompletion K)} :
    ofAdicCompletionGL K v g ∈ upperTriangularGroup ι (FiniteAdeleRing R K) ↔
      g ∈ upperTriangularGroup ι (v.adicCompletion K) := by
  refine ⟨fun h ↦ ?_, fun h ↦ UpperTriangularGroup.mem_iff.2 fun i j hij ↦ ext K fun u ↦ ?_⟩
  · simpa using
      (UpperTriangularGroup.map (proj K v : _ →+* v.adicCompletion K) ⟨_, h⟩).property
  · rw [apply_eq_map_proj_apply]
    obtain rfl | hu := eq_or_ne u v
    · simpa using UpperTriangularGroup.mem_iff.1 h hij
    · rw [map_proj_ofAdicCompletionGL_of_ne hu]
      simp [(show j < i from hij).ne']

variable (K) in
/-- The homomorphism from the upper triangular matrices over the completion at `v` to those over the
finite adeles that places a matrix at `v`, with the identity matrix at the other places. It is the
restriction of `ofAdicCompletionGL K v`. -/
def ofAdicCompletionUpperTriangular :
    upperTriangularGroup ι (v.adicCompletion K) →* upperTriangularGroup ι (FiniteAdeleRing R K) :=
  ((ofAdicCompletionGL K v).comp (Subgroup.subtype _)).codRestrict _
    fun b ↦ (ofAdicCompletionGL_mem_upperTriangularGroup_iff v).2 b.property

/-- The matrix underlying `ofAdicCompletionUpperTriangular K v b` is `ofAdicCompletionGL K v b`. -/
@[simp]
theorem coe_ofAdicCompletionUpperTriangular (b : upperTriangularGroup ι (v.adicCompletion K)) :
    (ofAdicCompletionUpperTriangular K v b : GL ι (FiniteAdeleRing R K)) =
      ofAdicCompletionGL K v b := by
  simp only [ofAdicCompletionUpperTriangular, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply]

/-- The component of `ofAdicCompletionUpperTriangular K v b` at `v` is `b`. -/
@[simp]
theorem map_proj_ofAdicCompletionUpperTriangular_self
    (b : upperTriangularGroup ι (v.adicCompletion K)) :
    UpperTriangularGroup.map (proj K v : _ →+* v.adicCompletion K)
      (ofAdicCompletionUpperTriangular K v b) = b :=
  Subtype.ext <| by
    rw [UpperTriangularGroup.coe_map, coe_ofAdicCompletionUpperTriangular,
      map_proj_ofAdicCompletionGL_self]

variable {v} in
/-- The component of `ofAdicCompletionUpperTriangular K v b` at a place `u ≠ v` is `1`. -/
@[simp]
theorem map_proj_ofAdicCompletionUpperTriangular_of_ne {u : HeightOneSpectrum R} (h : u ≠ v)
    (b : upperTriangularGroup ι (v.adicCompletion K)) :
    UpperTriangularGroup.map (proj K u : _ →+* u.adicCompletion K)
      (ofAdicCompletionUpperTriangular K v b) = 1 :=
  Subtype.ext <| by
    rw [UpperTriangularGroup.coe_map, coe_ofAdicCompletionUpperTriangular,
      map_proj_ofAdicCompletionGL_of_ne h, Subgroup.coe_one]

/-- The diagonal entries of an upper triangular matrix placed at `v` are its diagonal entries
placed at `v`. -/
@[simp]
theorem diag_ofAdicCompletionUpperTriangular (b : upperTriangularGroup ι (v.adicCompletion K))
    (i : ι) :
    UpperTriangularGroup.diag (ofAdicCompletionUpperTriangular K v b) i =
      unitsOfAdicCompletion K v (UpperTriangularGroup.diag b i) := by
  ext : 1
  rw [UpperTriangularGroup.diag_apply_val, coe_ofAdicCompletionUpperTriangular]
  refine ext K fun u ↦ ?_
  rw [apply_eq_map_proj_apply]
  obtain rfl | hu := eq_or_ne u v
  · simp
  · rw [map_proj_ofAdicCompletionGL_of_ne hu]
    simp [ofAdicCompletion_apply_of_ne K hu]

end UpperTriangular

/-- The inverse transpose of a matrix placed at `v` is its inverse transpose placed at `v`. -/
@[simp]
theorem inverseTranspose_ofAdicCompletionGL (v : HeightOneSpectrum R)
    (g : GL ι (v.adicCompletion K)) :
    GeneralLinearGroup.inverseTranspose (ofAdicCompletionGL K v g) =
      ofAdicCompletionGL K v (GeneralLinearGroup.inverseTranspose g) := by
  refine generalLinearGroup_ext fun w ↦ ?_
  rw [GeneralLinearGroup.map_inverseTranspose]
  obtain rfl | hw := eq_or_ne w v
  · simp
  · simp [map_proj_ofAdicCompletionGL_of_ne hw]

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
  · rw [AlgHom.toRingHom_eq_coe, ContinuousAlgHom.toAlgHom_toRingHom]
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


/-! ### Matrices with an indicator, place by place -/

/-- Matrices over the finite adeles are determined by their components at the finite places. -/
theorem matrix_ext_mapMatrix {X Y : Matrix ι ι 𝔸ᶠ[R, K]}
    (h : ∀ v, (proj K v).toRingHom.mapMatrix X = (proj K v).toRingHom.mapMatrix Y) : X = Y :=
  matrix_ext fun v ↦ by simpa using h v

open Classical in
/-- At a place `v`, multiplying a matrix by the indicator of `S` keeps it when `v ∈ S` and kills
it otherwise. -/
theorem mapMatrix_proj_indicatorOne_smul (S : Set (HeightOneSpectrum R))
    (M : Matrix ι ι 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    (proj K v).toRingHom.mapMatrix (indicatorOne (K := K) S • M) =
      if v ∈ S then (proj K v).toRingHom.mapMatrix M else 0 := by
  ext i j
  by_cases hv : v ∈ S <;> simp [hv]

open Classical in
/-- At a place `v`, `1 + 1_S • (M - 1)` is `M` when `v ∈ S` and `1` otherwise. -/
theorem mapMatrix_proj_one_add_indicatorOne_smul (S : Set (HeightOneSpectrum R))
    (M : Matrix ι ι 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) :
    (proj K v).toRingHom.mapMatrix (1 + indicatorOne (K := K) S • (M - 1)) =
      if v ∈ S then (proj K v).toRingHom.mapMatrix M else 1 := by
  rw [map_add, map_one, mapMatrix_proj_indicatorOne_smul, map_sub, map_one]
  split_ifs
  exacts [add_sub_cancel _ _, add_zero _]

/-- The scalar matrices commute with taking components at a place. -/
theorem algebraMap_comp_proj_eq (v : HeightOneSpectrum R) :
    (algebraMap (v.adicCompletion K) (Matrix ι ι (v.adicCompletion K))).comp (proj K v).toRingHom =
      (proj K v).toRingHom.mapMatrix.comp (algebraMap 𝔸ᶠ[R, K] (Matrix ι ι 𝔸ᶠ[R, K])) := by
  ext x i j
  by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]

/-! ### Extension by one from a finite set of places -/

section ExtendByOne

variable {S : Set (HeightOneSpectrum R)} (hS : S.Finite)

/-- The element of `GL_n(𝔸ᶠ)` with **components `g` at a finite set `S` of places** and `1`
elsewhere, as a group homomorphism `GL_n(∏_{v ∈ S} K_v) → GL_n(𝔸ᶠ)`: the pair `(g, 1)` read through
the decomposition `𝔸ᶠ ≃ (∏_{v ∈ S} K_v) × 𝔸ᶠ^S` (`IsDedekindDomain.FiniteAdeleRing.awayEquiv`). -/
def extendByOneGL : GL ι (∀ v : S, v.val.adicCompletion K) →* GL ι (FiniteAdeleRing R K) :=
  (GeneralLinearGroup.map (awayEquiv R K hS).symm.toAlgEquiv.toRingHom).comp
    ((GeneralLinearGroup.prodEquiv ι (∀ v : S, v.val.adicCompletion K)
      (Away R K S)).symm.toMonoidHom.comp (MonoidHom.inl _ _))

/-- The entries of `extendByOneGL hS g` are those of `(g, 1)` read through `awayEquiv`. -/
theorem extendByOneGL_apply (g : GL ι (∀ v : S, v.val.adicCompletion K)) (i j : ι) :
    (extendByOneGL hS g : Matrix ι ι (FiniteAdeleRing R K)) i j =
      (awayEquiv R K hS).symm ((g : Matrix ι ι _) i j, (1 : Matrix ι ι (Away R K S)) i j) :=
  (rfl)

/-- The restriction of `extendByOneGL hS g` to `S` is `g`. -/
@[simp]
theorem map_restrictAt_extendByOneGL (g : GL ι (∀ v : S, v.val.adicCompletion K)) :
    GeneralLinearGroup.map (restrictAt K S) (extendByOneGL hS g) = g :=
  GeneralLinearGroup.ext fun i j ↦ by
    rw [GeneralLinearGroup.map_apply, extendByOneGL_apply]
    exact restrictAt_awayEquiv_symm hS _

/-- At a place `v ∈ S`, the component of `extendByOneGL hS g` is the component `g_v` of `g`. -/
@[simp]
theorem map_proj_extendByOneGL_of_mem (g : GL ι (∀ v : S, v.val.adicCompletion K))
    {v : HeightOneSpectrum R} (hv : v ∈ S) :
    GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) (extendByOneGL hS g) =
      GeneralLinearGroup.map (Pi.evalRingHom (fun w : S ↦ w.val.adicCompletion K) ⟨v, hv⟩) g :=
  GeneralLinearGroup.ext fun i j ↦ by
    rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, extendByOneGL_apply,
      RingHom.coe_coe, proj_apply, awayEquiv_symm_apply_of_mem R K hS _ v hv, Pi.evalRingHom_apply]

/-- At a place `v ∉ S`, the component of `extendByOneGL hS g` is `1`. -/
@[simp]
theorem map_proj_extendByOneGL_of_notMem (g : GL ι (∀ v : S, v.val.adicCompletion K))
    {v : HeightOneSpectrum R} (hv : v ∉ S) :
    GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) (extendByOneGL hS g) = 1 :=
  GeneralLinearGroup.ext fun i j ↦ by
    rw [GeneralLinearGroup.map_apply, extendByOneGL_apply, RingHom.coe_coe, proj_apply,
      awayEquiv_symm_apply_of_notMem R K hS _ v hv, Units.val_one, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp

/-- `extendByOneGL hS` is continuous. -/
@[fun_prop]
theorem continuous_extendByOneGL : Continuous (extendByOneGL (K := K) (ι := ι) hS) :=
  -- `g ↦ (g, 1)`, then `GL_n(K_S × 𝔸ᶠ^S) ≃* GL_n(K_S) × GL_n(𝔸ᶠ^S)` backwards, then `awayEquiv`.
  ((awayEquiv R K hS).symm.continuous.generalLinearGroup_map
      (f := (awayEquiv R K hS).symm.toAlgEquiv.toRingHom)).comp
    (GeneralLinearGroup.continuous_prodEquiv_symm.comp (continuous_id.prodMk continuous_const))

/-- The determinant of `extendByOneGL hS g` is the finite idele `extendByOneUnits hS (det g)` with
components `det g` at `S` and `1` elsewhere. -/
@[simp]
theorem det_extendByOneGL (g : GL ι (∀ v : S, v.val.adicCompletion K)) :
    GeneralLinearGroup.det (extendByOneGL hS g) = extendByOneUnits hS (GeneralLinearGroup.det g) :=
  Units.ext <| by
    simp only [extendByOneGL, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inl_apply,
      MulEquiv.coe_toMonoidHom, GeneralLinearGroup.map_det, coe_extendByOneUnits, Units.coe_map,
      GeneralLinearGroup.val_det_apply]
    rw [GeneralLinearGroup.val_prodEquiv_symm_apply, Matrix.det_prodRingEquiv_symm, Units.val_one,
      Matrix.det_one]
    -- The ring hom underlying `(awayEquiv R K hS).symm` is `(awayEquiv R K hS).symm`.
    rfl

end ExtendByOne

section Cut

variable {S : Set (HeightOneSpectrum R)}

/-- The component at `v ∈ S` of the cut of `x ∈ GL_n(𝔸_f)` along the indicator of `S` is that of
`x`. -/
theorem map_proj_cutGL_indicatorOne_of_mem (x : GL ι (FiniteAdeleRing R K))
    {v : HeightOneSpectrum R} (hv : v ∈ S) :
    GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K)
        ((isIdempotentElem_indicatorOne S).cutGL x) =
      GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) x :=
  GeneralLinearGroup.ext fun i j ↦ by
    simp [indicatorOne_apply_of_mem hv]

/-- The component at `v ∉ S` of the cut of `x ∈ GL_n(𝔸_f)` along the indicator of `S` is `1`. -/
theorem map_proj_cutGL_indicatorOne_of_notMem (x : GL ι (FiniteAdeleRing R K))
    {v : HeightOneSpectrum R} (hv : v ∉ S) :
    GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K)
        ((isIdempotentElem_indicatorOne S).cutGL x) = 1 :=
  GeneralLinearGroup.ext fun i j ↦ by
    simp [indicatorOne_apply_of_notMem hv, Matrix.one_apply]

/-- An element of `GL_n(𝔸_f)` with component `1` at every place of `S` restricts to `1` at `S`. -/
theorem map_restrictAt_eq_one {x : GL ι (FiniteAdeleRing R K)}
    (hx : ∀ v ∈ S, GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) x = 1) :
    GeneralLinearGroup.map (restrictAt K S) x = 1 :=
  Units.ext <| Matrix.ext fun i j ↦ funext fun v ↦ by
    simpa [restrictAt_apply, Matrix.one_apply, apply_ite (fun a : ∀ w : S, w.val.adicCompletion K ↦
      a v)] using congrArg (fun y : GL ι (v.val.adicCompletion K) ↦ y.val i j) (hx v v.property)

/-- **The cut of `x ∈ GL_n(𝔸_f)` along the indicator of a finite set `S`** is the element with
the components of `x` at `S` and `1` elsewhere. -/
theorem cutGL_indicatorOne_eq_extendByOneGL (hS : S.Finite) (x : GL ι (FiniteAdeleRing R K)) :
    (isIdempotentElem_indicatorOne S).cutGL x =
      extendByOneGL hS (GeneralLinearGroup.map (restrictAt K S) x) := by
  refine generalLinearGroup_ext fun v ↦ ?_
  rw [AlgHom.toRingHom_eq_coe, ContinuousAlgHom.toAlgHom_toRingHom]
  by_cases hv : v ∈ S
  · rw [map_proj_cutGL_indicatorOne_of_mem _ hv, map_proj_extendByOneGL_of_mem hS _ hv]
    exact GeneralLinearGroup.ext fun i j ↦ by simp [GeneralLinearGroup.map_apply, restrictAt_apply]
  · rw [map_proj_cutGL_indicatorOne_of_notMem _ hv, map_proj_extendByOneGL_of_notMem hS _ hv]

/-- The determinant of the cut of `x ∈ GL_n(𝔸_f)` along the indicator of a finite set `S` is the
finite idele with the components of `det x` at `S` and `1` elsewhere. -/
theorem det_cutGL_indicatorOne (hS : S.Finite) (x : GL ι (FiniteAdeleRing R K)) :
    GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL x) =
      extendByOneUnits hS
        (GeneralLinearGroup.det (GeneralLinearGroup.map (restrictAt K S) x)) := by
  rw [cutGL_indicatorOne_eq_extendByOneGL hS, det_extendByOneGL]

end Cut

end IsDedekindDomain.FiniteAdeleRing
