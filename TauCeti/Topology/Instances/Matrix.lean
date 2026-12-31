/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.Matrix
public import TauCeti.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.TensorProduct
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.Topology.Algebra.IsOpenUnits
public import TauCeti.Topology.PiCurry
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Topological properties of matrices

Mathlib gives `Matrix m n α` the product topology of `m → n → α`, so for countable index types it
is pseudo-metrizable whenever `α` is. This makes metrizable-codomain results, such as measurability
of pointwise limits of measurable maps, available for matrix-valued functions without choosing a
matrix norm.

Matrices with countably many rows and columns are second countable when their entries are, and
matrices with finitely many rows and columns are σ-compact, respectively locally compact, when
their entries are. Matrices over a compact space are compact, matrices over an `R1Space` form an
`R1Space`, and matrices over a totally disconnected space are totally disconnected.

Square matrices act jointly continuously on column vectors by `Matrix.mulVec`, the action of
`Mathlib.LinearAlgebra.Matrix.Action`; through the unit group, so does `GL n R`
(`Units.continuousSMul`).

A matrix-valued function is continuous on a set when each of its entries is
(`TauCeti.continuousOn_matrix`). Left and right multiplication by a constant matrix preserve
continuity under continuous addition and separately continuous multiplication
(`Continuous.matrix_const_mul`, `Continuous.matrix_mul_const`), and the product of two
matrix-valued functions continuous on a set is continuous there (`ContinuousOn.matrix_mul`). So are
the dot product of two vector-valued functions (`ContinuousOn.dotProduct`) and the product of a
matrix-valued and a vector-valued function (`ContinuousOn.matrix_mulVec`). The Vandermonde matrix
varies continuously with its nodes (`Continuous.matrix_vandermonde`).

Matrices whose entries are continuous functions are equal when their values at every point are
(`Matrix.ext_map_evalRingHom`), and these values depend continuously on the point
(`Matrix.continuous_map_evalRingHom`).

The same product topology gives entrywise control of a matrix-valued map into any pseudo-metric
space near a point of continuity, again without a matrix norm
(`ContinuousAt.exists_ball_subset_forall_dist_lt`), and the product uniformity gives the
uniform version for uniformly continuous maps (`UniformContinuous.exists_pos_forall_dist_lt`).

Over a topological field, the inverse of a matrix-valued function that is continuous at a point
with invertible value is continuous there (`ContinuousAt.matrix_inv`), and so are its entries
(`ContinuousAt.matrix_inv_apply`). For an everywhere invertible family, inversion preserves
continuity (`Continuous.matrix_inv`).

Square matrices over a commutative topological ring `R` with open units again have open units
(`Matrix.instIsOpenUnits`). The invertible matrices are the preimage of the open set of units of
`R` under the continuous determinant, and the inverse `A⁻¹ = (det A)⁻¹ • adj A` is continuous on
them because the inverse of the determinant is. Over a nonarchimedean local field `E`, which has
open units because it is a Hausdorff topological field, this says that `GL_n(E)` with the
topology of the unit group is the open subspace `{det ≠ 0}` of the matrices `M_n(E)`. The
hypothesis on `R` cannot be dropped: over the adeles, inversion is not continuous on the units
for the subspace topology, already for `n = 1`.

Each characteristic coefficient is continuous over a commutative topological ring
(`Matrix.continuous_charpoly_coeff`). The proof uses Mathlib's universal characteristic polynomial
`Matrix.charpoly.univ`, whose coefficients are multivariate polynomials in the matrix entries;
so is each coefficient of the reversed characteristic polynomial `det (1 - X A)`
(`Matrix.continuous_charpolyRev_coeff`), and over a Hausdorff ring the matrices with a given
characteristic polynomial form a closed set (`Matrix.isClosed_setOf_charpoly_eq`).
Hence two continuous maps `ρ ρ' : Γ → Mₙ(A)` into a Hausdorff topological ring whose
characteristic polynomials agree on a dense subset of `Γ` have the same characteristic polynomial
everywhere (`Matrix.charpoly_eq_of_dense`). In size two the characteristic polynomial is
determined by the trace and the determinant (`Matrix.charpoly_eq_charpoly_iff_fin_two`), so for
maps `ρ ρ' : Γ → M₂(A)`, such as continuous representations `Γ → GL₂(A)` composed with
`Units.val`, it suffices that the traces and determinants agree on the dense subset
(`Matrix.charpoly_eq_of_dense_fin_two`).

The Kronecker map (`Continuous.matrix_kroneckerMap`) and in particular the Kronecker product
(`Continuous.matrix_kronecker`) of two continuously varying matrices are continuous in the product
topology. In particular the ⋆-algebra homomorphisms `A ↦ A ⊗ₖ 1` and `B ↦ 1 ⊗ₖ B` are continuous.
So are both partial traces of a continuously varying matrix on a product index.

A matrix-valued function converges exactly when each of its entries does
(`Matrix.tendsto_iff_tendsto_apply`), and exactly when its products with all column vectors do
(`Matrix.tendsto_iff_forall_tendsto_mulVec`). In particular, Gram matrices of sesquilinear forms in
any pair of finite bases converge exactly when the forms converge on all pairs of basis vectors
(`LinearMap.tendsto_toMatrix₂_iff`). Square matrices tending to a matrix with nonzero determinant
eventually have nonzero determinant (`Filter.Tendsto.eventually_matrix_det_ne_zero`), and over an
ordered ring the matrices close to the identity have `det (1 + Q) > 0`
(`Matrix.eventually_det_one_add_pos`), as do the matrices close to a `2 × 2` matrix `P` of
determinant one without the eigenvalue `-1` some nonzero power of which has the eigenvalue `1`
(`Matrix.eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero`), in particular the matrices close
to a `2 × 2` matrix of determinant one with the eigenvalue `1`
(`Matrix.eventually_det_one_add_pos_of_det_one_sub_eq_zero`). The matrices with nonnegative
diagonal form a closed set (`Matrix.isClosed_setOfPred_nonneg_diag`), and over a T₁ space so do the
matrices with prescribed entries at the positions satisfying a predicate
(`Matrix.isClosed_setOfPred_forall_apply_eq`).

The matrices whose entries all lie in a closed set form a closed set (`IsClosed.matrix`), and those
whose entries all lie in a dense set are dense (`Dense.matrix`). These are the closed and the dense
counterpart of Mathlib's `IsOpen.matrix`.

`Matrix.replicateColHomeomorph` bundles `Matrix.replicateCol` as a homeomorphism from vectors to
matrices with a single column, whose inverse reads that column. Appending a column to a matrix is
continuous (`Matrix.continuous_snocCol`). Reading a matrix as the family of its columns, and
conjugate transposition, are additive homeomorphisms (`Matrix.colContinuousAddEquiv`,
`Matrix.conjTransposeContinuousAddEquiv`). Flattening a family of matrices
`(i : ι) → Matrix (κ i) (μ i) α` to `(Σ i, κ i × μ i) → α` is a homeomorphism for the entrywise
product topologies (`TauCeti.piMatrixHomeomorph`), matching `TauCeti.piMatrixLinearEquiv` as a
bijection and yielding continuity of `piMatrixLinearEquiv` and its inverse.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §3, pp. 3–4.
-/

public section

namespace TauCeti

/-- Multiplication by a continuous rectangular matrix family preserves coordinatewise locally
uniform convergence if the limiting coordinates are continuous on the domain. -/
theorem tendstoLocallyUniformlyOn_mulVec
    {X m n R κ : Type*} [TopologicalSpace X] [Fintype n] [NormedRing R]
    (P : X → Matrix m n R) {s : Set X} (hP : ContinuousOn P s)
    {u : κ → X → n → R} {v : X → n → R} {l : Filter κ}
    (hcont : ∀ j, ContinuousOn (fun z ↦ v z j) s)
    (hv : ∀ j, TendstoLocallyUniformlyOn (fun k z ↦ u k z j) (fun z ↦ v z j) l s) :
    TendstoLocallyUniformlyOn (fun k z ↦ (P z).mulVec (u k z))
      (fun z ↦ (P z).mulVec (v z)) l s := by
  apply tendstoLocallyUniformlyOn_pi
  intro i
  have hterm (j : n) : TendstoLocallyUniformlyOn (fun k z ↦ P z i j * u k z j)
      (fun z ↦ P z i j * v z j) l s := by
    have hentry : ContinuousOn (fun z ↦ P z i j) s :=
      (continuous_id.matrix_elem i j).comp_continuousOn hP
    exact ((tendstoUniformlyOn_const (fun z ↦ P z i j) l s).tendstoLocallyUniformlyOn).mul₀
      (hv j) hentry (hcont j)
  simpa only [Matrix.mulVec, dotProduct] using
    TendstoLocallyUniformlyOn.finsetSum Finset.univ (fun j _hj ↦ hterm j)

end TauCeti

namespace TauCeti

/-- A space of matrices with countably many rows and columns over a pseudo-metrizable space is
pseudo-metrizable. -/
instance {m n α : Type*} [Countable m] [Countable n] [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix m n α) :=
  open scoped Uniformity in
  let : UniformSpace α := TopologicalSpace.pseudoMetrizableSpaceUniformity α
  have : (𝓤 α).IsCountablyGenerated :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated α
  -- The topology of `Matrix m n α` is by definition the product topology on `m → n → α`.
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (m → n → α))

/-- Matrices with countably many rows and columns over a first-countable space are
first countable. -/
instance {m n α : Type*} [Countable m] [Countable n] [TopologicalSpace α]
    [FirstCountableTopology α] : FirstCountableTopology (Matrix m n α) :=
  inferInstanceAs (FirstCountableTopology (m → n → α))

/-- Matrices with countably many rows and columns over a second-countable space are
second countable. -/
instance {m n α : Type*} [Countable m] [Countable n] [TopologicalSpace α]
    [SecondCountableTopology α] : SecondCountableTopology (Matrix m n α) :=
  inferInstanceAs (SecondCountableTopology (m → n → α))

/-- Matrices with finitely many rows and columns over a σ-compact space form a σ-compact space. -/
instance {m n α : Type*} [Finite m] [Finite n] [TopologicalSpace α] [SigmaCompactSpace α] :
    SigmaCompactSpace (Matrix m n α) :=
  inferInstanceAs (SigmaCompactSpace (m → n → α))

/-- Matrices with finitely many rows and columns over a locally compact space form a locally
compact space. -/
instance {m n α : Type*} [Finite m] [Finite n] [TopologicalSpace α] [LocallyCompactSpace α] :
    LocallyCompactSpace (Matrix m n α) :=
  inferInstanceAs (LocallyCompactSpace (m → n → α))

/-- Matrices over a compact space form a compact space (Tychonoff). -/
instance {m n α : Type*} [TopologicalSpace α] [CompactSpace α] :
    CompactSpace (Matrix m n α) :=
  inferInstanceAs (CompactSpace (m → n → α))

/-- Matrices over an `R1Space` form an `R1Space`. -/
instance {m n α : Type*} [TopologicalSpace α] [R1Space α] : R1Space (Matrix m n α) :=
  inferInstanceAs (R1Space (m → n → α))

/-- Matrices over a totally disconnected space form a totally disconnected space. -/
instance {m n α : Type*} [TopologicalSpace α] [TotallyDisconnectedSpace α] :
    TotallyDisconnectedSpace (Matrix m n α) :=
  inferInstanceAs (TotallyDisconnectedSpace (m → n → α))

/-- Square matrices act jointly continuously on column vectors by `Matrix.mulVec`. -/
instance {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [TopologicalSpace R]
    [ContinuousAdd R] [ContinuousMul R] : ContinuousSMul (Matrix n n R) (n → R) :=
  ⟨continuous_fst.matrix_mulVec continuous_snd⟩

/-- A matrix-valued function is continuous on a set when each of its entries is, the
`ContinuousOn` counterpart of Mathlib's `continuous_matrix`. -/
theorem continuousOn_matrix {X m n R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {f : X → Matrix m n R} {s : Set X} (h : ∀ i j, ContinuousOn (fun x => f x i j) s) :
    ContinuousOn f s :=
  continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => h i j

end TauCeti

namespace Matrix

/-- Matrices of continuous functions are equal when their values at every point are. -/
theorem ext_map_evalRingHom {X m n A : Type*} [TopologicalSpace X] [NonAssocSemiring A]
    [TopologicalSpace A] [IsTopologicalSemiring A] {M N : Matrix m n C(X, A)}
    (h : ∀ x, M.map (FunLike.evalRingHom _ x) = N.map (FunLike.evalRingHom _ x)) : M = N :=
  Matrix.ext fun i j ↦ ContinuousMap.ext fun x ↦ by simpa using congr_fun₂ (h x) i j

/-- The value at `x` of a matrix of continuous functions depends continuously on `x`. -/
theorem continuous_map_evalRingHom {X m n A : Type*} [TopologicalSpace X] [NonAssocSemiring A]
    [TopologicalSpace A] [IsTopologicalSemiring A] (M : Matrix m n C(X, A)) :
    Continuous fun x ↦ M.map (FunLike.evalRingHom C(X, A) x) :=
  continuous_matrix fun i j ↦ by simpa using (M i j).continuous

/-- Reading a vector as a matrix with a single column, as a homeomorphism. Its inverse reads the
single column of a matrix as a vector. -/
def replicateColHomeomorph (m ι α : Type*) [Unique ι] [TopologicalSpace α] :
    (m → α) ≃ₜ Matrix m ι α where
  toFun := replicateCol ι
  invFun M i := M i default
  left_inv _ := rfl
  right_inv M := by
    ext i j
    rw [replicateCol_apply, Subsingleton.elim j default]
  continuous_toFun := continuous_id.matrix_replicateCol
  continuous_invFun := continuous_pi fun i ↦ continuous_id.matrix_elem i default

/-- `Matrix.replicateColHomeomorph` is `Matrix.replicateCol`. -/
@[simp] theorem coe_replicateColHomeomorph (m ι α : Type*) [Unique ι] [TopologicalSpace α] :
    ⇑(replicateColHomeomorph m ι α) = replicateCol ι := (rfl)

/-- The inverse of `Matrix.replicateColHomeomorph` reads the single column of a matrix. -/
@[simp] theorem replicateColHomeomorph_symm_apply {m ι α : Type*} [Unique ι] [TopologicalSpace α]
    (M : Matrix m ι α) : (replicateColHomeomorph m ι α).symm M = fun i ↦ M i default := (rfl)

/-- Appending a column to a matrix is jointly continuous in the matrix and the column. -/
@[fun_prop]
theorem continuous_snocCol {m α : Type*} {n : ℕ} [TopologicalSpace α] :
    Continuous fun p : Matrix m (Fin n) α × (m → α) ↦ snocCol p.1 p.2 :=
  continuous_matrix fun i j ↦ by
    induction j using Fin.lastCases <;> simp only [snocCol_apply_last, snocCol_apply_castSucc] <;>
      fun_prop

/-- A matrix as the family of its columns: `Matrix.colAddEquiv` as an additive homeomorphism. -/
def colContinuousAddEquiv (m n α : Type*) [TopologicalSpace α] [Add α] :
    Matrix m n α ≃ₜ+ (n → m → α) where
  __ := colAddEquiv m n α
  continuous_toFun := continuous_pi fun j ↦ continuous_pi fun i ↦ by
    simpa using continuous_id.matrix_elem i j
  continuous_invFun := continuous_matrix fun i j ↦ by
    have h_symm (f : n → m → α) : (colEquiv m n α).symm f = (of f)ᵀ :=
      (Equiv.symm_apply_eq _).2 (by simp)
    simpa [h_symm] using continuous_apply_apply j i

/-- `Matrix.colContinuousAddEquiv` sends a matrix to the family of its columns. -/
@[simp]
theorem colContinuousAddEquiv_apply {m n α : Type*} [TopologicalSpace α] [Add α]
    (A : Matrix m n α) : colContinuousAddEquiv m n α A = A.col := by
  simp [colContinuousAddEquiv]

/-- The inverse of `Matrix.colContinuousAddEquiv` sends a family of columns to the matrix with these
columns. -/
@[simp]
theorem colContinuousAddEquiv_symm_apply {m n α : Type*} [TopologicalSpace α] [Add α]
    (f : n → m → α) : (colContinuousAddEquiv m n α).symm f = (of f)ᵀ :=
  (colContinuousAddEquiv m n α).symm_apply_eq.2 (by ext; simp)

/-- Conjugate transposition: `Matrix.conjTransposeAddEquiv` as an additive homeomorphism. -/
def conjTransposeContinuousAddEquiv (m n α : Type*) [TopologicalSpace α] [AddMonoid α]
    [StarAddMonoid α] [ContinuousStar α] : Matrix m n α ≃ₜ+ Matrix n m α where
  __ := conjTransposeAddEquiv m n α
  continuous_toFun := continuous_id.matrix_conjTranspose.congr fun A ↦ by simp
  continuous_invFun := continuous_id.matrix_conjTranspose.congr fun A ↦ by simp

/-- `Matrix.conjTransposeContinuousAddEquiv` sends `A` to `Aᴴ`. -/
@[simp]
theorem conjTransposeContinuousAddEquiv_apply {m n α : Type*} [TopologicalSpace α] [AddMonoid α]
    [StarAddMonoid α] [ContinuousStar α] (A : Matrix m n α) :
    conjTransposeContinuousAddEquiv m n α A = Aᴴ := by
  simp [conjTransposeContinuousAddEquiv]

/-- The inverse of `Matrix.conjTransposeContinuousAddEquiv` sends `A` to `Aᴴ`. -/
@[simp]
theorem conjTransposeContinuousAddEquiv_symm_apply {m n α : Type*} [TopologicalSpace α]
    [AddMonoid α] [StarAddMonoid α] [ContinuousStar α] (A : Matrix n m α) :
    (conjTransposeContinuousAddEquiv m n α).symm A = Aᴴ :=
  (conjTransposeContinuousAddEquiv m n α).symm_apply_eq.2 (by simp)

end Matrix

namespace TauCeti

section MatrixCoordinates

variable {ι : Type*} (κ μ : ι → Type*) (α : Type*) [TopologicalSpace α]

/-- Flatten a family of matrices `(i : ι) → Matrix (κ i) (μ i) α` to a single coordinate tuple
indexed by `Σ i, κ i × μ i`, as a homeomorphism for the entrywise product topologies. -/
def piMatrixHomeomorph :
    ((i : ι) → Matrix (κ i) (μ i) α) ≃ₜ ((p : Σ i, κ i × μ i) → α) :=
  (Homeomorph.piCongrRight fun _ ↦
      Matrix.ofHomeomorph.symm.trans Homeomorph.piCurry.symm).trans
    (piCurryHomeomorph fun (_ : ι) (_ : κ _ × μ _) ↦ α).symm

@[simp]
theorem piMatrixHomeomorph_apply (A : (i : ι) → Matrix (κ i) (μ i) α) (p : Σ i, κ i × μ i) :
    piMatrixHomeomorph κ μ α A p = A p.1 p.2.1 p.2.2 := by
  simp [piMatrixHomeomorph, Function.uncurry]

@[simp]
theorem piMatrixHomeomorph_symm_apply (a : (p : Σ i, κ i × μ i) → α) (i : ι) (j : κ i) (k : μ i) :
    (piMatrixHomeomorph κ μ α).symm a i j k = a ⟨i, j, k⟩ := by
  simp [piMatrixHomeomorph, Function.curry]

/-- As an underlying equivalence, `TauCeti.piMatrixHomeomorph` agrees with
`TauCeti.piMatrixLinearEquiv`. -/
theorem piMatrixHomeomorph_toEquiv (R : Type*) [Semiring R] [AddCommMonoid α] [Module R α] :
    (piMatrixHomeomorph κ μ α).toEquiv = (piMatrixLinearEquiv R κ μ α).toEquiv := by
  ext A p; simp

/-- The forward map of `TauCeti.piMatrixHomeomorph` agrees with `TauCeti.piMatrixLinearEquiv`. -/
theorem coe_piMatrixHomeomorph_eq_piMatrixLinearEquiv (R : Type*) [Semiring R]
    [AddCommMonoid α] [Module R α] :
    ⇑(piMatrixHomeomorph κ μ α) = ⇑(piMatrixLinearEquiv R κ μ α) := by
  ext A p; simp

/-- The inverse map of `TauCeti.piMatrixHomeomorph` agrees with the inverse of
`TauCeti.piMatrixLinearEquiv`. -/
theorem coe_piMatrixHomeomorph_symm_eq_piMatrixLinearEquiv_symm (R : Type*) [Semiring R]
    [AddCommMonoid α] [Module R α] :
    ⇑(piMatrixHomeomorph κ μ α).symm = ⇑(piMatrixLinearEquiv R κ μ α).symm := by
  ext a i j k; simp

variable {κ μ α}

/-- The linear equivalence `TauCeti.piMatrixLinearEquiv` is continuous for the entrywise product
topologies. -/
@[continuity, fun_prop]
theorem continuous_piMatrixLinearEquiv {R : Type*} [Semiring R] [AddCommMonoid α] [Module R α] :
    Continuous (piMatrixLinearEquiv R κ μ α) :=
  coe_piMatrixHomeomorph_eq_piMatrixLinearEquiv κ μ α R ▸ (piMatrixHomeomorph κ μ α).continuous

/-- The inverse of `TauCeti.piMatrixLinearEquiv` is continuous for the entrywise product
topologies. -/
@[continuity, fun_prop]
theorem continuous_piMatrixLinearEquiv_symm {R : Type*} [Semiring R]
    [AddCommMonoid α] [Module R α] : Continuous (piMatrixLinearEquiv R κ μ α).symm :=
  coe_piMatrixHomeomorph_symm_eq_piMatrixLinearEquiv_symm κ μ α R ▸
    (piMatrixHomeomorph κ μ α).symm.continuous

end MatrixCoordinates

end TauCeti

namespace ContinuousAt

open Filter Metric
open scoped Topology

/-- If a matrix-valued map `a` between pseudo-metric spaces is continuous at `x`, then for every
neighbourhood `s` of `x` and every `ε > 0` there is a ball `B(x, r) ⊆ s` on which every entry of
`a` stays within distance strictly less than `ε` of its value at `x`. -/
theorem exists_ball_subset_forall_dist_lt {X α m n : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace α] [Finite m] [Finite n] {a : X → Matrix m n α} {x : X}
    (hcont : ContinuousAt a x) {s : Set X} (hs : s ∈ 𝓝 x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ s ∧ ∀ y ∈ ball x r, ∀ i j, dist (a y i j) (a x i j) < ε := by
  have hev : ∀ᶠ y in 𝓝 x, y ∈ s ∧ ∀ i j, dist (a y i j) (a x i j) < ε :=
    Eventually.and hs (eventually_all.2 fun i => eventually_all.2 fun j =>
      Metric.tendsto_nhds.1 ((continuous_id.matrix_elem i j).continuousAt.comp hcont) ε hε)
  obtain ⟨r, hr, hrx⟩ := Metric.eventually_nhds_iff_ball.1 hev
  exact ⟨r, hr, fun y hy => (hrx y hy).1, fun y hy => (hrx y hy).2⟩

end ContinuousAt

namespace UniformContinuous

open Filter Metric
open scoped Uniformity

/-- If a matrix-valued map `a` between pseudo-metric spaces is uniformly continuous, then for every
`ε > 0` there is `r > 0` such that every entry of `a` varies by strictly less than `ε` between any
two points at distance less than `r`. -/
theorem exists_pos_forall_dist_lt {X α m n : Type*} [PseudoMetricSpace X] [PseudoMetricSpace α]
    [Finite m] [Finite n] {a : X → Matrix m n α} (ha : UniformContinuous a) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, dist x y < r → ∀ i j, dist (a x i j) (a y i j) < ε := by
  have hev : ∀ᶠ z : X × X in 𝓤 X, ∀ i j, dist (a z.1 i j) (a z.2 i j) < ε :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      ((Matrix.uniformContinuous _ _ _).1 ha i j) (dist_mem_uniformity hε)
  obtain ⟨r, hr, hrz⟩ := uniformity_basis_dist.mem_iff.1 hev
  exact ⟨r, hr, fun x y hxy => @hrz (x, y) hxy⟩

end UniformContinuous

section Inverse

variable {X n K : Type*} [TopologicalSpace X] [Fintype n] [DecidableEq n] [Field K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] {A : X → Matrix n n K} {x : X}

/-- The inverse of a matrix-valued function is continuous at every point where the function is
continuous and its value is invertible. -/
@[fun_prop]
theorem ContinuousAt.matrix_inv (hA : ContinuousAt A x) (hdet : (A x).det ≠ 0) :
    ContinuousAt (fun y ↦ (A y)⁻¹) x :=
  (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)).comp hA

/-- The inverse of a continuous matrix-valued function with everywhere nonzero determinant
is continuous. -/
@[fun_prop]
theorem Continuous.matrix_inv (hA : Continuous A) (hdet : ∀ x, (A x).det ≠ 0) :
    Continuous (fun x ↦ (A x)⁻¹) :=
  continuous_iff_continuousAt.2 fun x ↦ hA.continuousAt.matrix_inv (hdet x)

/-- The entries of the inverse of a matrix-valued function are continuous at every point where the
function is continuous and its value is invertible. -/
@[fun_prop]
theorem ContinuousAt.matrix_inv_apply (hA : ContinuousAt A x) (hdet : (A x).det ≠ 0) (k l : n) :
    ContinuousAt (fun y ↦ (A y)⁻¹ k l) x :=
  (continuous_apply_apply k l).continuousAt.comp (hA.matrix_inv hdet)

end Inverse

open Filter Topology in
/-- The inverse of a real matrix scaled by `a` tends to zero as `a → ∞`, even for a singular
matrix under the totalized inverse convention. -/
theorem Matrix.tendsto_inv_smul {κ : Type*} [Fintype κ] [DecidableEq κ] (V : Matrix κ κ ℝ) :
    Tendsto (fun a : ℝ ↦ (a • V)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ ↦ a⁻¹ • V⁻¹) atTop (𝓝 ((0 : ℝ) • V⁻¹)) :=
    tendsto_inv_atTop_zero.smul_const _
  simpa only [Matrix.nonsing_inv_smul, zero_smul] using h

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R]

/-- Every characteristic coefficient is continuous for the entrywise matrix topology. -/
@[continuity, fun_prop]
theorem continuous_charpoly_coeff (k : ℕ) :
    Continuous (fun A : Matrix n n R => A.charpoly.coeff k) := by
  have h : Continuous (fun A : Matrix n n R =>
      MvPolynomial.eval (Function.uncurry (of.symm A)) ((charpoly.univ R n).coeff k)) :=
    (MvPolynomial.continuous_eval (p := (charpoly.univ R n).coeff k)).comp
      (continuous_pi fun ij => continuous_id.matrix_elem ij.1 ij.2)
  simpa only [MvPolynomial.eval, charpoly.univ_coeff_eval₂Hom, Function.curry_uncurry,
    Equiv.apply_symm_apply] using h

/-- Over a Hausdorff topological ring, the matrices with a given characteristic polynomial form a
closed set. Adapted from `New.isClosed_setOf_charpoly_eq` in grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/TraceFormula/CoprimeFactors.lean`. -/
theorem isClosed_setOf_charpoly_eq [T2Space R] (P : Polynomial R) :
    IsClosed {A : Matrix n n R | A.charpoly = P} := by
  simp only [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff, Set.ofPred_forall]
  exact isClosed_iInter fun k ↦ isClosed_eq (continuous_charpoly_coeff k) continuous_const

/-- Every coefficient of the reversed characteristic polynomial `det (1 - X A)` is continuous for
the entrywise matrix topology. -/
@[continuity, fun_prop]
theorem continuous_charpolyRev_coeff (k : ℕ) :
    Continuous (fun A : Matrix n n R => A.charpolyRev.coeff k) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  simp_rw [← reverse_charpoly, Polynomial.coeff_reverse, charpoly_natDegree_eq_dim]
  exact continuous_charpoly_coeff _

/-- **Recognition on a dense subset.** Two continuous matrix-valued maps `ρ ρ' : Γ → Mₙ(A)` into a
Hausdorff topological ring whose characteristic polynomials agree on a dense subset of `Γ` have
the same characteristic polynomial at every point. -/
theorem charpoly_eq_of_dense [T2Space R] {Γ : Type*} [TopologicalSpace Γ]
    {ρ ρ' : Γ → Matrix n n R} (hρ : Continuous ρ) (hρ' : Continuous ρ') {S : Set Γ}
    (hS : Dense S) (h : ∀ g ∈ S, (ρ g).charpoly = (ρ' g).charpoly) (g : Γ) :
    (ρ g).charpoly = (ρ' g).charpoly := by
  ext k
  exact congrFun (((continuous_charpoly_coeff k).comp hρ).ext_on hS
    ((continuous_charpoly_coeff k).comp hρ') fun x hx ↦ by simp [h x hx]) g

/-- **Recognition on a dense subset in rank two.** Two continuous maps `ρ ρ' : Γ → M₂(A)` into a
Hausdorff topological ring, such as continuous representations into `GL₂(A)` composed with
`Units.val`, whose traces and determinants agree on a dense subset of `Γ` have the same
characteristic polynomial at every point. -/
theorem charpoly_eq_of_dense_fin_two [T2Space R] {Γ : Type*} [TopologicalSpace Γ]
    {ρ ρ' : Γ → Matrix (Fin 2) (Fin 2) R} (hρ : Continuous ρ) (hρ' : Continuous ρ') {S : Set Γ}
    (hS : Dense S) (htr : ∀ g ∈ S, (ρ g).trace = (ρ' g).trace)
    (hdet : ∀ g ∈ S, (ρ g).det = (ρ' g).det) (g : Γ) :
    (ρ g).charpoly = (ρ' g).charpoly :=
  charpoly_eq_of_dense hρ hρ' hS
    (fun x hx ↦ (charpoly_eq_charpoly_iff_fin_two _ _).2 ⟨htr x hx, hdet x hx⟩) g

variable [IsOpenUnits R]

/-- Square matrices over a commutative topological ring with open units have open units: the
invertible matrices form an open set on which inversion is continuous. -/
instance instIsOpenUnits : IsOpenUnits (Matrix n n R) where
  isOpenEmbedding_unitsVal := by
    refine ⟨Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA ↦ ?_)
      fun u ↦ (coe_units_inv u).symm, ?_⟩
    · obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det A).1 hA
      exact (continuousAt_matrix_inv A
        (hu ▸ IsOpenUnits.continuousAt_ringInverse u)).continuousWithinAt
    · have hrange : Set.range (Units.val : (Matrix n n R)ˣ → Matrix n n R) =
          det ⁻¹' Set.range (Units.val : Rˣ → R) := by
        ext A
        exact isUnit_iff_isUnit_det A
      rw [hrange]
      exact IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.preimage continuous_id.matrix_det

end Matrix

/-- Left multiplication by a constant matrix is continuous under continuous addition and separately
continuous multiplication. -/
@[continuity, fun_prop]
theorem Continuous.matrix_const_mul {X l m n R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [Fintype m] [Mul R] [AddCommMonoid R] [ContinuousAdd R] [SeparatelyContinuousMul R]
    {A : X → Matrix m n R} (hA : Continuous A) (L : Matrix l m R) :
    Continuous fun x ↦ L * A x :=
  continuous_matrix fun i j ↦
    continuous_finsetSum _ fun k _ ↦ (hA.matrix_elem k j).const_mul (L i k)

/-- Right multiplication by a constant matrix is continuous under continuous addition and separately
continuous multiplication. -/
@[continuity, fun_prop]
theorem Continuous.matrix_mul_const {X l m n R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [Fintype m] [Mul R] [AddCommMonoid R] [ContinuousAdd R] [SeparatelyContinuousMul R]
    {A : X → Matrix l m R} (hA : Continuous A) (M : Matrix m n R) :
    Continuous fun x ↦ A x * M :=
  continuous_matrix fun i j ↦
    continuous_finsetSum _ fun k _ ↦ (hA.matrix_elem i k).mul_const (M k j)

/-- The product of two matrix-valued functions that are continuous on a set is continuous there,
the `ContinuousOn` counterpart of Mathlib's `Continuous.matrix_mul`. -/
@[fun_prop]
theorem ContinuousOn.matrix_mul {X l m n R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [Fintype m] [Mul R] [AddCommMonoid R] [ContinuousAdd R] [ContinuousMul R]
    {A : X → Matrix l m R} {B : X → Matrix m n R} {s : Set X} (hA : ContinuousOn A s)
    (hB : ContinuousOn B s) : ContinuousOn (fun x ↦ A x * B x) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hB)

open scoped Matrix in
/-- The dot product of two vector-valued functions that are continuous on a set is continuous there,
the `ContinuousOn` counterpart of Mathlib's `Continuous.dotProduct`. -/
@[fun_prop]
protected theorem ContinuousOn.dotProduct {X n R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [Fintype n] [Mul R] [AddCommMonoid R] [ContinuousAdd R] [ContinuousMul R]
    {v w : X → n → R} {s : Set X} (hv : ContinuousOn v s) (hw : ContinuousOn w s) :
    ContinuousOn (fun x ↦ v x ⬝ᵥ w x) s :=
  (continuous_fst.dotProduct continuous_snd).comp_continuousOn (hv.prodMk hw)

open scoped Matrix in
/-- The product of a matrix-valued and a vector-valued function that are continuous on a set is
continuous there, the `ContinuousOn` counterpart of Mathlib's `Continuous.matrix_mulVec`. -/
@[fun_prop]
theorem ContinuousOn.matrix_mulVec {X m n R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [Fintype n] [NonUnitalNonAssocSemiring R] [ContinuousAdd R] [ContinuousMul R]
    {A : X → Matrix m n R} {v : X → n → R} {s : Set X} (hA : ContinuousOn A s)
    (hv : ContinuousOn v s) : ContinuousOn (fun x ↦ A x *ᵥ v x) s :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hA.prodMk hv)

/-- The Vandermonde matrix of a continuous family of nodes is continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_vandermonde {X R : Type*} [TopologicalSpace X] [CommRing R]
    [TopologicalSpace R] [ContinuousMul R] {n : ℕ} {v : X → Fin n → R} (hv : Continuous v) :
    Continuous fun x ↦ Matrix.vandermonde (v x) :=
  continuous_matrix fun i j ↦ by
    simp only [Matrix.vandermonde_apply]
    exact ((continuous_apply i).comp hv).pow (j : ℕ)

open scoped Kronecker

/-- The Kronecker map of two continuous matrix-valued functions under a jointly continuous
combining function is continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_kroneckerMap {X α β γ l m n p : Type*} [TopologicalSpace X]
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ] {f : α → β → γ}
    {A : X → Matrix l m α} {B : X → Matrix n p β}
    (hA : Continuous A) (hB : Continuous B) (hf : Continuous fun p : α × β ↦ f p.1 p.2) :
    Continuous (fun x ↦ Matrix.kroneckerMap f (A x) (B x)) :=
  continuous_matrix fun i j ↦ hf.comp ((hA.matrix_elem i.1 j.1).prodMk (hB.matrix_elem i.2 j.2))

/-- The Kronecker product of two continuous matrix-valued functions is continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_kronecker {X R l m n p : Type*} [TopologicalSpace X]
    [TopologicalSpace R] [Mul R] [ContinuousMul R]
    {A : X → Matrix l m R} {B : X → Matrix n p R}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x ↦ A x ⊗ₖ B x) :=
  hA.matrix_kroneckerMap hB continuous_mul

section PartialTrace

variable {X R m n : Type*} [TopologicalSpace X] [TopologicalSpace R] [AddCommMonoid R]
  [ContinuousAdd R] {A : X → Matrix (m × n) (m × n) R}

/-- The partial trace over the second factor of a continuous matrix-valued function is
continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_partialTraceRight [Fintype n] (hA : Continuous A) :
    Continuous fun x ↦ (A x).partialTraceRight :=
  continuous_matrix fun i j ↦ by
    simpa only [Matrix.partialTraceRight_apply] using
      continuous_finsetSum _ fun k _ ↦ hA.matrix_elem (i, k) (j, k)

/-- The partial trace over the first factor of a continuous matrix-valued function is
continuous. -/
@[continuity, fun_prop]
theorem Continuous.matrix_partialTraceLeft [Fintype m] (hA : Continuous A) :
    Continuous fun x ↦ (A x).partialTraceLeft :=
  continuous_matrix fun i j ↦ by
    simpa only [Matrix.partialTraceLeft_apply] using
      continuous_finsetSum _ fun k _ ↦ hA.matrix_elem (k, i) (k, j)

end PartialTrace

namespace Matrix

section KroneckerStarAlgHom

variable {R α m n : Type*} [CommSemiring R] [Semiring α] [StarRing α] [Algebra R α]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [TopologicalSpace α]

/-- Tensoring by the identity on the right (`A ↦ A ⊗ₖ 1`) is continuous for the entrywise matrix
topology. -/
@[continuity, fun_prop]
theorem continuous_kroneckerOneStarAlgHom :
    Continuous (kroneckerOneStarAlgHom R (α := α) (m := m) n) :=
  (continuous_pi fun _ ↦ continuous_id).matrix_blockDiagonal.congr fun A ↦
    (kronecker_one A).symm.trans (kroneckerOneStarAlgHom_apply A).symm

/-- Tensoring by the identity on the left (`B ↦ 1 ⊗ₖ B`) is continuous for the entrywise matrix
topology. -/
@[continuity, fun_prop]
theorem continuous_oneKroneckerStarAlgHom :
    Continuous (oneKroneckerStarAlgHom R (α := α) (m := m) n) :=
  ((continuous_pi fun _ ↦ continuous_id).matrix_blockDiagonal.matrix_reindex _ _).congr fun B ↦
    (one_kronecker B).symm.trans (oneKroneckerStarAlgHom_apply B).symm

end KroneckerStarAlgHom

open Filter Topology in
/-- Convergence of a matrix-valued function is entrywise convergence. -/
theorem tendsto_iff_tendsto_apply {α m n R : Type*} [TopologicalSpace R] {l : Filter α}
    {M : α → Matrix m n R} {D : Matrix m n R} :
    Tendsto M l (𝓝 D) ↔ ∀ i j, Tendsto (fun x ↦ M x i j) l (𝓝 (D i j)) :=
  tendsto_pi_nhds.trans <| forall_congr' fun _ ↦ tendsto_pi_nhds

open Filter Topology in
/-- A matrix-valued function converges exactly when its products with every column vector do. -/
theorem tendsto_iff_forall_tendsto_mulVec {α m n R : Type*} [Fintype n] [NonAssocSemiring R]
    [TopologicalSpace R] [ContinuousAdd R] [SeparatelyContinuousMul R] {l : Filter α}
    {M : α → Matrix m n R} {D : Matrix m n R} :
    Tendsto M l (𝓝 D) ↔ ∀ v, Tendsto (fun x ↦ M x *ᵥ v) l (𝓝 (D *ᵥ v)) := by
  classical
  refine ⟨fun h v ↦ ?_, fun h ↦ tendsto_iff_tendsto_apply.2 fun i j ↦ ?_⟩
  · have hmul : Continuous (fun A : Matrix m n R ↦ A *ᵥ v) :=
      continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_id.matrix_elem i j).mul_const (v j)
    exact (hmul.tendsto D).comp h
  · simpa [mulVec_single_one] using tendsto_pi_nhds.1 (h (Pi.single j 1)) i

open Filter Topology in
/-- Over a linearly ordered ring, the matrices `Q` close to the identity have `det (1 + Q) > 0`,
since `det (1 + 1) = 2 ^ n`. -/
theorem eventually_det_one_add_pos {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [ClosedIicTopology R] : ∀ᶠ Q in 𝓝 (1 : Matrix n n R), 0 < (1 + Q).det := by
  have hpos : 0 < (1 + 1 : Matrix n n R).det := by
    rw [← two_smul R (1 : Matrix n n R), det_smul, det_one, mul_one]
    positivity
  exact (continuous_const.add continuous_id).matrix_det.continuousAt.eventually
    (eventually_gt_nhds hpos)

open Filter Topology in
/-- **`det (1 + Q) > 0` near a matrix with a power of eigenvalue `1`.** Let `P` be a `2 × 2` matrix
of determinant one over a linearly ordered ring with `det (1 - P ^ n) = 0` for some `n ≠ 0`. Then
`|trace P| ≤ 2`, so `det (1 + P) = 2 + trace P ≥ 0`
(`Matrix.det_one_add_nonneg_of_det_one_sub_pow_eq_zero`), and if `-1` is not an eigenvalue of `P`,
then `det (1 + Q) > 0` for every `Q` close to `P`. -/
theorem eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [ClosedIicTopology R] {P : Matrix (Fin 2) (Fin 2) R} (hdet : P.det = 1) {n : ℕ} (hn : n ≠ 0)
    (h : (1 - P ^ n).det = 0) (hP : (1 + P).det ≠ 0) : ∀ᶠ Q in 𝓝 P, 0 < (1 + Q).det :=
  (continuous_const.add continuous_id).matrix_det.continuousAt.eventually <| eventually_gt_nhds <|
    (det_one_add_nonneg_of_det_one_sub_pow_eq_zero hdet hn h).lt_of_ne hP.symm

open Filter Topology in
/-- **`det (1 + Q) > 0` near a determinant-one matrix with eigenvalue `1`.** If a `2 × 2` matrix `P`
over a linearly ordered ring has determinant one and eigenvalue `1`, so that `det (1 - P) = 0`,
then `trace P = 2` and `det (1 + P) = 4` (`Matrix.det_one_add_eq_four_of_det_one_sub_eq_zero`),
and `det (1 + Q) > 0` for every `Q` close to `P`: the case `n = 1` of
`Matrix.eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero`. -/
theorem eventually_det_one_add_pos_of_det_one_sub_eq_zero {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [ClosedIicTopology R] {P : Matrix (Fin 2) (Fin 2) R} (hdet : P.det = 1)
    (hP : (1 - P).det = 0) : ∀ᶠ Q in 𝓝 P, 0 < (1 + Q).det :=
  eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero hdet one_ne_zero (by rwa [pow_one])
    (by rw [det_one_add_eq_four_of_det_one_sub_eq_zero hdet hP]; norm_num)

/-- The matrices with nonnegative diagonal form a closed set. -/
theorem isClosed_setOfPred_nonneg_diag {n R : Type*} [TopologicalSpace R] [Zero R] [Preorder R]
    [OrderClosedTopology R] : IsClosed {M : Matrix n n R | ∀ i, 0 ≤ M i i} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_id.matrix_elem i i)

/-- **The matrices with prescribed entries at the positions satisfying `p` form a closed set**: the
matrices `M` with `M i j = A i j` whenever `p i j`, over a T₁ space. -/
theorem isClosed_setOfPred_forall_apply_eq {m n R : Type*} [TopologicalSpace R] [T1Space R]
    (p : m → n → Prop) (A : Matrix m n R) :
    IsClosed {M : Matrix m n R | ∀ i j, p i j → M i j = A i j} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_id.matrix_elem i j)

end Matrix

open Filter Topology in
/-- Square matrices tending to a matrix with nonzero determinant along a filter eventually have
nonzero determinant. -/
theorem Filter.Tendsto.eventually_matrix_det_ne_zero {α n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] {l : Filter α}
    {M : α → Matrix n n R} {A : Matrix n n R} (hM : Tendsto M l (𝓝 A)) (hA : A.det ≠ 0) :
    ∀ᶠ x in l, (M x).det ≠ 0 :=
  ((continuous_id.matrix_det.tendsto A).comp hM).eventually_ne hA

namespace LinearMap

open Filter Topology in
/-- Gram matrices of sesquilinear forms in a pair of finite bases converge along a filter exactly
when the forms converge on every pair of basis vectors. -/
theorem tendsto_toMatrix₂_iff {R M₁ M₂ N₂ n m α : Type*} [CommSemiring R] [AddCommMonoid M₁]
    [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N₂] [Module R N₂]
    [TopologicalSpace N₂] {σ₁ σ₂ : R →+* R} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (b₁ : Module.Basis n R M₁) (b₂ : Module.Basis m R M₂) {l : Filter α}
    {B : α → M₁ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] N₂} {B₀ : M₁ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] N₂} :
    Tendsto (fun a ↦ toMatrix₂ b₁ b₂ (B a)) l (𝓝 (toMatrix₂ b₁ b₂ B₀)) ↔
      ∀ i j, Tendsto (fun a ↦ B a (b₁ i) (b₂ j)) l (𝓝 (B₀ (b₁ i) (b₂ j))) := by
  simp only [Matrix.tendsto_iff_tendsto_apply, toMatrix₂_apply]

end LinearMap

/-- The matrices whose entries all lie in a closed set `S` form a closed set. -/
theorem IsClosed.matrix {m n R : Type*} [TopologicalSpace R] {S : Set R} (hS : IsClosed S) :
    IsClosed (S.matrix : Set (Matrix m n R)) := by
  rw [Set.matrix_eq_pi]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_set_pi fun _ _ ↦ hS).preimage
    Matrix.ofHomeomorph.symm.continuous

/-- The matrices whose entries all lie in a dense set `S` form a dense set. -/
theorem Dense.matrix {m n R : Type*} [TopologicalSpace R] {S : Set R} (hS : Dense S) :
    Dense (S.matrix : Set (Matrix m n R)) := by
  rw [Set.matrix_eq_pi]
  exact (dense_pi Set.univ fun _ _ ↦ dense_pi Set.univ fun _ _ ↦ hS).preimage
    Matrix.ofHomeomorph.symm.isOpenMap
