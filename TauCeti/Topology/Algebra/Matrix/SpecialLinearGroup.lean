/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.MetricSpace.Polish.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Convergence in special linear groups

The special linear group `SL(n, R)` carries the topology induced from the matrices, which is the
product topology on the entries. So a sequence, or more generally a function along any filter,
converges in `SL(n, R)` exactly when each of its entries converges. For the same reason `SL(n, R)`
acts jointly continuously on column vectors, and it is second countable when `R` is; over a
topological ring, so then is its quotient `PSL(n, R)`. Over a `T1` topological ring it is a closed
subset of the matrices, so it is σ-compact, compact, locally compact, or Polish, when `R` is.
Over any topological ring it is totally disconnected when `R` is. Over a ring without zero
divisors its centre is finite, hence compact. The real dilation family depends continuously
on its parameter.

## Main results

* `RingHom.discreteTopology_range_specialLinearGroup_map`: a ring homomorphism with discrete
  range induces a map of special linear groups with discrete range.
* `Matrix.SpecialLinearGroup.tendsto_iff_tendsto_apply`: convergence in `SL(n, R)` is entrywise
  convergence.
* `Matrix.SpecialLinearGroup.continuous_transvection`: transvections depend continuously on the
  parameter.
* `Matrix.SpecialLinearGroup.continuous_diag2nUnit`: the diagonal matrices with entries `a` and
  `a⁻¹` depend continuously on the unit `a`.
* `Matrix.SpecialLinearGroup.one_mem_closure_conjugatesOf_transvection`: if `0` is a limit of units
  of `R`, then `1` is a limit of conjugates of every transvection.
* `Matrix.SpecialLinearGroup.continuous_dilation` gives continuity of the real dilation family.
* `Matrix.SpecialLinearGroup.instContinuousSMulVec`: `SL(n, R)` acts jointly continuously on
  column vectors.
* `Matrix.SpecialLinearGroup.instSigmaCompactSpace`: over a σ-compact `T1` topological ring,
  `SL(n, R)` is σ-compact.
* `Matrix.SpecialLinearGroup.instCompactSpace`: over a compact `T1` topological ring, `SL(n, R)`
  is compact.
* `Matrix.SpecialLinearGroup.instLocallyCompactSpace`: over a locally compact `T1` topological
  ring, `SL(n, R)` is locally compact.
* `Matrix.SpecialLinearGroup.instTotallyDisconnectedSpace`: over a totally disconnected ring,
  `SL(n, R)` is totally disconnected.
* `Matrix.SpecialLinearGroup.instPolishSpace`: over a Polish topological ring, `SL(n, R)` is
  Polish.
* `Matrix.SpecialLinearGroup.isCompact_center`: over a ring without zero divisors, the centre of
  `SL(n, R)` is compact.
* `Matrix.SpecialLinearGroup.instSecondCountableTopology`: over a second-countable ring,
  `SL(n, R)` is second countable, and hence so is its quotient `PSL(n, R)`.
* `Matrix.SpecialLinearGroup.exists_tendsto_dilation_conj`: a sequence in `SL(2, ℝ)` whose first
  diagonal entry converges to that of a diagonal matrix `D`, and whose off-diagonal products tend
  to `0`, converges to `D` after conjugating each term by a suitable power of a dilation.
-/

public section

open Filter Topology
open scoped MatrixGroups

/-- If the range of `f` is discrete in `S`, then the image of scalar extension
from `SL(n, R)` to `SL(n, S)` is discrete. -/
theorem RingHom.discreteTopology_range_specialLinearGroup_map
    {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [TopologicalSpace S]
    (f : R →+* S) (hf : DiscreteTopology (Set.range f)) :
    DiscreteTopology (Matrix.SpecialLinearGroup.map (n := n) f).range := by
  let m := Matrix.SpecialLinearGroup.map (n := n) f
  let entries (A : m.range) (i j : n) : Set.range f :=
    ⟨A.val i j, by
      obtain ⟨B, hB⟩ := A.property
      refine ⟨B i j, ?_⟩
      rw [← hB]
      simp only [m, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]⟩
  have hcoe : IsEmbedding
      (Pi.map fun _ : n ↦ Pi.map fun _ : n ↦ (Subtype.val : Set.range f → S)) :=
    .piMap fun _ ↦ .piMap fun _ ↦ .subtypeVal
  have hmat : IsEmbedding (fun A : m.range ↦ (A.val : Matrix n n S)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hentries : IsEmbedding entries := hcoe.of_comp_iff.mp hmat
  exact hentries.discreteTopology

namespace Matrix.SpecialLinearGroup

variable {n R α : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]

/-- Convergence in `SL(n, R)` is entrywise convergence. -/
theorem tendsto_iff_tendsto_apply {l : Filter α} {M : α → SpecialLinearGroup n R}
    {D : SpecialLinearGroup n R} :
    Tendsto M l (𝓝 D) ↔ ∀ i j, Tendsto (fun x ↦ M x i j) l (𝓝 (D i j)) := by
  exact (IsInducing.subtypeVal (t := {A : Matrix n n R | A.det = 1})).tendsto_nhds_iff.trans
    Matrix.tendsto_iff_tendsto_apply

/-- The transvections at a fixed pair of distinct indices depend continuously on the
parameter. -/
@[fun_prop]
theorem continuous_transvection {i j : n} (hij : i ≠ j) :
    Continuous (transvection hij : R → SpecialLinearGroup n R) := by
  refine continuous_induced_rng.mpr
    (?_ : Continuous fun c : R ↦ (transvection hij c : Matrix n n R))
  refine continuous_matrix fun k l ↦ ?_
  refine (continuous_id.if_const (i = k ∧ j = l) (continuous_const (y := (1 : Matrix n n R) k l))
    ).congr fun c ↦ ?_
  rw [transvection_coe, Matrix.add_apply, Matrix.single_apply]
  split_ifs with h
  · rw [← h.1, ← h.2, Matrix.one_apply_ne hij, zero_add, id]
  · rw [add_zero]

/-- The diagonal matrices with entries `a` and `a⁻¹` at a fixed pair of distinct indices depend
continuously on the unit `a`. -/
@[fun_prop]
theorem continuous_diag2nUnit {i j : n} (hij : i ≠ j) :
    Continuous (diag2nUnit hij : Rˣ → SpecialLinearGroup n R) := by
  refine continuous_induced_rng.mpr
    (?_ : Continuous fun a : Rˣ ↦ (diag2nUnit hij a : Matrix n n R))
  simp only [diag2nUnit_coe]
  exact (continuous_pi fun r ↦ Units.continuous_val.if_const _
    (Units.continuous_coe_inv.if_const _ continuous_const)).matrix_diagonal

/-- **Transvections have conjugates arbitrarily close to `1`** if `R` has units arbitrarily close to
`0`: the transvection of parameter `u ^ 2 * c`, for a unit `u`, is conjugate to that of parameter
`c`. -/
theorem one_mem_closure_conjugatesOf_transvection [ContinuousMul R] {i j : n} (hij : i ≠ j)
    (c : R) (h : (0 : R) ∈ closure {x | IsUnit x}) :
    1 ∈ closure (conjugatesOf (transvection hij c)) := by
  have hc : Continuous fun x : R ↦ transvection hij (x ^ 2 * c) :=
    (continuous_transvection hij).comp (by fun_prop)
  rw [show (1 : SpecialLinearGroup n R) = transvection hij (0 ^ 2 * c) by simp]
  refine map_mem_closure (f := fun x ↦ transvection hij (x ^ 2 * c)) hc h ?_
  rintro _ ⟨u, rfl⟩
  exact isConj_transvection_units_sq_mul hij u c

/-- The dilation matrix depends continuously on its signed real parameter. -/
@[fun_prop]
theorem continuous_dilation : Continuous dilation := by
  have hmatrix : Continuous fun s : ℝ ↦ (dilation s : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [coe_dilation]
    fun_prop
  exact (Topology.IsEmbedding.subtypeVal.continuous_iff (f := dilation)).mpr hmatrix

/-- When addition and multiplication are continuous on `R`, `SL(n, R)` acts jointly continuously
on column vectors, by restricting the action of all square matrices. -/
instance instContinuousSMulVec [ContinuousAdd R] [ContinuousMul R] :
    ContinuousSMul (SpecialLinearGroup n R) (n → R) :=
  IsInducing.id.continuousSMul (M := Matrix n n R) continuous_subtypeVal
    (SpecialLinearGroup.smul_def _ _)

/-- Over a σ-compact `T1` topological ring, `SL(n, R)` is σ-compact, as a closed subset of the
σ-compact space of matrices. -/
instance instSigmaCompactSpace [IsTopologicalRing R] [T1Space R] [SigmaCompactSpace R] :
    SigmaCompactSpace (SpecialLinearGroup n R) :=
  isClosedEmbedding_val.sigmaCompactSpace

/-- Over a compact `T1` topological ring, `SL(n, R)` is compact, as a closed subset of the compact
space of matrices. -/
instance instCompactSpace [IsTopologicalRing R] [T1Space R] [CompactSpace R] :
    CompactSpace (SpecialLinearGroup n R) :=
  isClosedEmbedding_val.compactSpace

/-- Over a locally compact `T1` topological ring, `SL(n, R)` is locally compact, as a closed
subset of the locally compact space of matrices. -/
instance instLocallyCompactSpace [IsTopologicalRing R] [T1Space R] [LocallyCompactSpace R] :
    LocallyCompactSpace (SpecialLinearGroup n R) :=
  isClosedEmbedding_val.locallyCompactSpace

/-- Over a totally disconnected ring, `SL(n, R)` is totally disconnected, as a subspace of the
totally disconnected space of matrices. -/
instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (SpecialLinearGroup n R) :=
  inferInstanceAs (TotallyDisconnectedSpace {A : Matrix n n R // A.det = 1})

/-- Over a Polish topological ring, `SL(n, R)` is a Polish space, as a closed subset of the Polish
space of matrices. -/
instance instPolishSpace [IsTopologicalRing R] [PolishSpace R] :
    PolishSpace (SpecialLinearGroup n R) :=
  isClosedEmbedding_val.polishSpace

/-- Over a ring without zero divisors, the centre of `SL(n, R)` is compact, since it is finite
(`Matrix.SpecialLinearGroup.finite_center`). -/
theorem isCompact_center [NoZeroDivisors R] :
    IsCompact (Subgroup.center (SpecialLinearGroup n R) : Set (SpecialLinearGroup n R)) :=
  (Set.finite_coe_iff.mp finite_center).isCompact

/-- Over a second-countable ring, `SL(n, R)` is second countable, as a subspace of the
second-countable space of matrices.

Over a topological ring, `PSL(n, R)` is the quotient of `SL(n, R)` by its centre, so it is then
second countable as well, by `QuotientGroup.instSecondCountableTopology`; in particular `SL(2, ℝ)`
and `PSL(2, ℝ)` are second countable. -/
instance instSecondCountableTopology [SecondCountableTopology R] :
    SecondCountableTopology (SpecialLinearGroup n R) :=
  (IsInducing.subtypeVal (t := {A : Matrix n n R | A.det = 1})).secondCountableTopology

/-- If the first diagonal entry of a sequence of matrices of `SL(2, ℝ)` converges to that of a
diagonal matrix `D` and the products of its off-diagonal entries tend to `0`, then conjugating each
term by a suitable power of `dilation s`, `s > 0`, gives a sequence converging to `D`. The other
diagonal entry then converges too, by the determinant. -/
theorem exists_tendsto_dilation_conj {s : ℝ} (hs : 0 < s) {M : ℕ → SL(2, ℝ)} {D : SL(2, ℝ)}
    (h00 : Tendsto (fun n ↦ M n 0 0) atTop (𝓝 (D 0 0))) (hD01 : D 0 1 = 0) (hD10 : D 1 0 = 0)
    (hβ : Tendsto (fun n ↦ M n 0 1 * M n 1 0) atTop (𝓝 0)) :
    ∃ k : ℕ → ℤ, Tendsto (fun n ↦ dilation (k n * s) * M n * dilation (-(k n * s))) atTop
      (𝓝 D) := by
  -- the other diagonal entry converges as well, by the determinant identities
  have hdetD : D 0 0 * D 1 1 = 1 := by
    have h := D.det_coe
    rw [Matrix.det_fin_two, hD01, hD10] at h
    linarith
  have hD00 : D 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdetD
  have h11 : Tendsto (fun n ↦ M n 1 1) atTop (𝓝 (D 1 1)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).add hβ).div h00 hD00
    have hD11 : D 1 1 = (1 + 0) / D 0 0 := by field_simp; linarith
    rw [hD11]
    refine h.congr' ((h00.eventually_ne hD00).mono fun n hn ↦ ?_)
    have hdet := (M n).det_coe
    rw [Matrix.det_fin_two] at hdet
    simp only [Pi.div_apply]
    field_simp
    linarith
  -- the radius `ρₙ = √|βₙ| + 1 / (n + 1)` bounds the balanced off-diagonal entries
  set ρ : ℕ → ℝ := fun n ↦ √|M n 0 1 * M n 1 0| + 1 / ((n : ℝ) + 1)
  have hρ0 (n : ℕ) : 0 < ρ n := by positivity
  have hρsq (n : ℕ) : |M n 0 1 * M n 1 0| ≤ ρ n ^ 2 := by
    have h := Real.sq_sqrt (abs_nonneg (M n 0 1 * M n 1 0))
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    nlinarith [Real.sqrt_nonneg |M n 0 1 * M n 1 0|]
  have hρ : Tendsto (fun n ↦ Real.exp s * ρ n) atTop (𝓝 0) := by
    have habs := hβ.abs
    rw [abs_zero] at habs
    have h := ((Real.continuous_sqrt.tendsto 0).comp habs).add
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.sqrt_zero, zero_add] at h
    have h' := h.const_mul (Real.exp s)
    rw [mul_zero] at h'
    exact h'
  choose k hk using fun n ↦ exists_dilation_conj_le hs (hρ0 n) (hρsq n)
  set C : ℕ → SL(2, ℝ) := fun n ↦ dilation (k n * s) * M n * dilation (-(k n * s))
  have h01 : Tendsto (fun n ↦ C n 0 1) atTop (𝓝 (D 0 1)) := by
    rw [hD01]
    refine squeeze_zero_norm (fun n ↦ ?_) hρ
    simpa only [C, Real.norm_eq_abs] using (hk n).1
  have h10 : Tendsto (fun n ↦ C n 1 0) atTop (𝓝 (D 1 0)) := by
    rw [hD10]
    refine squeeze_zero_norm (fun n ↦ ?_) hρ
    simpa only [C, Real.norm_eq_abs] using (hk n).2
  refine ⟨k, tendsto_iff_tendsto_apply.mpr (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_, h01⟩, Fin.forall_fin_two.mpr ⟨h10, ?_⟩⟩)⟩
  · simpa only [C, dilation_conj_apply_zero_zero] using h00
  · simpa only [C, dilation_conj_apply_one_one] using h11

end Matrix.SpecialLinearGroup
