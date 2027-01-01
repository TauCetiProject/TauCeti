/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.MultiDigraph.AdjMatrix
public import TauCeti.Combinatorics.MultiDigraph.StronglyConnected
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Basic

import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Extension.Linear
import TauCeti.Analysis.Matrix.Eigenvalues.Enumeration
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Comparison
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.NeumannSeries

/-!
# The weighted incidence matrix of a graph-directed system and its Perron root

Let `G : TauCeti.GraphIFS V ι X` be a graph-directed system with finitely many vertices and edges.
For a real exponent `β` its weighted incidence matrix `G.weightMatrix β` has as `(u, v)` entry the
sum of `G.ratio e ^ β` over the edges `e` from `u` to `v`; at `β = 0` it is the matrix of edge
counts. Its Perron root `G.perronRoot β` is the spectral radius of this matrix. For a graph with one
vertex it is `∑ e, G.ratio e ^ β`, the function whose value `1` defines the similarity dimension of
an iterated function system. For several vertices the exponent `s` with `G.perronRoot s = 1` takes
the place of the similarity dimension.

The Perron root is a continuous function of the exponent, with no hypothesis on the graph
(`TauCeti.GraphIFS.continuous_perronRoot`). Enlarging the exponent from `β` to `γ` multiplies each
entry of the matrix by a factor between the powers `γ - β` of the smallest and of the largest ratio,
and hence so does the Perron root. If every vertex is the source of an edge, then the Perron root is
strictly decreasing (`TauCeti.GraphIFS.strictAnti_perronRoot`) and equals `1` at exactly one
exponent (`TauCeti.GraphIFS.existsUnique_perronRoot_eq_one`). Both conclusions hold exactly when the
Perron root of the matrix of edge counts is not `0`. The exponent is always nonnegative
(`TauCeti.GraphIFS.nonneg_of_perronRoot_eq_one`).

The graph need not be strongly connected. If all vertices are joined by walks with at least one
edge, then the matrices `G.weightMatrix β` are irreducible
(`TauCeti.GraphIFS.isIrreducible_weightMatrix_iff`), and the Perron root has an eigenvector with
positive entries (`TauCeti.GraphIFS.exists_pos_mulVec_eq_perronRoot_smul`). At the other extreme,
if the vertices are partially ordered and the source of every edge is at most its target, then the
matrices are upper triangular for a linear extension of the order, and the Perron root is the
supremum of the diagonal entries (`TauCeti.GraphIFS.perronRoot_eq_iSup_of_src_le_tgt`): their
maximum if there is a vertex, and `0` otherwise.

## References

* R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*, Trans.
  Amer. Math. Soc. 309 (1988), 811–829, Theorem 2. The proof there uses a variational formula for
  the logarithm of the Perron root; here it is replaced by comparisons of nonnegative matrices.
-/

public section

open Filter Finset Function Matrix
open scoped NNReal Topology

namespace TauCeti.GraphIFS

variable {V ι X : Type*} [MetricSpace X] (G : GraphIFS V ι X) [DecidableEq V] [Fintype ι]
  {β γ s : ℝ}

/-! ### The weighted incidence matrix -/

/-- The weighted incidence matrix of a graph-directed system at the exponent `β`: its `(u, v)` entry
is the sum of `G.ratio e ^ β` over the edges `e` from `u` to `v`. -/
noncomputable def weightMatrix (β : ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ ∑ e with G.src e = u ∧ G.tgt e = v, (G.ratio e : ℝ) ^ β

@[simp]
theorem weightMatrix_apply (β : ℝ) (u v : V) :
    G.weightMatrix β u v = ∑ e with G.src e = u ∧ G.tgt e = v, (G.ratio e : ℝ) ^ β := by
  rw [weightMatrix, of_apply]

/-- At the exponent `0` the weighted incidence matrix is the matrix of edge counts. -/
@[simp]
theorem weightMatrix_zero : G.weightMatrix 0 = G.adjMatrix ℝ := by
  ext u v
  simp

theorem weightMatrix_nonneg (β : ℝ) (u v : V) : 0 ≤ G.weightMatrix β u v := by
  rw [weightMatrix_apply]
  positivity

/-- An entry of a weighted incidence matrix is positive exactly when there is an edge between the
two vertices, whatever the exponent. -/
theorem weightMatrix_pos_iff {u v : V} :
    0 < G.weightMatrix β u v ↔ ∃ e, G.src e = u ∧ G.tgt e = v := by
  have h (e : ι) : 0 < (G.ratio e : ℝ) ^ β := Real.rpow_pos_of_pos (G.ratio_pos e) β
  simp [sum_pos_iff_of_nonneg fun e _ ↦ (h e).le, h]

/-- Multiplying a vector by the weighted incidence matrix sums it over the edges leaving each
vertex, weighted by the powers of their ratios. -/
theorem weightMatrix_mulVec_apply [Fintype V] (β : ℝ) (x : V → ℝ) (u : V) :
    (G.weightMatrix β *ᵥ x) u = ∑ e ∈ G.outEdges u, (G.ratio e : ℝ) ^ β * x (G.tgt e) := by
  have h : G.outEdges u = ({e | G.src e = u} : Finset ι) := by
    ext
    simp
  simp only [mulVec, dotProduct, weightMatrix_apply, sum_mul, h, sum_filter]
  rw [sum_comm]
  simp [ite_and]

/-- A weighted incidence matrix is irreducible exactly when all vertices of the graph are joined by
walks with at least one edge, whatever the exponent. -/
theorem isIrreducible_weightMatrix_iff :
    (G.weightMatrix β).IsIrreducible ↔ G.IsSStronglyConnected :=
  MultiDigraph.isIrreducible_iff_isSStronglyConnected (G.weightMatrix_nonneg β)
    fun _ _ ↦ G.weightMatrix_pos_iff

/-! ### The Perron root -/

variable [Fintype V]

/-- The Perron root of a graph-directed system at the exponent `β`: the spectral radius of its
weighted incidence matrix, viewed as a complex matrix. -/
noncomputable def perronRoot (β : ℝ) : ℝ :=
  (spectralRadius ℂ ((G.weightMatrix β).map (↑) : Matrix V V ℂ)).toReal

theorem perronRoot_nonneg (β : ℝ) : 0 ≤ G.perronRoot β :=
  ENNReal.toReal_nonneg

/-- The spectral radius of a weighted incidence matrix is finite: it is the Perron root. -/
theorem spectralRadius_weightMatrix (β : ℝ) :
    spectralRadius ℂ ((G.weightMatrix β).map (↑) : Matrix V V ℂ) =
      ENNReal.ofReal (G.perronRoot β) := by
  refine (ENNReal.ofReal_toReal ?_).symm
  cases isEmpty_or_nonempty V
  · simp
  · obtain ⟨r, -, hr, -⟩ := exists_mulVec_eq_smul_of_nonneg (G.weightMatrix_nonneg β)
    exact hr ▸ ENNReal.ofReal_ne_top

@[simp]
theorem perronRoot_of_isEmpty_vertices [IsEmpty V] : G.perronRoot β = 0 := by
  simp [perronRoot]

@[simp]
theorem perronRoot_of_isEmpty_edges [IsEmpty ι] : G.perronRoot β = 0 := by
  have h : G.weightMatrix β = 0 := by
    ext
    simp
  simp [perronRoot, h]

variable {G} in
/-- An eigenvalue of a weighted incidence matrix with an eigenvector whose entries are positive is
the Perron root. -/
theorem perronRoot_eq_of_mulVec_eq_smul [Nonempty V] {x : V → ℝ} {r : ℝ} (hx : ∀ v, 0 < x v)
    (h : G.weightMatrix β *ᵥ x = r • x) : G.perronRoot β = r := by
  have hr : 0 ≤ r := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have := mulVec_nonneg (G.weightMatrix_nonneg β) (fun w ↦ (hx w).le) v
    rw [h] at this
    exact nonneg_of_mul_nonneg_left this (hx v)
  rw [perronRoot, spectralRadius_eq_of_mulVec_eq_smul (G.weightMatrix_nonneg β) hx h,
    ENNReal.toReal_ofReal hr]

/-- The Perron root is an eigenvalue of the weighted incidence matrix, with a nonzero eigenvector
whose entries are nonnegative. -/
theorem exists_mulVec_eq_perronRoot_smul [Nonempty V] (β : ℝ) :
    ∃ x : V → ℝ, 0 ≤ x ∧ x ≠ 0 ∧ G.weightMatrix β *ᵥ x = G.perronRoot β • x := by
  obtain ⟨r, hr, hρ, x, hx, hx₀, h⟩ := exists_mulVec_eq_smul_of_nonneg (G.weightMatrix_nonneg β)
  exact ⟨x, hx, hx₀, by rw [h, perronRoot, hρ, ENNReal.toReal_ofReal hr]⟩

variable {G} in
/-- If all vertices of the graph are joined by walks with at least one edge, then the Perron root
has an eigenvector whose entries are positive. -/
theorem exists_pos_mulVec_eq_perronRoot_smul (h : G.IsSStronglyConnected) (β : ℝ) :
    ∃ x : V → ℝ, (∀ v, 0 < x v) ∧ G.weightMatrix β *ᵥ x = G.perronRoot β • x := by
  cases isEmpty_or_nonempty V
  · exact ⟨0, isEmptyElim, Subsingleton.elim _ _⟩
  · obtain ⟨r, -, x, hx, hr⟩ := (G.isIrreducible_weightMatrix_iff.2 h).exists_mulVec_eq_smul
    exact ⟨x, hx, by rw [hr, perronRoot_eq_of_mulVec_eq_smul hx hr]⟩

variable {G} in
/-- If `t * y ≤ A * y` entrywise for the weighted incidence matrix `A` and a nonzero vector `y` with
nonnegative entries, then `t` is at most the Perron root. -/
theorem le_perronRoot_of_smul_le_mulVec {y : V → ℝ} {t : ℝ} (hy : 0 ≤ y) (hy₀ : y ≠ 0)
    (h : t • y ≤ G.weightMatrix β *ᵥ y) : t ≤ G.perronRoot β := by
  rw [← ENNReal.ofReal_le_ofReal_iff (G.perronRoot_nonneg β), ← spectralRadius_weightMatrix]
  exact ofReal_le_spectralRadius_of_smul_le_mulVec (G.weightMatrix_nonneg β) hy hy₀ h

/-- For a graph with at most one vertex, on which every edge is a loop, the Perron root is the sum
of the powers of the ratios. The exponent at which it is `1` is then the similarity dimension of the
iterated function system of the maps. -/
theorem perronRoot_eq_sum_of_subsingleton [Subsingleton V] (β : ℝ) :
    G.perronRoot β = ∑ e, (G.ratio e : ℝ) ^ β := by
  cases isEmpty_or_nonempty V
  · have := Function.isEmpty G.src
    simp
  refine perronRoot_eq_of_mulVec_eq_smul (x := 1) (fun _ ↦ one_pos) (funext fun v ↦ ?_)
  have h : G.outEdges v = univ := eq_univ_of_forall fun e ↦ by
    simp [Subsingleton.elim (G.src e) v]
  simp [weightMatrix_mulVec_apply, h]

/-- The conclusion of `TauCeti.GraphIFS.perronRoot_eq_iSup_of_src_le_tgt` for the order of the
vertices given by an injective map into a linear order. -/
private theorem perronRoot_eq_iSup_of_injective {W : Type*} [LinearOrder W] {f : V → W}
    (hf : Injective f) (h : ∀ e, f (G.src e) ≤ f (G.tgt e)) (β : ℝ) :
    G.perronRoot β = ⨆ v, G.weightMatrix β v v := by
  let : LinearOrder V := LinearOrder.lift' f hf
  -- In this order `u ≤ v` means `f u ≤ f v`, by definition.
  replace h (e : ι) : G.src e ≤ G.tgt e := h e
  have hA : ((G.weightMatrix β).map (↑) : Matrix V V ℂ).IsUpperTriangular := fun u v huv ↦ by
    have : ({e | G.src e = u ∧ G.tgt e = v} : Finset ι) = ∅ :=
      filter_eq_empty_iff.2 fun e _ ⟨hu, hv⟩ ↦ (hu ▸ hv ▸ h e).not_gt huv
    simp [this]
  rw [perronRoot, hA.isEigenvalueEnumeration_diag.spectralRadius_eq_iSup,
    ENNReal.toReal_iSup fun _ ↦ eNorm_ne_top]
  exact iSup_congr fun v ↦ by
    simp [-weightMatrix_apply, abs_of_nonneg (G.weightMatrix_nonneg β v v)]

/-- If the vertices are partially ordered and the source of every edge is at most its target, then
the Perron root is the supremum over the vertices `v` of the diagonal entries of the weighted
incidence matrix, the sums of `G.ratio e ^ β` over the loops `e` at `v`. This is their maximum if
there is a vertex, and `0` otherwise. -/
theorem perronRoot_eq_iSup_of_src_le_tgt [PartialOrder V] (h : ∀ e, G.src e ≤ G.tgt e) (β : ℝ) :
    G.perronRoot β = ⨆ v, G.weightMatrix β v v :=
  -- `LinearExtension V` is a synonym of `V` with a linear order that extends the partial order, and
  -- `toLinearExtension` is the identity map, so it is injective.
  G.perronRoot_eq_iSup_of_injective (f := toLinearExtension) injective_id
    (fun e ↦ toLinearExtension.monotone (h e)) β

/-! ### Dependence on the exponent -/

/-- If `c` bounds the powers `γ - β` of the ratios, then passing from the exponent `β` to `γ`
multiplies the Perron root by at most `c`, since it does so to every entry of the matrix. -/
private theorem perronRoot_le_mul {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ e, (G.ratio e : ℝ) ^ (γ - β) ≤ c) : G.perronRoot γ ≤ c * G.perronRoot β := by
  have hle (u v : V) : G.weightMatrix γ u v ≤ c * G.weightMatrix β u v := by
    simp only [weightMatrix_apply, mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    have he : (0 : ℝ) < G.ratio e := G.ratio_pos e
    rw [← sub_add_cancel γ β, Real.rpow_add he]
    exact mul_le_mul_of_nonneg_right (h e) (by positivity)
  have key := spectralRadius_le_spectralRadius_of_nonneg_of_le (B := c • G.weightMatrix β)
    (G.weightMatrix_nonneg γ) hle
  rw [spectralRadius_map_smul, spectralRadius_weightMatrix, spectralRadius_weightMatrix,
    abs_of_nonneg hc, ← ENNReal.ofReal_mul hc] at key
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (G.perronRoot_nonneg β))).1 key

/-- Raising the exponent from `β` to `γ` multiplies the Perron root by at most the power `γ - β` of
the largest ratio. -/
theorem perronRoot_le_maxRatio_rpow_mul (h : β ≤ γ) :
    G.perronRoot γ ≤ (G.maxRatio : ℝ) ^ (γ - β) * G.perronRoot β :=
  G.perronRoot_le_mul (by positivity) fun e ↦
    Real.rpow_le_rpow (by positivity) (mod_cast G.ratio_le_maxRatio e) (sub_nonneg.2 h)

/-- Lowering the exponent from `β` to `γ` multiplies the Perron root by at most the power `γ - β` of
the smallest ratio. -/
private theorem perronRoot_le_iInf_ratio_rpow_mul (h : γ ≤ β) :
    G.perronRoot γ ≤ ((⨅ e, G.ratio e : ℝ≥0) : ℝ) ^ (γ - β) * G.perronRoot β := by
  cases isEmpty_or_nonempty ι
  · simp
  exact G.perronRoot_le_mul (by positivity) fun e ↦ Real.rpow_le_rpow_of_nonpos G.iInf_ratio_pos
    (mod_cast ciInf_le (OrderBot.bddBelow _) e) (sub_nonpos.2 h)

/-- Raising the exponent from `β` to `γ` multiplies the Perron root by at least the power `γ - β` of
the smallest ratio. -/
theorem iInf_ratio_rpow_mul_le_perronRoot (h : β ≤ γ) :
    ((⨅ e, G.ratio e : ℝ≥0) : ℝ) ^ (γ - β) * G.perronRoot β ≤ G.perronRoot γ := by
  cases isEmpty_or_nonempty ι
  · simp
  have hm : (0 : ℝ) < (⨅ e, G.ratio e : ℝ≥0) := G.iInf_ratio_pos
  refine (mul_le_mul_of_nonneg_left (G.perronRoot_le_iInf_ratio_rpow_mul h)
    (by positivity)).trans ?_
  rw [← mul_assoc, ← Real.rpow_add hm]
  simp

/-- The Perron root is a nonincreasing function of the exponent. -/
theorem antitone_perronRoot : Antitone G.perronRoot := fun β γ h ↦
  (G.perronRoot_le_maxRatio_rpow_mul h).trans <| mul_le_of_le_one_left (G.perronRoot_nonneg β) <|
    Real.rpow_le_one (by positivity) (mod_cast G.maxRatio_le_one) (sub_nonneg.2 h)

/-- The Perron root is a continuous function of the exponent. -/
theorem continuous_perronRoot : Continuous G.perronRoot := by
  cases isEmpty_or_nonempty ι
  · simpa [funext fun β ↦ G.perronRoot_of_isEmpty_edges (β := β)] using continuous_const
  have hm : (0 : ℝ) < (⨅ e, G.ratio e : ℝ≥0) := G.iInf_ratio_pos
  set m : ℝ := ((⨅ e, G.ratio e : ℝ≥0) : ℝ)
  refine continuous_iff_continuousAt.2 fun β ↦ ?_
  -- The value at `γ` lies between the value at `β` and its product with `m ^ (γ - β)`.
  have hg : Tendsto (fun γ ↦ m ^ (γ - β) * G.perronRoot β) (𝓝 β) (𝓝 (G.perronRoot β)) := by
    have : Continuous fun γ ↦ m ^ (γ - β) * G.perronRoot β :=
      ((Real.continuous_const_rpow hm.ne').comp (continuous_id.sub continuous_const)).mul_const _
    simpa using this.tendsto β
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hg.min (tendsto_const_nhds (x := G.perronRoot β)))
    (by simpa using hg.max (tendsto_const_nhds (x := G.perronRoot β)))
    (fun γ ↦ ?_) (fun γ ↦ ?_)
  · rcases le_total β γ with h | h
    · exact (min_le_left _ _).trans (G.iInf_ratio_rpow_mul_le_perronRoot h)
    · exact (min_le_right _ _).trans (G.antitone_perronRoot h)
  · rcases le_total β γ with h | h
    · exact (G.antitone_perronRoot h).trans (le_max_right _ _)
    · exact (G.perronRoot_le_iInf_ratio_rpow_mul h).trans (le_max_left _ _)

/-- The Perron root tends to `0` as the exponent tends to infinity. -/
theorem tendsto_perronRoot_atTop : Tendsto G.perronRoot atTop (𝓝 0) := by
  have h : Tendsto (fun β : ℝ ↦ (G.maxRatio : ℝ) ^ β * G.perronRoot 0) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_atTop_of_base_lt_one _
      (neg_one_lt_zero.trans_le G.maxRatio.coe_nonneg)
      (mod_cast G.maxRatio_lt_one)).mul_const (G.perronRoot 0)
  refine squeeze_zero' (.of_forall G.perronRoot_nonneg) ?_ h
  filter_upwards [eventually_ge_atTop 0] with β hβ
  simpa using G.perronRoot_le_maxRatio_rpow_mul hβ

/-- If the Perron root is positive at one exponent, then it is positive at every exponent. -/
theorem perronRoot_pos_iff_perronRoot_pos (β γ : ℝ) : 0 < G.perronRoot β ↔ 0 < G.perronRoot γ := by
  suffices H : ∀ β γ, 0 < G.perronRoot β → 0 < G.perronRoot γ from ⟨H β γ, H γ β⟩
  intro β γ h
  rcases le_total γ β with hγ | hγ
  · exact h.trans_le (G.antitone_perronRoot hγ)
  · cases isEmpty_or_nonempty ι
    · simp at h
    have hm : (0 : ℝ) < (⨅ e, G.ratio e : ℝ≥0) := G.iInf_ratio_pos
    exact (mul_pos (Real.rpow_pos_of_pos hm _) h).trans_le
      (G.iInf_ratio_rpow_mul_le_perronRoot hγ)

/-- The Perron root is strictly decreasing in the exponent exactly when it is positive at the
exponent `0`. Otherwise it is constantly `0`. -/
theorem strictAnti_perronRoot_iff : StrictAnti G.perronRoot ↔ 0 < G.perronRoot 0 := by
  refine ⟨fun h ↦ (G.perronRoot_nonneg 1).trans_lt (h one_pos), fun h β γ hβγ ↦ ?_⟩
  refine (G.perronRoot_le_maxRatio_rpow_mul hβγ.le).trans_lt <|
    mul_lt_of_lt_one_left ((G.perronRoot_pos_iff_perronRoot_pos 0 β).1 h) ?_
  exact Real.rpow_lt_one (by positivity) (mod_cast G.maxRatio_lt_one) (sub_pos.2 hβγ)

/-! ### The matrix of edge counts -/

variable {G} in
/-- If there is a nonempty set `S` of vertices such that every vertex of `S` is the source of an
edge with target in `S`, then the spectral radius of the matrix of edge counts is at least `1`. -/
theorem one_le_perronRoot_zero_of_forall_exists {S : Set V} (hS : S.Nonempty)
    (h : ∀ v ∈ S, ∃ e, G.src e = v ∧ G.tgt e ∈ S) : 1 ≤ G.perronRoot 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  have hnn : 0 ≤ S.indicator (1 : V → ℝ) := Set.indicator_nonneg fun _ _ ↦ zero_le_one
  refine le_perronRoot_of_smul_le_mulVec hnn (fun h₀ ↦ ?_) fun v ↦ ?_
  · simpa [hv₀] using congrFun h₀ v₀
  · rw [one_smul, weightMatrix_mulVec_apply]
    simp only [Real.rpow_zero, one_mul]
    by_cases hv : v ∈ S
    · obtain ⟨e, he, heS⟩ := h v hv
      calc S.indicator (1 : V → ℝ) v = S.indicator 1 (G.tgt e) := by simp [hv, heS]
        _ ≤ _ := single_le_sum (f := fun e ↦ S.indicator (1 : V → ℝ) (G.tgt e))
            (fun _ _ ↦ hnn _) (G.mem_outEdges.2 he)
    · rw [Set.indicator_of_notMem hv]
      exact sum_nonneg fun _ _ ↦ hnn _

variable {G} in
/-- If every vertex is the source of an edge, then the spectral radius of the matrix of edge counts
is at least `1`. -/
theorem one_le_perronRoot_zero [Nonempty V] (hsrc : Surjective G.src) : 1 ≤ G.perronRoot 0 :=
  one_le_perronRoot_zero_of_forall_exists Set.univ_nonempty fun v _ ↦
    have ⟨e, he⟩ := hsrc v
    ⟨e, he, Set.mem_univ _⟩

variable {G} in
/-- If every vertex is the source of exactly `d` edges, then the spectral radius of the matrix of
edge counts is `d`: the constant vector `1` is an eigenvector for `d`. -/
theorem perronRoot_zero_eq_of_forall_outDegree_eq [Nonempty V] {d : ℕ}
    (h : ∀ v, G.outDegree v = d) : G.perronRoot 0 = d :=
  perronRoot_eq_of_mulVec_eq_smul (x := 1) (fun _ ↦ one_pos) <| funext fun v ↦ by simp [h]

/-- The spectral radius of the matrix of edge counts is `0` or at least `1`. -/
theorem one_le_perronRoot_zero_iff : 1 ≤ G.perronRoot 0 ↔ 0 < G.perronRoot 0 := by
  refine ⟨one_pos.trans_le, fun h ↦ ?_⟩
  cases isEmpty_or_nonempty V
  · simp at h
  obtain ⟨x, -, hx₀, hGx⟩ := G.exists_mulVec_eq_perronRoot_smul 0
  -- Each vertex of the support of an eigenvector has an edge into the support.
  refine one_le_perronRoot_zero_of_forall_exists (support_nonempty_iff.2 hx₀) fun v hv ↦ ?_
  have hsum : (G.weightMatrix 0 *ᵥ x) v ≠ 0 := by
    rw [hGx]
    exact mul_ne_zero h.ne' hv
  rw [weightMatrix_mulVec_apply] at hsum
  obtain ⟨e, he, hxe⟩ := exists_ne_zero_of_sum_ne_zero hsum
  exact ⟨e, G.mem_outEdges.1 he, right_ne_zero_of_mul hxe⟩

/-! ### The exponent -/

/-- The Perron root is `1` at exactly one exponent if and only if it is positive at the exponent
`0`. -/
theorem existsUnique_perronRoot_eq_one_iff :
    (∃! s, G.perronRoot s = 1) ↔ 0 < G.perronRoot 0 := by
  refine ⟨fun ⟨s, hs, _⟩ ↦ (G.perronRoot_pos_iff_perronRoot_pos s 0).1 (hs ▸ one_pos), fun h ↦ ?_⟩
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge G.continuous_perronRoot
    (G.tendsto_perronRoot_atTop.eventually_le_const one_pos).exists
    ⟨0, G.one_le_perronRoot_zero_iff.2 h⟩
  exact ⟨s, hs, fun t ht ↦ (G.strictAnti_perronRoot_iff.2 h).injective (ht.trans hs.symm)⟩

section Source

variable [Nonempty V] {G} (hsrc : Surjective G.src)
include hsrc

/-- If every vertex is the source of an edge, then the Perron root is strictly decreasing in the
exponent (Mauldin and Williams 1988, Theorem 2, there for graphs with at most one edge from a vertex
to another and for cycles with product of ratios below `1`). -/
theorem strictAnti_perronRoot : StrictAnti G.perronRoot :=
  G.strictAnti_perronRoot_iff.2 (one_pos.trans_le (one_le_perronRoot_zero hsrc))

/-- If every vertex is the source of an edge, then there is exactly one exponent at which the
weighted incidence matrix has spectral radius `1` (Mauldin and Williams 1988, Theorem 2, there for
graphs with at most one edge from a vertex to another and for cycles with product of ratios below
`1`). -/
theorem existsUnique_perronRoot_eq_one : ∃! s, G.perronRoot s = 1 :=
  G.existsUnique_perronRoot_eq_one_iff.2 (one_pos.trans_le (one_le_perronRoot_zero hsrc))

end Source

variable {G}

/-- The exponent at which the Perron root is `1` is nonnegative. -/
theorem nonneg_of_perronRoot_eq_one (hs : G.perronRoot s = 1) : 0 ≤ s := by
  have h : 0 < G.perronRoot 0 := (G.perronRoot_pos_iff_perronRoot_pos s 0).1 (hs ▸ one_pos)
  exact (G.strictAnti_perronRoot_iff.2 h).le_iff_ge.1
    (hs.trans_le (G.one_le_perronRoot_zero_iff.2 h))

/-- The exponent at which the Perron root is `1` is `0` exactly when the matrix of edge counts has
spectral radius `1`. -/
theorem eq_zero_iff_perronRoot_zero_eq_one (hs : G.perronRoot s = 1) :
    s = 0 ↔ G.perronRoot 0 = 1 := by
  have h := G.strictAnti_perronRoot_iff.2 <|
    (G.perronRoot_pos_iff_perronRoot_pos s 0).1 (hs ▸ one_pos)
  rw [← h.injective.eq_iff, hs, eq_comm]

end TauCeti.GraphIFS
