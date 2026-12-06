/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Geometry.Manifold.Boundary.Collar.Basic

/-!
# The corner stratification of the orthant

The orthant `ℝ≥0^ι = ι → ℝ≥0`, for a finite type `ι`, is the local model of a corner: near a
configuration broken `k` times, a compactified moduli space of Floer trajectories or of
pseudoholomorphic curves looks like a neighbourhood of `0` in `ℝ≥0^k` times a manifold, each
coordinate of `ℝ≥0^k` being a gluing parameter that vanishes on the corresponding broken stratum.
Its faces are indexed by the subsets `s ⊆ ι`: the face of `s` is the set of points whose
coordinates vanish off `s`, a copy of `ℝ≥0^s`, and a point lies in the relative interior of the
face of its set of positive coordinates. This file shows that this face stratification is
cell-like (Pardon, Example 6.1.4).

* **The half-line.** `ℝ≥0` is a topological manifold of dimension `1` with boundary `{0}`
  (`TauCeti.isManifoldBoundaryPair_univ_nnreal`), read as the half-space `EuclideanHalfSpace 1`
  (`TauCeti.euclideanHalfSpaceOneHomeomorphNNReal`).
* **The orthant.** `ℝ≥0^ι` is a topological manifold of dimension `#ι` whose boundary is the set of
  points with a vanishing coordinate (`TauCeti.isManifoldBoundaryPair_univ_pi_nnreal`). For
  `ι = Fin (m + 1)` this is the product of the half-line with `ℝ≥0^m`, splitting off the first
  coordinate, and products of manifolds with boundary are manifolds with boundary, their corners
  being smoothed into half-spaces (`TauCeti.IsManifoldBoundaryPair.prod`).
* **The stratification.** The stratum of a point `x` is the set `{i | 0 < x i}` of its positive
  coordinates (`TauCeti.orthantStratum`), ordered by inclusion. The closed stratum of `s` is the
  face `{x | x i = 0 for i ∉ s}` (`TauCeti.preimage_orthantStratum_Iic`), and the stratum of `x`
  lies strictly below `s` exactly when `x` lies on the face of `s` with a vanishing coordinate in
  `s` (`TauCeti.preimage_orthantStratum_Iio`).
* **Cell-likeness.** For finite `ι` the stratification is cell-like for the dimension `s ↦ #s`
  (`TauCeti.isCellLike_orthantStratum`): splitting the coordinates into those in `s` and the others
  identifies the face of `s` with `ℝ≥0^s × {0}`, and its points with a vanishing coordinate in `s`
  with the boundary of `ℝ≥0^s` times `{0}`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 6.1.2 and
  Example 6.1.4.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

/-! ### The orthant as a manifold with boundary -/

/-- **The half-line is a manifold with boundary.** `ℝ≥0` is a topological manifold of dimension `1`
with boundary the point `0`: it is the half-space `EuclideanHalfSpace 1`, through its only
coordinate (`TauCeti.euclideanHalfSpaceOneHomeomorphNNReal`), which carries `0` to the boundary
hyperplane. -/
theorem isManifoldBoundaryPair_univ_nnreal :
    IsManifoldBoundaryPair (univ : Set ℝ≥0) {0} 1 := by
  -- `ℝ≥0` is the one-dimensional half-space, through its only coordinate.
  refine isManifoldBoundaryPair_iff.2 ⟨subset_univ _, fun y _ ↦ Or.inr ⟨0, by norm_num,
    (Homeomorph.Set.univ ℝ≥0).toOpenPartialHomeomorph.trans
      euclideanHalfSpaceOneHomeomorphNNReal.symm.toOpenPartialHomeomorph, by simp,
    fun z _ ↦ by simp⟩⟩

/-- **The orthant is a manifold with boundary.** For a finite type `κ`, the orthant `κ → ℝ≥0` is a
topological manifold of dimension `#κ` whose boundary is the set of points with a vanishing
coordinate. -/
theorem isManifoldBoundaryPair_univ_pi_nnreal (κ : Type*) [Finite κ] :
    IsManifoldBoundaryPair (univ : Set (κ → ℝ≥0)) {x | ∃ i, x i = 0} (Nat.card κ) := by
  -- First `κ = Fin m`, by induction on `m`.
  have hfin (m : ℕ) :
      IsManifoldBoundaryPair (univ : Set (Fin m → ℝ≥0)) {x | ∃ i, x i = 0} m := by
    induction m with
    | zero =>
      -- `ℝ≥0^0` is a point, and no point has a vanishing coordinate.
      rw [univ_unique, show {x : Fin 0 → ℝ≥0 | ∃ i, x i = 0} = ∅ by simp]
      exact isManifoldBoundaryPair_singleton _
    | succ m ih =>
      -- Split off the first coordinate: `ℝ≥0^(m + 1) ≃ ℝ≥0 × ℝ≥0^m`.
      let φ : (Fin (m + 1) → ℝ≥0) ≃ₜ ℝ≥0 × (Fin m → ℝ≥0) :=
        { toFun x := (x 0, Fin.tail x)
          invFun p := Fin.cons p.1 p.2
          left_inv x := Fin.cons_self_tail x
          right_inv p := by simp
          continuous_toFun := (continuous_apply 0).prodMk continuous_id.finTail
          continuous_invFun := Continuous.finCons (A := fun _ ↦ ℝ≥0) continuous_fst continuous_snd }
      convert (isManifoldBoundaryPair_univ_nnreal.prod ih).preimage_homeomorph φ using 1
      · simp
      · ext x
        simp [φ, Fin.exists_fin_succ, Fin.tail]
      · push_cast
        ring
  -- Then any finite `κ`, through a bijection `κ ≃ Fin m`.
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  convert (hfin m).preimage_homeomorph (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ≥0) e.symm).symm
    using 1
  · simp
  · ext x
    simp only [mem_ofPred_eq, mem_preimage, Homeomorph.piCongrLeft_symm_apply]
    exact (e.symm.exists_congr fun _ ↦ Iff.rfl).symm
  · rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### The face stratification -/

variable {ι : Type*}

/-- The **corner stratum** of a point `x` of the orthant `ι → ℝ≥0`: the set `{i | 0 < x i}` of its
positive coordinates. Its closed stratum `x ↦ orthantStratum x ⊆ s` is the face of `s`, the set of
points whose coordinates vanish off `s` (`TauCeti.preimage_orthantStratum_Iic`), and `x` lies in the
relative interior of the face of `orthantStratum x`. -/
def orthantStratum (x : ι → ℝ≥0) : Set ι :=
  {i | 0 < x i}

@[simp]
theorem mem_orthantStratum {x : ι → ℝ≥0} {i : ι} : i ∈ orthantStratum x ↔ 0 < x i :=
  Iff.rfl

/-- The closed stratum of `s` is the face of `s`: the points whose coordinates vanish off `s`. -/
theorem preimage_orthantStratum_Iic (s : Set ι) :
    orthantStratum ⁻¹' Iic s = {x | ∀ i ∉ s, x i = 0} := by
  ext x
  simp only [mem_preimage, mem_Iic, subset_def, mem_orthantStratum, mem_ofPred_eq, pos_iff_ne_zero]
  exact forall_congr' fun _ ↦ not_imp_comm

/-- The open-boundary stratum of `s` is the part of the face of `s` with a vanishing coordinate in
`s`. -/
theorem preimage_orthantStratum_Iio (s : Set ι) :
    orthantStratum ⁻¹' Iio s = {x | (∀ i ∉ s, x i = 0) ∧ ∃ i ∈ s, x i = 0} := by
  ext x
  rw [mem_preimage, mem_Iio, lt_iff_le_not_ge, ← mem_Iic, ← mem_preimage,
    preimage_orthantStratum_Iic]
  simp [subset_def, pos_iff_ne_zero]

/-- **The face stratification of the orthant is cell-like** (Pardon, Example 6.1.4). For a finite
type `ι`, the stratification of the orthant `ι → ℝ≥0` by its sets of positive coordinates, ordered
by inclusion, is cell-like for the dimension `s ↦ #s`: the face of `s` is a topological manifold of
dimension `#s` whose boundary is the union of the faces of the proper subsets of `s`. -/
theorem isCellLike_orthantStratum [Finite ι] :
    IsCellLike (orthantStratum (ι := ι)) fun s ↦ (s.ncard : ℤ) := by
  refine isCellLike_iff.2 ⟨isStratification_iff.2 fun s ↦ ?_, isCellLikeOn_iff.2 fun s ↦ ?_⟩
  · have hface : {x : ι → ℝ≥0 | ∀ i ∉ s, x i = 0} = ⋂ i ∈ sᶜ, {x | x i = 0} := by
      ext
      simp
    rw [preimage_orthantStratum_Iic, hface]
    exact isClosed_biInter fun i _ ↦ isClosed_eq (continuous_apply i) continuous_const
  · classical
    rw [univ_inter, univ_inter, preimage_orthantStratum_Iic, preimage_orthantStratum_Iio]
    -- Splitting the coordinates into those in `s` and the others identifies the face of `s` with
    -- `ℝ≥0^s × {0}`.
    let φ := Homeomorph.piEquivPiSubtypeProd (· ∈ s) fun _ : ι ↦ ℝ≥0
    convert ((isManifoldBoundaryPair_univ_pi_nnreal {i // i ∈ s}).prod
      (isManifoldBoundaryPair_singleton (0 : {i // i ∉ s} → ℝ≥0))).preimage_homeomorph φ using 1
    · ext x
      simp [φ, funext_iff]
    · ext x
      simp [φ, funext_iff, and_comm]
    · simp [Nat.card_coe_set_eq]

end TauCeti
