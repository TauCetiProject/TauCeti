/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Plucker
public import TauCeti.Topology.Algebra.Plucker
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.Grassmannian.Graph

import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.Logic.Function.Update

/-!
# The continuous Plücker map of a finite Grassmannian

The Plücker point of an `r`-plane in `𝕜^N` lies in projective space with coordinates
indexed by the `r`-element subsets of `Fin N`. The fixed-rank map `pluckerMap` is
continuous for the frame-quotient topology and injective. Consequently the finite
real and complex Grassmannians are Hausdorff, including the empty and extreme-rank
cases. No compactness or choice of orthonormal frames is needed.

The algebraic input is `TauCeti.mk_plucker_eq_mk_plucker_iff`: proportional maximal
minors characterize equality of spans. The topology on the target is the native
projective quotient topology developed in `TauCeti.Topology.Algebra.Projectivization`.

In ordered graph charts, the graph frame gives homogeneous Plücker coordinates, and
ratios of its maximal minors recover the graph entries as in Buch,
*Notes on Grassmannians*, §1. The continuous construction follows Milnor–Stasheff,
*Characteristic Classes*, §5.
-/

public section

open Set Topology Function

namespace TauCeti.finiteGrassmannian

variable {𝕜 : Type*} [Field 𝕜] {r N : ℕ}

/-- The existing `Submodule.relativePluckerPoint`, transported to the projective
coordinate space indexed by `r` rather than by the subspace's dimension. -/
noncomputable def pluckerMap (V : finiteGrassmannian 𝕜 r N) :
    Projectivization 𝕜 (Set.powersetCard (Fin N) r → 𝕜) :=
  cast (congrArg (fun n ↦ Projectivization 𝕜 (Set.powersetCard (Fin N) n → 𝕜)) V.property)
    V.val.relativePluckerPoint

/-- The fixed-rank Plücker map is computed by the maximal minors of any basis. -/
theorem pluckerMap_eq_mk (V : finiteGrassmannian 𝕜 r N) (b : Module.Basis (Fin r) 𝕜 V.val) :
    pluckerMap V = Projectivization.mk 𝕜 (plucker fun i ↦ (b i : Fin N → 𝕜))
      ((plucker_ne_zero_iff _).2 b.linearIndependent_coe_basis) := by
  rcases V with ⟨V, hV⟩
  subst r
  exact Submodule.relativePluckerPoint_eq_mk b

/-- The Plücker map is computed by the maximal minors of any spanning frame. -/
@[simp]
theorem pluckerMap_frameSpan (f : finiteFullRankFrame 𝕜 r N) :
    pluckerMap (frameSpan f) =
      Projectivization.mk 𝕜 (plucker f.val) ((plucker_ne_zero_iff _).2 f.property) := by
  let b := Module.finBasisOfFinrankEq 𝕜 (frameSpan f).val (frameSpan f).property
  rw [pluckerMap_eq_mk _ b]
  apply (mk_plucker_eq_mk_plucker_iff b.linearIndependent_coe_basis f.property).2
  simpa only [coe_frameSpan] using
    (Submodule.span_range_subtype_eq_top_iff _ fun i ↦ (b i).property).1 b.span_eq

/-- The Plücker point determines the subspace. -/
theorem pluckerMap_injective :
    Function.Injective (pluckerMap (𝕜 := 𝕜) (r := r) (N := N)) := by
  intro V W h
  obtain ⟨f, rfl⟩ := frameSpan_surjective V
  obtain ⟨g, rfl⟩ := frameSpan_surjective W
  apply Subtype.ext
  simp only [coe_frameSpan]
  exact (mk_plucker_eq_mk_plucker_iff f.property g.property).1
      (by simpa only [pluckerMap_frameSpan] using h)

section Graph

variable {ι : Type*} {q : ℕ}

/-- The projective Plücker point of an ordered graph is represented by the maximal minors
of its reindexed graph frame, with the homogeneous coordinates relabelled by `d`. -/
theorem _root_.Equiv.reindex_pluckerMap_orderedGraph [TopologicalSpace 𝕜]
    (e : Fin (r + q) ≃ Fin N) (d : Set.powersetCard (Fin N) r ≃ ι) (A : Matrix (Fin r) (Fin q) 𝕜) :
    let v := plucker (fun i ↦ (graphFrame A).val i ∘ e.symm) ∘ d.symm
    ∃ hv : v ≠ 0, Projectivization.reindex 𝕜 d (pluckerMap (orderedGraph e A)) =
      Projectivization.mk 𝕜 v hv := by
  have hframe : ⇑(LinearEquiv.funCongrLeft 𝕜 𝕜 e.symm) ∘ (graphFrame A).val =
      fun i ↦ (graphFrame A).val i ∘ e.symm := by
    funext i j
    simp only [Function.comp_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  simp only [orderedGraph_eq_frameSpan, pluckerMap_frameSpan, Projectivization.reindex_mk,
    finiteFullRankFrame.coe_map, LinearEquiv.coe_toLinearMap, hframe]
  have hLI := (finiteFullRankFrame.map (LinearEquiv.funCongrLeft 𝕜 𝕜 e.symm).toLinearMap
    (LinearEquiv.injective _) (graphFrame A)).property
  rw [finiteFullRankFrame.coe_map, LinearEquiv.coe_toLinearMap, hframe] at hLI
  exact ⟨fun h ↦ (plucker_ne_zero_iff _).2 hLI (d.symm.surjective.injective_comp_right h),
    trivial⟩

private def pivotEmbedding (e : Fin (r + q) ≃ Fin N) : Fin r ↪ Fin N :=
  (Fin.castAddEmb q).trans e.toEmbedding

private def replacementEmbedding (e : Fin (r + q) ≃ Fin N) (i : Fin r) (j : Fin q) :
    Fin r ↪ Fin N where
  toFun := e ∘ Function.update (Fin.castAdd q) i (Fin.natAdd r j)
  inj' := by
    apply e.injective.comp
    exact Set.injOn_univ.mp (Set.injOn_update_of_injOn_diff
      (Fin.castAddEmb q).injective.injOn fun a _ _ ↦ Fin.castAdd_ne_natAdd a j)

private theorem submatrix_graphFrame_pivot (e : Fin (r + q) ≃ Fin N)
    (A : Matrix (Fin r) (Fin q) 𝕜) :
    (Matrix.of (fun k ↦ (graphFrame A).val k ∘ e.symm)).submatrix id
      (pivotEmbedding e) = 1 := by
  ext a b
  simp [pivotEmbedding, graphFrame_castAdd, Matrix.one_apply, Pi.single_apply, eq_comm]

private theorem det_submatrix_graphFrame_replacement (e : Fin (r + q) ≃ Fin N)
    (A : Matrix (Fin r) (Fin q) 𝕜) (i : Fin r) (j : Fin q) :
    ((Matrix.of (fun k ↦ (graphFrame A).val k ∘ e.symm)).submatrix id
        (replacementEmbedding e i j)).det = A i j := by
  have hcols : ⇑(replacementEmbedding e i j) =
      Function.update (pivotEmbedding e) i (e (Fin.natAdd r j)) :=
    Function.comp_update e (Fin.castAdd q) i (Fin.natAdd r j)
  rw [hcols, ← Matrix.updateCol_submatrix_eq_submatrix_update, submatrix_graphFrame_pivot,
    ← Matrix.cramer_apply, Matrix.cramer_one]
  simp only [one_apply_eq_self, Matrix.of_apply, Function.comp_apply, Equiv.symm_apply_apply,
    id_eq, graphFrame_natAdd]

/-- In an ordered graph chart, the pivot Plücker coordinate is nonzero, and each graph
entry is a signed ratio of a single-column replacement coordinate to the pivot coordinate.
The pivot, replacement indices and signs are independent of the graph matrix. -/
theorem _root_.Equiv.exists_plucker_graphFrame_reading (e : Fin (r + q) ≃ Fin N)
    (d : Set.powersetCard (Fin N) r ≃ ι) :
    ∃ (p : ι) (s : Fin r → Fin q → ι) (c : Fin r → Fin q → 𝕜),
      ∀ A : Matrix (Fin r) (Fin q) 𝕜,
        let v := plucker (fun i ↦ (graphFrame A).val i ∘ e.symm) ∘ d.symm
        v p ≠ 0 ∧ ∀ i j, c i j * (v (s i j) / v p) = A i j := by
  obtain ⟨σ, hσ⟩ := (pivotEmbedding e).exists_perm_forall_det_submatrix_eq_sign_mul_plucker (R := 𝕜)
  choose τ hτ using fun i j ↦
    (replacementEmbedding e i j).exists_perm_forall_det_submatrix_eq_sign_mul_plucker (R := 𝕜)
  refine ⟨d (Set.powersetCard.ofFinEmb r (Fin N) (pivotEmbedding e)),
    fun i j ↦ d (Set.powersetCard.ofFinEmb r (Fin N) (replacementEmbedding e i j)),
    fun i j ↦ (τ i j).sign * (σ.sign : 𝕜)⁻¹, fun A ↦ ?_⟩
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have h₀ := hσ (Matrix.of (fun k ↦ (graphFrame A).val k ∘ e.symm))
  rw [submatrix_graphFrame_pivot, Matrix.det_one, Matrix.row_of] at h₀
  refine ⟨right_ne_zero_of_mul_eq_one h₀.symm, fun i j ↦ ?_⟩
  rw [← det_submatrix_graphFrame_replacement e A i j, hτ i j]
  simp only [Matrix.row_of, div_eq_mul_inv]
  rw [mul_mul_mul_comm, ← mul_inv, ← h₀, inv_one, mul_one]

end Graph

variable [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]

/-- The fixed-rank Plücker map is continuous for the quotient topology on the
Grassmannian and the quotient topology on projective space. -/
@[fun_prop]
theorem continuous_pluckerMap :
    Continuous (pluckerMap (𝕜 := 𝕜) (r := r) (N := N)) := by
  apply isQuotientMap_frameSpan.continuous_iff.2
  simpa only [Function.comp_def, pluckerMap_frameSpan] using
    Projectivization.continuous_mk
      (continuous_plucker.comp (continuous_subtypeVal :
        Continuous fun f : finiteFullRankFrame 𝕜 r N ↦ f.val))
      (fun f ↦ (plucker_ne_zero_iff _).2 f.property)

/-- Finite Grassmannians over Hausdorff topological fields are Hausdorff.
In particular, this applies over the real and complex numbers. -/
instance [T2Space 𝕜] : T2Space (finiteGrassmannian 𝕜 r N) := by
  let : SeparatingDual 𝕜 (Set.powersetCard (Fin N) r → 𝕜) := ⟨fun x hx ↦ by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hx
    exact ⟨ContinuousLinearMap.proj s, hs⟩⟩
  exact T2Space.of_injective_continuous pluckerMap_injective continuous_pluckerMap

end TauCeti.finiteGrassmannian
