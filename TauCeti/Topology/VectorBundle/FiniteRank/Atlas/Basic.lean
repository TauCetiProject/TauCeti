/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Basic
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.Constructions.SumProd

import TauCeti.Topology.FiberBundle.Sigma
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Small variable-rank vector-bundle atlases

`TauCeti.FiniteRankAtlas` assembles point-indexed Mathlib vector-bundle cores on the
clopen strata of a locally constant natural-number rank. Its data use only the base
universe (and the scalar universe), not the universe of any original bundle's fibres.
There is no bounded-rank or finite-cover hypothesis. `FiniteRankAtlas.stratumCore`
packages each clopen rank stratum's coordinate core as a `TauCeti.FiniteRankBundleCore`.

The reconstructed total space is a native `Bundle.TotalSpace`, with the topology of the
disjoint union of the core total spaces. Each core total space embeds openly, with image
exactly its rank stratum. Thus its existing Mathlib vector-bundle topology is retained,
rather than replaced by the product topology on coordinates.

`FiniteRankAtlas.chartBaseSet` exposes the open domain in `X` of the preferred stratum chart
at each base point. `FiniteRankAtlas.ofBundles` takes actual vector bundles on the rank strata,
in any fibre universe. `FiniteRankAtlas.reconstructionHomeomorph` compares the reconstruction
with their disjoint union, using `TauCeti.pointIndexedCoreHomeomorph` on each stratum. Its
forward and inverse formulas retain the continuous linear fibre identifications.
Over a point, `FiniteRankAtlas.fiberHomeomorphTotalSpace` identifies the only fibre with the
reconstructed total space.
-/

public section

open Bundle Topology

namespace TauCeti

universe u v w

variable (𝕜 : Type v) [NontriviallyNormedField 𝕜] (X : Type u) [TopologicalSpace X]

/-- A variable finite-rank bundle atlas, with charts indexed by the points of each
clopen rank stratum. All stored coordinate data are independent of the fibre universe. -/
structure FiniteRankAtlas where
  /-- The locally constant, not necessarily bounded, rank. -/
  rank : LocallyConstant X ℕ
  /-- The actual coordinate bundle core on each rank stratum. -/
  charts (n : ℕ) : VectorBundleCore 𝕜 {x : X // rank x = n} (Fin n → 𝕜)
    {x : X // rank x = n}
  /-- Each point labels its own preferred chart. -/
  indexAt_eq (n : ℕ) (x : {x : X // rank x = n}) : (charts n).indexAt x = x

namespace FiniteRankAtlas

variable {𝕜 X} (A : FiniteRankAtlas 𝕜 X)

/-- The finite coordinate fibre of the reconstructed variable-rank bundle.
This is an abbreviation so the standard topological-module instances are available. -/
abbrev Fiber (x : X) := Fin (A.rank x) → 𝕜

/-- Package the point-indexed coordinate core on the rank-`n` clopen stratum of `A` as a
`FiniteRankBundleCore`. -/
-- Reduce the rank also during implicit-argument matching of coordinate-map simp lemmas.
@[expose, implicit_reducible]
def stratumCore (n : ℕ) : FiniteRankBundleCore 𝕜 {x : X // A.rank x = n} where
  rank := n
  core := A.charts n
  indexAt_eq := A.indexAt_eq n

/-- Rank of `A.stratumCore n`. -/
@[simp]
theorem rank_stratumCore (n : ℕ) : (A.stratumCore n).rank = n := (rfl)

/-- Underlying `VectorBundleCore` of `A.stratumCore n`. -/
@[simp]
theorem core_stratumCore (n : ℕ) : (A.stratumCore n).core = A.charts n := (rfl)

/-- The disjoint union of the native core total spaces. -/
abbrev GluedTotalSpace := Σ n : ℕ, (A.charts n).TotalSpace

/-- The projection of the disjoint union to the original base. -/
def gluedProj (p : A.GluedTotalSpace) : X := p.2.proj.val

@[simp] theorem gluedProj_mk (n : ℕ) (p : (A.charts n).TotalSpace) :
    A.gluedProj ⟨n, p⟩ = p.proj.val := (rfl)

/-- The glued projection is continuous, since each stratum projection is continuous. -/
@[continuity, fun_prop] theorem continuous_gluedProj : Continuous A.gluedProj :=
  continuous_sigma fun n => continuous_subtypeVal.comp (A.charts n).continuous_proj

/-- The glued projection is open: the rank strata are open in the base. -/
theorem isOpenMap_gluedProj : IsOpenMap A.gluedProj := by
  apply isOpenMap_sigma.2
  intro n
  exact ((A.rank.isLocallyConstant.isOpen_fiber n).isOpenEmbedding_subtypeVal.isOpenMap).comp
    (A.charts n).isOpenMap_proj

/-- Reindex the disjoint union as a native total space over the original base.
The cast uses the stratum equation to identify its coordinate index with the rank at `x`. -/
private def totalSpaceEquiv : A.GluedTotalSpace ≃ TotalSpace Unit A.Fiber where
  toFun p := ⟨p.2.proj.val, fun i => p.2.snd (Fin.cast p.2.proj.property i)⟩
  invFun p := ⟨A.rank p.proj, ⟨⟨p.proj, rfl⟩, p.snd⟩⟩
  left_inv p := by
    rcases p with ⟨n, ⟨⟨x, hx⟩, v⟩⟩
    cases hx
    rfl
  right_inv p := by
    cases p
    rfl

/-- The reconstructed topology is the disjoint-union topology of the native bundle
cores, transported to the total space over `X`. -/
instance : TopologicalSpace (TotalSpace Unit A.Fiber) :=
  TopologicalSpace.induced (fun p : TotalSpace Unit A.Fiber =>
    (⟨A.rank p.proj, ⟨⟨p.proj, rfl⟩, p.snd⟩⟩ : A.GluedTotalSpace)) inferInstance

/-- Reindexing the core total spaces gives the reconstructed bundle topology. -/
def totalSpaceHomeomorph : A.GluedTotalSpace ≃ₜ TotalSpace Unit A.Fiber :=
  (A.totalSpaceEquiv.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm

@[simp] theorem totalSpaceHomeomorph_apply (p : A.GluedTotalSpace) :
    A.totalSpaceHomeomorph p =
      ⟨p.2.proj.val, fun i => p.2.snd (Fin.cast p.2.proj.property i)⟩ := (rfl)

@[simp] theorem totalSpaceHomeomorph_symm_apply (p : TotalSpace Unit A.Fiber) :
    A.totalSpaceHomeomorph.symm p = ⟨A.rank p.proj, ⟨⟨p.proj, rfl⟩, p.snd⟩⟩ := (rfl)

/-- The reconstructed total-space projection is continuous. -/
@[continuity, fun_prop] theorem continuous_proj :
    Continuous (TotalSpace.proj : TotalSpace Unit A.Fiber → X) :=
  A.continuous_gluedProj.comp A.totalSpaceHomeomorph.symm.continuous

/-- The reconstructed total-space projection is open. -/
theorem isOpenMap_proj : IsOpenMap (TotalSpace.proj : TotalSpace Unit A.Fiber → X) :=
  A.isOpenMap_gluedProj.comp A.totalSpaceHomeomorph.symm.isOpenMap

/-- Each native core total space is an open subspace of the reconstruction. -/
theorem isOpenEmbedding_stratum (n : ℕ) :
    IsOpenEmbedding (fun p : (A.charts n).TotalSpace => A.totalSpaceHomeomorph ⟨n, p⟩) :=
  A.totalSpaceHomeomorph.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk

/-- The image of the `n`th core total space is exactly the rank-`n` part of the
reconstructed total space. -/
theorem range_stratum (n : ℕ) :
    Set.range (fun p : (A.charts n).TotalSpace => A.totalSpaceHomeomorph ⟨n, p⟩) =
      {p : TotalSpace Unit A.Fiber | A.rank p.proj = n} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact q.proj.property
  · intro hp
    cases p with
    | mk x v =>
      cases hp
      exact ⟨⟨⟨x, rfl⟩, v⟩, rfl⟩

/-- Including a single fibre into the reconstructed total space of a variable-rank atlas is
inducing. -/
theorem isInducing_mk (x : X) :
    IsInducing (fun v : A.Fiber x ↦ (⟨x, v⟩ : TotalSpace Unit A.Fiber)) :=
  FiberBundle.isInducing_of_comp_eq_sigmaMk_totalSpaceMk (A.rank x) ⟨x, rfl⟩
    A.totalSpaceHomeomorph.symm.isInducing fun v ↦ A.totalSpaceHomeomorph_symm_apply ⟨x, v⟩

/-- Over a point, the only fibre of a variable-rank atlas is homeomorphic to the reconstructed
total space, by the fibre inclusion. -/
def fiberHomeomorphTotalSpace (A : FiniteRankAtlas 𝕜 PUnit.{u + 1}) :
    A.Fiber PUnit.unit ≃ₜ TotalSpace Unit A.Fiber :=
  Equiv.toHomeomorphOfIsInducing
    { toFun v := ⟨PUnit.unit, v⟩
      invFun p := p.snd
      left_inv _ := rfl
      right_inv _ := rfl }
    (A.isInducing_mk PUnit.unit)

@[simp]
theorem fiberHomeomorphTotalSpace_apply (A : FiniteRankAtlas 𝕜 PUnit.{u + 1})
    (v : A.Fiber PUnit.unit) : A.fiberHomeomorphTotalSpace v = ⟨PUnit.unit, v⟩ := (rfl)

@[simp]
theorem fiberHomeomorphTotalSpace_symm_apply (A : FiniteRankAtlas 𝕜 PUnit.{u + 1})
    (p : TotalSpace Unit A.Fiber) : A.fiberHomeomorphTotalSpace.symm p = p.snd := (rfl)

section Continuity

variable {Y : Type*} [TopologicalSpace Y] {b : Y → X}

/-- A map into a reconstructed total space is continuous exactly when its restrictions
to the rank strata, read in the native core total spaces, are continuous. -/
theorem continuous_mk_iff_rankStrata (hb : Continuous b) (s : ∀ y, A.Fiber (b y)) :
    Continuous (fun y => (⟨b y, s y⟩ : TotalSpace Unit A.Fiber)) ↔
      ∀ n : ℕ, Continuous (fun y : {y : Y // A.rank (b y) = n} =>
        (⟨⟨b y, y.property⟩, fun i => s y (Fin.cast y.property.symm i)⟩ :
          (A.charts n).TotalSpace)) := by
  rw [A.totalSpaceHomeomorph.symm.isInducing.continuous_iff]
  exact (A.rank.isLocallyConstant.comp_continuous hb).continuous_iff_of_eq_sigmaMk _
    fun n ⟨y, hy⟩ ↦ by cases hy; simp

/-- The zero section of a variable-rank atlas is continuous. -/
@[fun_prop]
theorem continuous_zeroSection :
    Continuous (fun x => (⟨x, 0⟩ : TotalSpace Unit A.Fiber)) := by
  apply (A.continuous_mk_iff_rankStrata continuous_id _).2
  intro n
  exact (Bundle.Trivialization.continuous_zeroSection 𝕜
    (F := Fin n → 𝕜) (E := (A.charts n).Fiber)).congr (fun _ => rfl)

end Continuity

section ChartBaseSet

/-- The open domain in `X` of the preferred chart of `A` centred at `z`, lying inside the clopen
stratum `{x : X | A.rank x = A.rank z}`. -/
def chartBaseSet (z : X) : Set X :=
  Subtype.val '' (A.charts (A.rank z)).baseSet ⟨z, rfl⟩

theorem chartBaseSet_def (z : X) :
    A.chartBaseSet z = Subtype.val '' (A.charts (A.rank z)).baseSet ⟨z, rfl⟩ := (rfl)

variable {A} in
/-- Membership in `A.chartBaseSet z` means matching rank with `z` and membership in the stratum
chart at `z`. -/
theorem mem_chartBaseSet_iff {z x : X} :
    x ∈ A.chartBaseSet z ↔
      ∃ hx : A.rank x = A.rank z, ⟨x, hx⟩ ∈ (A.charts (A.rank z)).baseSet ⟨z, rfl⟩ := by
  constructor
  · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
    exact ⟨hy, hmem⟩
  · rintro ⟨hx, hmem⟩
    exact ⟨⟨x, hx⟩, hmem, rfl⟩

variable {A} in
/-- Every point in the preferred chart centred at `z` has the same rank as `z`. -/
theorem rank_eq_of_mem_chartBaseSet {z x : X} (hx : x ∈ A.chartBaseSet z) :
    A.rank x = A.rank z :=
  (mem_chartBaseSet_iff.1 hx).1

/-- Each preferred chart domain `A.chartBaseSet z` is open in the base `X`. -/
theorem isOpen_chartBaseSet (z : X) : IsOpen (A.chartBaseSet z) :=
  (A.rank.isLocallyConstant.isOpen_fiber (A.rank z)).isOpenEmbedding_subtypeVal.isOpenMap _
    ((A.charts (A.rank z)).isOpen_baseSet ⟨z, rfl⟩)

/-- Every base point belongs to the domain of its own preferred chart. -/
@[simp] theorem mem_chartBaseSet_self (z : X) : z ∈ A.chartBaseSet z :=
  mem_chartBaseSet_iff.2
    ⟨rfl, by simpa only [A.indexAt_eq] using (A.charts (A.rank z)).mem_baseSet_at ⟨z, rfl⟩⟩

/-- On the rank-`m` stratum, the domain of the chart at `z` is the preimage of `A.chartBaseSet z.1`
under `Subtype.val`. -/
theorem baseSet_charts {m : ℕ} (z : {x : X // A.rank x = m}) :
    (A.charts m).baseSet z = Subtype.val ⁻¹' A.chartBaseSet z.val := by
  rcases z with ⟨z, rfl⟩
  ext ⟨x, hx⟩
  simp [mem_chartBaseSet_iff, hx]

variable {A} in
/-- A point of the rank-`m` stratum belongs to the stratum chart at `z` if and only if its
underlying point in `X` belongs to `A.chartBaseSet z.1`. -/
theorem mem_baseSet_charts_iff {m : ℕ} {z x : {x : X // A.rank x = m}} :
    x ∈ (A.charts m).baseSet z ↔ x.val ∈ A.chartBaseSet z.val := by
  rw [A.baseSet_charts z, Set.mem_preimage]

end ChartBaseSet

section Reconstruction

variable (𝕜) (r : LocallyConstant X ℕ)
  (E : ∀ n : ℕ, {x : X // r x = n} → Type w)
  [∀ n x, AddCommMonoid (E n x)] [∀ n x, Module 𝕜 (E n x)]
  [∀ n x, TopologicalSpace (E n x)]
  [∀ n, TopologicalSpace (TotalSpace (Fin n → 𝕜) (E n))]
  [∀ n, FiberBundle (Fin n → 𝕜) (E n)]
  [∀ n, VectorBundle 𝕜 (Fin n → 𝕜) (E n)]

/-- Encode actual bundles on the clopen rank strata by small point-indexed cores.
The original fibre universe does not appear in the resulting atlas type. -/
-- Expose the rank projection to identify the reconstructed dependent coordinate fibres.
@[expose] noncomputable def ofBundles : FiniteRankAtlas 𝕜 X where
  rank := r
  charts n := pointIndexedCore 𝕜 (Fin n → 𝕜) (E n)
  indexAt_eq n := pointIndexedCore_indexAt 𝕜 (Fin n → 𝕜) (E n)

@[simp] theorem rank_ofBundles : (ofBundles 𝕜 r E).rank = r := (rfl)

@[simp] theorem charts_ofBundles (n : ℕ) :
    (ofBundles 𝕜 r E).charts n = pointIndexedCore 𝕜 (Fin n → 𝕜) (E n) := (rfl)

/-- The preferred chart domain of `ofBundles 𝕜 r E` at `z` is the image in `X` of the preferred
stratum trivialization domain at `z`. -/
@[simp] theorem chartBaseSet_ofBundles (z : X) :
    (ofBundles 𝕜 r E).chartBaseSet z =
      Subtype.val '' (trivializationAt (Fin (r z) → 𝕜) (E (r z)) ⟨z, rfl⟩).baseSet := by
  rw [chartBaseSet_def]
  dsimp only [ofBundles]
  rw [VectorBundleCore.baseSet_at, pointIndexedCore_localTriv_baseSet]

private noncomputable def gluedReconstructionHomeomorph :
    (ofBundles 𝕜 r E).GluedTotalSpace ≃ₜ Σ n : ℕ, TotalSpace (Fin n → 𝕜) (E n) :=
  Homeomorph.sigmaCongrRight fun n => pointIndexedCoreHomeomorph 𝕜 (Fin n → 𝕜) (E n)

/-- The reconstructed atlas is homeomorphic, over the base, to the disjoint union
of the original bundles. The fibre maps are the preferred-chart continuous linear
equivalences `pointIndexedCoreFiberEquiv`. -/
noncomputable def reconstructionHomeomorph :
    TotalSpace Unit (ofBundles 𝕜 r E).Fiber ≃ₜ Σ n : ℕ, TotalSpace (Fin n → 𝕜) (E n) :=
  (ofBundles 𝕜 r E).totalSpaceHomeomorph.symm.trans (gluedReconstructionHomeomorph 𝕜 r E)

/-- On a rank stratum reconstruction is the original preferred-chart fibre equivalence. -/
@[simp] theorem reconstructionHomeomorph_apply (p : TotalSpace Unit (ofBundles 𝕜 r E).Fiber) :
    reconstructionHomeomorph 𝕜 r E p =
      ⟨r p.proj, ⟨⟨p.proj, rfl⟩,
        pointIndexedCoreFiberEquiv 𝕜 (Fin (r p.proj) → 𝕜) (E (r p.proj)) ⟨p.proj, rfl⟩ p.snd⟩⟩ := by
  simp only [reconstructionHomeomorph, Homeomorph.trans_apply, totalSpaceHomeomorph_symm_apply,
    gluedReconstructionHomeomorph]
  -- `gluedReconstructionHomeomorph` has domain `(ofBundles 𝕜 r E).GluedTotalSpace` with
  -- `charts` = `pointIndexedCore`; align the domain type so `Homeomorph.sigmaCongrRight_apply`
  -- matches at reducible transparency.
  change (Homeomorph.sigmaCongrRight fun n => pointIndexedCoreHomeomorph 𝕜 (Fin n → 𝕜) (E n))
    ⟨r p.proj, ⟨⟨p.proj, rfl⟩, p.snd⟩⟩ = _
  rw [Homeomorph.sigmaCongrRight_apply, pointIndexedCoreHomeomorph_apply]

/-- The inverse comparison is the inverse preferred-chart fibre equivalence, followed
by the canonical inclusion of that stratum into the reconstructed total space. -/
@[simp] theorem reconstructionHomeomorph_symm_apply
    (p : Σ n : ℕ, TotalSpace (Fin n → 𝕜) (E n)) :
    (reconstructionHomeomorph 𝕜 r E).symm p =
      (ofBundles 𝕜 r E).totalSpaceHomeomorph
        ⟨p.1, ⟨p.2.proj,
          (pointIndexedCoreFiberEquiv 𝕜 (Fin p.1 → 𝕜) (E p.1) p.2.proj).symm p.2.snd⟩⟩ := by
  simp only [reconstructionHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    gluedReconstructionHomeomorph]
  refine congrArg (ofBundles 𝕜 r E).totalSpaceHomeomorph ?_
  -- Align the codomain `(ofBundles 𝕜 r E).GluedTotalSpace` with
  -- `Σ n, (pointIndexedCore ...).TotalSpace` so `Homeomorph.sigmaCongrRight_symm` matches.
  change (Homeomorph.sigmaCongrRight fun n =>
    pointIndexedCoreHomeomorph 𝕜 (Fin n → 𝕜) (E n)).symm p = _
  rw [Homeomorph.sigmaCongrRight_symm, Homeomorph.sigmaCongrRight_apply,
    pointIndexedCoreHomeomorph_symm_apply]
  -- `Sigma.mk` on `(ofBundles 𝕜 r E).GluedTotalSpace` identifies `(pointIndexedCore ...).Fiber`
  -- with `(ofBundles 𝕜 r E).charts p.1 |>.Fiber`.
  rfl

/-- The reconstruction comparison covers the identity map on the original base. -/
@[simp] theorem proj_reconstructionHomeomorph
    (p : TotalSpace Unit (ofBundles 𝕜 r E).Fiber) :
    (reconstructionHomeomorph 𝕜 r E p).2.proj.val = p.proj := by
  rw [reconstructionHomeomorph_apply]

end Reconstruction
end FiniteRankAtlas
end TauCeti
