/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Hom
public import TauCeti.Topology.VectorBundle.Projectivization.Basic
public import TauCeti.Topology.VectorBundle.Subbundle

/-!
# The tautological line bundle of a projective bundle

Let `E → B` be a vector bundle over `𝕜 = ℝ` or `ℂ` with fibre inner products, and let
`P(E) = TauCeti.ProjectiveBundle 𝕜 F E V` be its projectivization, with projection
`π : P(E) → B` (`TauCeti.ProjectiveBundle.proj`). A point `y` of `P(E)` is a line of the fibre
`E (π y)`, its tautological line `TauCeti.ProjectiveBundle.tautologicalLine y`. These lines are
subspaces of the fibres of the pullback `π^* E`, and this file shows that they form a line
subbundle `H ⊆ π^* E`, the **tautological line bundle** of `P(E)`: a topological vector bundle of
rank one over `P(E)` (`TauCeti.ProjectiveBundle.TautologicalBundle`), whose total space carries
the topology of a subspace of the total space of `π^* E`.

The tautological line has continuous local frames
(`TauCeti.ProjectiveBundle.hasLocalSubbundleFrames_pullbackTautologicalLine`). Over the base set
of the preferred trivialization of `E` at `b`, the chart of `P(E)` at `b` reads a point `y` as a
line `ℓ y` of `V`, and the tautological line of `y` is the image of `ℓ y` under the Gram–Schmidt
frame `φ_{π y} : V ≃ E (π y)` of that chart
(`TauCeti.ProjectiveBundle.fiberHomeomorph_eq_mapProjectivization_trivializationAt_snd`). Fix a
point `y₀` and a nonzero vector `v₀` of `ℓ y₀`. Where `⟪v₀, ·⟫` does not vanish on `ℓ y`, the
vector of `ℓ y` on which it takes the value `1` (`Projectivization.normalizedRep`) depends
continuously on `y`, and its image under `φ_{π y}` is a nowhere-vanishing continuous section of
the tautological line near `y₀`
(`TauCeti.ProjectiveBundle.isSubbundleFrameOn_pullbackTautologicalLine`).
By the local frame criterion for subbundles (`TauCeti.HasLocalSubbundleFrames.vectorBundle`)
these frames make the tautological lines a vector bundle with model fibre `Fin 1 → 𝕜`.

The tautological line bundle is the line bundle whose characteristic classes generate the
cohomology of a projective bundle over that of its base (the Leray–Hirsch theorem); the
Stiefel–Whitney and Chern classes of `E` are defined from the relation that the first class
`a` of `H` satisfies.

For a line bundle `E` the tautological line of every point `y` of `P(E)` is the whole fibre
`E (π y)`, so the inclusion of `H` is a fibrewise isomorphism with `π^* E`
(`TauCeti.ProjectiveBundle.tautologicalBundleEquivOfFinrankEqOne`).

## Main definitions

* `TauCeti.ProjectiveBundle.proj`: the projection of `P(E)` as a continuous map.
* `TauCeti.ProjectiveBundle.TautologicalBundle`: the tautological line bundle of `P(E)`, a
  topological vector bundle with model fibre `Fin 1 → 𝕜`.
* `TauCeti.ProjectiveBundle.tautologicalBundleEquivOfFinrankEqOne`: for a line bundle `E`, the
  isomorphism of the tautological line of a point `y` with the fibre of `E` over `π y`.

## Main results

* `TauCeti.ProjectiveBundle.isSubbundleFrameOn_pullbackTautologicalLine`: the explicit continuous
  local frame of the tautological line near a point.
* `TauCeti.ProjectiveBundle.hasLocalSubbundleFrames_pullbackTautologicalLine`: the tautological
  lines have continuous local frames of size one.
* `TauCeti.ProjectiveBundle.continuous_tautologicalBundle_inclusion`: the inclusion of the
  tautological line bundle into `E` is continuous.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), §5 (the canonical line bundle) and §14.
* A. Hatcher, *Vector Bundles and K-Theory*, §3.1 (the projectivization of a vector bundle and its
  canonical line bundle).
-/

public section

open Set Topology Bundle Module
open scoped LinearAlgebra.Projectivization InnerProductSpace

namespace TauCeti

namespace ProjectiveBundle

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [TopologicalSpace B] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [FiniteDimensional 𝕜 V] [hV : Fact (finrank 𝕜 V = finrank 𝕜 F)]

variable (𝕜 F E V) in
/-- The projection `π : P(E) → B` of the projectivization, as a continuous map. The tautological
line of a point `y` of `P(E)` is a subspace of the fibre of the pullback `π^* E` over `y`, the
fibre `E y.proj`; its body is exposed so that this identification of fibres is definitional. -/
@[expose] def proj : C(TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V), B) :=
  ⟨TotalSpace.proj, FiberBundle.continuous_proj (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)⟩

@[simp]
theorem coe_proj : ⇑(proj 𝕜 F E V) = TotalSpace.proj :=
  (rfl)

variable (𝕜 F E V) in
/-- The tautological line of a point `y` of `P(E)` (`TauCeti.ProjectiveBundle.tautologicalLine`),
read as a subspace of the fibre of the pullback `π^* E` over `y`. That fibre is `E y.proj`, and
this is the same subspace (`TauCeti.ProjectiveBundle.mem_pullbackTautologicalLine_iff`); the
subbundle API takes families of subspaces of the fibres of a bundle over `P(E)`, here `π^* E`. -/
noncomputable def pullbackTautologicalLine (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    Submodule 𝕜 (((proj 𝕜 F E V : _ → B) *ᵖ E) y) :=
  tautologicalLine y

@[simp]
theorem mem_pullbackTautologicalLine_iff {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)}
    {v : E y.proj} : v ∈ pullbackTautologicalLine 𝕜 F E V y ↔ v ∈ tautologicalLine y :=
  Iff.rfl

/-! ### Local frames of the tautological line -/

variable (F E) in
/-- **The local frame of the tautological line** at `b` normalized by a vector `v₀` of `V`: the
image, under the Gram–Schmidt frame of the chart of `P(E)` at `b`, of the vector of the
coordinate line of `y` in that chart on which `⟪v₀, ·⟫` takes the value `1`. -/
noncomputable def tautologicalFrame (b : B) (v₀ : V)
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) : E y.proj :=
  OrthonormalFrameBundle.chartFrame F (𝕜 := 𝕜) (E := E) (V := V) b y.proj
    (Projectivization.normalizedRep (innerₛₗ 𝕜 v₀)
      (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b y).2)

theorem tautologicalFrame_def (b : B) (v₀ : V)
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    tautologicalFrame F E b v₀ y =
      OrthonormalFrameBundle.chartFrame F (𝕜 := 𝕜) (E := E) (V := V) b y.proj
        (Projectivization.normalizedRep (innerₛₗ 𝕜 v₀)
          (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b y).2) :=
  (rfl)

variable (𝕜 F E V) in
/-- The domain of the local frame `TauCeti.ProjectiveBundle.tautologicalFrame F E b v₀`: the
points over the base set of the chart at `b` whose coordinate line in that chart is not
orthogonal to `v₀`. -/
noncomputable def tautologicalFrameDomain (b : B) (v₀ : V) :
    Set (TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :=
  TotalSpace.proj ⁻¹' (trivializationAt F E b).baseSet ∩
    (fun y ↦ (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b y).2) ⁻¹'
      Projectivization.linearProjectionDomain (innerₛₗ 𝕜 v₀)

theorem mem_tautologicalFrameDomain_iff {b : B} {v₀ : V}
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)} :
    y ∈ tautologicalFrameDomain 𝕜 F E V b v₀ ↔ y.proj ∈ (trivializationAt F E b).baseSet ∧
      ⟪v₀, (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b y).2.rep⟫_𝕜 ≠ 0 := by
  rw [tautologicalFrameDomain, mem_inter_iff, mem_preimage, mem_preimage,
    Projectivization.mem_linearProjectionDomain_iff, innerₛₗ_apply_apply]

/-- The domain of the local frame is open. -/
theorem isOpen_tautologicalFrameDomain (b : B) (v₀ : V) :
    IsOpen (tautologicalFrameDomain 𝕜 F E V b v₀) := by
  set eP := trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b
  have hsource : eP.source = TotalSpace.proj ⁻¹' (trivializationAt F E b).baseSet := by
    rw [eP.source_eq, baseSet_trivializationAt]
  have hc : ContinuousOn (fun y ↦ (eP y).2) eP.source :=
    continuous_snd.comp_continuousOn eP.continuousOn
  rw [hsource] at hc
  exact hc.isOpen_inter_preimage
    ((trivializationAt F E b).open_baseSet.preimage (FiberBundle.continuous_proj _ _))
    (Projectivization.isOpen_linearProjectionDomain (innerSL 𝕜 v₀).continuous)

/-- A point `y₀` of `P(E)` lies in the domain of the local frame at `π y₀` normalized by the
chosen representative of its coordinate line in the chart at `π y₀`. -/
theorem mem_tautologicalFrameDomain_self (y₀ : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    y₀ ∈ tautologicalFrameDomain 𝕜 F E V y₀.proj
      (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) y₀.proj y₀).2.rep := by
  rw [mem_tautologicalFrameDomain_iff]
  exact ⟨mem_baseSet_trivializationAt F E y₀.proj,
    inner_self_ne_zero.2 (Projectivization.rep_ne_zero _)⟩

/-- On its domain, the local frame lies on the tautological line. -/
theorem tautologicalFrame_mem_tautologicalLine {b : B} {v₀ : V}
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)}
    (hy : y.proj ∈ (trivializationAt F E b).baseSet) :
    tautologicalFrame F E b v₀ y ∈ tautologicalLine y := by
  rw [tautologicalLine_eq_map_trivializationAt_snd hy]
  exact Submodule.mem_map_of_mem (Projectivization.normalizedRep_mem_submodule _ _)

/-- On its domain, `⟪v₀, ·⟫` takes the value `1` on the local frame read back in the chart
frame: the normalization that defines the frame. -/
theorem inner_chartFrame_symm_tautologicalFrame {b : B} {v₀ : V}
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)}
    (hy : y ∈ tautologicalFrameDomain 𝕜 F E V b v₀) :
    ⟪v₀, (OrthonormalFrameBundle.chartFrame F (𝕜 := 𝕜) (E := E) (V := V) b y.proj).symm
      (tautologicalFrame F E b v₀ y)⟫_𝕜 = 1 := by
  rw [tautologicalFrame_def, LinearIsometryEquiv.symm_apply_apply, ← innerₛₗ_apply_apply,
    Projectivization.apply_normalizedRep hy.2]

/-- On its domain, the local frame does not vanish. -/
theorem tautologicalFrame_ne_zero {b : B} {v₀ : V}
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)}
    (hy : y ∈ tautologicalFrameDomain 𝕜 F E V b v₀) : tautologicalFrame F E b v₀ y ≠ 0 := by
  rw [tautologicalFrame, map_ne_zero_iff _ (LinearIsometryEquiv.injective _)]
  exact Projectivization.normalizedRep_ne_zero hy.2

/-- On its domain, the local frame spans the tautological line. -/
theorem span_singleton_tautologicalFrame {b : B} {v₀ : V}
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)}
    (hy : y ∈ tautologicalFrameDomain 𝕜 F E V b v₀) :
    𝕜 ∙ tautologicalFrame F E b v₀ y = tautologicalLine y := by
  rw [tautologicalLine_eq_map_trivializationAt_snd hy.1,
    ← Projectivization.span_singleton_normalizedRep hy.2, Submodule.map_span, image_singleton,
    LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, tautologicalFrame_def]

/-- The local frame is continuous on its domain, as a section of `E` along the projection. -/
theorem continuousOn_tautologicalFrame (b : B) (v₀ : V) :
    ContinuousOn (fun y ↦ (⟨y.proj, tautologicalFrame F E b v₀ y⟩ : TotalSpace F E))
      (tautologicalFrameDomain 𝕜 F E V b v₀) := by
  set e := trivializationAt F E b
  set T := fun x : B ↦ (e.continuousLinearMapAt 𝕜 x).comp
    ((OrthonormalFrameBundle.chartFrame F (𝕜 := 𝕜) (E := E) (V := V) b x).toContinuousLinearEquiv :
      V →L[𝕜] E x)
  -- Read in the trivialization `e`, the frame is the chart-frame operator `T` applied to the
  -- normalized representative of the chart line; both depend continuously on the point.
  have hT : ContinuousOn T e.baseSet := by
    simpa only [inter_self] using e.continuousOn_continuousLinearMapAt_comp_orthonormalFrameAt
      (Module.finBasisOfFinrankEq 𝕜 F hV.out.symm) (stdOrthonormalBasis 𝕜 V) e
  set eP := trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b
  have hline : ContinuousOn (fun y ↦ (eP y).2) (tautologicalFrameDomain 𝕜 F E V b v₀) := by
    refine (continuous_snd.comp_continuousOn eP.continuousOn).mono
      fun y (hy : y ∈ tautologicalFrameDomain 𝕜 F E V b v₀) ↦ ?_
    rw [eP.mem_source, baseSet_trivializationAt]
    exact hy.1
  have hrep : ContinuousOn
      (fun y ↦ Projectivization.normalizedRep (innerₛₗ 𝕜 v₀) (eP y).2)
      (tautologicalFrameDomain 𝕜 F E V b v₀) :=
    (Projectivization.continuousOn_normalizedRep (innerSL 𝕜 v₀).continuous).comp hline
      fun _ (hy : _ ∈ tautologicalFrameDomain 𝕜 F E V b v₀) ↦ hy.2
  have hcoord : ContinuousOn (fun y ↦ (y.proj, T y.proj
      (Projectivization.normalizedRep (innerₛₗ 𝕜 v₀) (eP y).2)))
      (tautologicalFrameDomain 𝕜 F E V b v₀) :=
    (FiberBundle.continuous_proj _ _).continuousOn.prodMk
      ((hT.comp (FiberBundle.continuous_proj _ _).continuousOn
        fun _ (hy : _ ∈ tautologicalFrameDomain 𝕜 F E V b v₀) ↦ hy.1).clm_apply hrep)
  refine (e.continuousOn_symm.comp hcoord
    fun y (hy : y ∈ tautologicalFrameDomain 𝕜 F E V b v₀) ↦ ⟨hy.1, mem_univ _⟩).congr
      fun y hy ↦ ?_
  -- The trivialization inverts its own coordinate of the frame.
  simp only [Function.comp_apply, T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hy.1]
  rw [tautologicalFrame_def, e.symm_apply_apply_mk hy.1]

/-- **The explicit local frame of the tautological line.** On the open set
`TauCeti.ProjectiveBundle.tautologicalFrameDomain 𝕜 F E V b v₀`, the section
`TauCeti.ProjectiveBundle.tautologicalFrame F E b v₀` of the pullback `π^* E` is a continuous
frame of the tautological line. -/
theorem isSubbundleFrameOn_pullbackTautologicalLine (b : B) (v₀ : V) :
    IsSubbundleFrameOn F (pullbackTautologicalLine 𝕜 F E V)
      (fun _ : Fin 1 ↦ tautologicalFrame F E b v₀) (tautologicalFrameDomain 𝕜 F E V b v₀) where
  continuousOn _ := by
    refine (inducing_pullbackTotalSpaceEmbedding F E (proj 𝕜 F E V)).continuousOn_iff.2 ?_
    exact continuousOn_id.prodMk (continuousOn_tautologicalFrame b v₀)
  linearIndependent hy := linearIndependent_unique_iff.2 (tautologicalFrame_ne_zero hy)
  span_eq {y} hy := by
    have h := span_singleton_tautologicalFrame hy
    rw [← range_const (ι := Fin 1)] at h
    -- The two sides are the same subspaces, typed in `E y.proj` and in the pullback fibre.
    exact h

/-- **The tautological lines have continuous local frames**: every point of `P(E)` has an open
neighbourhood on which a single continuous section of `π^* E` spans the tautological line at each
point. By the local frame criterion (`TauCeti.HasLocalSubbundleFrames.vectorBundle`) the
tautological lines therefore form a line subbundle of `π^* E`. -/
theorem hasLocalSubbundleFrames_pullbackTautologicalLine :
    HasLocalSubbundleFrames F (Fin 1) (pullbackTautologicalLine 𝕜 F E V) :=
  hasLocalSubbundleFrames_iff.2 fun y₀ ↦ ⟨_, isOpen_tautologicalFrameDomain _ _,
    mem_tautologicalFrameDomain_self y₀, _, isSubbundleFrameOn_pullbackTautologicalLine _ _⟩

/-! ### The tautological line bundle -/

variable (𝕜 F E V) in
/-- The **tautological line bundle** `H → P(E)` of the projectivization of `E`: its fibre over a
point `y` of `P(E)` is the tautological line of `y`, the line of `E (π y)` that `y` represents.
It is a line subbundle of the pullback `π^* E`: a topological vector bundle with model fibre
`Fin 1 → 𝕜`, whose total space has the topology of a subspace of the total space of `π^* E`. -/
abbrev TautologicalBundle (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) : Type _ :=
  pullbackTautologicalLine 𝕜 F E V y

/-- The total space of the tautological line bundle has the topology of a subspace of the total
space of the pullback `π^* E` (`TauCeti.subbundleTopology`). -/
noncomputable instance instTopologicalSpaceTautologicalBundle :
    TopologicalSpace (TotalSpace (Fin 1 → 𝕜) (TautologicalBundle 𝕜 F E V)) :=
  subbundleTopology F (pullbackTautologicalLine 𝕜 F E V)

/-- The tautological line bundle is a fibre bundle with fibre `Fin 1 → 𝕜`, trivialized by the
continuous local frames of the tautological line. -/
noncomputable instance instFiberBundleTautologicalBundle :
    FiberBundle (Fin 1 → 𝕜) (TautologicalBundle 𝕜 F E V) :=
  hasLocalSubbundleFrames_pullbackTautologicalLine.fiberBundle

/-- **The tautological line bundle is a topological vector bundle** of rank one. -/
instance instVectorBundleTautologicalBundle :
    VectorBundle 𝕜 (Fin 1 → 𝕜) (TautologicalBundle 𝕜 F E V) :=
  hasLocalSubbundleFrames_pullbackTautologicalLine.vectorBundle

/-- The tautological line bundle has rank one. -/
@[simp]
theorem finrank_tautologicalBundle (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    finrank 𝕜 (TautologicalBundle 𝕜 F E V y) = 1 :=
  finrank_tautologicalLine y

/-- The fibres of the tautological line bundle are lines, so finite-dimensional. -/
instance instFiniteDimensionalTautologicalBundle
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    FiniteDimensional 𝕜 (TautologicalBundle 𝕜 F E V y) :=
  .of_finrank_eq_succ (finrank_tautologicalBundle y)

/-- The fibres of the tautological line bundle are finite-dimensional and Hausdorff, so their
subspace topology is the module topology. With it, a linear equivalence onto a fibre from another
module carrying the module topology is a continuous linear equivalence
(`LinearEquiv.toContinuousLinearEquivOfIsModuleTopology`). -/
instance instIsModuleTopologyTautologicalBundle
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    IsModuleTopology 𝕜 (TautologicalBundle 𝕜 F E V y) :=
  isModuleTopologyOfFiniteDimensional

/-- **The inclusion of the tautological line bundle into `E` is continuous**: a vector `v` of the
tautological line of `y` goes to the vector `v` of `E` over `π y`. -/
theorem continuous_tautologicalBundle_inclusion :
    Continuous fun p : TotalSpace (Fin 1 → 𝕜) (TautologicalBundle 𝕜 F E V) ↦
      (⟨p.proj.proj, (p.snd : ((proj 𝕜 F E V : _ → B) *ᵖ E) p.proj)⟩ : TotalSpace F E) :=
  (Pullback.continuous_lift F E (proj 𝕜 F E V)).comp
    (isEmbedding_totalSpace_subbundle F (Fin 1 → 𝕜) (pullbackTautologicalLine 𝕜 F E V)).continuous

/-! ### The tautological line of a line bundle -/

/-- **The tautological line bundle of a line bundle is the pullback.** For a line bundle `E`, the
tautological line of a point `y` of `P(E)` is the whole fibre of `E` over `π y`
(`TauCeti.ProjectiveBundle.tautologicalLine_eq_top_of_finrank_eq_one`), so its inclusion is an
isomorphism `H_y ≃ E (π y)`: the tautological line bundle `H` is `π^* E`. -/
noncomputable def tautologicalBundleEquivOfFinrankEqOne (h : finrank 𝕜 F = 1)
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    TautologicalBundle 𝕜 F E V y ≃L[𝕜] E y.proj :=
  (LinearEquiv.ofTop (pullbackTautologicalLine 𝕜 F E V y)
    (tautologicalLine_eq_top_of_finrank_eq_one h y)).toContinuousLinearEquiv

/-- The isomorphism of the tautological line of a line bundle with the fibre is the inclusion. -/
@[simp]
theorem tautologicalBundleEquivOfFinrankEqOne_apply (h : finrank 𝕜 F = 1)
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)} (v : TautologicalBundle 𝕜 F E V y) :
    tautologicalBundleEquivOfFinrankEqOne h y v = v.val :=
  (rfl)

/-- The inverse isomorphism reads a vector of the fibre as a vector of the tautological line. -/
@[simp]
theorem coe_tautologicalBundleEquivOfFinrankEqOne_symm_apply (h : finrank 𝕜 F = 1)
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)} (v : E y.proj) :
    ((tautologicalBundleEquivOfFinrankEqOne h y).symm v).val = v :=
  (rfl)

end ProjectiveBundle

end TauCeti
