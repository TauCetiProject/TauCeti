/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import TauCeti.Topology.VectorBundle.Coordinates
public import TauCeti.Topology.VectorBundle.RestrictScalars
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Continuous bundle homomorphisms and their inverses

For a bundle with finite-dimensional model source, continuity of a fibrewise linear map
on total spaces is equivalent to continuity as a section of Mathlib's Hom bundle. This rests on
continuity in coordinates: read in linear trivializations, a fibrewise continuous linear map over
a map of bases, with finite-dimensional model source and continuous total-space map, is a
continuous family of linear maps between the model fibres
(`TauCeti.continuousOn_continuousLinearMapAt_comp_symmL`).
Consequently a continuous fibrewise linear equivalence, or one whose underlying continuous linear
maps form a continuous Hom-bundle section, gives a homeomorphism of total spaces
(`TauCeti.bundleHomeomorph`, `TauCeti.bundleHomeomorphOfHom`): continuity of the inverse need not
be supplied separately. So a section is continuous exactly when its image under a continuous
fibrewise linear equivalence is (`TauCeti.continuous_totalSpaceMk_iff_bundleHomeomorph`), and the
inverse equivalence carries continuous sections to continuous sections
(`TauCeti.continuous_totalSpaceMk_bundle_symm`).

We also prove local continuity of inversion for Hom-bundle sections with a Banach model
source. This local result does not require finite rank or invertibility away from the
point under consideration. The inverse is Mathlib's `ContinuousLinearMap.inverse`,
which is zero at noninvertible maps. In the same generality, invertibility of the fibre
maps is an open condition along a continuous Hom-bundle section, composition of
continuous Hom-bundle sections is continuous, and a `σ`-semilinear Hom-bundle section whose
preferred-frame coordinate expression is locally constant around each frame centre is continuous
(`TauCeti.continuous_hom_bundle_of_inCoordinates_eq_const`). Read in the trivializations at a
fixed point, a continuous Hom-bundle section is a continuous family of operators on their common
base set (`TauCeti.continuousOn_inCoordinates`).

Real-linear Hom bundles, and more generally Hom bundles over a normed field extension, carry
the larger scalar field on their values whenever the target bundle does.
`Bundle.ContinuousLinearMap.vectorBundleOfNormedAlgebra` registers this structure on the existing
Hom atlas; the source bundle needs only the smaller field. Restricting scalars from `𝕝` to `𝕜`
commutes with the Hom-bundle coordinate change `continuousLinearMapCoordChange`
(`Bundle.Pretrivialization.restrictScalars_continuousLinearMapCoordChange_apply`).

For two vector bundle cores, a section of Mathlib's Hom bundle between them is continuous
exactly when it is continuous in every pair of a source chart and a target chart, on their
common domain, with chart expressions `VectorBundleCore.inChartCoordinates`
(`VectorBundleCore.continuous_hom_bundle_iff_forall_continuousOn`). Both directions read the
section through the local trivializations of the two charts
(`VectorBundleCore.inChartCoordinates_eq_localTriv_comp` in
`TauCeti.Topology.VectorBundle.Coordinates`).

In the trivializations at a point, the coordinate expression of a linear fibre map evaluated on
the coordinates of a fibre vector is the coordinate of its value on it
(`ContinuousLinearMap.inCoordinates_apply_continuousLinearMapAt`), and likewise the coordinate
expression of a bilinear fibre map evaluated on the coordinates of two fibre vectors is the
coordinate of its value on them (`ContinuousLinearMap.inCoordinates_apply_continuousLinearMapAt₂`);
for a bilinear fibre map with
values in a fixed space this is its value on the two fibre vectors
(`ContinuousLinearMap.inCoordinates_apply_continuousLinearMapAt₂_eq_apply`). Conversely, the
Hom-bundle vector with coordinates `T` in these trivializations sends a fibre vector to the vector
whose coordinates are `T` applied to its coordinates (`TauCeti.hom_trivializationAt_symm_apply`).

Read in the trivializations of a fibrewise product bundle `E₂ ×ᵇ E₃`, a linear map into the
product is the `prod` of the readings of its two components, at every point of both base sets
(`ContinuousLinearMap.inCoordinates_prod_eq`, `ContinuousLinearMap.inCoordinates_prod`).
Precomposition with a linear map between fibres, acting on functionals with values in a fixed space,
is read as precomposition with the reading of that map
(`ContinuousLinearMap.inCoordinates_precomp`).

The coordinate argument uses `ContinuousLinearMap.inCoordinates_inverse` and parallels
the smooth inverse argument in `TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic`.
For the classical finite-rank bundle-isomorphism criterion see Hatcher,
*Vector Bundles and K-Theory*, §1.1.
-/

public section

open Bundle FiberBundle Set
open scoped Topology

namespace Bundle.Pretrivialization

variable {B 𝕜 𝕝 F₁ F₂ : Type*} [TopologicalSpace B]
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕝] [NormedAlgebra 𝕜 𝕝]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedSpace 𝕝 F₁] [IsScalarTower 𝕜 𝕝 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedSpace 𝕝 F₂] [IsScalarTower 𝕜 𝕝 F₂]
  {V₁ V₂ : B → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, Module 𝕝 (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, Module 𝕝 (V₂ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [TopologicalSpace (TotalSpace F₂ V₂)]

/-- Restricting scalars on the model Hom space commutes with a coordinate change. -/
theorem restrictScalars_continuousLinearMapCoordChange_apply
    {e₁ e₁' : Trivialization F₁ (π F₁ V₁)} {e₂ e₂' : Trivialization F₂ (π F₂ V₂)}
    [e₁.IsLinear 𝕜] [e₁.IsLinear 𝕝] [e₁'.IsLinear 𝕜] [e₁'.IsLinear 𝕝]
    [e₂.IsLinear 𝕜] [e₂.IsLinear 𝕝] [e₂'.IsLinear 𝕜] [e₂'.IsLinear 𝕝]
    (b : B) (L : F₁ →L[𝕝] F₂) :
    (continuousLinearMapCoordChange (RingHom.id 𝕝) e₁ e₁' e₂ e₂' b L).restrictScalars 𝕜 =
      continuousLinearMapCoordChange (RingHom.id 𝕜) e₁ e₁' e₂ e₂' b (L.restrictScalars 𝕜) := by
  ext v
  simp only [continuousLinearMapCoordChange, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.arrowCongrSL_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  have h₁ (v : F₁) : (e₁'.coordChangeL 𝕝 e₁ b) v = (e₁'.coordChangeL 𝕜 e₁ b) v :=
    DFunLike.congr_fun (Trivialization.restrictScalars_coordChangeL 𝕜 𝕝 e₁' e₁) v
  have h₂ (v : F₂) : (e₂.coordChangeL 𝕝 e₂' b) v = (e₂.coordChangeL 𝕜 e₂' b) v :=
    DFunLike.congr_fun (Trivialization.restrictScalars_coordChangeL 𝕜 𝕝 e₂ e₂') v
  rw [h₁, h₂]

end Bundle.Pretrivialization

section OfInCoordinates

/-! ### Fibre maps between moving base points

A family of fibre maps `ϕ m : V (b₁ m) →L[𝕜] W (b₂ m)` over two base maps is read through the
preferred trivializations centred at `b₁ m₀` and `b₂ m₀`, as in Mathlib's
`ContinuousAt.clm_apply_of_inCoordinates`. Continuity of this coordinate expression within a set
at `m₀` is preserved by composition and inversion, and makes invertibility an open condition at
`m₀` relative to the set. The Hom-bundle lemmas below are the case of a single base map. -/

open ContinuousLinearMap

variable {𝕜 M B B' B'' F F' F'' : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace M]
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {W : B' → Type*} [∀ x, AddCommMonoid (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F' W)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  {U : B'' → Type*} [∀ x, AddCommMonoid (U x)] [∀ x, Module 𝕜 (U x)]
  [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace F'' U)]
  [FiberBundle F'' U] [VectorBundle 𝕜 F'' U]
  {b₁ : M → B} {b₂ : M → B'} {b₃ : M → B''} {s : Set M} {m₀ : M}

/-- If two families of fibre maps are continuous within `s` at `m₀` in coordinates, so is their
composite, provided the intermediate base map is continuous within `s` at `m₀`. -/
theorem ContinuousWithinAt.inCoordinates_clm_comp {ψ : ∀ m, W (b₂ m) →L[𝕜] U (b₃ m)}
    {ϕ : ∀ m, V (b₁ m) →L[𝕜] W (b₂ m)}
    (hψ : ContinuousWithinAt
      (fun m ↦ inCoordinates F' W F'' U (b₂ m₀) (b₂ m) (b₃ m₀) (b₃ m) (ψ m)) s m₀)
    (hϕ : ContinuousWithinAt
      (fun m ↦ inCoordinates F V F' W (b₁ m₀) (b₁ m) (b₂ m₀) (b₂ m) (ϕ m)) s m₀)
    (hb₂ : ContinuousWithinAt b₂ s m₀) :
    ContinuousWithinAt (fun m ↦
      inCoordinates F V F'' U (b₁ m₀) (b₁ m) (b₃ m₀) (b₃ m) ((ψ m).comp (ϕ m))) s m₀ := by
  have h₂ := mem_baseSet_trivializationAt F' W (b₂ m₀)
  refine (hψ.clm_comp hϕ).congr_of_eventuallyEq ?_ (inCoordinates_comp _ _ h₂)
  filter_upwards [hb₂.preimage_mem_nhdsWithin
    ((trivializationAt F' W (b₂ m₀)).open_baseSet.mem_nhds h₂)] with m hm
  exact inCoordinates_comp _ _ hm

/-- If two families of fibre maps are continuous at `m₀` in coordinates, so is their composite,
provided the intermediate base map is continuous at `m₀`. -/
theorem ContinuousAt.inCoordinates_clm_comp {ψ : ∀ m, W (b₂ m) →L[𝕜] U (b₃ m)}
    {ϕ : ∀ m, V (b₁ m) →L[𝕜] W (b₂ m)}
    (hψ : ContinuousAt
      (fun m ↦ inCoordinates F' W F'' U (b₂ m₀) (b₂ m) (b₃ m₀) (b₃ m) (ψ m)) m₀)
    (hϕ : ContinuousAt (fun m ↦ inCoordinates F V F' W (b₁ m₀) (b₁ m) (b₂ m₀) (b₂ m) (ϕ m)) m₀)
    (hb₂ : ContinuousAt b₂ m₀) :
    ContinuousAt (fun m ↦
      inCoordinates F V F'' U (b₁ m₀) (b₁ m) (b₃ m₀) (b₃ m) ((ψ m).comp (ϕ m))) m₀ := by
  rw [← continuousWithinAt_univ] at hψ hϕ hb₂ ⊢
  exact hψ.inCoordinates_clm_comp hϕ hb₂

variable [CompleteSpace F] {ϕ : ∀ m, V (b₁ m) →L[𝕜] W (b₂ m)}

/-- Along a family of fibre maps continuous within `s` at `m₀` in coordinates and invertible at
`m₀`, the fibre maps at nearby points of `s` are invertible, provided both base maps are
continuous within `s` at `m₀`. -/
theorem ContinuousWithinAt.eventually_isInvertible_of_inCoordinates
    (hϕ : ContinuousWithinAt
      (fun m ↦ inCoordinates F V F' W (b₁ m₀) (b₁ m) (b₂ m₀) (b₂ m) (ϕ m)) s m₀)
    (hb₁ : ContinuousWithinAt b₁ s m₀) (hb₂ : ContinuousWithinAt b₂ s m₀)
    (hm₀ : (ϕ m₀).IsInvertible) :
    ∀ᶠ m in 𝓝[s] m₀, (ϕ m).IsInvertible := by
  have h₁ := mem_baseSet_trivializationAt F V (b₁ m₀)
  have h₂ := mem_baseSet_trivializationAt F' W (b₂ m₀)
  -- Invertibility is an open condition on the coordinate expression centred at `m₀`.
  have hinv := ((isInvertible_inCoordinates_iff h₁ h₂).2 hm₀).eventually_nhds
  filter_upwards [hϕ.eventually hinv,
    hb₁.preimage_mem_nhdsWithin ((trivializationAt F V (b₁ m₀)).open_baseSet.mem_nhds h₁),
    hb₂.preimage_mem_nhdsWithin ((trivializationAt F' W (b₂ m₀)).open_baseSet.mem_nhds h₂)]
    with m hm hm₁ hm₂
  exact (isInvertible_inCoordinates_iff hm₁ hm₂).1 hm

/-- Along a family of fibre maps continuous at `m₀` in coordinates and invertible at `m₀`, the
fibre maps at nearby points are invertible, provided both base maps are continuous at `m₀`. -/
theorem ContinuousAt.eventually_isInvertible_of_inCoordinates
    (hϕ : ContinuousAt (fun m ↦ inCoordinates F V F' W (b₁ m₀) (b₁ m) (b₂ m₀) (b₂ m) (ϕ m)) m₀)
    (hb₁ : ContinuousAt b₁ m₀) (hb₂ : ContinuousAt b₂ m₀) (hm₀ : (ϕ m₀).IsInvertible) :
    ∀ᶠ m in 𝓝 m₀, (ϕ m).IsInvertible := by
  rw [← continuousWithinAt_univ] at hϕ hb₁ hb₂
  simpa only [nhdsWithin_univ] using hϕ.eventually_isInvertible_of_inCoordinates hb₁ hb₂ hm₀

/-- Inversion preserves continuity within `s` at `m₀` in coordinates of a family of fibre maps
invertible at `m₀`. No continuity of the base maps is needed. Only the model source must be
complete. -/
theorem ContinuousWithinAt.inCoordinates_clm_inverse
    (hϕ : ContinuousWithinAt
      (fun m ↦ inCoordinates F V F' W (b₁ m₀) (b₁ m) (b₂ m₀) (b₂ m) (ϕ m)) s m₀)
    (hm₀ : (ϕ m₀).IsInvertible) :
    ContinuousWithinAt
      (fun m ↦ inCoordinates F' W F V (b₂ m₀) (b₂ m) (b₁ m₀) (b₁ m) (ϕ m).inverse) s m₀ := by
  have h₁ := mem_baseSet_trivializationAt F V (b₁ m₀)
  have h₂ := mem_baseSet_trivializationAt F' W (b₂ m₀)
  have hinv := (isInvertible_inCoordinates_iff h₁ h₂).2 hm₀
  -- The inverse in coordinates is the inverse of the coordinate expression, and inversion is
  -- continuous at an invertible map.
  exact ((hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
    (f := fun m ↦ inCoordinates F V F' W (b₁ m₀) (b₁ m) (b₂ m₀) (b₂ m) (ϕ m)) hϕ)
    |>.congr_of_eventuallyEq (.of_forall fun m ↦ inCoordinates_inverse (ϕ m))
      (inCoordinates_inverse (ϕ m₀))

/-- Inversion preserves continuity at `m₀` in coordinates of a family of fibre maps invertible at
`m₀`. No continuity of the base maps is needed. Only the model source must be complete. -/
theorem ContinuousAt.inCoordinates_clm_inverse
    (hϕ : ContinuousAt (fun m ↦ inCoordinates F V F' W (b₁ m₀) (b₁ m) (b₂ m₀) (b₂ m) (ϕ m)) m₀)
    (hm₀ : (ϕ m₀).IsInvertible) :
    ContinuousAt
      (fun m ↦ inCoordinates F' W F V (b₂ m₀) (b₂ m) (b₁ m₀) (b₁ m) (ϕ m).inverse) m₀ := by
  rw [← continuousWithinAt_univ] at hϕ ⊢
  exact hϕ.inCoordinates_clm_inverse hm₀

end OfInCoordinates

namespace TauCeti

section Fiberwise

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {B' : Type*} [TopologicalSpace B']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E' : B' → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module 𝕜 (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']
  {g : B' → B} {φ : ∀ b', E' b' →L[𝕜] E (g b')}

/-- **A fibrewise linear map is continuous in coordinates.** Let the model fibre `F'` of `E'` be
finite-dimensional over a complete field `𝕜`. Read in linear trivializations `e'` of `E'` and `e`
of `E`, a family of continuous linear maps `φ b' : E'_{b'} → E_{g b'}` over a map of bases `g`,
with continuous total-space map, is a continuous family of linear maps `F' → F` on the set of
points `x` of the base set of `e'` with `g x` in the base set of `e`. -/
theorem continuousOn_continuousLinearMapAt_comp_symmL [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F']
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    (e : Trivialization F (π F E)) [e.IsLinear 𝕜] (e' : Trivialization F' (π F' E'))
    [e'.IsLinear 𝕜] :
    ContinuousOn (fun x ↦ (e.continuousLinearMapAt 𝕜 (g x)).comp
      ((φ x).comp (e'.symmL 𝕜 x))) (e'.baseSet ∩ g ⁻¹' e.baseSet) := by
  refine continuousOn_clm_apply.2 fun v ↦ ?_
  -- Pointwise, the map is `x ↦ (e (φ (e'⁻¹ (x, v)))).2`, a composite of maps continuous on the
  -- relevant sets.
  have hsymm : ContinuousOn (fun x ↦ TotalSpace.mk' F' x (e'.symm x v)) e'.baseSet :=
    e'.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, mem_univ v⟩
  have hcomp : ContinuousOn (fun x ↦ (e (TotalSpace.mk' F (g x) (φ x (e'.symm x v)))).2)
      (e'.baseSet ∩ g ⁻¹' e.baseSet) :=
    continuous_snd.comp_continuousOn <| e.continuousOn.comp
      ((hφ.comp_continuousOn hsymm).mono inter_subset_left) fun x hx ↦ e.mem_source.2 hx.2
  refine hcomp.congr fun x hx ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, e'.symmL_apply hx.1,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 e hx.2]

end Fiberwise

end TauCeti

section

variable {𝕜 B F₁ F₂ M : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [TopologicalSpace M]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ : B → Type*} {E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- Inverse Hom-frame coordinates conjugate a model operator by the inverse target frame and
forward source frame. No square identity or equality of the two model fibres is required, and
both sides vanish outside the common base set. -/
theorem Bundle.Trivialization.continuousLinearMap_symmL
    (e₁ : Trivialization F₁ (TotalSpace.proj : TotalSpace F₁ E₁ → B))
    (e₂ : Trivialization F₂ (TotalSpace.proj : TotalSpace F₂ E₂ → B))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂]
    (x : B) (A : F₁ →L[𝕜] F₂) :
    (e₁.continuousLinearMap (RingHom.id 𝕜) e₂).symmL 𝕜 x A =
      (e₂.symmL 𝕜 x).comp (A.comp (e₁.continuousLinearMapAt 𝕜 x)) := by
  by_cases hx : x ∈ e₁.baseSet ∩ e₂.baseSet
  · rw [Trivialization.symmL_apply (R := 𝕜)
      (e := e₁.continuousLinearMap (RingHom.id 𝕜) e₂) (by simpa only
        [Trivialization.baseSet_continuousLinearMap] using hx)]
    -- The Hom trivialization and its native pretrivialization share the inverse fibre map.
    convert! Bundle.Pretrivialization.continuousLinearMap_symm_apply'
      (RingHom.id 𝕜) e₁ e₂ hx A using 1
  · rw [Trivialization.symmL_apply_of_notMem (R := 𝕜)
      (e := e₁.continuousLinearMap (RingHom.id 𝕜) e₂) (by simpa only
        [Trivialization.baseSet_continuousLinearMap] using hx)]
    ext v
    by_cases h₁ : x ∈ e₁.baseSet
    · have h₂ : x ∉ e₂.baseSet := fun h₂ ↦ hx ⟨h₁, h₂⟩
      simp [Trivialization.symmL_apply_of_notMem _ h₂]
    · simp [Trivialization.continuousLinearMapAt, Trivialization.coe_linearMapAt, h₁]


namespace TauCeti

/-- For a finite-dimensional model source, a fibrewise continuous linear map is continuous
on total spaces exactly when it is continuous as a section of the Hom bundle. The target
need not have finite rank. -/
theorem continuous_hom_bundle_iff [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    (ϕ : ∀ x, E₁ x →L[𝕜] E₂ x) :
    Continuous (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) x (ϕ x)) ↔
      Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (ϕ p.proj p.snd)) := by
  constructor
  · intro hϕ
    exact (hϕ.comp (continuous_proj F₁ E₁)).clm_bundle_apply continuous_id
  · intro hϕ
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rw [continuousAt_hom_bundle]
    -- In the trivializations at `x`, the coordinate expression of `ϕ` is continuous on the
    -- common base set, a neighbourhood of `x`.
    let e₁ := trivializationAt F₁ E₁ x
    let e₂ := trivializationAt F₂ E₂ x
    have hx : e₁.baseSet ∩ id ⁻¹' e₂.baseSet ∈ 𝓝 x :=
      (e₁.open_baseSet.inter e₂.open_baseSet).mem_nhds
        ⟨mem_baseSet_trivializationAt F₁ E₁ x, mem_baseSet_trivializationAt F₂ E₂ x⟩
    exact ⟨continuousAt_id,
      (continuousOn_continuousLinearMapAt_comp_symmL (g := id) hϕ e₂ e₁).continuousAt hx⟩

/-- On the common base set of the trivializations at `x₀`, the coordinate expressions of a
continuous Hom-bundle section in these fixed trivializations form a continuous family of
operators. -/
theorem continuousOn_inCoordinates {ϕ : ∀ x, E₁ x →L[𝕜] E₂ x}
    (hϕ : Continuous fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) x (ϕ x))
    (x₀ : B) :
    ContinuousOn (fun x ↦ ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ x x₀ x (ϕ x))
      ((trivializationAt F₁ E₁ x₀).baseSet ∩ (trivializationAt F₂ E₂ x₀).baseSet) := by
  let e := trivializationAt (F₁ →L[𝕜] F₂) (fun x ↦ E₁ x →L[𝕜] E₂ x) x₀
  -- The section stays in the source of `e` over its base set, the common base set.
  have hmaps : MapsTo (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) x (ϕ x))
      ((trivializationAt F₁ E₁ x₀).baseSet ∩ (trivializationAt F₂ E₂ x₀).baseSet) e.source :=
    fun x hx ↦ by rwa [e.mem_source, hom_trivializationAt_baseSet]
  -- The fibre coordinate of `e` is the coordinate expression in the trivializations at `x₀`.
  refine (e.continuousOn.comp hϕ.continuousOn hmaps).snd.congr fun x _ ↦ ?_
  simp only [Function.comp_apply, e, hom_trivializationAt_apply]

end TauCeti

section Invertible

variable [CompleteSpace F₁]
  {b : M → B} {ϕ : ∀ m, E₁ (b m) →L[𝕜] E₂ (b m)} {s : Set M} {x : M}

/-- Along a Hom-bundle section continuous within a set at a point where its fibre map is
invertible, the fibre maps at nearby points of the set are invertible too. Only the model
source must be complete. -/
theorem ContinuousWithinAt.eventually_clm_bundle_isInvertible
    (hϕ : ContinuousWithinAt
      (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y)
        (b m) (ϕ m)) s x)
    (hx : (ϕ x).IsInvertible) :
    ∀ᶠ m in 𝓝[s] x, (ϕ m).IsInvertible := by
  rw [continuousWithinAt_hom_bundle] at hϕ
  exact hϕ.2.eventually_isInvertible_of_inCoordinates hϕ.1 hϕ.1 hx

/-- Along a Hom-bundle section continuous at a point where its fibre map is invertible, the
fibre maps at nearby points are invertible too. -/
theorem ContinuousAt.eventually_clm_bundle_isInvertible
    (hϕ : ContinuousAt (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b m) (ϕ m)) x)
    (hx : (ϕ x).IsInvertible) :
    ∀ᶠ m in 𝓝 x, (ϕ m).IsInvertible := by
  rw [← continuousWithinAt_univ] at hϕ
  simpa only [nhdsWithin_univ] using hϕ.eventually_clm_bundle_isInvertible hx

/-- The points at which a continuous Hom-bundle section is invertible form an open set. -/
theorem Continuous.isOpen_setOf_clm_bundle_isInvertible
    (hϕ : Continuous (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b m) (ϕ m))) :
    IsOpen {m | (ϕ m).IsInvertible} :=
  isOpen_iff_mem_nhds.2 fun _ hm ↦ hϕ.continuousAt.eventually_clm_bundle_isInvertible hm

end Invertible

section Inverse

variable [CompleteSpace F₁]
  [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  {b : M → B} {ϕ : ∀ m, E₁ (b m) →L[𝕜] E₂ (b m)} {s : Set M} {x : M}

/-- Inversion of a continuous Hom-bundle section is continuous within a set at any point
where the fibre map is invertible. Only the model source must be complete. -/
theorem ContinuousWithinAt.clm_bundle_inverse
    (hϕ : ContinuousWithinAt
      (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y)
        (b m) (ϕ m)) s x)
    (hx : (ϕ x).IsInvertible) :
    ContinuousWithinAt
      (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun y ↦ E₂ y →L[𝕜] E₁ y)
        (b m) (ϕ m).inverse) s x := by
  rw [continuousWithinAt_hom_bundle] at hϕ ⊢
  exact ⟨hϕ.1, hϕ.2.inCoordinates_clm_inverse hx⟩

/-- Inversion of a continuous Hom-bundle section is continuous at a point where its fibre
map is invertible. -/
theorem ContinuousAt.clm_bundle_inverse
    (hϕ : ContinuousAt (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b m) (ϕ m)) x)
    (hx : (ϕ x).IsInvertible) :
    ContinuousAt (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁)
      (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (b m) (ϕ m).inverse) x := by
  rw [← continuousWithinAt_univ] at hϕ ⊢
  exact hϕ.clm_bundle_inverse hx

/-- Inversion preserves continuity on a set of fibrewise invertible Hom-bundle maps. -/
theorem ContinuousOn.clm_bundle_inverse
    (hϕ : ContinuousOn (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b m) (ϕ m)) s)
    (hs : ∀ x ∈ s, (ϕ x).IsInvertible) :
    ContinuousOn (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁)
      (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (b m) (ϕ m).inverse) s :=
  fun x hx ↦ (hϕ x hx).clm_bundle_inverse (hs x hx)

/-- Inversion preserves continuity of a fibrewise invertible Hom-bundle section. -/
theorem Continuous.clm_bundle_inverse
    (hϕ : Continuous (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b m) (ϕ m)))
    (hinv : ∀ x, (ϕ x).IsInvertible) :
    Continuous (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁)
      (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (b m) (ϕ m).inverse) :=
  continuous_iff_continuousAt.mpr fun x ↦ hϕ.continuousAt.clm_bundle_inverse (hinv x)

end Inverse

section Comp

variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {E₃ : B → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)]
  [∀ x, TopologicalSpace (E₃ x)] [TopologicalSpace (TotalSpace F₃ E₃)]
  [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]
  [∀ x, IsTopologicalAddGroup (E₃ x)] [∀ x, ContinuousSMul 𝕜 (E₃ x)]
  {b : M → B} {ψ : ∀ m, E₂ (b m) →L[𝕜] E₃ (b m)} {ϕ : ∀ m, E₁ (b m) →L[𝕜] E₂ (b m)}
  {s : Set M} {x : M}

/-- Composition of Hom-bundle sections continuous within a set is continuous within it. -/
theorem ContinuousWithinAt.clm_bundle_comp
    (hψ : ContinuousWithinAt (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃)
      (E := fun y ↦ E₂ y →L[𝕜] E₃ y) (b m) (ψ m)) s x)
    (hϕ : ContinuousWithinAt (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b m) (ϕ m)) s x) :
    ContinuousWithinAt (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
      (E := fun y ↦ E₁ y →L[𝕜] E₃ y) (b m) ((ψ m).comp (ϕ m))) s x := by
  rw [continuousWithinAt_hom_bundle] at hψ hϕ ⊢
  exact ⟨hϕ.1, hψ.2.inCoordinates_clm_comp hϕ.2 hϕ.1⟩

/-- Composition of Hom-bundle sections continuous at a point is continuous there. -/
theorem ContinuousAt.clm_bundle_comp
    (hψ : ContinuousAt (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃)
      (E := fun y ↦ E₂ y →L[𝕜] E₃ y) (b m) (ψ m)) x)
    (hϕ : ContinuousAt (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b m) (ϕ m)) x) :
    ContinuousAt (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
      (E := fun y ↦ E₁ y →L[𝕜] E₃ y) (b m) ((ψ m).comp (ϕ m))) x := by
  rw [← continuousWithinAt_univ] at hψ hϕ ⊢
  exact hψ.clm_bundle_comp hϕ

/-- Composition of Hom-bundle sections continuous on a set is continuous on it. -/
theorem ContinuousOn.clm_bundle_comp
    (hψ : ContinuousOn (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃)
      (E := fun y ↦ E₂ y →L[𝕜] E₃ y) (b m) (ψ m)) s)
    (hϕ : ContinuousOn (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b m) (ϕ m)) s) :
    ContinuousOn (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
      (E := fun y ↦ E₁ y →L[𝕜] E₃ y) (b m) ((ψ m).comp (ϕ m))) s :=
  fun x hx ↦ (hψ x hx).clm_bundle_comp (hϕ x hx)

/-- Composition of continuous Hom-bundle sections is continuous. -/
theorem Continuous.clm_bundle_comp
    (hψ : Continuous (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃)
      (E := fun y ↦ E₂ y →L[𝕜] E₃ y) (b m) (ψ m)))
    (hϕ : Continuous (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (b m) (ϕ m))) :
    Continuous (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₃)
      (E := fun y ↦ E₁ y →L[𝕜] E₃ y) (b m) ((ψ m).comp (ϕ m))) :=
  continuous_iff_continuousAt.mpr fun _ ↦ hψ.continuousAt.clm_bundle_comp hϕ.continuousAt

end Comp

namespace TauCeti

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]

section

omit [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- A continuous fibrewise linear equivalence with finite-dimensional model source has a
continuous inverse on total spaces. No compactness or separation of the base is needed. -/
theorem continuous_bundle_symm (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd))) :
    Continuous (fun p : TotalSpace F₂ E₂ ↦ TotalSpace.mk' F₁ p.proj ((e p.proj).symm p.snd)) := by
  let := FiniteDimensional.completeSpace 𝕜 F₁
  have : ∀ x, IsTopologicalAddGroup (E₁ x) := VectorBundle.isTopologicalAddGroup 𝕜 F₁ E₁
  have : ∀ x, ContinuousSMul 𝕜 (E₁ x) := VectorBundle.continuousSMul 𝕜 F₁ E₁
  have : ∀ x, IsTopologicalAddGroup (E₂ x) := VectorBundle.isTopologicalAddGroup 𝕜 F₂ E₂
  have : ∀ x, ContinuousSMul 𝕜 (E₂ x) := VectorBundle.continuousSMul 𝕜 F₂ E₂
  have h := (continuous_hom_bundle_iff (fun x ↦ (e x).toContinuousLinearMap)).mpr he
  have hi := h.clm_bundle_inverse (fun x ↦ ContinuousLinearMap.isInvertible_equiv)
  have ha := (hi.comp (continuous_proj F₂ E₂)).clm_bundle_apply continuous_id
  simpa only [ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe] using ha

/-- The homeomorphism of total spaces induced by a continuous family of fibrewise linear
equivalences. Continuity of the inverse follows from finite dimensionality. -/
def bundleHomeomorph (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd))) :
    TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂ where
  toFun p := ⟨p.proj, e p.proj p.snd⟩
  invFun p := ⟨p.proj, (e p.proj).symm p.snd⟩
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := he
  continuous_invFun := continuous_bundle_symm e he

@[simp]
theorem bundleHomeomorph_apply (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd)))
    (p : TotalSpace F₁ E₁) : bundleHomeomorph e he p = ⟨p.proj, e p.proj p.snd⟩ :=
  (rfl)

@[simp]
theorem bundleHomeomorph_symm_apply (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd)))
    (p : TotalSpace F₂ E₂) : (bundleHomeomorph e he).symm p = ⟨p.proj, (e p.proj).symm p.snd⟩ :=
  (rfl)

/-- **Sections through a continuous fibrewise linear equivalence**: a section `ψ` of `E₁` is
continuous exactly when its image `x ↦ e x (ψ x)` is a continuous section of `E₂`. -/
theorem continuous_totalSpaceMk_iff_bundleHomeomorph (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd)))
    {ψ : ∀ x, E₁ x} :
    Continuous (fun x ↦ TotalSpace.mk' F₁ x (ψ x)) ↔
      Continuous (fun x ↦ TotalSpace.mk' F₂ x (e x (ψ x))) :=
  (bundleHomeomorph e he).comp_continuous_iff.symm

/-- **Inverse images of continuous sections**: for a continuous fibrewise linear equivalence `e`,
a continuous section `φ` of `E₂` gives the continuous section `x ↦ (e x).symm (φ x)` of `E₁`. -/
theorem continuous_totalSpaceMk_bundle_symm (e : ∀ x, E₁ x ≃L[𝕜] E₂ x)
    (he : Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd)))
    {φ : ∀ x, E₂ x} (hφ : Continuous (fun x ↦ TotalSpace.mk' F₂ x (φ x))) :
    Continuous (fun x ↦ TotalSpace.mk' F₁ x ((e x).symm (φ x))) :=
  (bundleHomeomorph e he).symm.continuous.comp hφ

end

section

variable (e : ∀ x, E₁ x ≃L[𝕜] E₂ x) (he : Continuous (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂)
  (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (e x).toContinuousLinearMap))

/-- The homeomorphism of total spaces induced by a family of fibrewise continuous linear
equivalences whose underlying continuous linear maps form a continuous Hom-bundle section. -/
def bundleHomeomorphOfHom : TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂ :=
  bundleHomeomorph e
    (((continuous_hom_bundle_iff (fun x ↦ (e x).toContinuousLinearMap)).1 he).congr fun _ ↦ rfl)

@[simp] theorem bundleHomeomorphOfHom_apply (p : TotalSpace F₁ E₁) :
    bundleHomeomorphOfHom e he p = ⟨p.proj, e p.proj p.snd⟩ := (rfl)

@[simp] theorem bundleHomeomorphOfHom_symm_apply (p : TotalSpace F₂ E₂) :
    (bundleHomeomorphOfHom e he).symm p = ⟨p.proj, (e p.proj).symm p.snd⟩ := (rfl)

end

omit [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)] in
/-- A continuous fibrewise bijective linear map between vector bundles with a
finite-dimensional model source is induced by a homeomorphism of total spaces. -/
theorem exists_bundleHomeomorph_of_bijective (ϕ : ∀ x, E₁ x →L[𝕜] E₂ x)
    (hϕ : Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (ϕ p.proj p.snd)))
    (hbij : ∀ x, Function.Bijective (ϕ x)) :
    ∃ h : TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂,
      ∀ (x : B) (v : E₁ x), h ⟨x, v⟩ = ⟨x, ϕ x v⟩ := by
  let e (x : B) : E₁ x ≃L[𝕜] E₂ x := by
    have := VectorBundle.isTopologicalAddGroup 𝕜 F₁ E₁ x
    have := VectorBundle.continuousSMul 𝕜 F₁ E₁ x
    have := VectorBundle.isTopologicalAddGroup 𝕜 F₂ E₂ x
    have := VectorBundle.continuousSMul 𝕜 F₂ E₂ x
    let := FiberBundle.t2Space F₁ E₁ x
    let := FiberBundle.t2Space F₂ E₂ x
    let := VectorBundle.finiteDimensional 𝕜 F₁ E₁ x
    exact (LinearEquiv.ofBijective (ϕ x).toLinearMap (hbij x)).toContinuousLinearEquiv
  have he : Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ p.proj (e p.proj p.snd)) :=
    hϕ.congr fun p ↦ by simp [e]
  exact ⟨bundleHomeomorph e he, fun x v ↦ by simp [e]⟩

end TauCeti

end

namespace VectorBundleCore

variable {𝕜 B F G ι κ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

section inChartCoordinates

variable {Z : VectorBundleCore 𝕜 B F ι} {W : VectorBundleCore 𝕜 B G κ}

/-- A section of the Hom bundle between two cores that is continuous on the common domain of
a source chart and a target chart is continuous in those charts there. -/
theorem continuousOn_inChartCoordinates {f : B → F →L[𝕜] G} {i : ι} {j : κ}
    (hf : ContinuousOn (fun x ↦
      TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ Z.Fiber y →L[𝕜] W.Fiber y) x (f x))
      (Z.baseSet i ∩ W.baseSet j)) :
    ContinuousOn (fun x ↦ Z.inChartCoordinates W i j x (f x)) (Z.baseSet i ∩ W.baseSet j) := by
  have : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  have : MemTrivializationAtlas (W.localTriv j) := ⟨⟨j, rfl⟩⟩
  -- Read the section in the Hom-bundle trivialization built from the two fixed charts.
  let e := (Z.localTriv i).continuousLinearMap (RingHom.id 𝕜) (W.localTriv j)
  have he : ContinuousOn (fun x ↦ (e ⟨x, f x⟩).2) (Z.baseSet i ∩ W.baseSet j) :=
    (e.continuousOn.comp hf fun _ hx ↦ e.mem_source.2 hx).snd
  exact he.congr fun x hx ↦ inChartCoordinates_eq_localTriv_comp hx.1 hx.2 (f x)

/-- A family of fibre maps is a continuous section of the Hom bundle between two cores exactly
when it is continuous in every pair of charts. -/
theorem continuous_hom_bundle_iff_forall_continuousOn {f : B → F →L[𝕜] G} :
    (Continuous fun x ↦
      TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ Z.Fiber y →L[𝕜] W.Fiber y) x (f x)) ↔
    ∀ i j, ContinuousOn (fun x ↦ Z.inChartCoordinates W i j x (f x))
      (Z.baseSet i ∩ W.baseSet j) := by
  refine ⟨fun hf _ _ ↦ continuousOn_inChartCoordinates hf.continuousOn,
    fun h ↦ continuous_iff_continuousAt.2 fun x₀ ↦ ?_⟩
  have hx₀ : x₀ ∈ Z.baseSet (Z.indexAt x₀) ∩ W.baseSet (W.indexAt x₀) :=
    ⟨Z.mem_baseSet_at x₀, W.mem_baseSet_at x₀⟩
  have hU := ((Z.isOpen_baseSet _).inter (W.isOpen_baseSet _)).mem_nhds hx₀
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ((h _ _).continuousAt hU).congr ?_⟩
  filter_upwards [hU] with x hx
  ext v
  rw [Z.inCoordinates_eq W (f x) hx.1 hx.2, inChartCoordinates_apply]
  -- `ContinuousLinearMap.comp_apply` does not fire on a vector of the core fibre `Z.Fiber`,
  -- which is the model fibre `F` only up to unfolding.
  rfl

end inChartCoordinates

end VectorBundleCore

namespace TauCeti

section ConstantCoordinates

variable {𝕜₁ 𝕜₂ B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ]
  [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜₁ F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜₂ F₂]
  {E₁ : B → Type*} {E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜₁ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜₂ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜₂ (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜₁ F₁ E₁]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜₂ F₂ E₂]

/-- A section of the `σ`-semilinear Hom bundle is continuous whenever its coordinate expression in
each preferred frame pair is locally constant around the frame centre. Topological counterpart of
`TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const`. -/
theorem continuous_hom_bundle_of_inCoordinates_eq_const
    {ϕ : ∀ x, E₁ x →SL[σ] E₂ x} {c : B → F₁ →SL[σ] F₂}
    (hϕ : ∀ a x, x ∈ (trivializationAt F₁ E₁ a).baseSet →
      x ∈ (trivializationAt F₂ E₂ a).baseSet →
      ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ a x a x (ϕ x) = c a) :
    Continuous (fun x ↦ TotalSpace.mk' (F₁ →SL[σ] F₂) x (ϕ x)) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, (continuousAt_const (y := c a)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(trivializationAt F₁ E₁ a).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F₁ E₁ a), (trivializationAt F₂ E₂ a).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F₂ E₂ a)] with x hx₁ hx₂
  exact hϕ a x hx₁ hx₂

end ConstantCoordinates

end TauCeti

section TwoVariables

variable {𝕜 B F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {E₃ : B → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)]
  [∀ x, TopologicalSpace (E₃ x)] [TopologicalSpace (TotalSpace F₃ E₃)]
  [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]
  [∀ x, IsTopologicalAddGroup (E₃ x)] [∀ x, ContinuousSMul 𝕜 (E₃ x)]

omit [∀ x, IsTopologicalAddGroup (E₃ x)] [∀ x, ContinuousSMul 𝕜 (E₃ x)] in
/-- Over the base set of the source trivialization at `x₀`, the coordinate expression of a
linear fibre map, evaluated on the coordinates of a fibre vector, is the coordinate of the value of
the fibre map on it. -/
theorem ContinuousLinearMap.inCoordinates_apply_continuousLinearMapAt {x₀ x : B}
    (h₁ : x ∈ (trivializationAt F₁ E₁ x₀).baseSet) (ϕ : E₁ x →L[𝕜] E₂ x) (v : E₁ x) :
    inCoordinates F₁ E₁ F₂ E₂ x₀ x x₀ x ϕ
        ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt 𝕜 x v) =
      (trivializationAt F₂ E₂ x₀).continuousLinearMapAt 𝕜 x (ϕ v) := by
  rw [inCoordinates, comp_apply, comp_apply, Trivialization.symmL_continuousLinearMapAt _ h₁]

/-- Over the base sets of the source trivializations at `x₀`, the coordinate expression of a
bilinear fibre map, evaluated on the coordinates of two fibre vectors, is the coordinate of the
value of the fibre map on them. Outside the base set of the target trivialization both sides
vanish. -/
theorem ContinuousLinearMap.inCoordinates_apply_continuousLinearMapAt₂ {x₀ x : B}
    (h₁ : x ∈ (trivializationAt F₁ E₁ x₀).baseSet) (h₂ : x ∈ (trivializationAt F₂ E₂ x₀).baseSet)
    (ϕ : E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) (v : E₁ x) (w : E₂ x) :
    inCoordinates F₁ E₁ (F₂ →L[𝕜] F₃) (fun x ↦ E₂ x →L[𝕜] E₃ x) x₀ x x₀ x ϕ
        ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt 𝕜 x v)
        ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt 𝕜 x w) =
      (trivializationAt F₃ E₃ x₀).continuousLinearMapAt 𝕜 x (ϕ v w) := by
  by_cases h₃ : x ∈ (trivializationAt F₃ E₃ x₀).baseSet
  · rw [inCoordinates_apply_eq₂ h₁ h₂ h₃]
    simp [Trivialization.symm_linearMapAt _ h₁, Trivialization.symm_linearMapAt _ h₂]
  · have hhom : x ∉ (trivializationAt (F₂ →L[𝕜] F₃) (fun x ↦ E₂ x →L[𝕜] E₃ x) x₀).baseSet := by
      simp [hom_trivializationAt_baseSet, h₃]
    simp [inCoordinates, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_def_of_notMem _ hhom,
      Trivialization.linearMapAt_def_of_notMem _ h₃]

/-- Over the base sets of the source trivializations at `x₀`, the coordinate expression of a
bilinear fibre map with values in a fixed space, evaluated on the coordinates of two fibre vectors,
is the value of the fibre map on them. -/
theorem ContinuousLinearMap.inCoordinates_apply_continuousLinearMapAt₂_eq_apply {x₀ x : B}
    (h₁ : x ∈ (trivializationAt F₁ E₁ x₀).baseSet) (h₂ : x ∈ (trivializationAt F₂ E₂ x₀).baseSet)
    (ϕ : E₁ x →L[𝕜] E₂ x →L[𝕜] F₃) (v : E₁ x) (w : E₂ x) :
    inCoordinates F₁ E₁ (F₂ →L[𝕜] F₃) (fun x ↦ E₂ x →L[𝕜] F₃) x₀ x x₀ x ϕ
        ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt 𝕜 x v)
        ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt 𝕜 x w) = ϕ v w := by
  rw [inCoordinates_apply_continuousLinearMapAt₂ (E₃ := Bundle.Trivial B F₃) h₁ h₂]
  simp

end TwoVariables

section HomFrame
variable {𝕜 B F G : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V L : B → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [∀ x, AddCommGroup (L x)] [∀ x, Module 𝕜 (L x)] [∀ x, TopologicalSpace (L x)]
  [TopologicalSpace (TotalSpace G L)] [FiberBundle G L] [VectorBundle 𝕜 G L]
  [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul 𝕜 (L x)]

/-- The native Hom frame is the induced arrow equivalence on original fibres. -/
theorem Bundle.Trivialization.continuousLinearEquivAt_continuousLinearMap (e : Trivialization F
  (π F V))
    [MemTrivializationAtlas e] (d : Trivialization G (π G L))
    [MemTrivializationAtlas d] {x : B} (hx : x ∈ e.baseSet ∩ d.baseSet) :
    (e.continuousLinearMap (RingHom.id 𝕜) d).continuousLinearEquivAt 𝕜 x (by simpa using hx) =
      (e.continuousLinearEquivAt 𝕜 x hx.1).arrowCongr
        (d.continuousLinearEquivAt 𝕜 x hx.2) := by
  ext T v
  simp only [Trivialization.continuousLinearEquivAt_apply,
    Trivialization.continuousLinearMap_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.arrowCongr_apply]
  rw [e.symmL_apply hx.1, Trivialization.continuousLinearEquivAt_symm_apply]
  simp [Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 d hx.2]

/-- Read in the preferred trivializations at `x₀`, the value at `v ∈ V x` of the Hom-bundle vector
with coordinates `T` is `T` applied to the coordinates of `v`. -/
theorem TauCeti.hom_trivializationAt_symm_apply {x₀ x : B}
    (hV : x ∈ (trivializationAt F V x₀).baseSet) (hL : x ∈ (trivializationAt G L x₀).baseSet)
    (T : F →L[𝕜] G) (v : V x) :
    (trivializationAt G L x₀
        ⟨x, (trivializationAt (F →L[𝕜] G) (fun x ↦ V x →L[𝕜] L x) x₀).symm x T v⟩).2 =
      T (trivializationAt F V x₀ ⟨x, v⟩).2 := by
  -- `T` is the reading of `(trivializationAt _ _ x₀).symm x T` in the trivializations at `x₀`.
  have hT : (trivializationAt (F →L[𝕜] G) (fun x ↦ V x →L[𝕜] L x) x₀
      ⟨x, (trivializationAt (F →L[𝕜] G) (fun x ↦ V x →L[𝕜] L x) x₀).symm x T⟩).2 = T := by
    rw [Trivialization.apply_mk_symm _ (by exact ⟨hV, hL⟩)]
  rw [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates_eq hV hL] at hT
  conv_rhs => rw [← hT]
  simp [hV]

end HomFrame

section ScalarExtensionHom

variable {𝕜 𝕜' B F G : Type*} [NontriviallyNormedField 𝕜]
  [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace 𝕜' G] [IsScalarTower 𝕜 𝕜' G]
  {V W : B → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, Module 𝕜' (W x)]
  [∀ x, IsScalarTower 𝕜 𝕜' (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [∀ x, ContinuousConstSMul 𝕜' (W x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle 𝕜 G W] [VectorBundle 𝕜' G W]

/-- Homomorphisms into a bundle admitting a scalar extension form a vector bundle over the
larger field, acting on their values. The source bundle is only over the smaller field. -/
noncomputable instance (priority := 50) Bundle.ContinuousLinearMap.vectorBundleOfNormedAlgebra :
    VectorBundle 𝕜' (F →L[𝕜] G) (fun x ↦ V x →L[𝕜] W x) := by
  apply VectorBundle.ofLinear 𝕜 𝕜' (F →L[𝕜] G) (fun x ↦ V x →L[𝕜] W x)
  intro e he
  obtain ⟨e', ⟨e₁, e₂, he₁, he₂, rfl⟩, rfl⟩ := he.out
  let := he₁
  let := he₂
  -- The native prebundle atlas consists of exactly these induced Hom trivializations.
  change (e₁.continuousLinearMap (RingHom.id 𝕜) e₂).IsLinear 𝕜'
  refine ⟨fun b hb ↦ ⟨((e₁.continuousLinearMap (RingHom.id 𝕜) e₂).linear 𝕜 hb).map_add, ?_⟩⟩
  intro c v
  ext u
  simp only [Bundle.Trivialization.continuousLinearMap_apply, ContinuousLinearMap.comp_apply,
    smul_apply]
  simpa only [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 e₂ hb.2] using
    (e₂.linear 𝕜' hb.2).map_smul c (v (e₁.symmL 𝕜 b u))

end ScalarExtensionHom

section InCoordinates

variable {𝕜 B B' F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [TopologicalSpace B']
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {E₂ : B' → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {E₃ : B' → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)]
  [∀ x, TopologicalSpace (E₃ x)] [TopologicalSpace (TotalSpace F₃ E₃)]
  [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]

/-- Read in the trivializations of a fibrewise product bundle, a linear map into the product is the
pair of the readings of its two components, at every point of both base sets. -/
theorem ContinuousLinearMap.inCoordinates_prod_eq {x₀ x : B} {y₀ y : B'}
    (hy₂ : y ∈ (trivializationAt F₂ E₂ y₀).baseSet)
    (hy₃ : y ∈ (trivializationAt F₃ E₃ y₀).baseSet) (ϕ : E₁ x →L[𝕜] (E₂ ×ᵇ E₃) y) :
    inCoordinates F₁ E₁ (F₂ × F₃) (E₂ ×ᵇ E₃) x₀ x y₀ y ϕ =
      (inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ((ContinuousLinearMap.fst 𝕜 _ _).comp ϕ)).prod
        (inCoordinates F₁ E₁ F₃ E₃ x₀ x y₀ y ((ContinuousLinearMap.snd 𝕜 _ _).comp ϕ)) := by
  have hy : y ∈ ((trivializationAt F₂ E₂ y₀).prod (trivializationAt F₃ E₃ y₀)).baseSet := ⟨hy₂, hy₃⟩
  -- The preferred trivializations of `E₂ ×ᵇ E₃` are the products of those of `E₂` and `E₃`, by
  -- the definition of the instance `FiberBundle.prod`.
  have he : trivializationAt (F₂ × F₃) (E₂ ×ᵇ E₃) y₀ =
      (trivializationAt F₂ E₂ y₀).prod (trivializationAt F₃ E₃ y₀) := rfl
  rw [inCoordinates, inCoordinates, inCoordinates,
    ← Trivialization.coe_continuousLinearEquivAt_eq' (trivializationAt (F₂ × F₃) (E₂ ×ᵇ E₃) y₀) hy,
    ← Trivialization.coe_continuousLinearEquivAt_eq' _ hy₂,
    ← Trivialization.coe_continuousLinearEquivAt_eq' _ hy₃]
  simp only [he, Trivialization.continuousLinearEquivAt_prod]
  ext v <;> simp

/-- Read in the trivializations of a fibrewise product bundle, the `prod` of two linear maps is the
pair of their readings, at every point of both base sets. -/
theorem ContinuousLinearMap.inCoordinates_prod {x₀ x : B} {y₀ y : B'}
    (hy₂ : y ∈ (trivializationAt F₂ E₂ y₀).baseSet)
    (hy₃ : y ∈ (trivializationAt F₃ E₃ y₀).baseSet) (ϕ : E₁ x →L[𝕜] E₂ y)
    (ψ : E₁ x →L[𝕜] E₃ y) :
    inCoordinates F₁ E₁ (F₂ × F₃) (E₂ ×ᵇ E₃) x₀ x y₀ y
        (ϕ.prod ψ : E₁ x →L[𝕜] (E₂ ×ᵇ E₃) y) =
      (inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ).prod (inCoordinates F₁ E₁ F₃ E₃ x₀ x y₀ y ψ) :=
  by rw [inCoordinates_prod_eq hy₂ hy₃, fst_comp_prod, snd_comp_prod]

/-- Precomposition with a linear map `A : E₁ x → E₂ y` sends functionals on `E₂ y` with values in a
fixed space `F₃` to functionals on `E₁ x`. Read in the trivializations of the Hom bundles, it is
precomposition with the reading of `A`. At points outside the base sets both sides vanish. -/
theorem ContinuousLinearMap.inCoordinates_precomp (x₀ x : B) (y₀ y : B') (A : E₁ x →L[𝕜] E₂ y) :
    inCoordinates (F₂ →L[𝕜] F₃) (fun y ↦ E₂ y →L[𝕜] Trivial B' F₃ y)
        (F₁ →L[𝕜] F₃) (fun x ↦ E₁ x →L[𝕜] Trivial B F₃ x) y₀ y x₀ x (precomp F₃ A) =
      precomp F₃ (inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y A) := by
  ext p v
  -- The preferred trivialization of the Hom bundle is induced by those of its two factors, by the
  -- definition of its fibre bundle structure.
  have hp : (trivializationAt (F₂ →L[𝕜] F₃) (fun y ↦ E₂ y →L[𝕜] Trivial B' F₃ y) y₀).symmL 𝕜 y p =
      ((trivializationAt F₃ (Trivial B' F₃) y₀).symmL 𝕜 y).comp
        (p.comp ((trivializationAt F₂ E₂ y₀).continuousLinearMapAt 𝕜 y)) :=
    Trivialization.continuousLinearMap_symmL _ _ y p
  have hb : (trivializationAt (F₁ →L[𝕜] F₃) (fun x ↦ E₁ x →L[𝕜] Trivial B F₃ x) x₀).baseSet =
      (trivializationAt F₁ E₁ x₀).baseSet := by
    simp [hom_trivializationAt_baseSet]
  by_cases hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet
  · rw [inCoordinates, comp_apply, comp_apply, hp,
      Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ (hb ▸ hx), hom_trivializationAt_apply]
    simp only [inCoordinates, comp_apply, precomp_apply,
      Bundle.Trivial.eq_trivialization B F₃ (trivializationAt F₃ (Trivial B F₃) _),
      Bundle.Trivial.eq_trivialization B' F₃ (trivializationAt F₃ (Trivial B' F₃) _),
      Bundle.Trivial.continuousLinearMapAt_trivialization, Bundle.Trivial.symmL_trivialization,
      id_apply]
  · have h₀ : inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y A v = 0 := by
      rw [inCoordinates, comp_apply, comp_apply, Trivialization.symmL_apply_of_notMem _ hx,
        map_zero, map_zero]
    rw [precomp_apply, comp_apply, h₀, map_zero, inCoordinates, comp_apply, comp_apply,
      Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_def_of_notMem _ (hb ▸ hx), LinearMap.zero_apply, zero_apply]

end InCoordinates
