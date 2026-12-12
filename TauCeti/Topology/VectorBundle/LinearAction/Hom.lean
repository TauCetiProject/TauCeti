/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.LinearAction.Constructions

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bundles of homomorphisms and dual bundles of `G`-vector bundles

Let a group `G` act on two vector bundles `E₁ → M` and `E₂ → M` by linear isomorphisms of the
fibres covering one action on `M` (`TauCeti.LinearBundleAction`). Then `G` acts on the bundle of
homomorphisms `y ↦ (E₁ y →L E₂ y)` by conjugation: `g` maps a homomorphism `φ` over `g⁻¹ • y` to
`Φ₂ g y ∘ φ ∘ (Φ₁ g y)⁻¹` over `y` (`TauCeti.LinearBundleAction.hom`). Taking for `E₂` the trivial
line with the trivial action gives the action on the dual bundle `y ↦ (E₁ y)*`, by which `g` maps a
functional `ψ` over `g⁻¹ • y` to `ψ ∘ (Φ₁ g y)⁻¹` (`TauCeti.LinearBundleAction.dual`). The fixed
points of the action on homomorphisms are the equivariant bundle maps
(`TauCeti.LinearBundleAction.hom_apply_eq_iff`), the bundle maps averaged in
`TauCeti.Topology.VectorBundle.LinearAction.HomAverage`.

The continuity of the action on the total space of the Hom bundle, which the definition of a
`G`-vector bundle requires, holds when both bundles have finite rank. It is checked in charts: read
in trivializations, the fibre maps of `g` and their inverses form continuous families of operators
in `(g, y)` (`TauCeti.LinearBundleAction.continuousOn_continuousLinearMapAt_comp_apply_comp_symmL`
and `TauCeti.LinearBundleAction.continuousOn_continuousLinearMapAt_comp_symm_comp_symmL`), since a
family of operators on a finite-dimensional space is continuous in the operator norm as soon as it
is continuous vector by vector. Conjugating the chart expression of a homomorphism by these two
families gives the chart expression of its image.

## Main definitions

* `TauCeti.LinearBundleAction.hom`: the action on the bundle of homomorphisms between two
  `G`-vector bundles of finite rank.
* `TauCeti.LinearBundleAction.dual`: the action on the dual bundle of a `G`-vector bundle of finite
  rank.

## Main results

* `TauCeti.LinearBundleAction.hom_apply`, `TauCeti.LinearBundleAction.dual_apply`: the fibre maps
  of the two constructions.
* `TauCeti.LinearBundleAction.hom_apply_eq_iff`: a bundle map is fixed by the action on
  homomorphisms exactly when it is equivariant.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (`G`-vector bundles and the
  operations on them).
-/

public section

noncomputable section

open Bundle Set
open scoped Topology

namespace TauCeti

namespace LinearBundleAction

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace M]
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]

section Coordinates

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  (Φ : LinearBundleAction 𝕜 F E G)

omit [VectorBundle 𝕜 F E] in
/-- **The inverse fibre maps are continuous in charts.** Read in linear trivializations `e'` at the
source and `e` at the target, the inverse fibre maps `(Φ g y)⁻¹ : E y → E (g⁻¹ • y)` form a
continuous family of operators on the model fibre, on the set of pairs `(g, y)` with `y` in the
base set of `e'` and `g⁻¹ • y` in the base set of `e`, when the model fibre is finite-dimensional
over a complete field. -/
theorem continuousOn_continuousLinearMapAt_comp_symm_comp_symmL [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F] (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜] :
    ContinuousOn (fun q : G × M ↦ (e.continuousLinearMapAt 𝕜 (q.1⁻¹ • q.2)).comp
      (((Φ q.1 q.2).symm : E q.2 →L[𝕜] E (q.1⁻¹ • q.2)).comp (e'.symmL 𝕜 q.2)))
      {q | q.2 ∈ e'.baseSet ∧ q.1⁻¹ • q.2 ∈ e.baseSet} := by
  refine continuousOn_clm_apply.2 fun v ↦ ?_
  -- Pointwise, the map is `(g, y) ↦ (e ((Φ g y)⁻¹ (e'⁻¹ (y, v)))).2`.
  have hsymm : ContinuousOn (fun q : G × M ↦ TotalSpace.mk' F q.2 (e'.symm q.2 v))
      {q | q.2 ∈ e'.baseSet ∧ q.1⁻¹ • q.2 ∈ e.baseSet} :=
    e'.continuousOn_symm.comp (continuous_snd.prodMk continuous_const).continuousOn
      fun q hq ↦ ⟨hq.1, mem_univ v⟩
  have hmove := Φ.continuous_symm.comp_continuousOn (continuousOn_fst.prodMk hsymm)
  have hcoord : ContinuousOn (fun q : G × M ↦
      (e (TotalSpace.mk' F (q.1⁻¹ • q.2) ((Φ q.1 q.2).symm (e'.symm q.2 v)))).2)
      {q | q.2 ∈ e'.baseSet ∧ q.1⁻¹ • q.2 ∈ e.baseSet} :=
    continuous_snd.comp_continuousOn <| e.continuousOn.comp hmove fun q hq ↦ e.mem_source.2 hq.2
  refine hcoord.congr fun q hq ↦ ?_
  simp [e'.symmL_apply hq.1, e.continuousLinearMapAt_apply_of_mem 𝕜 hq.2]

/-- **The fibre maps are continuous in charts.** Read in linear trivializations `e` at the source
and `e'` at the target, the fibre maps `Φ g y : E (g⁻¹ • y) → E y` form a continuous family of
operators on the model fibre, on the set of pairs `(g, y)` with `y` in the base set of `e'` and
`g⁻¹ • y` in the base set of `e`, when the model fibre is finite-dimensional over a complete field
and inversion on `G` is continuous. -/
theorem continuousOn_continuousLinearMapAt_comp_apply_comp_symmL [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F] [ContinuousInv G] (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜]
    [e'.IsLinear 𝕜] :
    ContinuousOn (fun q : G × M ↦ (e'.continuousLinearMapAt 𝕜 q.2).comp
      ((Φ q.1 q.2 : E (q.1⁻¹ • q.2) →L[𝕜] E q.2).comp (e.symmL 𝕜 (q.1⁻¹ • q.2))))
      {q | q.2 ∈ e'.baseSet ∧ q.1⁻¹ • q.2 ∈ e.baseSet} := by
  refine continuousOn_clm_apply.2 fun v ↦ ?_
  -- The vector with coordinates `v` in `e` over `g⁻¹ • y` depends continuously on `(g, y)`.
  have hsymm : ContinuousOn (fun q : G × M ↦ TotalSpace.mk' F (q.1⁻¹ • q.2)
      (e.symm (q.1⁻¹ • q.2) v)) {q | q.2 ∈ e'.baseSet ∧ q.1⁻¹ • q.2 ∈ e.baseSet} :=
    e.continuousOn_symm.comp (Φ.continuous_inv_smul.prodMk continuous_const).continuousOn
      fun q hq ↦ ⟨hq.2, mem_univ v⟩
  -- Its image under `Φ g` is its image under the inverse fibre map of `g⁻¹`.
  have hmove : ContinuousOn (fun q : G × M ↦ TotalSpace.mk' F q.2
      (Φ q.1 q.2 (e.symm (q.1⁻¹ • q.2) v))) {q | q.2 ∈ e'.baseSet ∧ q.1⁻¹ • q.2 ∈ e.baseSet} :=
    (Φ.continuous_symm.comp_continuousOn (continuousOn_fst.inv.prodMk hsymm)).congr fun q _ ↦
      Φ.totalSpaceMk_apply q.1 q.2 _
  have hcoord : ContinuousOn (fun q : G × M ↦
      (e' (TotalSpace.mk' F q.2 (Φ q.1 q.2 (e.symm (q.1⁻¹ • q.2) v)))).2)
      {q | q.2 ∈ e'.baseSet ∧ q.1⁻¹ • q.2 ∈ e.baseSet} :=
    continuous_snd.comp_continuousOn <| e'.continuousOn.comp hmove fun q hq ↦ e'.mem_source.2 hq.1
  refine hcoord.congr fun q hq ↦ ?_
  simp [e.symmL_apply hq.2, e'.continuousLinearMapAt_apply_of_mem 𝕜 hq.1]

end Coordinates

section ChartNeighbourhood

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [TopologicalSpace F₂]
  {E₁ E₂ : M → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂]
  (Φ₁ : LinearBundleAction 𝕜 F₁ E₁ G)

include Φ₁ in
/-- **Chart neighbourhoods for two bundles.** Near `(g₀, y₀)`, the point `y` lies in the base sets
of the preferred trivializations of two bundles `E₁` and `E₂` at `y₀`, and `g⁻¹ • y` lies in their
base sets at `g₀⁻¹ • y₀`. -/
theorem eventually_mem_baseSet_inter (g₀ : G) (y₀ : M) :
    ∀ᶠ p : G × M in 𝓝 (g₀, y₀),
      p.2 ∈ (trivializationAt F₁ E₁ y₀).baseSet ∩ (trivializationAt F₂ E₂ y₀).baseSet ∧
        p.1⁻¹ • p.2 ∈ (trivializationAt F₁ E₁ (g₀⁻¹ • y₀)).baseSet ∩
          (trivializationAt F₂ E₂ (g₀⁻¹ • y₀)).baseSet :=
  ((continuous_snd.isOpen_preimage _
      ((trivializationAt F₁ E₁ y₀).open_baseSet.inter
        (trivializationAt F₂ E₂ y₀).open_baseSet)).inter
    (Φ₁.continuous_inv_smul.isOpen_preimage _
      ((trivializationAt F₁ E₁ (g₀⁻¹ • y₀)).open_baseSet.inter
        (trivializationAt F₂ E₂ (g₀⁻¹ • y₀)).open_baseSet))).mem_nhds
    ⟨⟨mem_baseSet_trivializationAt F₁ E₁ y₀, mem_baseSet_trivializationAt F₂ E₂ y₀⟩,
      mem_baseSet_trivializationAt F₁ E₁ _, mem_baseSet_trivializationAt F₂ E₂ _⟩

end ChartNeighbourhood

section Hom

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ E₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, NormedSpace 𝕜 (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, NormedSpace 𝕜 (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  (Φ₁ : LinearBundleAction 𝕜 F₁ E₁ G) (Φ₂ : LinearBundleAction 𝕜 F₂ E₂ G)

/-- **Continuity of the conjugation action on the Hom bundle.** For bundles of finite rank over a
complete field, the map sending `g` and a homomorphism `φ` over `y` to the homomorphism
`(Φ₂ g y)⁻¹ ∘ φ ∘ Φ₁ g y` over `g⁻¹ • y` is continuous on `G` times the total space of the Hom
bundle. -/
private theorem continuous_homSymm [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    [FiniteDimensional 𝕜 F₂] [ContinuousInv G] :
    Continuous fun q : G × TotalSpace (F₁ →L[𝕜] F₂) (fun y ↦ E₁ y →L[𝕜] E₂ y) ↦
      TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (q.1⁻¹ • q.2.proj)
        (((Φ₂ q.1 q.2.proj).symm : E₂ q.2.proj →L[𝕜] E₂ (q.1⁻¹ • q.2.proj)).comp
          (q.2.snd.comp (Φ₁ q.1 q.2.proj : E₁ (q.1⁻¹ • q.2.proj) →L[𝕜] E₁ q.2.proj))) := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  rw [continuousAt_hom_bundle]
  have hproj : Continuous fun q : G × TotalSpace (F₁ →L[𝕜] F₂) (fun y ↦ E₁ y →L[𝕜] E₂ y) ↦
      (q.1, q.2.proj) :=
    continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp continuous_snd)
  refine ⟨(Φ₁.continuous_inv_smul.comp hproj).continuousAt, ?_⟩
  set y₀ := q₀.2.proj
  set x₀ := q₀.1⁻¹ • y₀
  set a₁ := trivializationAt F₁ E₁ x₀
  set a₂ := trivializationAt F₂ E₂ x₀
  set b₁ := trivializationAt F₁ E₁ y₀
  set b₂ := trivializationAt F₂ E₂ y₀
  -- The set of pairs `(g, y)` on which all four charts are defined is a neighbourhood of
  -- `(g₀, y₀)`.
  have hU : ∀ᶠ p : G × M in 𝓝 (q₀.1, y₀),
      p.2 ∈ b₁.baseSet ∩ b₂.baseSet ∧ p.1⁻¹ • p.2 ∈ a₁.baseSet ∩ a₂.baseSet :=
    Φ₁.eventually_mem_baseSet_inter q₀.1 y₀
  -- The three factors: the inverse fibre map of `E₂` and the fibre map of `E₁` read in charts,
  -- and the homomorphism read in the charts at `y₀`.
  have hA := ((Φ₂.continuousOn_continuousLinearMapAt_comp_symm_comp_symmL a₂ b₂).continuousAt
    (Filter.mem_of_superset hU fun p hp ↦ ⟨hp.1.2, hp.2.2⟩)).comp_of_eq hproj.continuousAt rfl
  have hC := ((Φ₁.continuousOn_continuousLinearMapAt_comp_apply_comp_symmL a₁ b₁).continuousAt
    (Filter.mem_of_superset hU fun p hp ↦ ⟨hp.1.1, hp.2.1⟩)).comp_of_eq hproj.continuousAt rfl
  have hB : ContinuousAt (fun q : G × TotalSpace (F₁ →L[𝕜] F₂) (fun y ↦ E₁ y →L[𝕜] E₂ y) ↦
      ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ y₀ q.2.proj y₀ q.2.proj q.2.snd) q₀ :=
    ((continuousAt_hom_bundle (RingHom.id 𝕜) (fun φ ↦ φ) (x₀ := q₀.2)).1
      continuousAt_id).2.comp_of_eq continuous_snd.continuousAt rfl
  refine ((hA.clm_comp hB).clm_comp hC).congr ?_
  filter_upwards [hproj.continuousAt.preimage_mem_nhds hU] with q hq
  -- Between the charts, the chart maps at the intermediate points cancel.
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [b₁.symmL_continuousLinearMapAt hq.1.1, b₂.symmL_continuousLinearMapAt hq.1.2]

/-- **The bundle of homomorphisms between two `G`-vector bundles.** For actions `Φ₁` and `Φ₂` of
`G` on bundles `E₁` and `E₂` of finite rank over a complete field, `g` maps a homomorphism
`φ : E₁ (g⁻¹ • y) → E₂ (g⁻¹ • y)` to `Φ₂ g y ∘ φ ∘ (Φ₁ g y)⁻¹ : E₁ y → E₂ y`. -/
def hom [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂] [ContinuousInv G] :
    LinearBundleAction 𝕜 (F₁ →L[𝕜] F₂) (fun y ↦ E₁ y →L[𝕜] E₂ y) G where
  toFun g y := (Φ₁ g y).arrowCongr (Φ₂ g y)
  map_one' s y := by
    ext v
    -- Moving `v` back by `1`, applying `s` and moving forward by `1` returns `s y v`, as points
    -- of the total space.
    have h₁ := congrArg (fun q : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ q.proj (s q.proj q.snd))
      (Φ₁.totalSpaceMk_symm_one y v)
    have h₂ := Φ₂.totalSpaceMk_symm_one y (s y v)
    rw [← h₂] at h₁
    simp [TotalSpace.mk_inj.1 h₁]
  map_mul' g h s y := by
    ext v
    -- Moving `v` back by `g * h` is moving it back by `g` and then by `h`.
    have h₁ := Φ₁.totalSpaceMk_symm_mul g h y v
    have h₂ := congrArg (fun q : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ q.proj (s q.proj q.snd)) h₁
    simpa using Φ₂.apply_mul_of_totalSpaceMk_eq g h y h₂
  continuous_symm' := Φ₁.continuous_homSymm Φ₂

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂] [ContinuousInv G]

/-- The fibre maps of the bundle of homomorphisms conjugate by the fibre maps of the two
bundles. -/
@[simp]
theorem hom_apply (g : G) (y : M) (φ : E₁ (g⁻¹ • y) →L[𝕜] E₂ (g⁻¹ • y)) :
    Φ₁.hom Φ₂ g y φ =
      (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp (φ.comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y))) :=
  (rfl)

/-- The inverse fibre maps of the bundle of homomorphisms conjugate by the inverse fibre maps of
the two bundles. -/
@[simp]
theorem hom_symm_apply (g : G) (y : M) (φ : E₁ y →L[𝕜] E₂ y) :
    (Φ₁.hom Φ₂ g y).symm φ =
      ((Φ₂ g y).symm : E₂ y →L[𝕜] E₂ (g⁻¹ • y)).comp (φ.comp (Φ₁ g y : E₁ (g⁻¹ • y) →L[𝕜] E₁ y)) :=
  (rfl)

/-- **The fixed points of the action on homomorphisms are the equivariant bundle maps.** A bundle
map `s` is fixed by `g` over `y` exactly when `s y (Φ₁ g y w) = Φ₂ g y (s (g⁻¹ • y) w)` for every
vector `w` over `g⁻¹ • y`. -/
theorem hom_apply_eq_iff (s : ∀ y, E₁ y →L[𝕜] E₂ y) (g : G) (y : M) :
    Φ₁.hom Φ₂ g y (s (g⁻¹ • y)) = s y ↔
      ∀ w : E₁ (g⁻¹ • y), s y (Φ₁ g y w) = Φ₂ g y (s (g⁻¹ • y) w) := by
  refine ⟨fun h w ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    simp
  · ext v
    simp [← h]

end Hom

section Dual

variable [ContinuousInv G] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  (Φ : LinearBundleAction 𝕜 F E G)

/-- **The dual of a `G`-vector bundle.** For an action `Φ` of `G` on a bundle `E` of finite rank
over a complete field, `g` maps a continuous linear functional `ψ` on the fibre over `g⁻¹ • y` to
the functional `ψ ∘ (Φ g y)⁻¹` on the fibre over `y`. It is the action on homomorphisms into the
trivial line, on which `G` acts trivially. -/
def dual [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] :
    LinearBundleAction 𝕜 (StrongDual 𝕜 F) (fun y ↦ StrongDual 𝕜 (E y)) G :=
  -- The action on the base is continuous, as `Φ` is, so the trivial line carries the trivial
  -- action.
  have := Φ.continuousSMul
  Φ.hom (trivial M (ContRepresentation.trivial 𝕜 G 𝕜) continuous_snd)

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

/-- The fibre maps of the dual bundle precompose with the inverse fibre maps of the bundle. -/
@[simp]
theorem dual_apply (g : G) (y : M) (ψ : StrongDual 𝕜 (E (g⁻¹ • y))) :
    Φ.dual g y ψ = ψ.comp ((Φ g y).symm : E y →L[𝕜] E (g⁻¹ • y)) := by
  have := Φ.continuousSMul
  rw [dual, hom_apply]
  ext v
  -- The fibres `Trivial M 𝕜 y` of the trivial line are `𝕜` only up to unfolding `Trivial`, so the
  -- fibre map of the trivial line is evaluated by `trivial_apply` directly rather than by `simp`.
  exact (trivial_apply (M := M) (ContRepresentation.trivial 𝕜 G 𝕜) continuous_snd g y _).trans
    (ContRepresentation.trivial_apply (R := 𝕜) g _)

/-- The inverse fibre maps of the dual bundle precompose with the fibre maps of the bundle. -/
@[simp]
theorem dual_symm_apply (g : G) (y : M) (ψ : StrongDual 𝕜 (E y)) :
    (Φ.dual g y).symm ψ = ψ.comp (Φ g y : E (g⁻¹ • y) →L[𝕜] E y) := by
  have := Φ.continuousSMul
  rw [dual, hom_symm_apply]
  ext v
  -- As in `dual_apply`, the inverse fibre map of the trivial line is evaluated by
  -- `trivial_symm_apply` directly, as its fibres are `𝕜` only up to unfolding `Trivial`.
  exact (trivial_symm_apply (M := M) (ContRepresentation.trivial 𝕜 G 𝕜) continuous_snd g y _).trans
    (ContRepresentation.trivial_apply (R := 𝕜) g⁻¹ _)

end Dual

end LinearBundleAction

end TauCeti
