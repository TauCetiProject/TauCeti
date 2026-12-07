/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.GFiniteDensity
public import TauCeti.Topology.VectorBundle.ContinuousSection.Span
public import TauCeti.Topology.VectorBundle.IsometricAction

/-!
# The representation of a group on the continuous sections of a vector bundle

Let a group `G` act continuously on a compact space `M` (each `g • ·` is continuous), and on a
vector bundle `E → M` of finite rank by linear isometries of the fibres covering this action
(`TauCeti.IsometricBundleAction`), the fibre norm being continuous on the total space. Then `g`
moves a continuous section `s` of `E` to the continuous section `y ↦ Φ g y (s (g⁻¹ • y))`
(`TauCeti.IsometricBundleAction.continuous_section`), and this is a representation of `G` on the
Banach space `Γ(E) = TauCeti.ContinuousSection 𝕜 F E` of continuous sections with the sup norm,
by linear isometries (`TauCeti.IsometricBundleAction.continuousSectionRepresentation`):

`(π g s)(y) = Φ g y (s (g⁻¹ • y))`
(`TauCeti.IsometricBundleAction.continuousSectionRepresentation_apply`).

When `G` is a topological group acting continuously on continuous sections, in the sense that
moving a continuous section gives a continuous family of vectors `(g, y) ↦ Φ g y (s (g⁻¹ • y))`,
the representation is strongly continuous, and even jointly continuous in `(s, g)`
(`TauCeti.IsometricBundleAction.continuous_continuousSectionRepresentation`): this is the
transport of continuous sections along continuous families of bundle maps
(`TauCeti.ContinuousSection.continuous_compBundleMap`), and needs no density argument since the base
is compact. For a compact group, over `ℝ` or `ℂ`, the `G`-finite continuous sections, whose orbits
span finite-dimensional subspaces, are therefore dense in `Γ(E)` for the sup norm
(`TauCeti.IsometricBundleAction.dense_gFiniteSubmodule_continuousSectionRepresentation`). This is
the approximation by `G`-finite sections from which Segal constructs equivariant embeddings of
`G`-vector bundles into trivial bundles with a representation as fibre. Over a compact Hausdorff
base, finitely many `G`-finite sections span every fibre
(`TauCeti.ContinuousSection.exists_finite_span_apply_eq_top`), so the span of their orbits
is a finite-dimensional subrepresentation `W` whose values fill every fibre
(`TauCeti.IsometricBundleAction.exists_finiteDimensional_subrepresentation_forall_exists_apply_eq`),
so that the equivariant evaluation `(y, w) ↦ w y` maps the trivial bundle `M × W` onto `E`.

## Main definitions

* `TauCeti.IsometricBundleAction.continuousSectionRepresentation`: the representation on
  continuous sections.

## Main results

* `TauCeti.IsometricBundleAction.norm_continuousSectionRepresentation_apply`: each `π g` is an
  isometry for the sup norm.
* `TauCeti.IsometricBundleAction.mem_invariants_continuousSectionRepresentation_iff`: the invariant
  vectors are the invariant sections.
* `TauCeti.IsometricBundleAction.continuous_continuousSectionRepresentation` and
  `TauCeti.IsometricBundleAction.continuous_continuousSectionRepresentation_apply`: joint and strong
  continuity.
* `TauCeti.IsometricBundleAction.dense_gFiniteSubmodule_continuousSectionRepresentation`: density
  of the `G`-finite continuous sections for a compact group.
* `TauCeti.IsometricBundleAction.exists_finiteDimensional_subrepresentation_forall_exists_apply_eq`:
  a finite-dimensional subrepresentation of continuous sections whose values fill every fibre.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968) (`G`-vector bundles, and their
  embedding in trivial bundles through `G`-finite sections).
* M. F. Atiyah, *K-Theory*, Benjamin, 1967, Chapter I (the Banach space `Γ(E)` of continuous
  sections of a vector bundle over a compact space).
-/

public section

noncomputable section

open Bundle Set

namespace TauCeti

namespace IsometricBundleAction

/-! ### The representation on continuous sections -/

section Representation

variable {𝕜 M F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {G : Type*} [Group G] [MulAction G M] (Φ : IsometricBundleAction 𝕜 F E G)

/-- **Moving a continuous section.** For an action by homeomorphisms of the base and a bundle of
finite rank, the section `y ↦ Φ g y (s (g⁻¹ • y))` moved by `g` from a continuous section `s` is
continuous. -/
theorem continuous_section [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContinuousConstSMul G M]
    (g : G) {s : ∀ x, E x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) :
    Continuous fun y ↦ TotalSpace.mk' F y (Φ g y (s (g⁻¹ • y))) :=
  (Φ.isContinuousBundleMap g).continuous_section (continuous_const_smul g⁻¹) hs

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContinuousConstSMul G M] [CompactSpace M]
  [ContinuousFiberNorm F E]

/-- **The continuous-section representation.** An action of `G` on a vector bundle `E` of finite
rank over a compact space, by linear isometries of the fibres covering an action by homeomorphisms
of the base, acts on the Banach space of continuous sections of `E` with the sup norm by moving
sections: `(π g s)(y) = Φ g y (s (g⁻¹ • y))`. Each `π g` is the transport of continuous sections
along the bundle map `Φ g` covering `y ↦ g⁻¹ • y` (`TauCeti.ContinuousSection.compBundleMapₗᵢ`). -/
def continuousSectionRepresentation : ContRepresentation 𝕜 G (ContinuousSection 𝕜 F E) :=
  .ofMonoidHom
    { toFun g := (ContinuousSection.compBundleMapₗᵢ (MulAction.surjective g⁻¹) (Φ g)
          fun _ hs ↦ Φ.continuous_section g hs).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun s ↦ ContinuousSection.ext fun y ↦ by
        rw [LinearIsometry.coe_toContinuousLinearMap, ContinuousSection.compBundleMapₗᵢ_apply,
          one_apply_eq_self]
        exact Φ.map_one s y
      map_mul' g h := ContinuousLinearMap.ext fun s ↦ ContinuousSection.ext fun y ↦ by
        simp only [mul_apply_eq_comp, LinearIsometry.coe_toContinuousLinearMap,
          ContinuousSection.compBundleMapₗᵢ_apply]
        exact Φ.map_mul g h s y }

/-- `π g` moves a continuous section `s` to `y ↦ Φ g y (s (g⁻¹ • y))`. -/
@[simp]
theorem continuousSectionRepresentation_apply (g : G) (s : ContinuousSection 𝕜 F E) (y : M) :
    Φ.continuousSectionRepresentation g s y = Φ g y (s (g⁻¹ • y)) :=
  ContinuousSection.compBundleMapₗᵢ_apply _ _ _ s y

/-- Each `π g` is an isometry for the sup norm. -/
@[simp]
theorem norm_continuousSectionRepresentation_apply (g : G) (s : ContinuousSection 𝕜 F E) :
    ‖Φ.continuousSectionRepresentation g s‖ = ‖s‖ :=
  (ContinuousSection.compBundleMapₗᵢ (MulAction.surjective g⁻¹) (Φ g)
    fun _ hs ↦ Φ.continuous_section g hs).norm_map s

/-- **The invariant sections.** A continuous section is fixed by every `π g` exactly when it is
invariant: `Φ g y (s (g⁻¹ • y)) = s y` for every `g` and every `y`. -/
theorem mem_invariants_continuousSectionRepresentation_iff {s : ContinuousSection 𝕜 F E} :
    s ∈ Φ.continuousSectionRepresentation.invariants ↔
      ∀ (g : G) (y : M), Φ g y (s (g⁻¹ • y)) = s y := by
  simp only [ContRepresentation.mem_invariants, ContinuousSection.ext_iff,
    continuousSectionRepresentation_apply]

end Representation

/-! ### Strong continuity -/

section Continuity

variable {𝕜 M F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [TopologicalSpace M]
  [CompactSpace M] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {G : Type*} [Group G] [MulAction G M] [ContinuousConstSMul G M] [TopologicalSpace G]
  (Φ : IsometricBundleAction 𝕜 F E G)

/-- **Strong continuity of the continuous-section representation.** Suppose the action is
continuous on continuous sections: moving a continuous section `s` gives a continuous family of
vectors `(g, y) ↦ Φ g y (s (g⁻¹ • y))`. Then every orbit `g ↦ π g s` is continuous for the sup
norm. -/
theorem continuous_continuousSectionRepresentation_apply
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2))))
    (s : ContinuousSection 𝕜 F E) : Continuous fun g ↦ Φ.continuousSectionRepresentation g s :=
  (ContinuousSection.continuous_compBundleMap_apply (ψ := fun g y ↦ g⁻¹ • y)
    (A := fun g y ↦ (Φ g y).toContinuousLinearMap) hcont s).congr fun _ ↦
      ContinuousSection.ext fun _ ↦ by simp

/-- **Joint continuity of the continuous-section representation.** Under the hypotheses of
`TauCeti.IsometricBundleAction.continuous_continuousSectionRepresentation_apply`, the action
`(s, g) ↦ π g s` on continuous sections with the sup norm is jointly continuous. -/
theorem continuous_continuousSectionRepresentation
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2)))) :
    Continuous fun q : ContinuousSection 𝕜 F E × G ↦ Φ.continuousSectionRepresentation q.2 q.1 :=
  (ContinuousSection.continuous_compBundleMap (ψ := fun g y ↦ g⁻¹ • y)
    (A := fun g y ↦ (Φ g y).toContinuousLinearMap) hcont (C := 1)
    fun g y ↦ by simpa using (Φ g y).norm_toContinuousLinearMap_le).congr fun _ ↦
      ContinuousSection.ext fun _ ↦ by simp

end Continuity

/-! ### Density of the `G`-finite sections -/

section Density

variable {𝕜 M F : Type*} [RCLike 𝕜] [TopologicalSpace M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {G : Type*} [Group G] [MulAction G M] [ContinuousConstSMul G M] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (Φ : IsometricBundleAction 𝕜 F E G)

/-- **Density of the `G`-finite continuous sections.** For a compact group acting continuously on a
vector bundle of finite rank over a compact space, by isometries of a continuous metric, the
continuous sections whose orbits span finite-dimensional subspaces are dense in the continuous
sections for the sup norm. -/
theorem dense_gFiniteSubmodule_continuousSectionRepresentation
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2)))) :
    Dense (Φ.continuousSectionRepresentation.toRepresentation.gFiniteSubmodule :
      Set (ContinuousSection 𝕜 F E)) :=
  ContRepresentation.dense_gFiniteSubmodule _
    (Φ.continuous_continuousSectionRepresentation_apply hcont)

open Representation in
/-- **A finite-dimensional subrepresentation filling every fibre.** For a compact group acting
continuously on a vector bundle of finite rank over a compact Hausdorff space, by isometries of a
continuous metric, there is a finite-dimensional subrepresentation `W` of the continuous sections
whose values fill every fibre: every vector of every fibre is the value of a section in `W`. It is
the span of the orbits of finitely many `G`-finite sections spanning every fibre. Consequently the
evaluation `(y, w) ↦ w y`, which is equivariant by the definition of the representation, maps the
trivial bundle `M × W` onto `E`. -/
theorem exists_finiteDimensional_subrepresentation_forall_exists_apply_eq [T2Space M]
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2)))) :
    ∃ W : Subrepresentation Φ.continuousSectionRepresentation.toRepresentation,
      FiniteDimensional 𝕜 W.toSubmodule ∧ ∀ (x : M) (v : E x), ∃ s ∈ W, s x = v := by
  set ρ := Φ.continuousSectionRepresentation.toRepresentation
  obtain ⟨T, hTfin, hTS, hT⟩ := ContinuousSection.exists_finite_span_apply_eq_top fun _ ↦
    ContinuousSection.exists_mem_apply_eq_of_dense
      (Φ.dense_gFiniteSubmodule_continuousSectionRepresentation hcont)
  -- `W` is the sum of the subrepresentations generated by the finitely many sections of `T`.
  let W := hTfin.toFinset.sup (cyclicSubrepresentation ρ)
  have hTW : T ⊆ W := fun s hs ↦ Finset.le_sup (f := cyclicSubrepresentation ρ)
    (hTfin.mem_toFinset.2 hs) (mem_cyclicSubrepresentation_self s)
  refine ⟨W, Finset.sup_induction
    (p := fun W : Subrepresentation ρ ↦ FiniteDimensional 𝕜 W.toSubmodule)
    (by rw [Subrepresentation.toSubmodule_bot]; infer_instance)
    (fun W₁ _ W₂ _ ↦ by rw [Subrepresentation.toSubmodule_sup]; infer_instance)
    fun s hs ↦ ?_, fun x v ↦ ?_⟩
  · -- The subrepresentation generated by a `G`-finite section is finite-dimensional.
    rw [toSubmodule_cyclicSubrepresentation]
    exact (ρ.isGFinite_iff s).1 (ρ.mem_gFiniteSubmodule.1 (hTS (hTfin.mem_toFinset.1 hs)))
  · -- The values of `T` span the fibre, and they are values of sections of `W`.
    have hle : Submodule.span 𝕜 ((fun s : ContinuousSection 𝕜 F E ↦ s x) '' T) ≤
        W.toSubmodule.map (ContinuousSection.evalCLM (F := F) (E := E) 𝕜 x).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hTW hs, ContinuousSection.evalCLM_apply x s⟩
    obtain ⟨s, hs, hsv⟩ := hle (hT x ▸ Submodule.mem_top)
    exact ⟨s, hs, by simpa using hsv⟩

end Density

end IsometricBundleAction

end TauCeti
