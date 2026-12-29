/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.Section.Basic
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Topology.FiberBundle.Trivial
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian.Convergence

/-!
# The Banach space of continuous sections of a vector bundle

Let `E → B` be a vector bundle with model fibre `F` over a normed field `𝕜`. Its continuous
sections, those `s : Π x, E x` for which `x ↦ (x, s x)` is continuous into the total space, form the
`𝕜`-module `TauCeti.ContinuousSection 𝕜 F E` (the carrier of
`TauCeti.VectorBundle.continuousSectionsSubmodule`), which is also a module over the ring `C(B, 𝕜)`.
This needs only topological modules as fibres, so it applies to bundles whose fibres carry no
preferred norm, such as tensor products. When the fibres are normed spaces, the base is compact and
the fibre norm is continuous on the total space (`TauCeti.ContinuousFiberNorm`, for instance a
continuous Hermitian or Riemannian metric), the sup norm `‖s‖ = ⨆ x, ‖s x‖` makes it a normed space
(`TauCeti.ContinuousSection.norm_def`, `TauCeti.ContinuousSection.norm_le_iff`). For a
finite-dimensional model fibre over `ℝ` or `ℂ` it is a Banach space
(`TauCeti.ContinuousSection.instCompleteSpace`): a uniform limit of continuous sections is
continuous, because near each point the fibre norms bound the coordinates in a trivialization
(`Bundle.Trivialization.exists_eventually_norm_le_mul_norm_symm`). On a trivial bundle `B × F` it is
the space `C(B, F)` with its sup norm (`TauCeti.ContinuousSection.trivialEquiv`).

A bundle map `A y : E (ψ y) →L[𝕜] E' y` covering a map of bases `ψ : N → M` which carries
continuous sections to continuous sections transports them,
`(A^* s)(y) = A y (s (ψ y))` (`TauCeti.ContinuousSection.compBundleMap`). When `ψ` is the identity
this is linear over `C(B, 𝕜)` (`TauCeti.ContinuousSection.fiberwiseMap`). For normed fibres its
norm is at most any bound `C` of the fibre maps, and when the fibre maps are isometries and `ψ` is
surjective, for instance for the action of a group element on an equivariant bundle with invariant
metric, it is an isometry (`TauCeti.ContinuousSection.compBundleMapₗᵢ`).

For a family `A g` depending on a parameter `g` in a topological space `G`, if transporting each
continuous section gives a continuous family of vectors `(g, y) ↦ A g y (s (ψ g y))` and the fibre
maps are uniformly bounded, then `(s, g) ↦ A g^* s` is jointly continuous
(`TauCeti.ContinuousSection.continuous_compBundleMap`). In particular every orbit `g ↦ A g^* s` is
continuous (`TauCeti.ContinuousSection.continuous_compBundleMap_apply`): for a topological group
acting continuously on a vector bundle over a compact base, by isometries of a continuous metric,
this is the strong continuity of the induced action on continuous sections with the sup norm. Unlike
for `Lᵖ` sections (`TauCeti.LpSection.continuous_compBundleMapₗᵢ`), no density argument is needed:
each orbit is continuous since the base is compact.

## Main definitions

* `TauCeti.ContinuousSection 𝕜 F E`: the continuous sections of `E`, a `𝕜`-module. When the fibres
  are normed spaces with continuous fibre norm and the base is compact, it is normed by the sup
  norm.
* `TauCeti.ContinuousSection.toSubmodule`: the identification with
  `TauCeti.VectorBundle.continuousSectionsSubmodule`.
* The `C(B, 𝕜)`-module structure on `TauCeti.ContinuousSection 𝕜 F E`, by pointwise
  multiplication (`TauCeti.ContinuousSection.continuousMap_smul_apply`).
* `TauCeti.ContinuousSection.modelFiberEquiv`: changing the model fibre of the bundle does not
  change this module.
* `TauCeti.ContinuousSection.evalCLM`: evaluation at a point, a continuous linear map of norm at
  most `1` for the sup norm.
* `TauCeti.ContinuousSection.compBundleMap`: transport along a bundle map, functorial by
  `TauCeti.ContinuousSection.compBundleMap_comp` and `TauCeti.ContinuousSection.compBundleMap_id`.
* `TauCeti.ContinuousSection.fiberwiseMap`: transport along a bundle map over the identity, as a
  map of `C(B, 𝕜)`-modules.
* `TauCeti.ContinuousSection.compBundleMapₗᵢ`: transport along an isometric bundle map covering a
  surjective map, as a linear isometry.
* `TauCeti.ContinuousSection.trivialEquiv`: continuous sections of a trivial bundle are continuous
  maps to the fibre, with the same sup norm.

## Main results

* `IsCompact.exists_forall_norm_section_le`: on a compact set, the fibre norms of a section
  continuous there are bounded.
* `TauCeti.ContinuousSection.norm_apply_le` and `TauCeti.ContinuousSection.norm_le_iff`: the
  characterisation of the sup norm.
* `TauCeti.ContinuousSection.instCompleteSpace`: completeness for finite-rank bundles.
* `TauCeti.ContinuousSection.norm_compBundleMap_le`: the norm bound of transport.
* `TauCeti.ContinuousSection.continuous_compBundleMap` and
  `TauCeti.ContinuousSection.continuous_compBundleMap_apply`: joint and strong continuity of
  transport along continuous families of bundle maps.

## References

* M. F. Atiyah, *K-Theory*, Benjamin, 1967, Chapter I (the space of sections `Γ(E)` of a vector
  bundle over a compact space, with the sup norm of a metric).
* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968) (the action of a compact group on the
  sections of a `G`-vector bundle).
-/

public section

noncomputable section

open Bundle Filter Set Topology
open scoped NNReal

namespace TauCeti

/-- **A continuous section is bounded on a compact set**: if the fibre norm is continuous on the
total space and the section `s` is continuous on the compact set `K`, as a map into the total space,
then its fibre norms are bounded on `K`. -/
theorem _root_.IsCompact.exists_forall_norm_section_le {B F : Type*} [TopologicalSpace B]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [ContinuousFiberNorm F E] {K : Set B} (hK : IsCompact K) {s : ∀ x, E x}
    (hs : ContinuousOn (fun x ↦ TotalSpace.mk' F x (s x)) K) : ∃ C ≥ 0, ∀ x ∈ K, ‖s x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hs.norm_bundle_of_continuousFiberNorm
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦
    (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

/-! ### The module of continuous sections -/

section Basic

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E]

variable (𝕜 F E) in
/-- The **continuous sections** of a vector bundle `E → B` with model fibre `F`: the sections
`s : Π x, E x` for which `x ↦ (x, s x)` is continuous into the total space. They form a `𝕜`-module,
the carrier of `TauCeti.VectorBundle.continuousSectionsSubmodule`. When the fibres are normed
spaces, the base is compact and the fibre norm is continuous, it is normed by the sup norm
`‖s‖ = ⨆ x, ‖s x‖`. -/
@[expose] def ContinuousSection : Type _ := VectorBundle.continuousSectionsSubmodule 𝕜 F E

namespace ContinuousSection

instance : AddCommGroup (ContinuousSection 𝕜 F E) :=
  inferInstanceAs (AddCommGroup (VectorBundle.continuousSectionsSubmodule 𝕜 F E))

instance : Module 𝕜 (ContinuousSection 𝕜 F E) :=
  inferInstanceAs (Module 𝕜 (VectorBundle.continuousSectionsSubmodule 𝕜 F E))

instance : DFunLike (ContinuousSection 𝕜 F E) B E where
  coe s := (s : VectorBundle.continuousSectionsSubmodule 𝕜 F E).val
  coe_injective := Subtype.val_injective

variable (𝕜 F E) in
/-- The identification of `TauCeti.ContinuousSection 𝕜 F E` with the submodule
`TauCeti.VectorBundle.continuousSectionsSubmodule 𝕜 F E` of all sections that it is built from. -/
def toSubmodule : ContinuousSection 𝕜 F E ≃ₗ[𝕜] VectorBundle.continuousSectionsSubmodule 𝕜 F E :=
  LinearEquiv.refl 𝕜 (VectorBundle.continuousSectionsSubmodule 𝕜 F E)

@[simp]
theorem toSubmodule_apply_coe (s : ContinuousSection 𝕜 F E) :
    ((toSubmodule 𝕜 F E s : VectorBundle.continuousSectionsSubmodule 𝕜 F E) : ∀ x, E x) = s :=
  (rfl)

@[simp]
theorem toSubmodule_symm_apply (s : VectorBundle.continuousSectionsSubmodule 𝕜 F E) :
    ⇑((toSubmodule 𝕜 F E).symm s) = s :=
  (rfl)

variable {s t : ContinuousSection 𝕜 F E}

/-- A continuous section is continuous as a map into the total space. -/
theorem continuous (s : ContinuousSection 𝕜 F E) :
    Continuous fun x ↦ TotalSpace.mk' F x (s x) :=
  (VectorBundle.mem_continuousSectionsSubmodule 𝕜 F E _).1
    (s : VectorBundle.continuousSectionsSubmodule 𝕜 F E).property

@[ext]
theorem ext (h : ∀ x, s x = t x) : s = t :=
  DFunLike.ext _ _ h

variable (𝕜) in
/-- The continuous section given by a section `s` whose map into the total space is continuous. -/
def mk (s : ∀ x, E x) (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) :
    ContinuousSection 𝕜 F E :=
  (⟨s, (VectorBundle.mem_continuousSectionsSubmodule 𝕜 F E s).2 hs⟩ :
    VectorBundle.continuousSectionsSubmodule 𝕜 F E)

@[simp]
theorem coe_mk (s : ∀ x, E x) (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) :
    ⇑(mk 𝕜 s hs) = s :=
  (rfl)

@[simp]
theorem mk_coe (s : ContinuousSection 𝕜 F E) : mk 𝕜 s s.continuous = s :=
  (rfl)

/-! The module operations are pointwise. These instances supply the lemmas `zero_apply`,
`add_apply`, `neg_apply`, `sub_apply`, `smul_apply` and `sum_apply`, and their `FunLike.coe_`
forms. -/

instance : IsZeroApply (ContinuousSection 𝕜 F E) where

instance : IsAddApply (ContinuousSection 𝕜 F E) where

instance : IsNegApply (ContinuousSection 𝕜 F E) where

instance : IsSubApply (ContinuousSection 𝕜 F E) where

instance : IsSMulApply 𝕜 (ContinuousSection 𝕜 F E) where

/-! ### The module over the continuous functions -/

/-- A continuous scalar function acts on a continuous section by pointwise multiplication. -/
instance : SMul C(B, 𝕜) (ContinuousSection 𝕜 F E) where
  smul f s := mk 𝕜 (fun x ↦ f x • s x) <| continuous_iff_continuousAt.2 fun _ ↦
    f.continuous.continuousAt.smul_section s.continuous.continuousAt

/-- The action of a continuous scalar function on a continuous section is pointwise. -/
@[simp]
theorem continuousMap_smul_apply (f : C(B, 𝕜)) (s : ContinuousSection 𝕜 F E) (x : B) :
    (f • s) x = f x • s x :=
  (rfl)

/-- The continuous sections of a vector bundle over `B` form a module over the ring `C(B, 𝕜)` of
continuous scalar functions, by pointwise multiplication. -/
instance : Module C(B, 𝕜) (ContinuousSection 𝕜 F E) where
  one_smul s := ext fun x ↦ by simp
  mul_smul f g s := ext fun x ↦ by simp [mul_smul]
  smul_zero f := ext fun x ↦ by simp
  smul_add f s t := ext fun x ↦ by simp
  add_smul f g s := ext fun x ↦ by simp [add_smul]
  zero_smul s := ext fun x ↦ by simp

/-- The action of the scalars is the action of the constant functions. -/
instance : IsScalarTower 𝕜 C(B, 𝕜) (ContinuousSection 𝕜 F E) where
  smul_assoc c f s := ext fun x ↦ by simp [mul_smul]

/-- **Change of model fibre.** The module of continuous sections does not depend on the model fibre
used to present the bundle: if the total space of `E` with model fibre `F'` has the topology induced
along the identity of points from the one with model fibre `F`, for instance after transport along
an isomorphism `F ≃L[𝕜] F'` (`VectorBundle.exists_modelFiber_of_continuousLinearEquiv`), then the
two presentations have the same continuous sections. -/
def modelFiberEquiv {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    [TopologicalSpace (TotalSpace F' E)] [FiberBundle F' E] [VectorBundle 𝕜 F' E]
    (h_ind : IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd) :
    ContinuousSection 𝕜 F E ≃ₗ[C(B, 𝕜)] ContinuousSection 𝕜 F' E where
  toFun s := mk 𝕜 s (h_ind.continuous_iff.2 s.continuous)
  invFun s := mk 𝕜 s (h_ind.continuous.comp s.continuous)
  map_add' _ _ := ext fun _ ↦ by simp
  map_smul' _ _ := ext fun _ ↦ by simp
  left_inv _ := ext fun _ ↦ by simp
  right_inv _ := ext fun _ ↦ by simp

@[simp]
theorem modelFiberEquiv_apply {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    [TopologicalSpace (TotalSpace F' E)] [FiberBundle F' E] [VectorBundle 𝕜 F' E]
    (h_ind : IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd)
    (s : ContinuousSection 𝕜 F E) (x : B) : modelFiberEquiv h_ind s x = s x :=
  (rfl)

@[simp]
theorem modelFiberEquiv_symm_apply {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    [TopologicalSpace (TotalSpace F' E)] [FiberBundle F' E] [VectorBundle 𝕜 F' E]
    (h_ind : IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd)
    (s : ContinuousSection 𝕜 F' E) (x : B) : (modelFiberEquiv h_ind).symm s x = s x :=
  (rfl)

end ContinuousSection

end Basic

/-! ### The sup norm -/

section SupNorm

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E]

namespace ContinuousSection

variable {s : ContinuousSection 𝕜 F E}

/-- The sup norm `‖s‖ = ⨆ x, ‖s x‖` of a continuous section. It is a norm when the base is compact
and the fibre norm is continuous (`TauCeti.ContinuousSection.norm_le_iff`). -/
instance : Norm (ContinuousSection 𝕜 F E) :=
  ⟨fun s ↦ ⨆ x, ‖s x‖⟩

theorem norm_def (s : ContinuousSection 𝕜 F E) : ‖s‖ = ⨆ x, ‖s x‖ :=
  (rfl)

section Compact

variable [CompactSpace B] [ContinuousFiberNorm F E]

/-- Over a compact base, the fibre norms of a continuous section are bounded. -/
theorem bddAbove_range_norm (s : ContinuousSection 𝕜 F E) : BddAbove (range fun x ↦ ‖s x‖) :=
  (isCompact_range s.continuous.norm_bundle_of_continuousFiberNorm).bddAbove

theorem norm_apply_le (s : ContinuousSection 𝕜 F E) (x : B) : ‖s x‖ ≤ ‖s‖ :=
  le_ciSup s.bddAbove_range_norm x

/-- The sup norm of a continuous section is at most a nonnegative constant `C` if and only if all of
its fibre norms are. -/
theorem norm_le_iff {C : ℝ} (hC : 0 ≤ C) : ‖s‖ ≤ C ↔ ∀ x, ‖s x‖ ≤ C :=
  ⟨fun h x ↦ (s.norm_apply_le x).trans h, fun h ↦ Real.iSup_le h hC⟩

/-- The sup norm satisfies the axioms of a norm over a compact base with continuous fibre norm. -/
theorem normedSpaceCore : NormedSpace.Core 𝕜 (ContinuousSection 𝕜 F E) where
  norm_nonneg _ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  norm_smul c s := by
    simp_rw [norm_def, smul_apply, norm_smul]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm
  norm_triangle s t := Real.iSup_le (fun x ↦ (norm_add_le _ _).trans
      (add_le_add (s.norm_apply_le x) (t.norm_apply_le x)))
    (add_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
  norm_eq_zero_iff s := by
    refine ⟨fun h ↦ ext fun x ↦ norm_le_zero_iff.1 (h ▸ s.norm_apply_le x), ?_⟩
    rintro rfl
    simp [norm_def, zero_apply]

/-- Over a compact base with continuous fibre norm, the continuous sections form a normed group
under the sup norm. -/
instance : NormedAddCommGroup (ContinuousSection 𝕜 F E) :=
  .ofCore normedSpaceCore

instance : NormedSpace 𝕜 (ContinuousSection 𝕜 F E) :=
  .ofCore normedSpaceCore

theorem dist_apply_le (s t : ContinuousSection 𝕜 F E) (x : B) : dist (s x) (t x) ≤ dist s t := by
  simpa [dist_eq_norm, sub_apply] using (s - t).norm_apply_le x

variable (𝕜) in
/-- **Evaluation at a point**, `s ↦ s x`, as a continuous linear map from the continuous sections
with the sup norm to the fibre over `x`. This is the bundle counterpart of
`ContinuousMap.evalCLM`. -/
def evalCLM (x : B) : ContinuousSection 𝕜 F E →L[𝕜] E x :=
  LinearMap.mkContinuous
    { toFun s := s x
      map_add' s t := add_apply s t x
      map_smul' c s := smul_apply s c x } 1
    fun s ↦ by simpa using s.norm_apply_le x

@[simp]
theorem evalCLM_apply (x : B) (s : ContinuousSection 𝕜 F E) : evalCLM 𝕜 x s = s x :=
  (rfl)

theorem norm_evalCLM_le (x : B) : ‖evalCLM 𝕜 (F := F) (E := E) x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Compact

end ContinuousSection

end SupNorm

/-! ### Completeness -/

section Complete

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]

namespace ContinuousSection

/-- **Uniform limits of continuous sections are continuous.** For a vector bundle with
finite-dimensional model fibre over `ℝ` or `ℂ` and continuous fibre norm, a section `f` which is
approximated arbitrarily well in the fibre norms, uniformly over the base, by continuous sections is
continuous. This is the bundle counterpart of `continuous_of_uniform_approx_of_continuous`. -/
theorem continuous_of_uniform_approx {f : ∀ x, E x}
    (hf : ∀ ε > 0, ∃ s : ContinuousSection 𝕜 F E, ∀ x, ‖f x - s x‖ ≤ ε) :
    Continuous fun x ↦ TotalSpace.mk' F x (f x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  set e := trivializationAt F E x₀
  have he : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  -- Near `x₀`, the coordinates read in `e` are bounded by `|C|` times the fibre norm.
  obtain ⟨C, hC⟩ := e.exists_eventually_norm_le_mul_norm_symm 𝕜 he
  set U := {x | x ∈ e.baseSet ∧ ∀ v : F, ‖v‖ ≤ C * ‖e.symm x v‖}
  have hU : U ∈ 𝓝 x₀ := (e.open_baseSet.eventually_mem he).and hC
  have hUe : U ⊆ e.baseSet := fun _ hx ↦ hx.1
  have hcoord {x : B} (hx : x ∈ U) (w : E x) : ‖(e ⟨x, w⟩).2‖ ≤ |C| * ‖w‖ := by
    have h := hx.2 (e ⟨x, w⟩).2
    rw [e.symm_apply_apply_mk hx.1] at h
    exact h.trans (by gcongr; exact le_abs_self C)
  -- Hence the coordinates of `f` on `U` are uniform limits of those of continuous sections.
  have hcont : ContinuousOn (fun x ↦ (e ⟨x, f x⟩).2) U := by
    refine continuousOn_of_uniform_approx_of_continuousOn fun V hV ↦ ?_
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
    obtain ⟨s, hs⟩ := hf (ε / (|C| + 1)) (by positivity)
    refine ⟨fun x ↦ (e ⟨x, s x⟩).2, (e.continuousOn_section_iff hUe).1 s.continuous.continuousOn,
      fun x hx ↦ hεV ?_⟩
    beta_reduce
    rw [dist_eq_norm, ← e.continuousLinearMapAt_apply_of_mem 𝕜 hx.1,
      ← e.continuousLinearMapAt_apply_of_mem 𝕜 hx.1, ← map_sub,
      e.continuousLinearMapAt_apply_of_mem 𝕜 hx.1]
    calc _ ≤ |C| * ‖f x - s x‖ := hcoord hx _
      _ ≤ |C| * (ε / (|C| + 1)) := by gcongr; exact hs x
      _ < (|C| + 1) * (ε / (|C| + 1)) := by gcongr; linarith
      _ = ε := by field_simp
  exact (e.continuousAt_section_iff he).2 (hcont.continuousAt hU)

/-- **Completeness.** Over a compact base, the continuous sections of a vector bundle with
finite-dimensional model fibre over `ℝ` or `ℂ` and continuous fibre norm form a Banach space under
the sup norm. -/
instance instCompleteSpace [CompactSpace B] : CompleteSpace (ContinuousSection 𝕜 F E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  -- The fibres are finite-dimensional, hence complete.
  have (x : B) : CompleteSpace (E x) :=
    have := VectorBundle.finiteDimensional 𝕜 F E x
    FiniteDimensional.completeSpace 𝕜 (E x)
  -- The sequence converges pointwise, since evaluation is `1`-Lipschitz.
  have hux (x : B) : CauchySeq fun n ↦ u n x :=
    (LipschitzWith.of_dist_le_mul (f := fun s : ContinuousSection 𝕜 F E ↦ s x) (K := 1)
      fun s t ↦ by simpa using dist_apply_le s t x).uniformContinuous.comp_cauchySeq hu
  choose f hf using fun x ↦ cauchySeq_tendsto_of_complete (hux x)
  -- The convergence is uniform.
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖f x - u n x‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    filter_upwards [eventually_ge_atTop N] with n hn x
    rw [← dist_eq_norm]
    refine le_of_tendsto ((hf x).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact ((dist_apply_le _ _ x).trans (hN m hm n hn).le)
  refine ⟨mk 𝕜 f (continuous_of_uniform_approx fun ε hε ↦
    let ⟨n, hn⟩ := (hunif ε hε).exists; ⟨u n, hn⟩), Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine ((norm_le_iff (half_pos hε).le).2 fun x ↦ ?_).trans_lt (half_lt_self hε)
  simpa [sub_apply, norm_sub_rev] using hN n hn x

end ContinuousSection

end Complete

/-! ### Transport along bundle maps -/

section BundleMap

variable {𝕜 B N F F' : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] [TopologicalSpace N]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E' : N → Type*}
  [TopologicalSpace (TotalSpace F' E')] [∀ y, AddCommGroup (E' y)] [∀ y, Module 𝕜 (E' y)]
  [∀ y, TopologicalSpace (E' y)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

namespace ContinuousSection

variable {ψ : N → B}

/-- **Transport along a bundle map.** A bundle map `A y : E (ψ y) →L[𝕜] E' y` covering
`ψ : N → B`, which carries continuous sections of `E` to continuous sections of `E'`, induces the
linear map `s ↦ (y ↦ A y (s (ψ y)))` between the spaces of continuous sections. -/
def compBundleMap (A : ∀ y, E (ψ y) →L[𝕜] E' y)
    (hA : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun y ↦ TotalSpace.mk' F' y (A y (s (ψ y)))) :
    ContinuousSection 𝕜 F E →ₗ[𝕜] ContinuousSection 𝕜 F' E' where
  toFun s := mk 𝕜 (fun y ↦ A y (s (ψ y))) (hA s s.continuous)
  map_add' s t := ext fun y ↦ by simp
  map_smul' c s := ext fun y ↦ by simp

@[simp]
theorem compBundleMap_apply (A : ∀ y, E (ψ y) →L[𝕜] E' y)
    (hA : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun y ↦ TotalSpace.mk' F' y (A y (s (ψ y))))
    (s : ContinuousSection 𝕜 F E) (y : N) :
    compBundleMap A hA s y = A y (s (ψ y)) :=
  (rfl)

variable (𝕜 F E) in
/-- Transport along the identity bundle map is the identity. -/
theorem compBundleMap_id :
    compBundleMap (ψ := id) (fun x ↦ ContinuousLinearMap.id 𝕜 (E x)) (fun _ hs ↦ hs) =
      LinearMap.id (R := 𝕜) (M := ContinuousSection 𝕜 F E) :=
  LinearMap.ext fun _ ↦ ext fun _ ↦ rfl

/-- Transport along `A` followed by transport along `A₂` is transport along the composite bundle
map `z ↦ A₂ z ∘ A (ψ₂ z)`, covering `ψ ∘ ψ₂`. -/
theorem compBundleMap_comp {P F'' : Type*} [TopologicalSpace P] [NormedAddCommGroup F'']
    [NormedSpace 𝕜 F''] {E'' : P → Type*} [TopologicalSpace (TotalSpace F'' E'')]
    [∀ z, AddCommGroup (E'' z)] [∀ z, Module 𝕜 (E'' z)] [∀ z, TopologicalSpace (E'' z)]
    [FiberBundle F'' E''] [VectorBundle 𝕜 F'' E''] {ψ₂ : P → N} {A : ∀ y, E (ψ y) →L[𝕜] E' y}
    (hA : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun y ↦ TotalSpace.mk' F' y (A y (s (ψ y))))
    {A₂ : ∀ z, E' (ψ₂ z) →L[𝕜] E'' z}
    (hA₂ : ∀ s : ∀ y, E' y, Continuous (fun y ↦ TotalSpace.mk' F' y (s y)) →
      Continuous fun z ↦ TotalSpace.mk' F'' z (A₂ z (s (ψ₂ z)))) :
    (compBundleMap A₂ hA₂).comp (compBundleMap A hA) =
      compBundleMap (ψ := ψ ∘ ψ₂) (fun z ↦ (A₂ z).comp (A (ψ₂ z))) fun s hs ↦ hA₂ _ (hA s hs) :=
  LinearMap.ext fun _ ↦ ext fun _ ↦ rfl

/-! ### Transport as a map of modules over the continuous functions -/

section Linear

variable {F₂ F₃ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {E₂ : B → Type*}
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- **Transport along a bundle map over the identity**, as a map of modules over `C(B, 𝕜)`: a
bundle map `A x : E x →L[𝕜] E₂ x` which carries continuous sections to continuous sections induces
`s ↦ (x ↦ A x (s x))`. Over `𝕜` this is `TauCeti.ContinuousSection.compBundleMap`
(`TauCeti.ContinuousSection.restrictScalars_fiberwiseMap`). -/
def fiberwiseMap (A : ∀ x, E x →L[𝕜] E₂ x)
    (hA : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun x ↦ TotalSpace.mk' F₂ x (A x (s x))) :
    ContinuousSection 𝕜 F E →ₗ[C(B, 𝕜)] ContinuousSection 𝕜 F₂ E₂ where
  __ := compBundleMap (ψ := id) A hA
  map_smul' f s := ext fun x ↦ by simp

/-- Over `𝕜`, transport along a bundle map over the identity as a map of `C(B, 𝕜)`-modules is
`TauCeti.ContinuousSection.compBundleMap`. -/
@[simp]
theorem restrictScalars_fiberwiseMap (A : ∀ x, E x →L[𝕜] E₂ x)
    (hA : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun x ↦ TotalSpace.mk' F₂ x (A x (s x))) :
    (fiberwiseMap A hA).restrictScalars 𝕜 = compBundleMap (ψ := id) A hA :=
  (rfl)

@[simp]
theorem fiberwiseMap_apply (A : ∀ x, E x →L[𝕜] E₂ x)
    (hA : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun x ↦ TotalSpace.mk' F₂ x (A x (s x)))
    (s : ContinuousSection 𝕜 F E) (x : B) : fiberwiseMap A hA s x = A x (s x) :=
  (rfl)

variable (𝕜 F E) in
/-- Transport along the identity bundle map is the identity of the `C(B, 𝕜)`-module of sections. -/
theorem fiberwiseMap_id :
    fiberwiseMap (fun x ↦ ContinuousLinearMap.id 𝕜 (E x)) (fun _ hs ↦ hs) =
      LinearMap.id (R := C(B, 𝕜)) (M := ContinuousSection 𝕜 F E) :=
  LinearMap.ext fun _ ↦ ext fun _ ↦ rfl

/-- Transport along `A` followed by transport along `A'` is transport along the fibrewise
composite, as maps of `C(B, 𝕜)`-modules. -/
theorem fiberwiseMap_comp [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] {E₃ : B → Type*}
    [TopologicalSpace (TotalSpace F₃ E₃)] [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)]
    [∀ x, TopologicalSpace (E₃ x)] [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]
    {A : ∀ x, E x →L[𝕜] E₂ x}
    (hA : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun x ↦ TotalSpace.mk' F₂ x (A x (s x)))
    {A' : ∀ x, E₂ x →L[𝕜] E₃ x}
    (hA' : ∀ s : ∀ x, E₂ x, Continuous (fun x ↦ TotalSpace.mk' F₂ x (s x)) →
      Continuous fun x ↦ TotalSpace.mk' F₃ x (A' x (s x))) :
    (fiberwiseMap A' hA').comp (fiberwiseMap A hA) =
      fiberwiseMap (fun x ↦ (A' x).comp (A x)) fun s hs ↦ hA' _ (hA s hs) :=
  LinearMap.ext fun _ ↦ ext fun _ ↦ rfl

end Linear

end ContinuousSection

end BundleMap

section BoundedBundleMap

variable {𝕜 B N F F' : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] [TopologicalSpace N]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E' : N → Type*}
  [TopologicalSpace (TotalSpace F' E')] [∀ y, NormedAddCommGroup (E' y)]
  [∀ y, NormedSpace 𝕜 (E' y)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

namespace ContinuousSection

section Single

variable {ψ : N → B} [CompactSpace B] [CompactSpace N] [ContinuousFiberNorm F E]
  [ContinuousFiberNorm F' E']

/-- Transport along a bundle map whose fibre maps have norm at most `C` has norm at most `C`. -/
theorem norm_compBundleMap_le {A : ∀ y, E (ψ y) →L[𝕜] E' y}
    (hA : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun y ↦ TotalSpace.mk' F' y (A y (s (ψ y))))
    {C : ℝ≥0} (hAC : ∀ y, ‖A y‖ ≤ C) (s : ContinuousSection 𝕜 F E) :
    ‖compBundleMap A hA s‖ ≤ C * ‖s‖ :=
  (norm_le_iff (by positivity)).2 fun y ↦ ((A y).le_of_opNorm_le (hAC y) _).trans
    (by gcongr; exact s.norm_apply_le (ψ y))

/-- **Transport along an isometric bundle map.** A bundle map of linear isometries
`A y : E (ψ y) →ₗᵢ[𝕜] E' y` covering a surjective map `ψ : N → B`, which carries continuous sections
to continuous sections, induces a linear isometry `s ↦ (y ↦ A y (s (ψ y)))` for the sup norms. -/
def compBundleMapₗᵢ (hψ : Function.Surjective ψ) (A : ∀ y, E (ψ y) →ₗᵢ[𝕜] E' y)
    (hA : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun y ↦ TotalSpace.mk' F' y (A y (s (ψ y)))) :
    ContinuousSection 𝕜 F E →ₗᵢ[𝕜] ContinuousSection 𝕜 F' E' where
  -- The coercion of `(A y).toContinuousLinearMap` is that of `A y`.
  toLinearMap := compBundleMap (fun y ↦ (A y).toContinuousLinearMap) fun s hs ↦
    (hA s hs).congr fun _ ↦ rfl
  norm_map' s := by
    refine le_antisymm ((norm_le_iff (norm_nonneg _)).2 fun y ↦ ?_)
      ((norm_le_iff (norm_nonneg _)).2 fun x ↦ ?_)
    · simpa using s.norm_apply_le (ψ y)
    · obtain ⟨y, rfl⟩ := hψ x
      refine le_trans ?_ (norm_apply_le _ y)
      simp

@[simp]
theorem compBundleMapₗᵢ_apply (hψ : Function.Surjective ψ) (A : ∀ y, E (ψ y) →ₗᵢ[𝕜] E' y)
    (hA : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun y ↦ TotalSpace.mk' F' y (A y (s (ψ y))))
    (s : ContinuousSection 𝕜 F E) (y : N) :
    compBundleMapₗᵢ hψ A hA s y = A y (s (ψ y)) :=
  (rfl)

variable (𝕜 F E) in
/-- Transport along the identity bundle map of isometries is the identity. -/
theorem compBundleMapₗᵢ_id :
    compBundleMapₗᵢ (F := F) (F' := F) Function.surjective_id
      (fun x ↦ LinearIsometry.id (R := 𝕜) (E := E x)) (fun _ hs ↦ hs) =
      (LinearIsometry.id : ContinuousSection 𝕜 F E →ₗᵢ[𝕜] ContinuousSection 𝕜 F E) :=
  LinearIsometry.ext fun _ ↦ ext fun _ ↦ rfl

/-- Transport along `A` followed by transport along `A₂` is transport along the composite isometric
bundle map `z ↦ A₂ z ∘ A (ψ₂ z)`, covering `ψ ∘ ψ₂`. -/
theorem compBundleMapₗᵢ_comp {P F'' : Type*} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup F''] [NormedSpace 𝕜 F''] {E'' : P → Type*}
    [TopologicalSpace (TotalSpace F'' E'')] [∀ z, NormedAddCommGroup (E'' z)]
    [∀ z, NormedSpace 𝕜 (E'' z)] [FiberBundle F'' E''] [VectorBundle 𝕜 F'' E'']
    [ContinuousFiberNorm F'' E''] {ψ₂ : P → N} (hψ : Function.Surjective ψ)
    (hψ₂ : Function.Surjective ψ₂) {A : ∀ y, E (ψ y) →ₗᵢ[𝕜] E' y}
    (hA : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun y ↦ TotalSpace.mk' F' y (A y (s (ψ y))))
    {A₂ : ∀ z, E' (ψ₂ z) →ₗᵢ[𝕜] E'' z}
    (hA₂ : ∀ s : ∀ y, E' y, Continuous (fun y ↦ TotalSpace.mk' F' y (s y)) →
      Continuous fun z ↦ TotalSpace.mk' F'' z (A₂ z (s (ψ₂ z)))) :
    (compBundleMapₗᵢ hψ₂ A₂ hA₂).comp (compBundleMapₗᵢ hψ A hA) =
      compBundleMapₗᵢ (hψ.comp hψ₂) (fun z ↦ (A₂ z).comp (A (ψ₂ z))) fun s hs ↦
        hA₂ _ (hA s hs) :=
  LinearIsometry.ext fun _ ↦ ext fun _ ↦ rfl

end Single

/-! ### Strong continuity -/

variable [CompactSpace N] [ContinuousFiberNorm F' E'] {G : Type*} [TopologicalSpace G]
  {ψ : G → N → B} {A : ∀ g y, E (ψ g y) →L[𝕜] E' y}
  (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
    Continuous fun q : G × N ↦ TotalSpace.mk' F' q.2 (A q.1 q.2 (s (ψ q.1 q.2))))

include hcont in
/-- **Strong continuity of transport along a continuous family of bundle maps.** Let
`A g y : E (ψ g y) →L[𝕜] E' y` be bundle maps depending on a parameter `g` in a topological space
`G`, over a compact base `N`. If transporting any continuous section `s` gives a continuous family
of vectors `(g, y) ↦ A g y (s (ψ g y))`, then for every continuous section `s` the transported
section depends continuously on `g` in the sup norm. -/
theorem continuous_compBundleMap_apply (s : ContinuousSection 𝕜 F E) :
    Continuous fun g ↦
      compBundleMap (A g) (fun s hs ↦ (hcont s hs).comp (.prodMk_right g)) s := by
  refine continuous_iff_continuousAt.2 fun g₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- By compactness of `N`, the transported sections converge uniformly in the fibre norm.
  filter_upwards [(hcont s s.continuous).eventually_forall_norm_sub_lt 𝕜
    (t := fun g y ↦ A g y (s (ψ g y))) g₀ (half_pos hε)] with g hg
  rw [dist_eq_norm]
  refine ((norm_le_iff (half_pos hε).le).2 fun y ↦ ?_).trans_lt (half_lt_self hε)
  simpa using (hg y).le

include hcont in
/-- **Joint continuity of transport along a continuous family of bundle maps.** Under the
hypotheses of `TauCeti.ContinuousSection.continuous_compBundleMap_apply`, if moreover the fibre maps
are uniformly bounded, `‖A g y‖ ≤ C`, then `(s, g) ↦ (y ↦ A g y (s (ψ g y)))` is jointly continuous
for the sup norms. For a topological group acting on a vector bundle over a compact base by
isometries of a continuous metric, this is the continuity of the induced action on continuous
sections. -/
theorem continuous_compBundleMap [CompactSpace B] [ContinuousFiberNorm F E] {C : ℝ≥0}
    (hAC : ∀ g y, ‖A g y‖ ≤ C) :
    Continuous fun q : ContinuousSection 𝕜 F E × G ↦
      compBundleMap (A q.2) (fun s hs ↦ (hcont s hs).comp (.prodMk_right q.2)) q.1 := by
  refine continuous_prod_of_continuous_lipschitzWith _ C (continuous_compBundleMap_apply hcont)
    fun g ↦ LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_compBundleMap_le _ (hAC g) (s - t)

end ContinuousSection

end BoundedBundleMap

/-! ### Trivial bundles -/

section Trivial

variable (𝕜 B F : Type*) [TopologicalSpace B] [NormedAddCommGroup F] [NontriviallyNormedField 𝕜]
  [NormedSpace 𝕜 F] [CompactSpace B]

namespace ContinuousSection

/-- **Continuous sections of a trivial bundle.** Over a compact base, the continuous sections of the
trivial bundle `B × F` are the continuous maps `B → F`, with the same sup norm. -/
def trivialEquiv : ContinuousSection 𝕜 F (Trivial B F) ≃ₗᵢ[𝕜] C(B, F) where
  toFun s := ⟨fun x ↦ s x, Trivial.continuous_section_iff.1 s.continuous⟩
  invFun f := mk 𝕜 (fun x ↦ f x) (Trivial.continuous_section_iff.2 f.continuous)
  map_add' s t := (rfl)
  map_smul' c s := (rfl)
  left_inv s := (rfl)
  right_inv f := (rfl)
  norm_map' s := by
    rw [ContinuousMap.norm_eq_iSup_norm, norm_def]
    rfl

@[simp]
theorem trivialEquiv_apply (s : ContinuousSection 𝕜 F (Trivial B F)) (x : B) :
    trivialEquiv 𝕜 B F s x = s x :=
  (rfl)

@[simp]
theorem trivialEquiv_symm_apply (f : C(B, F)) (x : B) :
    (trivialEquiv 𝕜 B F).symm f x = f x :=
  (rfl)

end ContinuousSection

end Trivial

end TauCeti
