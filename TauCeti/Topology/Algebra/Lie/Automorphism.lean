/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Hom
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import Mathlib.Algebra.Lie.OfAssociative
import TauCeti.Topology.Algebra.Module.Finite

/-!
# The topology of the automorphism group of a Lie algebra

Let `L` be a Lie algebra over a topological commutative ring `K`. The group `L ≃ₗ⁅K⁆ L` of
automorphisms of `L` is a subgroup of the group `L ≃ₗ[K] L` of linear automorphisms, and it is given
the subspace topology: a family of automorphisms is continuous when the underlying endomorphisms and
those of the inverses are (`TauCeti.continuous_lieEquiv_iff`). No topology on `L` is needed; when
`L` has the module topology, an automorphism is evaluated continuously
(`TauCeti.continuous_lieEquiv_apply`).

For a finite projective Lie algebra over a Hausdorff ring, the automorphisms are cut out of the
linear automorphisms by the closed conditions `g ⁅x, y⁆ = ⁅g x, g y⁆`, so they form a closed
subgroup (`TauCeti.isClosedEmbedding_toLinearEquivMonoidHom`). In particular the automorphism group
of a finite-dimensional real or complex Lie algebra is a Hausdorff locally compact group.

Over a complete nontrivially normed field, a linear equivalence `e` of a finite-dimensional `L` with
a normed space `E` realizes the automorphisms of `L` as a closed subgroup of the units of the normed
algebra of operators on `E`, by `g ↦ e ∘ g ∘ e⁻¹` (`LinearEquiv.lieEquivToUnits`).

## Main definitions

* `LinearEquiv.lieEquivToUnits`: the automorphisms of `L` as units of an operator algebra.

## Main results

* `TauCeti.instTopologicalSpaceLieEquiv`, `TauCeti.instIsTopologicalGroupLieEquiv`: the topological
  group `L ≃ₗ⁅K⁆ L`.
* `TauCeti.isClosedEmbedding_toLinearEquivMonoidHom`: the automorphisms of a finite projective Lie
  algebra over a Hausdorff ring are closed in the linear automorphisms.
* `LieEquiv.continuous_conj`: transport of automorphisms along an isomorphism is continuous.
* `LinearEquiv.isClosedEmbedding_lieEquivToUnits`: the realization of the automorphisms as units of
  an operator algebra is a closed embedding.
-/

public section

open Topology

namespace TauCeti

section Basic

variable {K L : Type*} [CommRing K] [TopologicalSpace K] [LieRing L] [LieAlgebra K L]

/-- The automorphisms of a Lie algebra have the subspace topology from the linear automorphisms. -/
noncomputable instance instTopologicalSpaceLieEquiv : TopologicalSpace (L ≃ₗ⁅K⁆ L) :=
  TopologicalSpace.induced LieEquiv.toLinearEquivMonoidHom inferInstance

variable (K L) in
/-- The topology on the automorphisms of a Lie algebra is that of a subspace of the linear
automorphisms. -/
theorem isEmbedding_toLinearEquivMonoidHom :
    IsEmbedding (LieEquiv.toLinearEquivMonoidHom : (L ≃ₗ⁅K⁆ L) →* L ≃ₗ[K] L) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ LieEquiv.ext fun x ↦ by simpa using LinearEquiv.congr_fun h x⟩

/-- The automorphisms of a Lie algebra form a topological group. -/
instance instIsTopologicalGroupLieEquiv [ContinuousMul (Module.End K L)] :
    IsTopologicalGroup (L ≃ₗ⁅K⁆ L) :=
  (isEmbedding_toLinearEquivMonoidHom K L).isInducing.isTopologicalGroup _

/-- The automorphisms of a Lie algebra form a Hausdorff space when the linear automorphisms do, for
instance for a finite free Lie algebra over a Hausdorff ring. -/
instance instT2SpaceLieEquiv [T2Space (L ≃ₗ[K] L)] : T2Space (L ≃ₗ⁅K⁆ L) :=
  (isEmbedding_toLinearEquivMonoidHom K L).t2Space

/-- A family of Lie algebra automorphisms is continuous exactly when the underlying endomorphisms
and those of the inverses vary continuously. -/
theorem continuous_lieEquiv_iff {X : Type*} [TopologicalSpace X] {f : X → L ≃ₗ⁅K⁆ L} :
    Continuous f ↔ Continuous (fun x ↦ (f x : L →ₗ[K] L)) ∧
      Continuous (fun x ↦ ((f x).symm : L →ₗ[K] L)) := by
  rw [(isEmbedding_toLinearEquivMonoidHom K L).continuous_iff, continuous_linearEquiv_iff]
  simp only [Function.comp_apply, LieEquiv.toLinearEquivMonoidHom_apply]
  -- The inverse of a linear automorphism is by definition its symmetric equivalence.
  rfl

/-- Transport `θ ↦ e ∘ θ ∘ e⁻¹` of automorphisms along an isomorphism `e` is continuous. -/
@[fun_prop]
theorem _root_.LieEquiv.continuous_conj {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') : Continuous e.conj :=
  (isEmbedding_toLinearEquivMonoidHom K L').continuous_iff.mpr <|
    (e.toLinearEquiv.continuous_autCongr.comp
      (isEmbedding_toLinearEquivMonoidHom K L).continuous).congr fun θ ↦ by
        ext x
        have h : e.toLinearEquiv.symm x = e.symm x := by simp [LinearEquiv.symm_apply_eq]
        simp [LinearEquiv.autCongr_apply, h]

end Basic

section Finite

variable {K L : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  [LieRing L] [LieAlgebra K L] [Module.Finite K L]

/-- Evaluation of Lie algebra automorphisms is jointly continuous for the module topology on the
Lie algebra. -/
@[fun_prop]
theorem continuous_lieEquiv_apply [TopologicalSpace L] [IsModuleTopology K L] :
    Continuous (fun p : (L ≃ₗ⁅K⁆ L) × L ↦ p.1 p.2) := by
  simpa [Function.comp_def] using (continuous_linearEquiv_apply (K := K) (V := L)).comp
    ((isEmbedding_toLinearEquivMonoidHom K L).continuous.prodMap continuous_id)

variable [Module.Projective K L] [T2Space K]

variable (K L) in
/-- **The automorphisms of a finite projective Lie algebra form a closed subgroup** of the linear
automorphisms, cut out by the conditions `g ⁅x, y⁆ = ⁅g x, g y⁆`. -/
theorem isClosedEmbedding_toLinearEquivMonoidHom :
    IsClosedEmbedding (LieEquiv.toLinearEquivMonoidHom : (L ≃ₗ⁅K⁆ L) →* L ≃ₗ[K] L) := by
  refine ⟨isEmbedding_toLinearEquivMonoidHom K L, ?_⟩
  let _ : TopologicalSpace L := moduleTopology K L
  have : IsModuleTopology K L := ⟨rfl⟩
  have : T2Space L := t2Space_moduleTopology_of_projective (A := K)
  have hrange : Set.range (LieEquiv.toLinearEquivMonoidHom : (L ≃ₗ⁅K⁆ L) →* L ≃ₗ[K] L) =
      ⋂ (x : L) (y : L), {g | g ⁅x, y⁆ = ⁅g x, g y⁆} := by
    ext g
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun h ↦ ⟨{ g with map_lie' := h _ _ }, LinearEquiv.ext fun _ ↦ by simp⟩⟩
    rintro ⟨e, rfl⟩ x y
    simpa using e.map_lie x y
  have hev (x : L) : Continuous fun g : L ≃ₗ[K] L ↦ g x :=
    continuous_linearEquiv_apply.comp (continuous_id.prodMk continuous_const)
  have hbr : Continuous fun p : L × L ↦ ⁅p.1, p.2⁆ :=
    IsModuleTopology.continuous_bilinear_of_finite_left
      (LieModule.toEnd K L L : L →ₗ[K] Module.End K L)
  rw [hrange]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_eq (hev _) (hbr.comp ((hev x).prodMk (hev y)))

/-- The automorphisms of a finite projective Lie algebra over a Hausdorff ring form a locally
compact group when the linear automorphisms do, for instance for a finite free Lie algebra over a
Hausdorff locally compact ring. -/
instance instLocallyCompactSpaceLieEquiv [LocallyCompactSpace (L ≃ₗ[K] L)] :
    LocallyCompactSpace (L ≃ₗ⁅K⁆ L) :=
  (isClosedEmbedding_toLinearEquivMonoidHom K L).locallyCompactSpace

end Finite

section Normed

variable {𝕜 L E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [LieRing L] [LieAlgebra 𝕜 L]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- A linear equivalence `e` of a Lie algebra `L` with a finite-dimensional normed space `E`
realizes the automorphisms of `L` as units of the normed algebra of operators on `E`, by
`g ↦ e ∘ g ∘ e⁻¹`. -/
noncomputable def _root_.LinearEquiv.lieEquivToUnits (e : L ≃ₗ[𝕜] E) :
    (L ≃ₗ⁅𝕜⁆ L) →* (E →L[𝕜] E)ˣ :=
  (Units.mapContinuousMulEquiv e.endContinuousMulEquiv).toMulEquiv.toMonoidHom.comp <|
    (generalLinearContinuousMulEquiv (K := 𝕜) (V := L)).symm.toMulEquiv.toMonoidHom.comp
      LieEquiv.toLinearEquivMonoidHom

/-- The operator realizing `g` is `e ∘ g ∘ e⁻¹`. -/
@[simp]
theorem _root_.LinearEquiv.lieEquivToUnits_apply (e : L ≃ₗ[𝕜] E) (g : L ≃ₗ⁅𝕜⁆ L) (x : E) :
    (e.lieEquivToUnits g : E →L[𝕜] E) x = e (g (e.symm x)) := by
  have h : (e.lieEquivToUnits g : E →L[𝕜] E) = e.endContinuousMulEquiv (g : L →ₗ[𝕜] L) := by
    simp [LinearEquiv.lieEquivToUnits]
  simp [h]

/-- **The automorphisms of a finite-dimensional Lie algebra form a closed subgroup of the units of
an operator algebra**, with their own topology. -/
theorem _root_.LinearEquiv.isClosedEmbedding_lieEquivToUnits (e : L ≃ₗ[𝕜] E) :
    IsClosedEmbedding e.lieEquivToUnits :=
  have : FiniteDimensional 𝕜 L := Module.Finite.equiv e.symm
  (Units.mapContinuousMulEquiv e.endContinuousMulEquiv).toHomeomorph.isClosedEmbedding.comp <|
    (generalLinearContinuousMulEquiv (K := 𝕜) (V := L)).symm.toHomeomorph.isClosedEmbedding.comp <|
      isClosedEmbedding_toLinearEquivMonoidHom 𝕜 L

end Normed

end TauCeti
