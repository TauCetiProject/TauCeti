/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.RepresentationTheory.Langlands.Parameter.Basic
import TauCeti.FieldTheory.KrullTopology
import TauCeti.GroupTheory.CrossedCocycle.WildCutoff
import TauCeti.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.Topology.Algebra.PointTopology.NoSmallSubgroups
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Complex Langlands parameters are finite on inertia

Let `F` be a nonarchimedean local field with Weil group `W_F` and inertia group `I_F`, and let `G`
be an affine group of finite type over `ℂ` with an action of `W_F`. For a Langlands parameter `φ`
with values in `G(ℂ) ⋊ W_F`, the `G(ℂ)`-coordinate of `φ` is trivial on an open subgroup of `I_F`.
Hence it takes finitely many values on `I_F`. The reason is that `I_F` is profinite, while `G(ℂ)`
has no small subgroups.

## Main results

* `TauCeti.Langlands.Parameter.exists_openSubgroup_inertia`: the `G(ℂ)`-coordinate of a parameter is
  trivial on an open subgroup of inertia.
* `TauCeti.Langlands.Parameter.finite_range_inertia`: it takes finitely many values on inertia.

## References

* B. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, §2.
-/

public section

open CategoryTheory WithConv SemidirectProduct TauCeti.ClassFieldTheory

namespace TauCeti.Langlands.Parameter

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H S : _root_.CommHopfAlgCat.{0} ℂ} [Algebra.FiniteType ℂ H]
  {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {ρ : Q →* Aut H} [Finite ρ.range] {η : WeilGroup F →ₜ* Q}

/-- **A parameter has finite image on inertia**: the `G(ℂ)`-coordinate of a complex Langlands
parameter of a nonarchimedean local field takes finitely many values on the inertia group. -/
theorem finite_range_inertia (φ : Parameter ρ η S) :
    (Set.range fun σ : inertiaSubgroup F ↦ (φ (inertiaToWeil F σ, 1)).left).Finite := by
  have : CompactSpace (inertiaSubgroup F) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup F).isCompact
  have : NonarchimedeanGroup (Field.absoluteGaloisGroup F) := krullTopology.instNonarchimedeanGroup
  have hι : Continuous (inertiaToWeil F) := (isOpenEmbedding_inertiaToWeil F).continuous
  let c := φ.cocycle.comap ((MonoidHom.inl _ _).comp (inertiaToWeil F))
  have hc (σ : inertiaSubgroup F) : c σ = (φ (inertiaToWeil F σ, 1)).left := by simp [c]
  -- The kernel of the action of inertia on `G(ℂ)` is open, because it contains that of `η`.
  have hker : ((η : WeilGroup F →* Q).comp (inertiaToWeil F)).ker ≤
      (((CommHopfAlgCat.pointsAction (ρ.comp (η : WeilGroup F →* Q)) ℂ).comp (.fst _ _)).comp
        ((MonoidHom.inl _ (WithConv (S →ₐ[ℂ] ℂ))).comp (inertiaToWeil F))).ker := fun σ hσ ↦ by
    have hσ : η (inertiaToWeil F σ) = 1 := hσ
    simp [MonoidHom.mem_ker, CommHopfAlgCat.pointsAction_comp, hσ]
  have h := c.finite_image_of_hasNoSmallSubgroups (P := ⊤) isCompact_univ
    ((continuous_left.comp ((map_continuous φ).comp (hι.prodMk continuous_const))).congr
      fun σ ↦ (hc σ).symm).continuousOn
    ((Subgroup.isOpen_mono hker ((isOpen_discrete {1}).preimage
      (η.continuous.comp hι))).preimage continuous_subtypeVal)
    PointTopology.hasNoSmallSubgroups
  simpa only [Subgroup.coe_top, Set.image_univ, hc] using h

/-- **A parameter is trivial on an open subgroup of inertia**: the `G(ℂ)`-coordinate of a complex
Langlands parameter of a nonarchimedean local field has the value `1` on an open subgroup of the
inertia group. -/
theorem exists_openSubgroup_inertia (φ : Parameter ρ η S) :
    ∃ U : OpenSubgroup (inertiaSubgroup F), ∀ σ ∈ U, (φ (inertiaToWeil F σ, 1)).left = 1 := by
  have hι : Continuous (inertiaToWeil F) := (isOpenEmbedding_inertiaToWeil F).continuous
  have hlc : IsLocallyConstant fun σ : inertiaSubgroup F ↦ (φ (inertiaToWeil F σ, 1)).left :=
    .of_continuous_of_finite_range
      (continuous_left.comp ((map_continuous φ).comp (hι.prodMk continuous_const)))
      φ.finite_range_inertia
  let c := φ.cocycle.comap ((MonoidHom.inl _ _).comp (inertiaToWeil F))
  have hc : (c.ker : Set (inertiaSubgroup F)) = {σ | (φ (inertiaToWeil F σ, 1)).left = 1} :=
    Set.ext fun σ ↦ by simp [c]
  have ho : IsOpen (c.ker : Set (inertiaSubgroup F)) := hc ▸ hlc.isOpen_fiber 1
  exact ⟨⟨c.ker, ho⟩, fun σ hσ ↦ hc.subset hσ⟩

end TauCeti.Langlands.Parameter
