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
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.GroupTheory.CrossedCocycle.WildCutoff
import TauCeti.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.Topology.Algebra.PointTopology.NoSmallSubgroups
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.LocallyConstant.Basic

/-!
# Complex Langlands parameters are finite on inertia

Let `F` be a nonarchimedean local field with Weil group `W_F` and inertia group `I_F`, and let `G`
be an affine group of finite type over `ℂ` with an action of `W_F`. For a Langlands parameter `φ`
with values in `G(ℂ) ⋊ W_F`, the `G(ℂ)`-coordinate of `φ` is trivial on an open subgroup of `I_F`.
Hence it takes finitely many values on `I_F`. The reason is that `I_F` is profinite, while `G(ℂ)`
has no small subgroups. The action does not have to be continuous: it is enough that `W_F` acts
through finitely many automorphisms of `G`.

## Main results

* `TauCeti.Langlands.Parameter.exists_openSubgroup_inertia`: the `G(ℂ)`-coordinate of a parameter is
  trivial on an open subgroup of inertia.
* `TauCeti.Langlands.Parameter.finite_range_inertia`: it takes finitely many values on inertia.

## References

* B. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, §2.
-/

public section

open CategoryTheory WithConv SemidirectProduct TauCeti.ClassFieldTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.Parameter

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {H S : _root_.CommHopfAlgCat.{0} ℂ} [Algebra.FiniteType ℂ H]
  {Q : Type*} [Group Q] [TopologicalSpace Q]
  {ρ : Q →* Aut H} [Finite ρ.range] {η : WeilGroup F →ₜ* Q}

/-- **A parameter has finite image on inertia**: the `G(ℂ)`-coordinate of a complex Langlands
parameter of a nonarchimedean local field takes finitely many values on the inertia group. -/
theorem finite_range_inertia (φ : Parameter ρ η S) :
    (Set.range fun σ : inertiaSubgroup F ↦ (φ (inertiaToWeil F σ, 1)).left).Finite := by
  have : CompactSpace (inertiaSubgroup F) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup F).isCompact
  have : NonarchimedeanGroup (Field.absoluteGaloisGroup F) := krullTopology.instNonarchimedeanGroup
  let f := (MonoidHom.inl (WeilGroup F) (WithConv (S →ₐ[ℂ] ℂ))).comp (inertiaToWeil F)
  have hf : Continuous f :=
    (isOpenEmbedding_inertiaToWeil F).continuous.prodMk continuous_const
  -- The kernel of the action of inertia on `G(ℂ)` has finite index.
  have : (((pointsAction (ρ.comp (η : WeilGroup F →* Q)) ℂ).comp
      (MonoidHom.fst (WeilGroup F) (WithConv (S →ₐ[ℂ] ℂ)))).comp f).ker.FiniteIndex :=
    Subgroup.finiteIndex_of_le
      (H := (ρ.comp ((η : WeilGroup F →* Q).comp (inertiaToWeil F))).ker) fun _ hσ ↦
        ker_le_ker_pointsAction (ρ.comp (η : WeilGroup F →* Q)) ℂ hσ
  have h := CrossedCocycle.finite_image_of_hasNoSmallSubgroups (P := ⊤) (d := φ.cocycle.comap f)
    isCompact_univ
    ((continuous_left.comp ((map_continuous φ).comp hf)).congr fun σ ↦ by simp).continuousOn
    PointTopology.hasNoSmallSubgroups
  simpa [f] using h

/-- **A parameter is trivial on an open subgroup of inertia**: the `G(ℂ)`-coordinate of a complex
Langlands parameter of a nonarchimedean local field has the value `1` on an open subgroup of the
inertia group. -/
theorem exists_openSubgroup_inertia (φ : Parameter ρ η S) :
    ∃ U : OpenSubgroup (inertiaSubgroup F), ∀ σ ∈ U, (φ (inertiaToWeil F σ, 1)).left = 1 := by
  let c := φ.cocycle.comap ((MonoidHom.inl _ _).comp (inertiaToWeil F))
  have hc (σ : inertiaSubgroup F) : (φ (inertiaToWeil F σ, 1)).left = c σ := by simp [c]
  have hι : Continuous (inertiaToWeil F) := (isOpenEmbedding_inertiaToWeil F).continuous
  have hlc : IsLocallyConstant c := .of_continuous_of_finite_range
    ((continuous_left.comp ((map_continuous φ).comp (hι.prodMk continuous_const))).congr hc)
    (funext hc ▸ φ.finite_range_inertia)
  exact ⟨⟨c.ker, CrossedCocycle.isLocallyConstant_iff_isOpen_ker.mp hlc⟩, fun σ hσ ↦
    (hc σ).trans (CrossedCocycle.mem_ker.mp hσ)⟩

end TauCeti.Langlands.Parameter
