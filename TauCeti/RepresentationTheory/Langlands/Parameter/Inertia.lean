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

open CategoryTheory WithConv SemidirectProduct TauCeti.ClassFieldTheory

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
  have hι : Continuous (inertiaToWeil F) := (isOpenEmbedding_inertiaToWeil F).continuous
  let c := φ.cocycle.comap ((MonoidHom.inl _ _).comp (inertiaToWeil F))
  have hc (σ : inertiaSubgroup F) : c σ = (φ (inertiaToWeil F σ, 1)).left := by simp [c]
  -- The kernel `A` of the action of inertia on `G(ℂ)` has finite index, and `c` is a homomorphism
  -- on `A`.
  let A := (ρ.comp ((η : WeilGroup F →* Q).comp (inertiaToWeil F))).ker
  have hA {a : inertiaSubgroup F} (ha : a ∈ A) (σ : inertiaSubgroup F) : c (a * σ) = c a * c σ := by
    have h := MonoidHom.mem_ker.mp <|
      CommHopfAlgCat.ker_le_ker_pointsAction (ρ.comp (η : WeilGroup F →* Q)) ℂ ha
    exact (c.apply_mul a σ).trans (congrArg (c a * ·) (DFunLike.congr_fun h (c σ)))
  let f : A →ₜ* WithConv (H →ₐ[ℂ] ℂ) :=
    { toFun a := c a
      map_one' := c.apply_one
      map_mul' a b := hA a.property b
      continuous_toFun := ((continuous_left.comp ((map_continuous φ).comp
        (hι.prodMk continuous_const))).congr fun σ ↦ (hc σ).symm).comp continuous_subtypeVal }
  -- So `c` is trivial on the trace on `A` of an open subgroup `V` of inertia.
  obtain ⟨N, hN, hker⟩ :=
    f.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups PointTopology.hasNoSmallSubgroups
  obtain ⟨u, hu, huN⟩ := mem_nhds_subtype _ _ _ |>.mp hN
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean u hu
  have hVA {a : inertiaSubgroup F} (ha : a ∈ (V : Subgroup (inertiaSubgroup F)) ⊓ A) : c a = 1 :=
    hker ((V : Subgroup (inertiaSubgroup F)).subgroupOf A) (fun _ hb ↦ huN (hV hb))
      (show (⟨a, ha.2⟩ : A) ∈ _ from ha.1)
  -- This trace has finite index, and `c` is constant on its right cosets.
  have : (V : Subgroup (inertiaSubgroup F)).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  let g : inertiaSubgroup F ⧸ (V : Subgroup (inertiaSubgroup F)) ⊓ A → WithConv (H →ₐ[ℂ] ℂ) :=
    Quotient.lift (fun σ ↦ c σ⁻¹) fun σ τ h ↦ by
      have h := QuotientGroup.leftRel_apply.mp h
      have h' := hA (inv_mem h).2 σ⁻¹
      rw [hVA (inv_mem h), one_mul] at h'
      rw [← h']
      simp
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨σ, rfl⟩
  exact ⟨QuotientGroup.mk σ⁻¹, (congrArg c (inv_inv σ)).trans (hc σ)⟩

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
