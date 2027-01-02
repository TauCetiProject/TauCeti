/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.StructureGroup
public import TauCeti.Topology.FiberBundle.UnitInterval
public import TauCeti.Topology.Homotopy.Isotopy.Basic

/-!
# `G`-isotopies of trivializations over an interval

This file proves the first statement of `SurfaceBundlesAndMappingClassGroupsOfSpheres` §5.2:
two `G`-trivializations of a `G`-bundle over `[0, 1]` differ by a `G`-isotopy. More generally,
over any topological base `B`, two trivializations whose base sets contain a path `γ : [0, 1] → B`
are related along `γ` by an ambient isotopy of the fibre whose slices lie in `G`.

The coordinate change `g_t = e₁.coordChange e₂ (γ t)` is a family of homeomorphisms of the fibre
indexed by the interval. Together with its inverse `e₂.coordChange e₁ (γ t)` it is jointly
continuous in `(t, v)` by `Bundle.Trivialization.continuousOn_coordChange`. Composing with
`g₀⁻¹` turns it into a homeomorphism of `[0, 1] × F` preserving time and fixing the time-zero
slice, hence an `TauCeti.AmbientIsotopy F` (`Homeomorph.toAmbientIsotopy`). Because both
trivializations are `G`-compatible with the atlas, every slice `g_t`, and therefore every slice
`g_t * g₀⁻¹`, lies in `G`. The final homeomorphism satisfies
`Φ.finalHomeomorph * g₀ = g₁`.

## Main definitions

* `TauCeti.IsGIsotopy G Φ`: an ambient isotopy of `F` all of whose time slices lie in `G`.
* `TauCeti.IsGIsotopic G f₀ f₁`: `f₀` and `f₁` lie in `G` and are joined by a `G`-isotopy.
* `TauCeti.coordChangePath`: the coordinate change family along a continuous path in the base.
* `TauCeti.coordChangeAt`: the coordinate change at a point of the interval for two
  trivializations over all of `[0, 1]`.

## Main results

* `TauCeti.IsStructureGroupAtlas.coordChangePath_mem`: the coordinate change along a path lies in
  `G` at every time.
* `TauCeti.IsStructureGroupAtlas.exists_gaugeIsotopy`: the coordinate change along a path is a
  `G`-isotopy, up to its starting value: there is `Φ` with `IsGIsotopy G Φ` and
  `Φ.finalHomeomorph * g₀ = g₁`.
* `TauCeti.IsStructureGroupAtlas.exists_gaugeIsotopy_unitInterval`: the specialization to
  `G`-bundles over `[0, 1]`.
* `TauCeti.IsStructureGroupAtlas.trivializations_isGIsotopic_unitInterval`: two
  `G`-trivializations over `[0, 1]` have `G`-isotopic endpoint identifications.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §11.
-/

public section

noncomputable section

open Bundle Set Function
open Bundle.Trivialization
open scoped Topology unitInterval

namespace TauCeti

variable {F : Type*} [TopologicalSpace F]

/-- A **`G`-isotopy** of `F` is an ambient isotopy all of whose time slices lie in `G`. -/
def IsGIsotopy (G : Subgroup (F ≃ₜ F)) (Φ : AmbientIsotopy F) : Prop :=
  ∀ t : I, Φ.homeomorph t ∈ G

/-- Two homeomorphisms of `F` are **`G`-isotopic** if they lie in `G` and the second is obtained
from the first by a `G`-isotopy: `f₁ = Φ.finalHomeomorph * f₀`. -/
def IsGIsotopic (G : Subgroup (F ≃ₜ F)) (f₀ f₁ : F ≃ₜ F) : Prop :=
  f₀ ∈ G ∧ f₁ ∈ G ∧ ∃ Φ : AmbientIsotopy F, IsGIsotopy G Φ ∧ Φ.finalHomeomorph * f₀ = f₁

/-- `G`-isotopy is reflexive on `G`. -/
theorem isGIsotopic_refl {G : Subgroup (F ≃ₜ F)} {f : F ≃ₜ F} (hf : f ∈ G) :
    IsGIsotopic G f f := by
  refine ⟨hf, hf, AmbientIsotopy.refl F, ?_, ?_⟩
  · intro t
    rw [AmbientIsotopy.homeomorph_refl]
    exact Subgroup.one_mem G
  · ext x
    simp

variable {G : Subgroup (F ≃ₜ F)}

/-- The coordinate change between two trivializations along a continuous path in their common base
set. -/
def coordChangePath {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {p : Z → B} (e₁ e₂ : Trivialization F p) (γ : C(I, B))
    (hγ : ∀ t : I, γ t ∈ e₁.baseSet ∩ e₂.baseSet) (t : I) : F ≃ₜ F :=
  e₁.coordChangeHomeomorph e₂ (hγ t).1 (hγ t).2

/-- The coordinate change at a time `b ∈ [0, 1]` between two trivializations over all of
`[0, 1]`. -/
def coordChangeAt {Z : Type*} [TopologicalSpace Z] {p : Z → I}
    (e₁ e₂ : Trivialization F p) (he₁ : e₁.baseSet = univ) (he₂ : e₂.baseSet = univ)
    (b : I) : F ≃ₜ F :=
  e₁.coordChangeHomeomorph e₂ (by rw [he₁]; exact mem_univ b) (by rw [he₂]; exact mem_univ b)

/-- **The coordinate change along a path lies in `G`.** If both trivializations are `G`-compatible
with a `G`-atlas, then `e₁.coordChange e₂ (γ t)` lies in `G` at every time. -/
theorem IsStructureGroupAtlas.coordChangePath_mem {B Z : Type*} [TopologicalSpace B]
    [TopologicalSpace Z] {p : Z → B} {A : Set (Trivialization F p)}
    (hA : IsStructureGroupAtlas G A) (e₁ e₂ : Trivialization F p)
    (hc₁ : ∀ e ∈ A, e₁.IsCompatible G e) (hc₂ : ∀ e ∈ A, e₂.IsCompatible G e)
    (γ : C(I, B)) (hγ : ∀ t : I, γ t ∈ e₁.baseSet ∩ e₂.baseSet) (t : I) :
    coordChangePath e₁ e₂ γ hγ t ∈ G := by
  obtain ⟨e₀, he₀A, ht₀⟩ := hA.exists_mem_baseSet (γ t)
  have hmem := hγ t
  have h₁ : e₁.coordChangeHomeomorph e₀ hmem.1 ht₀ ∈ G :=
    (hc₁ e₀ he₀A).coordChangeHomeomorph_mem hmem.1 ht₀
  have h₂ : e₂.coordChangeHomeomorph e₀ hmem.2 ht₀ ∈ G :=
    (hc₂ e₀ he₀A).coordChangeHomeomorph_mem hmem.2 ht₀
  have hcomp : e₁.coordChangeHomeomorph e₂ hmem.1 hmem.2 =
      (e₂.coordChangeHomeomorph e₀ hmem.2 ht₀)⁻¹ * e₁.coordChangeHomeomorph e₀ hmem.1 ht₀ := by
    ext v
    rw [Homeomorph.mul_apply, Homeomorph.inv_apply, coordChangeHomeomorph_coe]
    have hsymm : (e₂.coordChangeHomeomorph e₀ hmem.2 ht₀).symm =
        e₀.coordChangeHomeomorph e₂ ht₀ hmem.2 := coordChangeHomeomorph_symm e₂ e₀ hmem.2 ht₀
    rw [hsymm, coordChangeHomeomorph_coe, coordChangeHomeomorph_coe]
    exact (coordChange_coordChange e₁ e₀ e₂ hmem.1 ht₀ v).symm
  rw [show coordChangePath e₁ e₂ γ hγ t = e₁.coordChangeHomeomorph e₂ hmem.1 hmem.2 from rfl,
    hcomp]
  exact G.mul_mem (G.inv_mem h₂) h₁

/-- The coordinate change at a point of `[0, 1]` between two `G`-compatible trivializations
over `[0, 1]` lies in `G`. -/
theorem IsStructureGroupAtlas.coordChangeAt_mem {Z : Type*} [TopologicalSpace Z] {p : Z → I}
    {A : Set (Trivialization F p)} (hA : IsStructureGroupAtlas G A)
    (e₁ e₂ : Trivialization F p) (he₁ : e₁.baseSet = univ) (he₂ : e₂.baseSet = univ)
    (hc₁ : ∀ e ∈ A, e₁.IsCompatible G e) (hc₂ : ∀ e ∈ A, e₂.IsCompatible G e) (b : I) :
    coordChangeAt e₁ e₂ he₁ he₂ b ∈ G := by
  let γ : C(I, I) := ContinuousMap.id I
  have hγ : ∀ t : I, γ t ∈ e₁.baseSet ∩ e₂.baseSet := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [he₁]
      exact mem_univ t
    · rw [he₂]
      exact mem_univ t
  have h := hA.coordChangePath_mem e₁ e₂ hc₁ hc₂ γ hγ b
  simpa only [coordChangeAt, coordChangePath, γ, ContinuousMap.id_apply] using h

/-- **From a continuous family of homeomorphisms to a `G`-isotopy.** Let
`g : [0,1] → F ≃ₜ F` be a family whose forward and inverse actions are jointly continuous and
whose slices lie in `G`. Then `g 1 * (g 0)⁻¹` is the final map of an ambient `G`-isotopy of `F`,
equivalently `Φ.finalHomeomorph * g 0 = g 1`. -/
theorem exists_ambientIsotopy_of_continuous {g : I → F ≃ₜ F}
    (hcont : Continuous fun q : I × F => g q.1 q.2)
    (hinv : Continuous fun q : I × F => (g q.1).symm q.2)
    (hG : ∀ t : I, g t ∈ G) :
    ∃ Φ : AmbientIsotopy F, IsGIsotopy G Φ ∧ Φ.finalHomeomorph * g 0 = g 1 := by
  let g₀ : F ≃ₜ F := g 0
  let H : I × F ≃ₜ I × F :=
    { toFun := fun q => (q.1, g q.1 (g₀.symm q.2))
      invFun := fun q => (q.1, g₀ ((g q.1).symm q.2))
      left_inv := fun q => by
        rcases q with ⟨t, x⟩
        simp only [Prod.mk.injEq, true_and]
        rw [Homeomorph.symm_apply_apply]
        exact Homeomorph.apply_symm_apply g₀ x
      right_inv := fun q => by
        rcases q with ⟨t, y⟩
        simp only [Prod.mk.injEq, true_and]
        rw [Homeomorph.symm_apply_apply]
        exact Homeomorph.apply_symm_apply (g t) y
      continuous_toFun := by
        exact continuous_fst.prodMk
          (hcont.comp (continuous_fst.prodMk (g₀.symm.continuous.comp continuous_snd)))
      continuous_invFun := by
        exact continuous_fst.prodMk (hcont.comp (continuous_const.prodMk hinv)) }
  let Φ : AmbientIsotopy F := H.toAmbientIsotopy (fun _ => rfl) (fun x => by
    change g 0 (g₀.symm x) = x
    exact Homeomorph.apply_symm_apply g₀ x)
  have hfinal : Φ.finalHomeomorph = g 1 * g₀.symm := by
    ext x
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    change (H.toAmbientIsotopy _ _).toContinuousMap (1, x) = (g 1 * g₀.symm) x
    rw [Homeomorph.toAmbientIsotopy_apply, Homeomorph.mul_apply]
    rfl
  refine ⟨Φ, ?_, ?_⟩
  · intro t
    have hslice : Φ.homeomorph t = g t * g₀.symm := by
      ext x
      rw [Homeomorph.mul_apply, AmbientIsotopy.homeomorph_apply]
      change (H.toAmbientIsotopy _ _).toContinuousMap (t, x) = g t (g₀.symm x)
      rw [Homeomorph.toAmbientIsotopy_apply]
      rfl
    rw [hslice]
    exact G.mul_mem (hG t) (G.inv_mem (hG 0))
  · have hfinal_mul : Φ.finalHomeomorph * g₀ = g 1 := by
      rw [hfinal]
      ext x
      simp only [Homeomorph.mul_apply, Homeomorph.symm_apply_apply]
    simpa only [g₀] using hfinal_mul

/-- **The coordinate change along a path is a `G`-isotopy.** If `e₁` and `e₂` are
`G`-compatible with a `G`-atlas and their base sets contain the image of a continuous path
`γ : [0, 1] → B`, then there is an ambient isotopy `Φ` of `F` with all slices in `G` and
`Φ.finalHomeomorph * g₀ = g₁`, where `g_t = e₁.coordChange e₂ (γ t)` is the coordinate change
along the path. -/
theorem IsStructureGroupAtlas.exists_gaugeIsotopy {B Z : Type*} [TopologicalSpace B]
    [TopologicalSpace Z] {p : Z → B} {A : Set (Trivialization F p)}
    (hA : IsStructureGroupAtlas G A) (e₁ e₂ : Trivialization F p)
    (hc₁ : ∀ e ∈ A, e₁.IsCompatible G e) (hc₂ : ∀ e ∈ A, e₂.IsCompatible G e)
    (γ : C(I, B)) (hγ : ∀ t : I, γ t ∈ e₁.baseSet ∩ e₂.baseSet) :
    ∃ Φ : AmbientIsotopy F, IsGIsotopy G Φ ∧
      Φ.finalHomeomorph * coordChangePath e₁ e₂ γ hγ 0 = coordChangePath e₁ e₂ γ hγ 1 := by
  let g : I → F ≃ₜ F := fun t => coordChangePath e₁ e₂ γ hγ t
  have hG : ∀ t : I, g t ∈ G := fun t => hA.coordChangePath_mem e₁ e₂ hc₁ hc₂ γ hγ t
  have hcont : Continuous fun q : I × F => g q.1 q.2 := by
    have hbase : ContinuousOn (fun q : B × F => e₁.coordChange e₂ q.1 q.2)
        ((e₁.baseSet ∩ e₂.baseSet) ×ˢ (univ : Set F)) := e₁.continuousOn_coordChange e₂
    have hmap : Continuous fun q : I × F => (γ q.1, q.2) :=
      (γ.continuous.comp continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo (fun q : I × F => (γ q.1, q.2)) univ
        ((e₁.baseSet ∩ e₂.baseSet) ×ˢ (univ : Set F)) := fun q _ => ⟨hγ q.1, mem_univ _⟩
    have hcomp' : Continuous fun q : I × F => e₁.coordChange e₂ (γ q.1) q.2 :=
      continuousOn_univ.mp (hbase.comp hmap.continuousOn hmaps)
    simpa only [g, coordChangePath, coordChangeHomeomorph_coe] using hcomp'
  have hinv : Continuous fun q : I × F => (g q.1).symm q.2 := by
    have hbase : ContinuousOn (fun q : B × F => e₂.coordChange e₁ q.1 q.2)
        ((e₂.baseSet ∩ e₁.baseSet) ×ˢ (univ : Set F)) := e₂.continuousOn_coordChange e₁
    have hmap : Continuous fun q : I × F => (γ q.1, q.2) :=
      (γ.continuous.comp continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo (fun q : I × F => (γ q.1, q.2)) univ
        ((e₂.baseSet ∩ e₁.baseSet) ×ˢ (univ : Set F)) := fun q _ =>
      ⟨⟨(hγ q.1).2, (hγ q.1).1⟩, mem_univ _⟩
    have hcomp' : Continuous fun q : I × F => e₂.coordChange e₁ (γ q.1) q.2 :=
      continuousOn_univ.mp (hbase.comp hmap.continuousOn hmaps)
    simpa only [g, coordChangePath, coordChangeHomeomorph_coe, coordChangeHomeomorph_symm]
      using hcomp'
  obtain ⟨Φ, hIso, hfinal⟩ := exists_ambientIsotopy_of_continuous hcont hinv hG
  refine ⟨Φ, hIso, ?_⟩
  simpa only [g] using hfinal

/-- **Two `G`-trivializations of a `G`-bundle over `[0, 1]` differ by a `G`-isotopy.** -/
theorem IsStructureGroupAtlas.exists_gaugeIsotopy_unitInterval {Z : Type*} [TopologicalSpace Z]
    {p : Z → I} {A : Set (Trivialization F p)} (hA : IsStructureGroupAtlas G A)
    (e₁ e₂ : Trivialization F p) (he₁ : e₁.baseSet = univ) (he₂ : e₂.baseSet = univ)
    (hc₁ : ∀ e ∈ A, e₁.IsCompatible G e) (hc₂ : ∀ e ∈ A, e₂.IsCompatible G e) :
    ∃ Φ : AmbientIsotopy F, IsGIsotopy G Φ ∧
      Φ.finalHomeomorph * coordChangeAt e₁ e₂ he₁ he₂ 0 =
        coordChangeAt e₁ e₂ he₁ he₂ 1 := by
  let γ : C(I, I) := ContinuousMap.id I
  have hγ : ∀ t : I, γ t ∈ e₁.baseSet ∩ e₂.baseSet := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [he₁]
      exact mem_univ t
    · rw [he₂]
      exact mem_univ t
  obtain ⟨Φ, hIso, hfinal⟩ := hA.exists_gaugeIsotopy e₁ e₂ hc₁ hc₂ γ hγ
  refine ⟨Φ, hIso, ?_⟩
  simpa only [coordChangeAt, coordChangePath, γ, ContinuousMap.id_apply] using hfinal

/-- **The endpoint identifications of two `G`-trivializations over `[0, 1]` are `G`-isotopic.** -/
theorem IsStructureGroupAtlas.trivializations_isGIsotopic_unitInterval {Z : Type*}
    [TopologicalSpace Z] {p : Z → I} {A : Set (Trivialization F p)}
    (hA : IsStructureGroupAtlas G A) (e₁ e₂ : Trivialization F p)
    (he₁ : e₁.baseSet = univ) (he₂ : e₂.baseSet = univ)
    (hc₁ : ∀ e ∈ A, e₁.IsCompatible G e) (hc₂ : ∀ e ∈ A, e₂.IsCompatible G e) :
    IsGIsotopic G (coordChangeAt e₁ e₂ he₁ he₂ 0) (coordChangeAt e₁ e₂ he₁ he₂ 1) := by
  have hm₀ : coordChangeAt e₁ e₂ he₁ he₂ 0 ∈ G :=
    hA.coordChangeAt_mem e₁ e₂ he₁ he₂ hc₁ hc₂ 0
  have hm₁ : coordChangeAt e₁ e₂ he₁ he₂ 1 ∈ G :=
    hA.coordChangeAt_mem e₁ e₂ he₁ he₂ hc₁ hc₂ 1
  obtain ⟨Φ, hIso, hfinal⟩ := hA.exists_gaugeIsotopy_unitInterval e₁ e₂ he₁ he₂ hc₁ hc₂
  exact ⟨hm₀, hm₁, Φ, hIso, hfinal⟩

end TauCeti
