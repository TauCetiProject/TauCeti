/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Constructions
public import TauCeti.Topology.FiberBundle.MapFiber
public import TauCeti.Topology.FiberBundle.StructureGroup
public import TauCeti.Topology.FiberBundle.UnitInterval

/-!
# Pullback `G`-atlases and transport along paths

This file proves the pullback/transport part of `SurfaceBundlesAndMappingClassGroupsOfSpheres`
§5.2 that does not require the square-triviality theorem: for a `G`-atlas of a map
`p : Z → B` and a continuous path `γ : [0, 1] → B`, the pullback of the atlas along `γ` is a
`G`-atlas of the pullback bundle, the interval triviality theorem gives a `G`-trivialization over
all of `[0, 1]`, and this trivialization yields a transport homeomorphism between the fibres of
`p` at `γ 0` and `γ 1`.

## Main definitions and results

* `TauCeti.pullbackAtlas`: the pullback of a set of trivializations of `p` along `γ`, as
  trivializations of the pullback bundle `γ *ᵖ MapFiber p`.
* `TauCeti.IsStructureGroupAtlas.pullbackAtlas`: the pullback of a `G`-atlas is a `G`-atlas.
* `TauCeti.exists_transport_trivialization`: there is a `G`-trivialization of the pullback bundle
  with base set `univ`.
* `TauCeti.transportEquiv`: the transport homeomorphism between `MapFiber p (γ 0)` and
  `MapFiber p (γ 1)` determined by a trivialization over `[0, 1]`.
* `TauCeti.transportEquiv_eq_of_trivialization`: two `G`-trivializations over `[0, 1]` give
  transport homeomorphisms differing by elements of `G` at the two endpoints.

The homotopy invariance of transport (which uses the square triviality theorem) and the
`G`-isotopy statement are not part of this file.
-/

public section

noncomputable section

open Bundle Set Function
open scoped Bundle Topology unitInterval

namespace TauCeti

variable {B Z F : Type*} [TopologicalSpace B] [TopologicalSpace Z] [TopologicalSpace F]
variable {p : Z → B} {γ : C(I, B)}

/-- A `G`-compatible trivialization of `p` is a `G`-compatible trivialization of the bundle of
its fibres. -/
theorem IsCompatible.toMapFiber {G : Subgroup (F ≃ₜ F)} {e₁ e₂ : Trivialization F p}
    (h : e₁.IsCompatible G e₂) : e₁.toMapFiber.IsCompatible G e₂.toMapFiber := by
  rw [Trivialization.isCompatible_iff] at h ⊢
  intro b h₁ h₂
  have hb₁ : b ∈ e₁.baseSet := by
    simpa only [Bundle.Trivialization.toMapFiber_baseSet] using h₁
  have hb₂ : b ∈ e₂.baseSet := by
    simpa only [Bundle.Trivialization.toMapFiber_baseSet] using h₂
  have hhom : e₁.toMapFiber.coordChangeHomeomorph e₂.toMapFiber h₁ h₂ =
      e₁.coordChangeHomeomorph e₂ hb₁ hb₂ := by
    ext v
    simp only [Bundle.Trivialization.coordChangeHomeomorph_coe,
      Bundle.Trivialization.toMapFiber_coordChange]
  rw [hhom]
  exact h hb₁ hb₂

/-- The coordinate change between two trivializations that are both `G`-compatible with a
`G`-atlas lies in `G`. -/
theorem IsStructureGroupAtlas.coordChangeHomeomorph_mem {G : Subgroup (F ≃ₜ F)}
    {A : Set (Trivialization F p)} (hA : IsStructureGroupAtlas G A)
    {e₁ e₂ : Trivialization F p} (hc₁ : ∀ e ∈ A, e₁.IsCompatible G e)
    (hc₂ : ∀ e ∈ A, e₂.IsCompatible G e) {b : B}
    (hb₁ : b ∈ e₁.baseSet) (hb₂ : b ∈ e₂.baseSet) :
    e₁.coordChangeHomeomorph e₂ hb₁ hb₂ ∈ G := by
  obtain ⟨e₀, he₀A, hb₀⟩ := hA.exists_mem_baseSet b
  have h₁ : e₁.coordChangeHomeomorph e₀ hb₁ hb₀ ∈ G :=
    (hc₁ e₀ he₀A).coordChangeHomeomorph_mem hb₁ hb₀
  have h₂ : e₂.coordChangeHomeomorph e₀ hb₂ hb₀ ∈ G :=
    (hc₂ e₀ he₀A).coordChangeHomeomorph_mem hb₂ hb₀
  have hcomp : e₁.coordChangeHomeomorph e₂ hb₁ hb₂ =
      (e₂.coordChangeHomeomorph e₀ hb₂ hb₀)⁻¹ * e₁.coordChangeHomeomorph e₀ hb₁ hb₀ := by
    ext v
    rw [Homeomorph.mul_apply, Homeomorph.inv_apply, Bundle.Trivialization.coordChangeHomeomorph_coe]
    have hsymm : (e₂.coordChangeHomeomorph e₀ hb₂ hb₀).symm =
        e₀.coordChangeHomeomorph e₂ hb₀ hb₂ :=
      Bundle.Trivialization.coordChangeHomeomorph_symm e₂ e₀ hb₂ hb₀
    rw [hsymm, Bundle.Trivialization.coordChangeHomeomorph_coe,
      Bundle.Trivialization.coordChangeHomeomorph_coe]
    exact (Bundle.Trivialization.coordChange_coordChange e₁ e₀ e₂ hb₁ hb₀ v).symm
  rw [hcomp]
  exact G.mul_mem (G.inv_mem h₂) h₁

variable [hp : ∀ b, Nonempty (MapFiber p b)]

/-- The coordinate change family of two trivializations of the pullback bundle over all of
`[0, 1]`. -/
noncomputable def coordChangeAt (T₁ T₂ : Trivialization F (π F ((γ : I → B) *ᵖ (MapFiber p))))
    (hT₁ : T₁.baseSet = univ) (hT₂ : T₂.baseSet = univ) (t : I) : F ≃ₜ F :=
  T₁.coordChangeHomeomorph T₂ (by rw [hT₁]; exact mem_univ t) (by rw [hT₂]; exact mem_univ t)

/-- Pulling back a `G`-compatible pair of trivializations of `p` along a path in the base gives
`G`-compatible trivializations of the pullback bundle. -/
theorem IsCompatible.toMapFiber_pullback {G : Subgroup (F ≃ₜ F)}
    {e₁ e₂ : Trivialization F p} (h : e₁.IsCompatible G e₂) :
    (e₁.toMapFiber.pullback γ).IsCompatible G (e₂.toMapFiber.pullback γ) := by
  have htf : e₁.toMapFiber.IsCompatible G e₂.toMapFiber :=
    TauCeti.IsCompatible.toMapFiber h
  rw [Trivialization.isCompatible_iff] at htf ⊢
  intro t h₁ h₂
  have hb₁ : γ t ∈ e₁.toMapFiber.baseSet := by
    simpa only [Bundle.Trivialization.pullback_baseSet, Set.mem_preimage] using h₁
  have hb₂ : γ t ∈ e₂.toMapFiber.baseSet := by
    simpa only [Bundle.Trivialization.pullback_baseSet, Set.mem_preimage] using h₂
  have hmem : (e₁.toMapFiber).coordChangeHomeomorph (e₂.toMapFiber) hb₁ hb₂ ∈ G := htf hb₁ hb₂
  have hhom :
      (e₁.toMapFiber.pullback γ).coordChangeHomeomorph (e₂.toMapFiber.pullback γ) h₁ h₂ =
        (e₁.toMapFiber).coordChangeHomeomorph (e₂.toMapFiber) hb₁ hb₂ := by
    ext v
    rw [Bundle.Trivialization.coordChangeHomeomorph_coe,
      Bundle.Trivialization.coordChangeHomeomorph_coe]
    exact Bundle.Trivialization.coordChange_pullback (e := e₁.toMapFiber)
      (e' := e₂.toMapFiber) γ hb₁ v
  rw [hhom]
  exact hmem

/-- The pullback of a set `A` of trivializations of `p` along a path `γ : [0,1] → B`, as
trivializations of the pullback bundle `γ *ᵖ MapFiber p`. -/
def pullbackAtlas (A : Set (Trivialization F p)) (γ : C(I, B)) :
    Set (Trivialization F (π F ((γ : I → B) *ᵖ (MapFiber p)))) :=
  {e' | ∃ e ∈ A, e.toMapFiber.pullback γ = e'}

/-- Membership in the pullback atlas means being the pullback of a member of `A`. -/
@[simp]
theorem mem_pullbackAtlas_iff {A : Set (Trivialization F p)}
    {e' : Trivialization F (π F ((γ : I → B) *ᵖ (MapFiber p)))} :
    e' ∈ pullbackAtlas A γ ↔ ∃ e ∈ A, e.toMapFiber.pullback γ = e' :=
  Iff.rfl

/-- **The pullback of a `G`-atlas is a `G`-atlas.** -/
theorem IsStructureGroupAtlas.pullbackAtlas {G : Subgroup (F ≃ₜ F)}
    {A : Set (Trivialization F p)} (hA : IsStructureGroupAtlas G A) :
    IsStructureGroupAtlas G (pullbackAtlas A γ) := by
  refine ⟨?_, ?_⟩
  · intro t
    obtain ⟨e, heA, ht⟩ := hA.exists_mem_baseSet (γ t)
    refine ⟨e.toMapFiber.pullback γ, ⟨e, heA, rfl⟩, ?_⟩
    simpa only [Bundle.Trivialization.pullback_baseSet, Set.mem_preimage,
      Bundle.Trivialization.toMapFiber_baseSet] using ht
  · rintro e₁' ⟨e₁, he₁A, rfl⟩ e₂' ⟨e₂, he₂A, rfl⟩
    exact TauCeti.IsCompatible.toMapFiber_pullback (hA.isCompatible e₁ he₁A e₂ he₂A)

/-- **Existence of a global `G`-trivialization of the pullback bundle.** From a `G`-atlas of
`p` and a path `γ : [0,1] → B` one obtains a `G`-trivialization of the pullback bundle over all
of `[0,1]`. -/
theorem exists_transport_trivialization {G : Subgroup (F ≃ₜ F)}
    {A : Set (Trivialization F p)} (hA : IsStructureGroupAtlas G A) :
    ∃ T : Trivialization F (π F ((γ : I → B) *ᵖ (MapFiber p))),
      T.baseSet = univ ∧ ∀ e' ∈ pullbackAtlas A γ, T.IsCompatible G e' := by
  have hA' : IsStructureGroupAtlas G (pullbackAtlas A γ) := hA.pullbackAtlas
  obtain ⟨e₀, he₀A, h0mem⟩ := hA.exists_mem_baseSet (γ 0)
  let e₀' : Trivialization F (π F ((γ : I → B) *ᵖ (MapFiber p))) := e₀.toMapFiber.pullback γ
  have h0e : (0 : I) ∈ e₀'.baseSet := by
    simpa only [e₀', Bundle.Trivialization.pullback_baseSet, Set.mem_preimage,
      Bundle.Trivialization.toMapFiber_baseSet] using h0mem
  have he₀ : ∀ e' ∈ pullbackAtlas A γ, ∀ h : (0 : I) ∈ e'.baseSet,
      e₀'.coordChangeHomeomorph e' h0e h ∈ G := by
    rintro e' ⟨e, heA, rfl⟩ h
    exact (TauCeti.IsCompatible.toMapFiber_pullback
      (hA.isCompatible e₀ he₀A e heA)).coordChangeHomeomorph_mem h0e h
  obtain ⟨T, hTbase, -, hTcompat⟩ :=
    hA'.exists_trivialization_baseSet_eq_univ_unitInterval e₀' h0e he₀
  exact ⟨T, hTbase, hTcompat⟩

/-- The fibre over `t` of a trivialization with base set `univ` is continuously equivalent to the
model fibre. -/
theorem continuous_equivAt {E : I → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ t, TopologicalSpace (E t)] [∀ t, Nonempty (E t)] [FiberBundle F E]
    (T : Trivialization F (π F E)) (hT : T.baseSet = univ) (t : I) :
    Continuous (T.equivAt t (by rw [hT]; exact mem_univ t)) := by
  have hTcont : Continuous fun z : TotalSpace F E => T z := by
    have h := T.continuousOn_toFun
    rwa [T.source_eq, hT, Set.preimage_univ, continuousOn_univ] at h
  have h := (continuous_snd.comp hTcont).comp (FiberBundle.continuous_totalSpaceMk F E t)
  convert h using 1
  ext x
  exact Bundle.Trivialization.equivAt_apply T t (by rw [hT]; exact mem_univ t) x

/-- The inverse fibre equivalence of a trivialization with base set `univ` is continuous. -/
theorem continuous_equivAt_symm {E : I → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ t, TopologicalSpace (E t)] [∀ t, Nonempty (E t)] [FiberBundle F E]
    (T : Trivialization F (π F E)) (hT : T.baseSet = univ) (t : I) :
    Continuous (T.equivAt t (by rw [hT]; exact mem_univ t)).symm := by
  have hsymm : Continuous fun v : F => T.symm t v := by
    rw [(FiberBundle.totalSpaceMk_isInducing F E t).continuous_iff]
    have hinv : Continuous fun z : I × F => T.toOpenPartialHomeomorph.symm z := by
      have h := T.continuousOn_invFun
      rw [T.target_eq, hT] at h
      simpa [continuousOn_univ] using h
    have hcomp : Continuous fun v : F => TotalSpace.mk' F t (T.symm t v) := by
      have hconst : Continuous fun _ : F => (t : I) := continuous_const
      have hid : Continuous (id : F → F) := continuous_id
      have h := hinv.comp (hconst.prodMk hid)
      convert h using 1
      funext v
      exact T.mk_symm (by rw [hT]; exact mem_univ t) v
    exact hcomp
  convert hsymm using 1
  ext v
  exact Bundle.Trivialization.equivAt_symm_apply T t (by rw [hT]; exact mem_univ t) v

/-- **Transport along a path** from a global `G`-trivialization of the pullback bundle: the
homeomorphism between the fibres of `p` over `γ 0` and `γ 1` obtained by identifying both with
the model fibre through the trivialization. -/
def transportEquiv [FiberBundle F (MapFiber p)]
    (T : Trivialization F (π F ((γ : I → B) *ᵖ (MapFiber p)))) (hT : T.baseSet = univ) :
    MapFiber p (γ 0) ≃ₜ MapFiber p (γ 1) := by
  let h0 : (0 : I) ∈ T.baseSet := by rw [hT]; exact mem_univ _
  let h1 : (1 : I) ∈ T.baseSet := by rw [hT]; exact mem_univ _
  let e0 : MapFiber p (γ 0) ≃ F := T.equivAt 0 h0
  let e1 : MapFiber p (γ 1) ≃ F := T.equivAt 1 h1
  exact
    { toFun := fun x => e1.symm (e0 x)
      invFun := fun y => e0.symm (e1 y)
      left_inv := fun x => by
        change e0.symm (e1 (e1.symm (e0 x))) = x
        simp
      right_inv := fun y => by
        change e1.symm (e0 (e0.symm (e1 y))) = y
        simp
      continuous_toFun := by
        exact (continuous_equivAt_symm T hT 1).comp (continuous_equivAt T hT 0)
      continuous_invFun := by
        exact (continuous_equivAt_symm T hT 0).comp (continuous_equivAt T hT 1) }

/-- Coordinate changes of two trivializations over `[0, 1]` act as the expected change of fibre
coordinates at every time. -/
theorem coordChangeAt_apply_equivAt
    (T₁ T₂ : Trivialization F (π F ((γ : I → B) *ᵖ (MapFiber p))))
    (hT₁ : T₁.baseSet = univ) (hT₂ : T₂.baseSet = univ) (t : I)
    (x : MapFiber p (γ t)) :
    (T₂.equivAt t (by rw [hT₂]; exact mem_univ t)) x =
      (coordChangeAt T₁ T₂ hT₁ hT₂ t)
        ((T₁.equivAt t (by rw [hT₁]; exact mem_univ t)) x) := by
  let x' : ((γ : I → B) *ᵖ (MapFiber p)) t := x
  change (T₂.equivAt t (by rw [hT₂]; exact mem_univ t)) x' =
    (coordChangeAt T₁ T₂ hT₁ hT₂ t)
      ((T₁.equivAt t (by rw [hT₁]; exact mem_univ t)) x')
  rw [coordChangeAt, Bundle.Trivialization.coordChangeHomeomorph_coe,
    Bundle.Trivialization.equivAt_apply, Bundle.Trivialization.equivAt_apply]
  exact (Bundle.Trivialization.coordChange_apply_snd T₁ T₂
    (p := TotalSpace.mk' F t x') (by rw [hT₁]; exact mem_univ t)).symm

/-- The endpoint coordinate change between two trivializations that are `G`-compatible with the
pullback of a `G`-atlas lies in `G`. -/
theorem coordChangeAt_mem {G : Subgroup (F ≃ₜ F)}
    {A : Set (Trivialization F p)} (hA : IsStructureGroupAtlas G A)
    (T₁ T₂ : Trivialization F (π F ((γ : I → B) *ᵖ (MapFiber p))))
    (hT₁ : T₁.baseSet = univ) (hT₂ : T₂.baseSet = univ)
    (hc₁ : ∀ e ∈ pullbackAtlas A γ, T₁.IsCompatible G e)
    (hc₂ : ∀ e ∈ pullbackAtlas A γ, T₂.IsCompatible G e) (t : I) :
    coordChangeAt T₁ T₂ hT₁ hT₂ t ∈ G :=
  (hA.pullbackAtlas).coordChangeHomeomorph_mem hc₁ hc₂
    (by rw [hT₁]; exact mem_univ t) (by rw [hT₂]; exact mem_univ t)

/-- **Endpoint `G`-ambiguity of transport.** Two global `G`-trivializations of the pullback
bundle give transports which, in the coordinates of the first trivialization, differ by the
element `g₁⁻¹ * g₀` of `G`, where `g₀` and `g₁` are the endpoint coordinate changes. -/
theorem transportEquiv_apply_eq_of_trivialization [FiberBundle F (MapFiber p)]
    (T₁ T₂ : Trivialization F (π F ((γ : I → B) *ᵖ (MapFiber p))))
    (hT₁ : T₁.baseSet = univ) (hT₂ : T₂.baseSet = univ) (x : MapFiber p (γ 0)) :
    (T₁.equivAt 1 (by rw [hT₁]; exact mem_univ 1)) (transportEquiv T₂ hT₂ x) =
      ((coordChangeAt T₁ T₂ hT₁ hT₂ 1)⁻¹ * (coordChangeAt T₁ T₂ hT₁ hT₂ 0))
        ((T₁.equivAt 0 (by rw [hT₁]; exact mem_univ 0)) x) := by
  let h1₁ : (1 : I) ∈ T₁.baseSet := by rw [hT₁]; exact mem_univ 1
  let h0₁ : (0 : I) ∈ T₁.baseSet := by rw [hT₁]; exact mem_univ 0
  let h1₂ : (1 : I) ∈ T₂.baseSet := by rw [hT₂]; exact mem_univ 1
  let h0₂ : (0 : I) ∈ T₂.baseSet := by rw [hT₂]; exact mem_univ 0
  let e11 : MapFiber p (γ 1) ≃ F := T₁.equivAt 1 h1₁
  let e10 : MapFiber p (γ 0) ≃ F := T₁.equivAt 0 h0₁
  let e21 : MapFiber p (γ 1) ≃ F := T₂.equivAt 1 h1₂
  let e20 : MapFiber p (γ 0) ≃ F := T₂.equivAt 0 h0₂
  let g1 := coordChangeAt T₁ T₂ hT₁ hT₂ 1
  let g0 := coordChangeAt T₁ T₂ hT₁ hT₂ 0
  have h0 : e20 x = g0 (e10 x) := coordChangeAt_apply_equivAt T₁ T₂ hT₁ hT₂ 0 x
  have hτ : e21 (transportEquiv T₂ hT₂ x) = e20 x := by
    unfold transportEquiv
    change e21 (e21.symm (e20 x)) = e20 x
    exact e21.apply_symm_apply (e20 x)
  have h1 : e21 (transportEquiv T₂ hT₂ x) =
      g1 (e11 (transportEquiv T₂ hT₂ x)) :=
    coordChangeAt_apply_equivAt T₁ T₂ hT₁ hT₂ 1 (transportEquiv T₂ hT₂ x)
  have hg : g1 (e11 (transportEquiv T₂ hT₂ x)) = e20 x := by
    rw [← h1, hτ]
  have hg' : e11 (transportEquiv T₂ hT₂ x) = g1⁻¹ (e20 x) := by
    have := congrArg (fun z => g1⁻¹ z) hg
    simpa using this
  change e11 (transportEquiv T₂ hT₂ x) = (g1⁻¹ * g0) (e10 x)
  rw [hg', h0, Homeomorph.mul_apply]

end TauCeti
