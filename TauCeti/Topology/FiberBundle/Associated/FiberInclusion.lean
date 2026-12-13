/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Category.TopCat.Trivialization

/-!
# The fibre inclusions of an associated bundle

Let `P` be a principal `G`-bundle over `B` and `F` a space with a continuous action of `G`. Every
point `p` of the total space of `P`, a frame over `p.proj`, identifies `F` with the fibre of the
associated bundle `P ×_G F` over `p.proj` by `v ↦ [p, v]`
(`TauCeti.AssociatedBundle.fiberInclusion`). This file records two facts about these inclusions.

* **They are the fibre inclusions of the preferred charts.** In the preferred trivialization of
  `P ×_G F` at `b`, the point with coordinates `(x, v)` is `[p, v]` for the frame `p` with
  coordinates `(x, 1)` in the preferred trivialization of `P` at `b`
  (`TauCeti.AssociatedBundle.trivializationAt_symm_eq_fiberInclusion`).
  In `TopCat`, with the projection `TauCeti.AssociatedBundle.projHom`, this says that the fibre
  inclusion of the preferred chart at `b` over `x` is the fibre inclusion of that frame
  (`TauCeti.AssociatedBundle.trivialization_fiberInclusion_trivializationAt`).
* **Joined frames give homotopic inclusions.** A path of frames `p_s` from `p` to `q` gives the
  homotopy `(s, v) ↦ [p_s, v]` from the inclusion of `p` to that of `q`
  (`TauCeti.AssociatedBundle.homotopic_fiberInclusion_of_joined`). So when the total space of `P` is
  path connected, all fibre inclusions of `P ×_G F` are homotopic, as maps into the total space.

The second fact lets a statement about the restrictions of global data to the fibres, such as the
basis hypothesis of the Leray–Hirsch theorem, be checked over a single frame.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §5 (the bundle `P ×_G F` and the maps `F → P ×_G F` given by points of `P`).
-/

public section

noncomputable section

open Bundle Topology

universe w

namespace TauCeti.AssociatedBundle

variable {G B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type*} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

variable (G F) in
/-- The **fibre inclusion of a frame**: a point `p` of the total space of the principal bundle `P`
includes `F` in the total space of `P ×_G F` as the fibre over `p.proj`, by `v ↦ [p, v]`. -/
def fiberInclusion (p : TotalSpace G P) : C(F, TotalSpace F (AssociatedBundle G P F)) where
  toFun v := ⟨p.proj, mk G p.snd v⟩
  continuous_toFun := Continuous.totalSpaceMk_associatedBundleMk (f := fun _ ↦ p.proj)
    (p := fun _ ↦ p.snd) continuous_const continuous_id

/-- The fibre inclusion of the frame `p` sends `v` to the class `[p, v]`. -/
@[simp]
theorem fiberInclusion_apply (p : TotalSpace G P) (v : F) :
    fiberInclusion G F p v = ⟨p.proj, mk G p.snd v⟩ :=
  (rfl)

/-- **The charts of the associated bundle are given by frames.** For a point `x` of the base set of
the preferred trivialization `e` of `P` at `b`, the inverse of the preferred trivialization of
`P ×_G F` at `b` sends `(x, v)` to `[p, v]`, where `p = e⁻¹(x, 1)` is the frame over `x` with
coordinate `1`. -/
theorem trivializationAt_symm_eq_fiberInclusion {b x : B}
    (hx : x ∈ (trivializationAt G P b).baseSet) (v : F) :
    (trivializationAt F (AssociatedBundle G P F) b).toOpenPartialHomeomorph.symm (x, v) =
      fiberInclusion G F ((trivializationAt G P b).toOpenPartialHomeomorph.symm (x, 1)) v := by
  set e := trivializationAt G P b
  set p := e.toOpenPartialHomeomorph.symm (x, 1)
  have hp : p.proj = x := e.proj_symm_apply' hx
  have hpb : p.proj ∈ e.baseSet := hp ▸ hx
  -- The frame `p` has coordinates `(x, 1)`, so `[p, v]` has coordinates `(x, v)`.
  have hep : e p = (x, 1) := e.apply_symm_apply' hx
  have hmem : fiberInclusion G F p v ∈ (trivializationAt F (AssociatedBundle G P F) b).source := by
    rw [Trivialization.mem_source, fiberInclusion_apply, baseSet_trivializationAt]
    exact hpb
  have happ : trivializationAt F (AssociatedBundle G P F) b (fiberInclusion G F p v) = (x, v) := by
    rw [fiberInclusion_apply, trivializationAt_mk hpb, TotalSpace.eta, hep, one_smul, hp]
  rw [← happ, ← Trivialization.coe_coe,
    (trivializationAt F (AssociatedBundle G P F) b).toOpenPartialHomeomorph.left_inv hmem]

/-- **Joined frames give homotopic fibre inclusions.** If two frames `p` and `q` are joined by a
path in the total space of `P`, then the inclusions `v ↦ [p, v]` and `v ↦ [q, v]` of `F` in the
total space of `P ×_G F` are homotopic. -/
theorem homotopic_fiberInclusion_of_joined {p q : TotalSpace G P} (h : Joined p q) :
    (fiberInclusion G F p).Homotopic (fiberInclusion G F q) := by
  let γ := h.somePath
  refine ⟨⟨⟨fun x ↦ fiberInclusion G F (γ x.1) x.2, ?_⟩, fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · have hγ : Continuous fun x : unitInterval × F ↦ TotalSpace.mk' G (γ x.1).proj (γ x.1).snd :=
      γ.continuous.comp continuous_fst
    exact hγ.totalSpaceMk_associatedBundleMk continuous_snd
  · simp [γ]
  · simp [γ]

end TauCeti.AssociatedBundle

/-! ### The charts in `TopCat` -/

namespace TauCeti.AssociatedBundle

variable {G : Type*} {B : Type w} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type w} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

variable (G P F) in
/-- The projection of the associated bundle `P ×_G F → B`, as a morphism of `TopCat`. -/
abbrev projHom : TopCat.of (TotalSpace F (AssociatedBundle G P F)) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj F (AssociatedBundle G P F)⟩

/-- The fibre inclusion of the preferred chart of `P ×_G F` at `b` over a point `x` of its base set
is the fibre inclusion of the frame over `x` with coordinate `1` in the preferred chart of `P`. -/
theorem trivialization_fiberInclusion_trivializationAt {b x : B}
    (hx : x ∈ (trivializationAt F (AssociatedBundle G P F) b).baseSet) :
    Bundle.Trivialization.fiberInclusion (p := projHom G P F)
        (trivializationAt F (AssociatedBundle G P F) b) hx =
      TopCat.ofHom (fiberInclusion G F
        ((trivializationAt G P b).toOpenPartialHomeomorph.symm (x, 1))) := by
  rw [baseSet_trivializationAt] at hx
  refine TopCat.ext fun v ↦ ?_
  rw [Bundle.Trivialization.fiberInclusion_apply, TopCat.ofHom_apply]
  exact trivializationAt_symm_eq_fiberInclusion hx v

end TauCeti.AssociatedBundle
