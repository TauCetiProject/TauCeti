/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Supports
import TauCeti.Topology.Sheaves.ConnectedFibers

/-!
# Supports of inverse images along maps with connected fibres

Let `f : X ⟶ Y` be a continuous map with connected fibres and `F` a sheaf of modules on `Y`. Along a
fibre `f⁻¹(y)`, a section of the inverse image `f⁻¹ F` has the germs of one section of `F` near `y`,
so it vanishes along the fibre as soon as it vanishes at one point of it. Hence a global section
supported in a closed subset `S` which contains no fibre is zero, and `H⁰_S(X; f⁻¹ F) = 0`. If no
fibre is compact, this applies to every compact subset `S`, and `f⁻¹ F` has no nonzero compactly
supported cohomology in degree `0`.

## Main results

* `TauCeti.Topology.isZero_supportedCechCohomology_zero_pullback`: `H⁰_S(X; f⁻¹ F) = 0` if the
  fibres of `f` are connected and none is contained in the closed subset `S`.
* `TauCeti.Topology.isZero_compactSupportCechCohomology_zero_pullback`: `H⁰_c(X; f⁻¹ F) = 0` if the
  fibres of `f` are connected and not compact, for Hausdorff `X` and `Y` with closed points.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf

universe u

namespace TauCeti.Topology

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}

/-- A global section of `f⁻¹ F` which vanishes off a closed subset `S` is zero, if the fibres of `f`
are connected and none is contained in `S`. -/
private theorem eq_zero_of_map_complInclusion_eq_zero (f : X ⟶ Y) (F : Y.Sheaf (ModuleCat.{u} R))
    (S : Closeds X) (hf : ∀ x, IsConnected (f ⁻¹' {f x})) (hS : ∀ x, ¬ f ⁻¹' {f x} ⊆ S)
    (s : ToType (((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj F).presheaf.obj (op ⊤)))
    (hs : ((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj F).presheaf.map
      (S.complInclusion ⊤).op s = 0) : s = 0 := by
  let G := (TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj F
  refine section_ext G _ _ _ fun x hx ↦ ?_
  obtain ⟨W, hW, σ, hσ⟩ := TopCat.Sheaf.exists_forall_germ_pullback_eq (ModuleCat.{u} R) f F s
    (hf x) (fun _ _ ↦ trivial)
  obtain ⟨x', hx', hx'S⟩ := Set.not_subset.1 (hS x)
  have hx'W : f x' ∈ W := (hx' : f x' = f x) ▸ hW
  -- the germ of `s` at `x'` is zero, so the germ of `σ` at `f x' = f x` is zero
  have h0 : G.presheaf.germ ⊤ x' trivial s = 0 := by
    rw [← germ_res_apply G.presheaf (S.complInclusion ⊤) x' ⟨trivial, hx'S⟩ s]
    exact (congrArg _ hs).trans (map_zero _)
  have hσ0 : F.presheaf.germ W (f x') hx'W σ = 0 := by
    apply (ModuleCat.mono_iff_injective
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{u} R) f F x').hom).1 inferInstance
    exact ((hσ x' hx' hx'W).symm.trans h0).trans (map_zero _).symm
  have hσ0' : F.presheaf.germ W (f x) hW σ = 0 := by
    have h : ∀ y (hyW : y ∈ W), y = f x' → F.presheaf.germ W y hyW σ = 0 := by
      rintro _ _ rfl
      exact hσ0
    exact h _ hW (Eq.symm hx')
  exact ((hσ x rfl hW).trans ((congrArg _ hσ0').trans (map_zero _))).trans (map_zero _).symm

/-- **Sections supported off every fibre.** Let `f : X ⟶ Y` be a continuous map with connected
fibres and `S` a closed subset of `X` which contains no fibre of `f`. Then the inverse image of a
sheaf `F` of modules on `Y` has no nonzero Čech cohomology with supports in `S` in degree `0`. -/
theorem isZero_supportedCechCohomology_zero_pullback (f : X ⟶ Y) (F : Y.Sheaf (ModuleCat.{u} R))
    (S : Closeds X) (hf : ∀ x, IsConnected (f ⁻¹' {f x})) (hS : ∀ x, ¬ f ⁻¹' {f x} ⊆ S) :
    IsZero (((supportedCechCohomology X (ModuleCat.{u} R) 0).obj S).obj
      ((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj F).obj) := by
  have : Mono (((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj F).obj.map
      (S.complInclusion ⊤).op) :=
    (ModuleCat.mono_iff_injective _).2 <| (injective_iff_map_eq_zero _).2 fun s hs ↦
      eq_zero_of_map_complInclusion_eq_zero f F S hf hS s hs
  exact (isZero_kernel_of_mono _).of_iso
    (supportedCechCohomologyZeroIso ((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj F) S)

/-- **No compactly supported sections along connected noncompact fibres.** Let `f : X ⟶ Y` be a
continuous map from a Hausdorff space to a space with closed points, with connected and noncompact
fibres. Then the inverse image of a sheaf `F` of modules on `Y` has no nonzero compactly supported
Čech cohomology in degree `0`. -/
theorem isZero_compactSupportCechCohomology_zero_pullback [T2Space X] [T1Space Y] (f : X ⟶ Y)
    (F : Y.Sheaf (ModuleCat.{u} R)) (hf : ∀ x, IsConnected (f ⁻¹' {f x}))
    (hc : ∀ x, ¬ IsCompact (f ⁻¹' {f x})) :
    IsZero ((compactSupportCechCohomology X (ModuleCat.{u} R) 0).obj
      ((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj F).obj) := by
  refine (IsZero.iff_id_eq_zero _).2 (compactSupportCechCohomology_hom_ext _ fun K ↦ ?_)
  refine (isZero_supportedCechCohomology_zero_pullback f F K.toCloseds hf fun x hx ↦ ?_).eq_of_src
    _ _
  -- a fibre contained in the compact set `K` is compact, as it is closed
  exact hc x (K.isCompact.of_isClosed_subset (isClosed_singleton.preimage f.hom.continuous) hx)

end TauCeti.Topology
