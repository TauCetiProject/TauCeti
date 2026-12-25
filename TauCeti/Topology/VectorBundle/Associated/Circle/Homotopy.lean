/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Analysis.Complex.Circle.Conj
public import TauCeti.Topology.FiberBundle.Principal.Trivialization.Basic
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.VectorBundle.Associated.Circle.Direction
import TauCeti.Topology.VectorBundle.HomotopyInvariance

/-!
# Homotopy invariance of the triviality of circle bundles

Let `X` be a paracompact R₁ space, for instance a paracompact Hausdorff space, and let `L` be a
principal `U(1)`-bundle over the cylinder `X × I`. A continuous section of `L` over one time slice
`X × {t₀}` extends to a continuous section over the whole cylinder
(`TauCeti.PrincipalBundle.exists_continuous_section_cylinder`). Consequently, whether the pullback
of a principal `U(1)`-bundle along a map out of `X` is trivial depends only on the homotopy class
of the map (`ContinuousMap.Homotopic.nonempty_globalTrivialization_pullback_iff`), and every
principal `U(1)`-bundle over a contractible paracompact R₁ space is trivial
(`TauCeti.PrincipalBundle.nonempty_globalTrivialization_of_contractibleSpace`).

The proof passes to the Hermitian line `L ×_{U(1)} ℂ`. A section `s` of `L` over `X × {t₀}` is the
nowhere zero section `[s, 1]` of the line there. The isomorphisms between the fibres of the line
over `(x, 0)` and `(x, t)` given by homotopy invariance of vector bundles
(`TauCeti.exists_continuousLinearEquiv_cylinder`) carry it to a nowhere zero section over the
cylinder, whose direction (`TauCeti.PrincipalBundle.lineDirection`) is a section of `L`.

## Main results

* `TauCeti.PrincipalBundle.exists_continuous_section_cylinder`: sections of circle bundles over a
  time slice extend over the cylinder.
* `ContinuousMap.Homotopic.nonempty_globalTrivialization_pullback_iff`: triviality of the pullback
  of a circle bundle is a homotopy invariant of the map.
* `TauCeti.PrincipalBundle.nonempty_globalTrivialization_of_contractibleSpace`: circle bundles over
  contractible spaces are trivial.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.2, Theorem 1.6, for homotopy invariance of
  pullbacks over paracompact bases.
-/

public section

open Bundle MulOpposite
open scoped unitInterval

namespace TauCeti.PrincipalBundle

section Cylinder

variable {X : Type*} [TopologicalSpace X] [R1Space X] [ParacompactSpace X]
  {L : X × I → Type*} [TopologicalSpace (TotalSpace Circle L)] [∀ q, TopologicalSpace (L q)]
  [FiberBundle Circle L] [∀ q, MulAction Circleᵐᵒᵖ (L q)] [PrincipalBundle Circle L]

/-- **Sections of circle bundles extend from a time slice over the cylinder.** Let `L` be a
principal `U(1)`-bundle over `X × I`, where `X` is paracompact and R₁. A continuous section of `L`
over `X × {t₀}` is the restriction of a continuous section of `L`. -/
theorem exists_continuous_section_cylinder (t₀ : I) {s : ∀ x, L (x, t₀)}
    (hs : Continuous fun x ↦ (⟨(x, t₀), s x⟩ : TotalSpace Circle L)) :
    ∃ τ : ∀ q, L q, Continuous (fun q ↦ (⟨q, τ q⟩ : TotalSpace Circle L)) ∧
      ∀ x, τ (x, t₀) = s x := by
  obtain ⟨Φ, hΦ, hΦs, -⟩ := exists_continuousLinearEquiv_cylinder (𝕜 := ℂ) (F := ℂ)
    (E := AssociatedBundle Circle L ℂ)
  -- The nowhere zero section `[s, 1]` of the line over `X × {t₀}`, moved to all times.
  let v (x : X) : AssociatedBundle Circle L ℂ (x, t₀) := AssociatedBundle.mk Circle (s x) 1
  let w (q : X × I) : AssociatedBundle Circle L ℂ q := Φ q ((Φ (q.1, t₀)).symm (v q.1))
  have hv : Continuous fun x ↦ TotalSpace.mk' ℂ (E := AssociatedBundle Circle L ℂ) (x, t₀) (v x) :=
    hs.totalSpaceMk_associatedBundleMk continuous_const
  have hv₀ : Continuous fun x ↦ TotalSpace.mk' ℂ (E := AssociatedBundle Circle L ℂ) (x, (0 : I))
      ((Φ (x, t₀)).symm (v x)) :=
    (Pullback.continuous_lift _ _ _).comp (hΦs.comp hv)
  have hw : Continuous fun q ↦ TotalSpace.mk' ℂ (E := AssociatedBundle Circle L ℂ) q (w q) :=
    hΦ.comp (f := fun q ↦ ⟨q, (Φ (q.1, t₀)).symm (v q.1)⟩)
      (Pullback.continuous_iff.2 ⟨continuous_id, hv₀.comp continuous_fst⟩)
  have hw₀ (q : X × I) :
      TotalSpace.mk' ℂ (E := AssociatedBundle Circle L ℂ) q (w q) ∈ zeroSectionCompl ℂ _ := by
    simp [w, v, mem_zeroSectionCompl, AssociatedBundle.mk_eq_zero_iff]
  -- The direction of the resulting nowhere zero section is a section of `L`.
  have hD (q : X × I) : ∃ p : L q, (⟨q, p⟩ : TotalSpace Circle L) = lineDirection L ⟨_, hw₀ q⟩ :=
    ⟨_, TotalSpace.mk_cast (proj_lineDirection L ⟨_, hw₀ q⟩) _⟩
  choose τ hτ using hD
  refine ⟨τ, ?_, fun x ↦ TotalSpace.mk_injective (F := Circle) (x, t₀) ?_⟩
  · exact ((map_continuous (lineDirection L)).comp (hw.subtype_mk hw₀)).congr fun q ↦ (hτ q).symm
  · have hx : w (x, t₀) = v x := (Φ (x, t₀)).apply_symm_apply _
    have h := lineDirection_mk_one L ⟨(x, t₀), s x⟩
    rw [hτ, ← h]
    congr 2
    exact congrArg (TotalSpace.mk' ℂ (x, t₀)) hx

end Cylinder

section Pullback

variable {X Y : Type*} [TopologicalSpace X] [R1Space X] [ParacompactSpace X] [TopologicalSpace Y]
  {L : Y → Type*} [TopologicalSpace (TotalSpace Circle L)] [∀ y, TopologicalSpace (L y)]
  [FiberBundle Circle L] [∀ y, MulAction Circleᵐᵒᵖ (L y)] [PrincipalBundle Circle L]

/-- A continuous section of a principal `U(1)`-bundle along `f₀ : X → Y` can be moved to one along
any map homotopic to `f₀`, when `X` is paracompact and R₁. -/
theorem exists_continuous_section_comp_of_homotopic {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁)
    {s : ∀ x, L (f₀ x)} (hs : Continuous fun x ↦ (⟨f₀ x, s x⟩ : TotalSpace Circle L)) :
    ∃ τ : ∀ x, L (f₁ x), Continuous fun x ↦ (⟨f₁ x, τ x⟩ : TotalSpace Circle L) := by
  have (y : Y) : Nonempty (L y) := ⟨(FiberBundle.homeomorphAt Circle L y).symm 1⟩
  obtain ⟨H⟩ := h
  let G : C(X × I, Y) := H.toContinuousMap.comp .prodSwap
  have h₀ (x : X) : f₀ x = G (x, 0) := (H.apply_zero x).symm
  have h₁ (x : X) : G (x, 1) = f₁ x := H.apply_one x
  obtain ⟨τ, hτ, -⟩ := exists_continuous_section_cylinder (L := (G : X × I → Y) *ᵖ L) 0
    (s := fun x ↦ cast (congrArg L (h₀ x)) (s x)) <| Pullback.continuous_iff.2
      ⟨continuous_id.prodMk continuous_const,
        hs.congr fun x ↦ (TotalSpace.mk_cast (F := Circle) (h₀ x) (s x)).symm⟩
  refine ⟨fun x ↦ cast (congrArg L (h₁ x)) (τ (x, 1)), ?_⟩
  exact (((Pullback.continuous_lift Circle L G).comp hτ).comp
    (continuous_id.prodMk continuous_const)).congr
      fun x ↦ (TotalSpace.mk_cast (F := Circle) (h₁ x) (τ (x, 1))).symm

/-- **Triviality of circle bundles is homotopy invariant.** Over a paracompact R₁ space `X`, the
pullbacks of a principal `U(1)`-bundle along homotopic maps `f₀ f₁ : C(X, Y)` are both trivial or
both nontrivial. -/
theorem _root_.ContinuousMap.Homotopic.nonempty_globalTrivialization_pullback_iff
    {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) :
    Nonempty (GlobalTrivialization Circle ((f₀ : X → Y) *ᵖ L)) ↔
      Nonempty (GlobalTrivialization Circle ((f₁ : X → Y) *ᵖ L)) := by
  have (y : Y) : Nonempty (L y) := ⟨(FiberBundle.homeomorphAt Circle L y).symm 1⟩
  have key {g₀ g₁ : C(X, Y)} (h : g₀.Homotopic g₁)
      (T : GlobalTrivialization Circle ((g₀ : X → Y) *ᵖ L)) :
      Nonempty (GlobalTrivialization Circle ((g₁ : X → Y) *ᵖ L)) := by
    obtain ⟨τ, hτ⟩ := exists_continuous_section_comp_of_homotopic (L := L) h
      (s := T.sectionValue) ((Pullback.continuous_lift _ _ _).comp T.continuous_sectionValue)
    exact ⟨.ofSection τ (Pullback.continuous_iff.2 ⟨continuous_id, hτ⟩)⟩
  exact ⟨fun ⟨T⟩ ↦ key h T, fun ⟨T⟩ ↦ key h.symm T⟩

/-- **Circle bundles over contractible spaces are trivial**, for a paracompact R₁ base. -/
theorem nonempty_globalTrivialization_of_contractibleSpace [ContractibleSpace X]
    (Q : X → Type*) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
    [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q] :
    Nonempty (GlobalTrivialization Circle Q) := by
  obtain ⟨x₀, h⟩ := id_nullhomotopic X
  let q₀ : Q x₀ := (FiberBundle.homeomorphAt Circle Q x₀).symm 1
  obtain ⟨τ, hτ⟩ := exists_continuous_section_comp_of_homotopic (L := Q) h.symm
    (s := fun _ ↦ q₀) (continuous_const (y := (⟨x₀, q₀⟩ : TotalSpace Circle Q)))
  exact ⟨.ofSection τ hτ⟩

end Pullback

end TauCeti.PrincipalBundle
