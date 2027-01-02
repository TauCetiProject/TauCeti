/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.BaseMap
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
import TauCeti.Topology.FiberBundle.Associated.FiberInclusion
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Connectivity of the maps of associated bundles over a map of bases

Let `φ : P → Q` be a map of principal `G`-bundles over a continuous map `f : B → B'`, and let `F` be
a space with a continuous action of `G`. The induced map `P ×_G F → Q ×_G F`, `[p, v] ↦ [φ p, v]`
(`TauCeti.AssociatedBundle.totalSpaceBaseMap`), is a homeomorphism from every fibre onto a fibre: in
the preferred charts it is translation by an element of `G`. Comparing the long exact sequences of
the two bundles, the induced map is as highly connected as `f`:

* `TauCeti.AssociatedBundle.isNConnected_totalSpaceBaseMap`: if `f` is `n`-connected, so is
  `P ×_G F → Q ×_G F`.

So finite-dimensional approximations of a classifying space give approximations of Borel
constructions, with a range of degrees that does not depend on `F`.

## References

* T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, 2008, §§6.3, 14.4.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
-/

public section

noncomputable section

open Bundle CategoryTheory MulOpposite

universe u

namespace TauCeti.AssociatedBundle

variable {G F B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] [Group G]
  [TopologicalSpace G]
  {P : B → Type u} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {Q : B' → Type u} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  {f : C(B, B')} {φ : ∀ b, P b → Q (f b)}
  (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op g • φ b p)

/-- In the preferred charts at `b` and at `f b`, the induced map from the fibre over `b` to the
fibre over `f b` is translation by an element of `G`. -/
private theorem exists_smul_trivializationAt_totalSpaceBaseMap (b : B) :
    ∃ g : G, ∀ w : AssociatedBundle G P F b,
      (trivializationAt F (AssociatedBundle G Q F) (f b) (totalSpaceBaseMap f φ hφ ⟨b, w⟩)).2 =
        g • (trivializationAt F (AssociatedBundle G P F) b ⟨b, w⟩).2 := by
  obtain ⟨p⟩ : Nonempty (P b) := ⟨(FiberBundle.homeomorphAt G P b).symm 1⟩
  refine ⟨(trivializationAt G Q (f b) ⟨f b, φ b p⟩).2 *
    ((trivializationAt G P b ⟨b, p⟩).2)⁻¹, fun w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (mk_bijective p).surjective w
  rw [totalSpaceBaseMap_mk, trivializationAt_mk_snd (mem_baseSet_trivializationAt G Q _),
    trivializationAt_mk_snd (mem_baseSet_trivializationAt G P _), mul_smul, inv_smul_smul]

/-- **Associated bundles over an `n`-connected map of bases.** Let `φ : P → Q` be a map of principal
`G`-bundles, continuous on total spaces, over an `n`-connected map `f : B → B'`. Then for every
space `F` with a continuous action of `G` the induced map `P ×_G F → Q ×_G F`, `[p, v] ↦ [φ p, v]`,
is `n`-connected. -/
theorem isNConnected_totalSpaceBaseMap
    (hφc : Continuous fun x : TotalSpace G P ↦ TotalSpace.mk' G (f x.proj) (φ x.proj x.snd))
    {n : ℕ} (hf : f.IsNConnected n) :
    (⟨totalSpaceBaseMap (F := F) f φ hφ, continuous_totalSpaceBaseMap hφ hφc⟩ :
      C(TotalSpace F (AssociatedBundle G P F), TotalSpace F (AssociatedBundle G Q F))).IsNConnected
        n := by
  have sq : CommSq
      (TopCat.ofHom (⟨totalSpaceBaseMap (F := F) f φ hφ, continuous_totalSpaceBaseMap hφ hφc⟩ :
        C(TotalSpace F (AssociatedBundle G P F), TotalSpace F (AssociatedBundle G Q F))))
      (projHom G P F) (projHom G Q F) (TopCat.ofHom f) :=
    ⟨TopCat.ext fun z ↦ totalSpaceBaseMap_proj f φ hφ z⟩
  refine TopCat.isNConnected_of_commSq
    (TopCat.mem_serreFibrations_proj F (AssociatedBundle G P F))
    (TopCat.mem_serreFibrations_proj F (AssociatedBundle G Q F)) sq hf fun b ↦ ?_
  -- On the fibre over `b` the map is a translation, between the two preferred charts.
  obtain ⟨g, hg⟩ := exists_smul_trivializationAt_totalSpaceBaseMap (F := F) hφ b
  have : ContinuousConstSMul G F := inferInstance
  let e := (trivializationAt F (AssociatedBundle G P F) b).preimageSingletonHomeomorph
    (FiberBundle.mem_baseSet_trivializationAt' b)
  let e' := (trivializationAt F (AssociatedBundle G Q F) (f b)).preimageSingletonHomeomorph
    (FiberBundle.mem_baseSet_trivializationAt' (f b))
  have h : (sq.fiberMap b).hom = ((e.trans (Homeomorph.smul g)).trans e'.symm).toContinuousMap := by
    refine ContinuousMap.ext fun x ↦ e'.injective ?_
    obtain ⟨⟨_, w⟩, rfl⟩ := x
    rw [Homeomorph.coe_toContinuousMap, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
      Homeomorph.trans_apply, Homeomorph.smul_apply,
      Trivialization.preimageSingletonHomeomorph_apply,
      Trivialization.preimageSingletonHomeomorph_apply, sq.fiberMap_apply_coe]
    exact hg w
  rw [h]
  exact ((e.trans (Homeomorph.smul g)).trans e'.symm).isWeakHomotopyEquivalence.isNConnected n

end TauCeti.AssociatedBundle
