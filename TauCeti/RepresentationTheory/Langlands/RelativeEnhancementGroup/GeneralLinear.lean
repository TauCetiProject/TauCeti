/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.RepresentationTheory.Langlands.RelativeEnhancementGroup.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Topology.Algebra.Algebra.FixedInvertedUnits
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

/-!
# The component groups of parameters of general linear groups

The L-group of `GLₙ` over a local field is `GLₙ(ℂ) × W`, for the Weil group `W`, and the derived
group of the dual group is `SLₙ(ℂ)`. For a homomorphism `ψ : D →* GLₙ(ℂ) × W`, this file studies the
group `S_ψ^♮ = S_ψ / (S_ψ ∩ SLₙ(ℂ))°`, the case of `MonoidHom.RelativeEnhancementGroup` that is used
for extended pure inner twists.

The centralizer of `ψ` is connected, so the enhancement group is trivial and the centre `ℂˣ` maps
onto `S_ψ^♮`. An irreducible representation of `S_ψ^♮` is therefore determined by its central
character, which records the extended pure inner twist. If only scalar matrices commute with the
values of `ψ`, as for an irreducible parameter, then `S_ψ^♮ = ℂˣ`, so every character of the centre
is the central character of a representation of `S_ψ^♮`.

## Main results

* `TauCeti.Langlands.connectedSpace_centralizer_generalLinear`: the centralizer `S_ψ` is connected.
* `TauCeti.Langlands.relativeEnhancementCenterHom_generalLinear_surjective`: the centre maps onto
  `S_ψ^♮`.
* `TauCeti.Langlands.relativeEnhancementCenterHom_generalLinear_bijective`: the centre maps
  isomorphically to `S_ψ^♮` if only scalar matrices commute with the values of `ψ`.

## References

* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §4.
-/

public section

open Matrix MonoidHom

namespace TauCeti.Langlands

variable {n D W : Type*} [Fintype n] [DecidableEq n] [Group D] [Group W]

variable [TopologicalSpace W] [IsTopologicalGroup W]

/-- The centralizer in `GL n ℂ` of a homomorphism to `GL n ℂ × W` is connected. -/
instance connectedSpace_centralizer_generalLinear (ψ : D →* GL n ℂ × W) :
    ConnectedSpace ↥(Subgroup.centralizer (Set.range ψ) ⊓ (snd (GL n ℂ) W).ker) := by
  have := connectedSpace_centralizer_units (Set.range ((fst (GL n ℂ) W).comp ψ))
  have hmem (g : Subgroup.centralizer (Set.range ((fst (GL n ℂ) W).comp ψ))) :
      ((g : GL n ℂ), (1 : W)) ∈ Subgroup.centralizer (Set.range ψ) ⊓ (snd (GL n ℂ) W).ker := by
    refine ⟨Subgroup.mem_centralizer_iff.mpr ?_, rfl⟩
    rintro _ ⟨d, rfl⟩
    exact Prod.ext (Subgroup.mem_centralizer_iff.mp g.property _ ⟨d, rfl⟩) (by simp)
  refine Function.Surjective.connectedSpace (f := fun g ↦ ⟨_, hmem g⟩) ?_ (by fun_prop)
  rintro ⟨⟨g, w⟩, hg, hw⟩
  obtain rfl : w = 1 := hw
  refine ⟨⟨g, Subgroup.mem_centralizer_iff.mpr ?_⟩, rfl⟩
  rintro _ ⟨d, rfl⟩
  exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hg _ ⟨d, rfl⟩)

omit [IsTopologicalGroup W] in
/-- The product with `1` of a closed subgroup of `GL n ℂ` is σ-compact. -/
private theorem sigmaCompactSpace_prod_bot {H : Subgroup (GL n ℂ)}
    (hH : IsClosed (H : Set (GL n ℂ))) :
    SigmaCompactSpace (H.prod (⊥ : Subgroup W)) := by
  have hc : Continuous fun g : GL n ℂ ↦ (g, (1 : W)) := by fun_prop
  refine isSigmaCompact_iff_sigmaCompactSpace.mp ?_
  convert (isSigmaCompact_univ.of_isClosed_subset hH (Set.subset_univ _)).image hc using 1
  ext ⟨g, w⟩
  simp [Subgroup.mem_prod, eq_comm]

/-- The kernel of the projection `GL n ℂ × W → W` is a Baire space, being homeomorphic to
`GL n ℂ`. -/
private theorem baireSpace_ker_snd : BaireSpace (snd (GL n ℂ) W).ker := by
  let e : (snd (GL n ℂ) W).ker ≃ₜ GL n ℂ :=
    { toFun := fun x ↦ x.val.1
      invFun := fun g ↦ ⟨(g, 1), rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.property.symm)
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := e.isClosedEmbedding.locallyCompactSpace
  infer_instance

/-- Only finitely many scalar matrices have determinant one. -/
private theorem finite_center_inf_ker_det :
    ((Subgroup.center (GL n ℂ) : Set (GL n ℂ)) ∩
      (GeneralLinearGroup.det (n := n) (R := ℂ)).ker).Finite := by
  refine ((Set.finite_coe_iff.mp (SpecialLinearGroup.finite_center (R := ℂ) (n := n))).image
    SpecialLinearGroup.toGL).subset fun g ⟨hg, hdet⟩ ↦ ?_
  let s : SpecialLinearGroup n ℂ := ⟨g, congrArg Units.val hdet⟩
  have hs : SpecialLinearGroup.toGL s = g := Units.ext rfl
  exact ⟨s, (SpecialLinearGroup.toGL_mem_center_iff s).mp (hs ▸ hg), hs⟩

/-- **The centre maps onto `S_ψ^♮` for `GLₙ`.** Let `ψ` be a homomorphism to `GL n ℂ × W` whose
composite with the projection to `W` is surjective. Every class of `S_ψ / (S_ψ ∩ SLₙ(ℂ))°` is the
class of a central element of `GL n ℂ × W`. Here `SLₙ(ℂ)` is the kernel of the determinant. -/
theorem relativeEnhancementCenterHom_generalLinear_surjective [T2Space W] (ψ : D →* GL n ℂ × W)
    (hψ : Function.Surjective ((snd (GL n ℂ) W).comp ψ)) :
    Function.Surjective (ψ.relativeEnhancementCenterHom (snd (GL n ℂ) W)
      (GeneralLinearGroup.det.ker.prod ⊥)) := by
  have hdet : IsClosed ((GeneralLinearGroup.det (n := n) (R := ℂ)).ker : Set (GL n ℂ)) :=
    isClosed_singleton.preimage GeneralLinearGroup.continuous_det
  have := sigmaCompactSpace_prod_bot (W := W) (Subgroup.isClosed_center (G := GL n ℂ))
  have := sigmaCompactSpace_prod_bot (W := W) hdet
  have := baireSpace_ker_snd (n := n) (W := W)
  have : Finite ↥((Subgroup.center (GL n ℂ)).prod (⊥ : Subgroup W) ⊓
      GeneralLinearGroup.det.ker.prod ⊥) := by
    refine ((finite_center_inf_ker_det (n := n)).prod (Set.finite_singleton (1 : W))).subset ?_
    rintro ⟨g, w⟩ ⟨⟨hg, hw⟩, hg', -⟩
    exact ⟨⟨hg, hg'⟩, hw⟩
  refine (relativeEnhancementCenterHom_surjective_iff ((Subgroup.center (GL n ℂ)).prod ⊥) _ ?_ ?_
    hψ).mpr inferInstance
  · refine le_antisymm (sup_le (fun x hx ↦ hx.2) fun x hx ↦ hx.2) fun ⟨g, w⟩ hw ↦ ?_
    obtain rfl : w = 1 := hw
    obtain ⟨s, z, rfl⟩ := GeneralLinearGroup.exists_toGL_mul_scalar_eq g
    rw [← mul_one (1 : W), ← Prod.mk_mul_mk]
    exact mul_mem (Subgroup.mem_sup_right ⟨Units.ext s.property, rfl⟩)
      (Subgroup.mem_sup_left ⟨scalar_mem_center z, rfl⟩)
  · rintro ⟨g, w⟩ ⟨hg, hw⟩
    obtain rfl : w = 1 := hw
    refine Subgroup.mem_centralizer_iff.mpr fun x _ ↦ ?_
    exact Prod.ext (Subgroup.mem_center_iff.mp hg x.1) (by simp)

/-- **The group `S_ψ^♮` of an irreducible parameter of `GLₙ`.** If moreover only scalar matrices
commute with the components of `ψ` in `GL n ℂ`, the centre is isomorphic to
`S_ψ / (S_ψ ∩ SLₙ(ℂ))°`. -/
theorem relativeEnhancementCenterHom_generalLinear_bijective [T2Space W] (ψ : D →* GL n ℂ × W)
    (hψ : Function.Surjective ((snd (GL n ℂ) W).comp ψ))
    (hirr : Subgroup.centralizer (Set.range ((fst (GL n ℂ) W).comp ψ)) ≤ Subgroup.center _) :
    Function.Bijective (ψ.relativeEnhancementCenterHom (snd (GL n ℂ) W)
      (GeneralLinearGroup.det.ker.prod ⊥)) := by
  refine ⟨?_, relativeEnhancementCenterHom_generalLinear_surjective ψ hψ⟩
  have : Finite ↥(Subgroup.centralizer (Set.range ψ) ⊓ (snd (GL n ℂ) W).ker ⊓
      GeneralLinearGroup.det.ker.prod ⊥) := by
    refine ((finite_center_inf_ker_det (n := n)).prod (Set.finite_singleton (1 : W))).subset ?_
    rintro ⟨g, w⟩ ⟨⟨hg, hw⟩, hg', -⟩
    refine ⟨⟨hirr (Subgroup.mem_centralizer_iff.mpr ?_), hg'⟩, hw⟩
    rintro _ ⟨d, rfl⟩
    exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hg _ ⟨d, rfl⟩)
  exact ψ.relativeEnhancementCenterHom_injective _ _ (ψ.relativeEnhancementKernel_eq_bot _ _)

end TauCeti.Langlands
