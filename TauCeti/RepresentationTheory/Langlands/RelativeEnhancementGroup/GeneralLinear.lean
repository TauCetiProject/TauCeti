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
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinear
import TauCeti.Topology.Algebra.Algebra.FixedInvertedUnits
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Instances.Matrix

/-!
# The component groups of parameters of general linear groups

The L-group of `GLₙ` over a local field is `GLₙ(ℂ) × W`, for the Weil group `W`, and the derived
group of the dual group is `SLₙ(ℂ)`. For a homomorphism `ψ : D →* GLₙ(ℂ) × W`, this file studies the
group `S_ψ^♮ = S_ψ / (S_ψ ∩ SLₙ(ℂ))°`, the case of `MonoidHom.RelativeEnhancementGroup` that is used
for extended pure inner twists.

The centralizer of `ψ` is connected, so the enhancement group is trivial and the centre of `GLₙ(ℂ)`,
which is `ℂˣ` for `n > 0`, maps onto `S_ψ^♮`. An irreducible representation of `S_ψ^♮` is therefore
determined by its central character, which records the extended pure inner twist. If only scalar
matrices commute with the values of `ψ`, as for an irreducible parameter, this map is an
isomorphism, so that `S_ψ^♮ = ℂˣ` for `n > 0`, and every character of the centre is the central
character of a representation of `S_ψ^♮`.

## Main results

* `MonoidHom.connectedSpace_centralizer_generalLinear`: the centralizer `S_ψ` is connected.
* `MonoidHom.relativeEnhancementCenterHom_generalLinear_surjective`: the centre maps onto
  `S_ψ^♮`.
* `MonoidHom.relativeEnhancementCenterHom_generalLinear_bijective`: the centre maps
  isomorphically to `S_ψ^♮` if only scalar matrices commute with the values of `ψ`.

## References

* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §4.
-/

public section

open Matrix

namespace MonoidHom

variable {n D W : Type*} [Fintype n] [DecidableEq n] [Group D] [Group W] [TopologicalSpace W]

/-- The centralizer in `GL n ℂ` of a homomorphism to `GL n ℂ × W` is connected. -/
instance connectedSpace_centralizer_generalLinear (ψ : D →* GL n ℂ × W) :
    ConnectedSpace ↥(Subgroup.centralizer (Set.range ψ) ⊓ (snd (GL n ℂ) W).ker) := by
  have := (Prod.fst '' Set.range ψ).connectedSpace_centralizer_units
  rw [Subgroup.centralizer_inf_ker_snd]
  infer_instance

variable [IsTopologicalGroup W]

/-- **The centre maps onto `S_ψ^♮` for `GLₙ`.** Let `ψ` be a homomorphism to `GL n ℂ × W`. Every
class of `S_ψ / (S_ψ ∩ SLₙ(ℂ))°` is the class of a central element of `GL n ℂ × W` with trivial
component in `W`. Here `SLₙ(ℂ)` is the kernel of the determinant. -/
theorem relativeEnhancementCenterHom_generalLinear_surjective (ψ : D →* GL n ℂ × W) :
    Function.Surjective (ψ.relativeEnhancementCenterHom (snd (GL n ℂ) W)
      (GeneralLinearGroup.det.ker.prod ⊥)) := by
  have hdet : IsClosed ((GeneralLinearGroup.det (n := n) (R := ℂ)).ker : Set (GL n ℂ)) :=
    isClosed_singleton.preimage GeneralLinearGroup.continuous_det
  have := hdet.sigmaCompactSpace
  have := (Subgroup.isClosed_center (G := GL n ℂ)).sigmaCompactSpace
  have : Finite ↥((Subgroup.center (GL n ℂ)).prod (⊥ : Subgroup W) ⊓
      GeneralLinearGroup.det.ker.prod ⊥) := by
    rw [Subgroup.prod_inf_prod, inf_idem]
    exact .of_equiv _ (Subgroup.prodEquiv _ _).symm.toEquiv
  have hsup : Subgroup.center (GL n ℂ) ⊔ GeneralLinearGroup.det.ker = ⊤ :=
    eq_top_iff.mpr fun g _ ↦ by
      obtain ⟨s, z, rfl⟩ := GeneralLinearGroup.exists_toGL_mul_scalar_eq g
      exact mul_mem (Subgroup.mem_sup_right (Units.ext s.property))
        (Subgroup.mem_sup_left (TauCeti.scalar_mem_center z))
  have hcenter : (Subgroup.center (GL n ℂ)).prod (⊥ : Subgroup W) ≤ Subgroup.center _ := by
    rw [Subgroup.center_prod]
    exact Subgroup.prod_mono le_rfl bot_le
  exact (ψ.relativeEnhancementCenterHom_surjective_iff _ ((Subgroup.center (GL n ℂ)).prod ⊥) _
    (by rw [Subgroup.prod_sup_prod, hsup, sup_idem, ker_snd])
    (hcenter.trans (Subgroup.center_le_centralizer _)) (inf_le_left.trans hcenter)).mpr
      inferInstance

/-- **The group `S_ψ^♮` of an irreducible parameter of `GLₙ`.** If only scalar matrices commute with
the components of `ψ` in `GL n ℂ`, the centre is isomorphic to `S_ψ / (S_ψ ∩ SLₙ(ℂ))°`. -/
theorem relativeEnhancementCenterHom_generalLinear_bijective (ψ : D →* GL n ℂ × W)
    (hirr : Subgroup.centralizer (Set.range ((fst (GL n ℂ) W).comp ψ)) ≤ Subgroup.center _) :
    Function.Bijective (ψ.relativeEnhancementCenterHom (snd (GL n ℂ) W)
      (GeneralLinearGroup.det.ker.prod ⊥)) := by
  refine ⟨?_, ψ.relativeEnhancementCenterHom_generalLinear_surjective⟩
  rw [coe_comp, Set.range_comp, coe_fst] at hirr
  have : Finite ↥(Subgroup.centralizer (Prod.fst '' Set.range ψ) ⊓ GeneralLinearGroup.det.ker) :=
    .of_injective _ (Subgroup.inclusion_injective (inf_le_inf_right _ hirr))
  have : TotallyDisconnectedSpace ↥(Subgroup.centralizer (Set.range ψ) ⊓ (snd (GL n ℂ) W).ker ⊓
      GeneralLinearGroup.det.ker.prod ⊥) := by
    rw [Subgroup.centralizer_inf_ker_snd, Subgroup.prod_inf_prod, inf_idem]
    infer_instance
  exact ψ.relativeEnhancementCenterHom_injective _ _ (ψ.relativeEnhancementKernel_eq_bot _ _)

end MonoidHom
