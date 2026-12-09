/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear
public import TauCeti.LinearAlgebra.BilinearForm.Polarization
public import TauCeti.Topology.Algebra.GroupExtension.FactorSet
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup

/-!
# Topology of the Heisenberg extension of a bilinear map

For a jointly continuous bilinear map `B : W × W → C` between topological additive groups, the
product topology makes the Heisenberg extension of `B` a topological group
(`LinearMap.BilinMap.isTopologicalGroup_extension_bilinearFactorSet`): its law
`(t, w) * (s, v) = (t + s + B w v, w + v)` is continuous in both factors. In particular the
Heisenberg group `H(W)` of a polarization `W = X × Y`, in the half-form convention
`½ (B x y' - B x' y)`, is a topological group when the pairing `B : X × Y → C` is jointly continuous
(`LinearMap.isTopologicalGroup_extension_halfForm`); this is the group on which the induced and
compactly induced models of the Schrödinger representation live.

## Joint continuity of the isometry action

The native isometry action of a bilinear form fixes the coefficient coordinate and evaluates the
isometry on the vector coordinate. For the native factor-set topology, its joint continuity is
therefore equivalent to joint continuity of evaluation on the vector space. The converse uses the
native continuous canonical section, so the equivalence needs no continuity of the bilinear form.

For a finite module with its module topology, the isometry subgroup inherits the topology on
linear automorphisms from `TauCeti.Topology.Algebra.Module.GeneralLinearGroup`. Evaluation, and
hence the native action, is jointly continuous. In particular this applies to finite-dimensional
spaces over nondiscrete local fields, including the half-alternating convention for the
oscillator action. The result applies to arbitrary bilinear forms.

The fixed-coefficient and composition laws are already provided by
`LinearMap.BilinForm.isometryGroupToMulAut_inl` and
`LinearMap.BilinForm.IsometryEquiv.extensionCongr_trans`. Group multiplication applies the right
factor first, while `IsometryEquiv.trans` applies its left argument first.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.1, pp. 3–4, and I.2, p. 6.
-/

public section

namespace LinearMap.BilinForm

open Multiplicative TauCeti

attribute [local instance] TauCeti.trivialMulDistribMulAction

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  [TopologicalSpace R] [TopologicalSpace W] (B : LinearMap.BilinForm R W)

/-- Joint continuity of the native isometry action on the extension is equivalent to joint
continuity of evaluation on the vector space. The isometry group may carry any topology. -/
theorem continuous_isometryGroupToMulAut_apply_iff
    [TopologicalSpace (LinearMap.isometryGroup B)] :
    (Continuous fun p : LinearMap.isometryGroup B × B.bilinearFactorSet.Extension ↦
      isometryGroupToMulAut B p.1 p.2) ↔
    Continuous (fun p : LinearMap.isometryGroup B × W ↦ (p.1 : W ≃ₗ[R] W) p.2) := by
  constructor
  · intro h
    have hs : Continuous fun p : LinearMap.isometryGroup B × W ↦
        (p.1, B.bilinearFactorSet.canonicalSection (ofAdd p.2)) :=
      continuous_fst.prodMk ((FactorSet.continuous_canonicalSection _).comp
        (continuous_ofAdd.comp continuous_snd))
    simpa only [Function.comp_def, isometryGroupToMulAut_apply,
      FactorSet.canonicalSection_apply, toAdd_ofAdd] using
      continuous_toAdd.comp (FactorSet.Extension.continuous_right.comp (h.comp hs))
  · intro h
    refine FactorSet.Extension.isInducing_leftRight.continuous_iff.mpr ?_
    simp only [Function.comp_def, isometryGroupToMulAut_apply]
    exact (FactorSet.Extension.continuous_left.comp continuous_snd).prodMk
      (continuous_ofAdd.comp (h.comp (continuous_fst.prodMk
        (continuous_toAdd.comp (FactorSet.Extension.continuous_right.comp continuous_snd)))))

/-- Over a commutative ring with continuous addition and multiplication, the native isometry
action on the Heisenberg extension of a finite module is jointly continuous for the isometry
subgroup topology inside linear automorphisms. -/
@[fun_prop]
theorem continuous_isometryGroupToMulAut_apply [IsTopologicalSemiring R] [IsModuleTopology R W]
    [Module.Finite R W] :
    Continuous (fun p : LinearMap.isometryGroup B × B.bilinearFactorSet.Extension ↦
      isometryGroupToMulAut B p.1 p.2) := by
  apply (continuous_isometryGroupToMulAut_apply_iff B).mpr
  exact continuous_linearEquiv_apply.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

/-- Over a commutative ring with continuous addition and multiplication, each isometry of a form on
a finite module acts continuously on its Heisenberg extension. -/
@[fun_prop]
theorem continuous_isometryGroupToMulAut [IsTopologicalSemiring R] [IsModuleTopology R W]
    [Module.Finite R W] (g : LinearMap.isometryGroup B) :
    Continuous (isometryGroupToMulAut B g) :=
  (continuous_isometryGroupToMulAut_apply B).comp (continuous_const.prodMk continuous_id)

end LinearMap.BilinForm

namespace LinearMap.BilinMap

open Multiplicative TauCeti

attribute [local instance] TauCeti.trivialMulDistribMulAction

variable {R W C : Type*} [CommSemiring R] [AddCommGroup W] [Module R W] [AddCommGroup C]
  [Module R C] [TopologicalSpace W] [TopologicalSpace C]

/-- The factor set `(w, v) ↦ B w v` of a jointly continuous bilinear map is continuous. -/
theorem continuous_bilinearFactorSet {B : LinearMap.BilinMap R W C}
    (hB : Continuous fun p : W × W ↦ B p.1 p.2) : Continuous ⇑B.bilinearFactorSet := by
  have : ⇑B.bilinearFactorSet =
      ofAdd ∘ (fun p : W × W ↦ B p.1 p.2) ∘ fun p : Multiplicative W × Multiplicative W ↦
        (p.1.toAdd, p.2.toAdd) := by
    funext p
    exact bilinearFactorSet_apply B p.1 p.2
  rw [this]
  exact continuous_ofAdd.comp (hB.comp ((continuous_toAdd.comp continuous_fst).prodMk
    (continuous_toAdd.comp continuous_snd)))

/-- **The Heisenberg extension of a continuous bilinear map is a topological group.** For a
jointly continuous bilinear map `B : W × W → C` between topological additive groups, the law
`(t, w) * (s, v) = (t + s + B w v, w + v)` and the inverse are continuous for the product
topology. -/
theorem isTopologicalGroup_extension_bilinearFactorSet [IsTopologicalAddGroup W]
    [IsTopologicalAddGroup C] {B : LinearMap.BilinMap R W C}
    (hB : Continuous fun p : W × W ↦ B p.1 p.2) :
    IsTopologicalGroup B.bilinearFactorSet.Extension :=
  have : ContinuousSMul (Multiplicative W) (Multiplicative C) :=
    ⟨by simpa only [trivialMulDistribMulAction_smul] using continuous_snd⟩
  FactorSet.Extension.isTopologicalGroup (continuous_bilinearFactorSet hB)

end LinearMap.BilinMap

namespace LinearMap

open TauCeti

attribute [local instance] TauCeti.trivialMulDistribMulAction

variable {R X Y C : Type*} [CommSemiring R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [AddCommGroup C] [Module R C] [Invertible (2 : R)] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [TopologicalSpace C]
  [IsTopologicalAddGroup C] [ContinuousConstSMul R C]

/-- **The Heisenberg group of a polarization is a topological group.** For a jointly continuous
pairing `B : X × Y → C`, the half-form Heisenberg group of `W = X × Y`, with factor set
`½ (B x y' - B x' y)`, is a topological group for the product topology. -/
theorem isTopologicalGroup_extension_halfForm {B : X →ₗ[R] Y →ₗ[R] C}
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2) :
    IsTopologicalGroup
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension :=
  BilinMap.isTopologicalGroup_extension_bilinearFactorSet <| by
    have h₁ : Continuous fun p : (X × Y) × (X × Y) ↦ B p.1.1 p.2.2 :=
      hB.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    have h₂ : Continuous fun p : (X × Y) × (X × Y) ↦ B p.2.1 p.1.2 :=
      hB.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))
    refine ((h₁.sub h₂).const_smul (⅟(2 : R))).congr fun p ↦ ?_
    simp

end LinearMap
