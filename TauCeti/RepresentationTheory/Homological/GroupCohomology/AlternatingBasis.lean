/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.AlternatingQuasiIso
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Alternating evaluation along an integral basis

An integral basis of a finite rank free abelian group gives the commuting
directions and coordinate functions for the comparison. The cohomology
isomorphism is induced by signed evaluation on the basis elements.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory HomologicalComplex

universe u

variable {ι : Type} [LinearOrder ι] [Finite ι] {k G : Type u} [CommRing k] [CommGroup G]
  (b : Module.Basis ι ℤ (Additive G)) (A : Rep.{u} k G)

theorem quasiIso_alternatingMap_basis :
    QuasiIso (alternatingMap A (fun i ↦ (b i).toMul) (fun _ _ _ ↦ Commute.all ..)) := by
  refine quasiIso_alternatingMap _ _ ?_ (fun i x ↦ b.repr (Additive.ofMul x) i) ?_ A
  · apply Subgroup.toAddSubgroup.injective
    rw [Subgroup.toAddSubgroup_closure, map_top, Set.range_comp',
      Additive.toMul.injective.preimage_image, ← Submodule.span_int_eq_addSubgroupClosure,
      b.span_eq, Submodule.top_toAddSubgroup]
  · intro i j x
    simp [Finsupp.single_apply, eq_comm]

/-- The comparison with action Koszul cohomology, induced by alternating evaluation. -/
def alternatingBasisIso (n : ℕ) :
    groupCohomology A n ≅
      (actionKoszul A (fun i ↦ (b i).toMul) (fun _ _ _ ↦ Commute.all ..)).homology n :=
  have := quasiIso_alternatingMap_basis b A
  isoOfQuasiIsoAt (alternatingMap A (fun i ↦ (b i).toMul) (fun _ _ _ ↦ Commute.all ..)) n

theorem alternatingBasisIso_hom (n : ℕ) :
    (alternatingBasisIso b A n).hom =
      homologyMap (alternatingMap A (fun i ↦ (b i).toMul) (fun _ _ _ ↦ Commute.all ..)) n :=
  (rfl)

local notation "g" => (fun i ↦ Additive.toMul (b i))
local notation "hg" => (fun _ _ _ ↦ Commute.all ..)

@[reassoc]
theorem alternatingBasisIso_naturality {B : Rep.{u} k G} (φ : A ⟶ B) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) φ n ≫ (alternatingBasisIso b B n).hom =
      (alternatingBasisIso b A n).hom ≫ homologyMap (actionKoszulMap g hg φ) n := by
  rw [alternatingBasisIso_hom, alternatingBasisIso_hom, groupCohomology.map,
    ← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun f ↦ homologyMap f n) (alternatingMap_naturality g hg φ)

@[reassoc]
theorem alternatingBasisIso_π (n : ℕ) :
    groupCohomology.π A n ≫ (alternatingBasisIso b A n).hom =
      cyclesMap (alternatingMap A g hg) n ≫ (actionKoszul A g hg).homologyπ n := by
  rw [alternatingBasisIso_hom]
  exact homologyπ_naturality _ _

omit [Finite ι] in
theorem alternatingBasisIso_cocycle {n : ℕ} (f : (Fin n → G) → A.V)
    (hf : inhomogeneousCochains.d A n f = 0) (J : Finset ι) :
    ((actionKoszul A g hg).iCycles n (cyclesMap (alternatingMap A g hg) n
      (groupCohomology.cocyclesMk f hf))).val J = alternatingEval g n f J := by
  have e := ConcreteCategory.congr_hom (cyclesMap_i (alternatingMap A g hg) n)
    (groupCohomology.cocyclesMk f hf)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at e
  rw [e]
  erw [groupCohomology.iCocycles_mk f hf]
  exact alternatingMap_apply A g hg n f J

end TauCeti
