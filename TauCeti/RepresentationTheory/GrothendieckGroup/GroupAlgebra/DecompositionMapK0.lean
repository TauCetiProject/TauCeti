/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Ring
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.StableLattice
public import TauCeti.RepresentationTheory.Subrepresentation

import Mathlib.RingTheory.Flat.Equalizer

/-!
# Brauer's decomposition homomorphism

Let `R` be a discrete valuation ring with fraction field `K`, and let `k` be a field equipped
with a surjective ring homomorphism `R → k` whose kernel is the maximal ideal of `R`. This
module constructs **Brauer's decomposition ring homomorphism**

`TauCeti.decompositionMapK0 : G₀(K[G]) →+* G₀(k[G])`,

characterized on lattices by `d([V]) = [k ⊗_R L]` for any `G`-stable `R`-lattice `L` in `V`:
the class of a finite-dimensional `K`-representation is sent to the class of the reduction of
any of its stable lattices, which does not depend on the lattice by
`TauCeti.reductionK0_eq_of_nonempty_equiv_baseChange_of_ker_eq_maximalIdeal`. Additivity along
short exact sequences of finite-dimensional representations is proved by pulling a lattice in
the middle term back and pushing it forward along the sequence.

## Main declarations

- `TauCeti.decompositionMapK0`: the decomposition ring homomorphism `G₀(K[G]) →+* G₀(k[G])`.
- `TauCeti.decompositionMapK0_of_lattice`: its characterization by any stable lattice.

## Attribution

The declarations in this file are ported from PaperLib:
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Map.lean` in
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`),
licensed under the Apache License 2.0.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §15.2 (the decomposition homomorphism `d : R_K(G) → R_k(G)`).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits Function TensorProduct
open _root_.Representation (IntertwiningMap)
open scoped _root_.MonoidAlgebra Pointwise Matrix ModuleCat.Algebra

universe u

section DecompositionMap

variable {R K k G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Monoid G] [Finite G]

section ChosenLattice

/-- Local `R`-module structure on an `FDRep K H` carrier via `algebraMap R K`. -/
private local instance instModuleRFDRep {H : Type u} [Monoid H] (V : FDRep K H) : Module R V :=
  Module.compHom V (algebraMap R K)

/-- Local scalar tower `IsScalarTower R K V` on an `FDRep K H` carrier. -/
private local instance instIsScalarTowerRKFDRep {H : Type u} [Monoid H] (V : FDRep K H) :
    IsScalarTower R K V :=
  IsScalarTower.of_compHom R K V

/-- A chosen `G`-stable full `R`-lattice in a finite-dimensional representation `V`,
obtained from `TauCeti.exists_isFullLattice_subrepresentation`. -/
private noncomputable def fdRepChosenLattice (V : FDRep K G) :
    Subrepresentation (_root_.Representation.restrictScalars R V.ρ) :=
  (TauCeti.exists_isFullLattice_subrepresentation (O := R) K V.ρ).choose

/-- The chosen lattice is a full lattice, finitely generated and free over `R`, and its
scalar extension to `K` recovers `V`. -/
private lemma fdRepChosenLattice_spec (V : FDRep K G) :
    (fdRepChosenLattice (R := R) V).toSubmodule.IsFullLattice K ∧
      Module.Finite R (fdRepChosenLattice (R := R) V).toSubmodule ∧
      Module.Free R (fdRepChosenLattice (R := R) V).toSubmodule ∧
      Nonempty ((_root_.Representation.baseChange K
        (fdRepChosenLattice (R := R) V).toRepresentation).Equiv V.ρ) := by
  let L := fdRepChosenLattice (R := R) V
  have hfull : L.toSubmodule.IsFullLattice K :=
    (TauCeti.exists_isFullLattice_subrepresentation (O := R) K V.ρ).choose_spec
  have : Module.IsTorsionFree R V := .trans_faithfulSMul R K V
  have : Module.Finite R L.toSubmodule := Submodule.IsLattice.finite K L.toSubmodule
  exact ⟨hfull, inferInstance, inferInstance, ⟨L.rationalizationEquiv⟩⟩

/-- The reduction class of the chosen lattice of `V`: the value at `V` of the
decomposition map before bundling. -/
private noncomputable def fdRepReductionObj (V : FDRep K G) :
    ExactK0 (finiteModulesExactStructure k[G]) :=
  let _ : Module.Finite R (fdRepChosenLattice (R := R) V).toSubmodule :=
    (fdRepChosenLattice_spec (R := R) V).2.1
  reductionK0 k (fdRepChosenLattice (R := R) V).toRepresentation

/-- The reduction class of the chosen lattice is the reduction of the lattice. -/
private lemma fdRepReductionObj_eq (V : FDRep K G)
    [Module.Finite R (fdRepChosenLattice (R := R) V).toSubmodule] :
    fdRepReductionObj (R := R) (k := k) V =
      reductionK0 k (fdRepChosenLattice (R := R) V).toRepresentation :=
  rfl

/-- The reduction class of the chosen lattice of `V` agrees with the reduction of any
other lattice whose scalar extension to `K` is equivalent to `V`. -/
private lemma fdRepReductionObj_eq_of_equiv
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (V : FDRep K G) {L : Type u} [AddCommGroup L] [Module R L]
    [Module.Finite R L] [Module.IsTorsionFree R L] (ρL : _root_.Representation R G L)
    (e : (_root_.Representation.baseChange K ρL).Equiv V.ρ) :
    fdRepReductionObj (R := R) (k := k) V =
      ExactK0.of (_root_.Representation.asModuleFG (_root_.Representation.baseChange k ρL)) := by
  obtain ⟨-, hfin, -, ⟨e₀⟩⟩ := fdRepChosenLattice_spec (R := R) V
  have : Module.Finite R (fdRepChosenLattice (R := R) V).toSubmodule := hfin
  have : Module.IsTorsionFree R V := .trans_faithfulSMul R K V
  rw [fdRepReductionObj_eq, exactK0_of_asModuleFG_baseChange]
  exact reductionK0_eq_of_nonempty_equiv_baseChange_of_ker_eq_maximalIdeal K
    (hk := hπ_surj) (hker_max := hπ_ker) (h := ⟨e₀.trans e.symm⟩)

/-- Additivity of the reduction class along a short exact sequence, given lattices in the
three terms related by intertwining maps exact over `R`. -/
private lemma fdRepReductionObj_shortExact_of_latticeMaps
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {S : ShortComplex (FDRep K G)}
    (L₁ : Subrepresentation (_root_.Representation.restrictScalars R S.X₁.ρ))
    (L₃ : Subrepresentation (_root_.Representation.restrictScalars R S.X₃.ρ))
    (e₁ : (_root_.Representation.baseChange K L₁.toRepresentation).Equiv S.X₁.ρ)
    (e₃ : (_root_.Representation.baseChange K L₃.toRepresentation).Equiv S.X₃.ρ)
    (φ : IntertwiningMap L₁.toRepresentation
      (fdRepChosenLattice (R := R) S.X₂).toRepresentation)
    (ψ : IntertwiningMap (fdRepChosenLattice (R := R) S.X₂).toRepresentation
      L₃.toRepresentation)
    (hφ_inj : Injective φ) (hφψ_ex : Exact φ ψ) (hψ_surj : Surjective ψ)
    [Module.Finite R L₁.toSubmodule] [Module.Finite R L₃.toSubmodule]
    [Module.Free R L₃.toSubmodule]
    [Module.IsTorsionFree R L₁.toSubmodule] [Module.IsTorsionFree R L₃.toSubmodule] :
    fdRepReductionObj (R := R) (k := k) S.X₂ =
      fdRepReductionObj (R := R) (k := k) S.X₁ +
        fdRepReductionObj (R := R) (k := k) S.X₃ := by
  let L₂ := fdRepChosenLattice (R := R) S.X₂
  obtain ⟨-, hfin₂, -, -⟩ := fdRepChosenLattice_spec (R := R) S.X₂
  have : Module.Finite R L₂.toSubmodule := hfin₂
  -- Since `L₃` is free over `R`, the reduced sequence of lattices is exact.
  let φk := IntertwiningMap.equivLinearMapAsModule _ _ (φ.baseChange k)
  let ψk := IntertwiningMap.equivLinearMapAsModule _ _ (ψ.baseChange k)
  have hφk_inj : Injective φk := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange]
    exact LinearMap.lTensor_injective_of_exact_of_flat ψ.toLinearMap hψ_surj φ.toLinearMap
      hφ_inj hφψ_ex k
  have hψk_surj : Surjective ψk := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange]
    exact LinearMap.lTensor_surjective k hψ_surj
  have hφψk_ex : Exact φk ψk := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange]
    exact lTensor_exact k hφψ_ex hψ_surj
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k L₁.toRepresentation).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k L₂.toRepresentation).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k L₃.toRepresentation).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  -- First rewrite all three reduction classes to the classes of the base-changed lattices.
  rw [fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker S.X₁ L₁.toRepresentation e₁,
    fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker S.X₃ L₃.toRepresentation e₃,
    fdRepReductionObj_eq, exactK0_of_asModuleFG_baseChange, exactK0_of_asModuleFG_baseChange,
    reductionK0_def, reductionK0_def, reductionK0_def]
  -- Then split the class of the middle lattice along the exact reduced sequence. The module
  -- types `M`, `N` and `P` must be given explicitly in these three steps: they are the
  -- base-changed lattice modules, and the `ExactK0.of` classes in the goal do not determine
  -- them, since `reductionK0` is only unfolded to an `ExactK0.of` of an `asModule` above.
  rw [exactK0_of_eq_range_add_range k[G]
      (M := (_root_.Representation.baseChange k L₁.toRepresentation).asModule)
      (N := (_root_.Representation.baseChange k L₂.toRepresentation).asModule)
      (P := (_root_.Representation.baseChange k L₃.toRepresentation).asModule) hφψk_ex,
    exactK0_of_range_of_injective k[G]
      (M := (_root_.Representation.baseChange k L₁.toRepresentation).asModule)
      (N := (_root_.Representation.baseChange k L₂.toRepresentation).asModule) hφk_inj,
    exactK0_of_range_of_surjective k[G]
      (M := (_root_.Representation.baseChange k L₂.toRepresentation).asModule)
      (N := (_root_.Representation.baseChange k L₃.toRepresentation).asModule) hψk_surj]

/-- The reduction class is additive along short exact sequences of finite-dimensional
representations. -/
private lemma fdRepReductionObj_shortExact
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {S : ShortComplex (FDRep K G)} (hS : S.ShortExact) :
    fdRepReductionObj (R := R) (k := k) S.X₂ =
      fdRepReductionObj (R := R) (k := k) S.X₁ +
        fdRepReductionObj (R := R) (k := k) S.X₃ := by
  let Fforget : FDRep K G ⥤ ModuleCat.{u} K :=
    Action.forget (FGModuleCat K) G ⋙ forget₂ (FGModuleCat K) (ModuleCat K)
  have hmod := hS.map_of_exact Fforget
  let fK : S.X₁ →ₗ[K] S.X₂ := S.f.hom.hom.hom
  let gK : S.X₂ →ₗ[K] S.X₃ := S.g.hom.hom.hom
  have hf_inj : Injective fK := hmod.moduleCat_injective_f
  have hg_surj : Surjective gK := hmod.moduleCat_surjective_g
  have hfg_ex : Exact fK gK :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hmod.exact
  have hf_comm (γ : G) (v : S.X₁) : fK (S.X₁.ρ γ v) = S.X₂.ρ γ (fK v) :=
    LinearMap.congr_fun (FDRep.hom_hom_hom_comm S.f γ) v
  have hg_comm (γ : G) (v : S.X₂) : gK (S.X₂.ρ γ v) = S.X₃.ρ γ (gK v) :=
    LinearMap.congr_fun (FDRep.hom_hom_hom_comm S.g γ) v
  let L₂ := fdRepChosenLattice (R := R) S.X₂
  obtain ⟨hfull₂, hfin₂, hfree₂, -⟩ := fdRepChosenLattice_spec (R := R) S.X₂
  have : L₂.toSubmodule.IsFullLattice K := hfull₂
  have : Module.Finite R L₂.toSubmodule := hfin₂
  have : Module.Free R L₂.toSubmodule := hfree₂
  let fI : IntertwiningMap (_root_.Representation.restrictScalars R S.X₁.ρ)
      (_root_.Representation.restrictScalars R S.X₂.ρ) :=
    IntertwiningMap.restrictScalars (S := R) fK hf_comm
  let gI : IntertwiningMap (_root_.Representation.restrictScalars R S.X₂.ρ)
      (_root_.Representation.restrictScalars R S.X₃.ρ) :=
    IntertwiningMap.restrictScalars (S := R) gK hg_comm
  let L₁ := L₂.comap fI
  let L₃ := L₂.map gI
  have hfI_apply (v : S.X₁) : fI v = fK v :=
    Representation.IntertwiningMap.restrictScalars_apply_coe fK hf_comm v
  have hgI_apply (v : S.X₂) : gI v = gK v :=
    Representation.IntertwiningMap.restrictScalars_apply_coe gK hg_comm v
  have hfI_toLinearMap : fI.toLinearMap = fK.restrictScalars R :=
    Representation.IntertwiningMap.restrictScalars_toLinearMap fK hf_comm
  have hgI_toLinearMap : gI.toLinearMap = gK.restrictScalars R :=
    Representation.IntertwiningMap.restrictScalars_toLinearMap gK hg_comm
  have hfull₁ : L₁.toSubmodule.IsFullLattice K := by
    rw [Subrepresentation.toSubmodule_comap, hfI_toLinearMap]
    exact Submodule.isFullLattice_comap L₂.toSubmodule fK hf_inj
  have hfull₃ : L₃.toSubmodule.IsFullLattice K := by
    rw [Subrepresentation.toSubmodule_map, hgI_toLinearMap]
    exact Submodule.isFullLattice_map L₂.toSubmodule gK hg_surj
  have : L₁.toSubmodule.IsFullLattice K := hfull₁
  have : L₃.toSubmodule.IsFullLattice K := hfull₃
  have : Module.IsTorsionFree R S.X₁ := .trans_faithfulSMul R K S.X₁
  have : Module.IsTorsionFree R S.X₃ := .trans_faithfulSMul R K S.X₃
  have : Module.Finite R L₁.toSubmodule := Submodule.IsLattice.finite K L₁.toSubmodule
  have : Module.Finite R L₃.toSubmodule := Submodule.IsLattice.finite K L₃.toSubmodule
  have : Module.Free R L₁.toSubmodule := Module.free_of_finite_type_torsion_free'
  have : Module.Free R L₃.toSubmodule := Module.free_of_finite_type_torsion_free'
  have hf_inj' : Injective fI := fun a b h => hf_inj (by
    rw [hfI_apply, hfI_apply] at h; exact h)
  have hfg_ex' : Exact fI gI := by
    intro x
    have hfun : (fI : S.X₁ → S.X₂) = (fK : S.X₁ → S.X₂) := funext hfI_apply
    simp only [hgI_apply]
    rw [hfun]
    exact hfg_ex x
  obtain ⟨φ, ψ, hφ_inj, hφψ_ex, hψ_surj⟩ :=
    Subrepresentation.exists_intertwiningMap_comap_map_exact fI gI hf_inj' hfg_ex' L₂
  exact fdRepReductionObj_shortExact_of_latticeMaps hπ_surj hπ_ker L₁ L₃
    L₁.rationalizationEquiv L₃.rationalizationEquiv φ ψ hφ_inj hφψ_ex hψ_surj

/-- The reduction class of the tensor unit is `1`. -/
private lemma fdRepReductionObj_tensorUnit
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    fdRepReductionObj (R := R) (k := k) (MonoidalCategoryStruct.tensorUnit (FDRep K G)) = 1 := by
  let _ : Module.Finite k[G]
      (_root_.Representation.baseChange k (_root_.Representation.trivial R G R)).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[G] (_root_.Representation.trivial k G k).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let htriv : (_root_.Representation.baseChange K
      (_root_.Representation.trivial R G R)).Equiv
      (MonoidalCategoryStruct.tensorUnit (FDRep K G)).ρ :=
    FDRep.isoToEquiv (baseChangeFDRepUnitIso (k := R) K)
  rw [fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker
    (MonoidalCategoryStruct.tensorUnit (FDRep K G))
    (_root_.Representation.trivial R G R) htriv, exactK0_of_asModuleFG_eq_fdRep]
  have hunit : ExactK0.of (FDRep.of (_root_.Representation.baseChange k
      (_root_.Representation.trivial R G R))) =
      (1 : ExactK0 (ExactStructure.abelian (FDRep k G))) := by
    rw [ExactK0.one_def]
    exact ExactK0.of_congr (baseChangeFDRepUnitIso (k := R) k)
  rw [hunit, map_one]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Finite G] in
/-- Scalar extension of a tensor product of lattices: the equivalence over `K` used for
multiplicativity of the reduction class. -/
private lemma baseChange_tprod_equiv_tensorObj (X Y : FDRep K G)
    {LX LY : Type u} [AddCommGroup LX] [Module R LX]
    [AddCommGroup LY] [Module R LY]
    (ρX : _root_.Representation R G LX) (ρY : _root_.Representation R G LY)
    (eX : (_root_.Representation.baseChange K ρX).Equiv X.ρ)
    (eY : (_root_.Representation.baseChange K ρY).Equiv Y.ρ) :
    Nonempty ((_root_.Representation.baseChange K (ρX.tprod ρY)).Equiv
      (MonoidalCategoryStruct.tensorObj X Y).ρ) :=
  ⟨(TauCeti.baseChangeTprodEquiv (k := R) K ρX ρY).trans
    ((eX.tprod eY).trans (FDRep.tprodEquiv X Y).symm)⟩

/-- The reduction class is multiplicative for the tensor product of representations. -/
private lemma fdRepReductionObj_tensorObj
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (X Y : FDRep K G) :
    fdRepReductionObj (R := R) (k := k) (MonoidalCategoryStruct.tensorObj X Y) =
      fdRepReductionObj (R := R) (k := k) X * fdRepReductionObj (R := R) (k := k) Y := by
  obtain ⟨LX, _, _, _, _, _, ρX, ⟨eX⟩⟩ := TauCeti.exists_free_lattice_equiv (O := R) X.ρ
  obtain ⟨LY, _, _, _, _, _, ρY, ⟨eY⟩⟩ := TauCeti.exists_free_lattice_equiv (O := R) Y.ρ
  obtain ⟨eXY⟩ := baseChange_tprod_equiv_tensorObj (R := R) X Y ρX ρY eX eY
  let WX : FDRep R G := FDRep.of ρX
  let WY : FDRep R G := FDRep.of ρY
  have hρ : (MonoidalCategoryStruct.tensorObj WX WY).ρ = ρX.tprod ρY := by
    ext g : 1
    rw [FDRep.tensor_ρ, _root_.Representation.tprod_apply, FDRep.of_ρ' ρX, FDRep.of_ρ' ρY]
  have iso_k : FDRep.of (_root_.Representation.baseChange k
      (MonoidalCategoryStruct.tensorObj WX WY).ρ) ≅
      MonoidalCategoryStruct.tensorObj
        (FDRep.of (_root_.Representation.baseChange k WX.ρ))
        (FDRep.of (_root_.Representation.baseChange k WY.ρ)) :=
    baseChangeFDRepTensorIso k WX WY
  rw [hρ] at iso_k
  have hXY_eq : fdRepReductionObj (R := R) (k := k) (MonoidalCategoryStruct.tensorObj X Y) =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of
        (_root_.Representation.baseChange k (ρX.tprod ρY)))) := by
    exact (fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker _ (ρX.tprod ρY) eXY).trans
      (exactK0_of_asModuleFG_eq_fdRep _)
  have hX_eq : fdRepReductionObj (R := R) (k := k) X =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of
        (_root_.Representation.baseChange k ρX))) := by
    exact (fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker X ρX eX).trans
      (exactK0_of_asModuleFG_eq_fdRep _)
  have hY_eq : fdRepReductionObj (R := R) (k := k) Y =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of
        (_root_.Representation.baseChange k ρY))) := by
    exact (fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker Y ρY eY).trans
      (exactK0_of_asModuleFG_eq_fdRep _)
  rw [hXY_eq, hX_eq, hY_eq, ← map_mul, ExactK0.of_mul_of]
  exact congrArg (fdRepK0RingEquiv k G) (ExactK0.of_congr iso_k)

/-- The decomposition map on finite-dimensional representations, before transport along
`TauCeti.fdRepK0RingEquiv`. -/
private noncomputable def decompositionMapFDRep
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    ExactK0.{u} (ExactStructure.abelian (FDRep K G)) →+*
      ExactK0 (finiteModulesExactStructure k[G]) :=
  ExactK0.liftRingHom
    { obj := fdRepReductionObj (R := R) (k := k)
      map_conflation := fun {S} hS ↦
        fdRepReductionObj_shortExact hπ_surj hπ_ker
          ((ExactStructure.abelian_conflation S).mp hS) }
    (fdRepReductionObj_tensorUnit (K := K) hπ_surj hπ_ker)
    (fdRepReductionObj_tensorObj (K := K) hπ_surj hπ_ker)

/-- **Brauer's modular decomposition ring homomorphism** `d : G₀(K[G]) →+* G₀(k[G])`
attached to a modular system `(K, R, k)` where `R` is a discrete valuation ring with
fraction field `K` and `k` is a residue field with surjective structure map `R → k` of
kernel `𝔪_R`. -/
noncomputable def decompositionMapK0
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    ExactK0 (finiteModulesExactStructure K[G]) →+*
      ExactK0 (finiteModulesExactStructure k[G]) :=
  (decompositionMapFDRep (R := R) hπ_surj hπ_ker).comp (fdRepK0RingEquiv K G).symm.toRingHom

/-- The decomposition map is the decomposition map on finite-dimensional representations
transported along `TauCeti.fdRepK0RingEquiv`: on a class coming from `FDRep K G` it agrees
with `decompositionMapFDRep`. -/
private lemma decompositionMapK0_fdRepK0RingEquiv
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (x : ExactK0.{u} (ExactStructure.abelian (FDRep K G))) :
    decompositionMapK0 hπ_surj hπ_ker (fdRepK0RingEquiv K G x) =
      decompositionMapFDRep hπ_surj hπ_ker x := by
  simp [decompositionMapK0]

/-- **Defining characterization of `TauCeti.decompositionMapK0` via any `G`-stable
`R`-lattice**: if `L` is a finitely generated torsion-free `R`-representation of `G` whose
`K`-scalar extension is equivalent to `V`, then `d([V]) = [k ⊗_R L]` in `G₀(k[G])`. -/
theorem decompositionMapK0_of_lattice
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : _root_.Representation K G V)
    {L : Type u} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.IsTorsionFree R L]
    (ρL : _root_.Representation R G L)
    (e : (_root_.Representation.baseChange K ρL).Equiv ρ) :
    decompositionMapK0 hπ_surj hπ_ker (ExactK0.of (_root_.Representation.asModuleFG ρ)) =
      reductionK0 k ρL := by
  rw [exactK0_of_asModuleFG_eq_fdRep,
    decompositionMapK0_fdRepK0RingEquiv hπ_surj hπ_ker]
  rw [decompositionMapFDRep, ExactK0.liftRingHom_of]
  rw [← exactK0_of_asModuleFG_baseChange]
  exact fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker (FDRep.of ρ) ρL e

end ChosenLattice

end DecompositionMap

end TauCeti
