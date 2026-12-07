/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Induction
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Reduction
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Ring
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.StableLattice
public import TauCeti.RepresentationTheory.Lattice

import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.GrothendieckGroup.BaseChange
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Finrank
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Projection
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal
import TauCeti.RepresentationTheory.Induction.BaseChange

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
- `TauCeti.decompositionMapK0_fdRepK0RingEquiv_of`: its value on classes coming from
  finite-dimensional representations via `TauCeti.fdRepK0RingEquiv`.

## Attribution

The declarations in this file are ported from PaperLib:
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Map.lean` in
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`),
licensed under the Apache License 2.0.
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
  [Field k] [Algebra R k] [Group G] [Finite G]

omit [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Group G] [Finite G] in
private lemma lTensor_injective_of_projective_quotient {L₁ L₂ L₃ : Type u}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    [AddCommGroup L₃] [Module R L₃] [Module.Projective R L₃]
    {f : L₁ →ₗ[R] L₂} {g : L₂ →ₗ[R] L₃}
    (hf : Injective f) (hfg : Exact f g) (hg : Surjective g) :
    Injective (f.lTensor k) := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hmem (x : L₂) : x - σ (g x) ∈ LinearMap.range f := by
    refine (hfg _).mp ?_
    rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
  let π : L₂ →ₗ[R] LinearMap.range f :=
    (LinearMap.id - σ ∘ₗ g).codRestrict (LinearMap.range f) hmem
  let τ : L₂ →ₗ[R] L₁ := (LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ π
  have hτ : τ ∘ₗ f = LinearMap.id := LinearMap.ext fun x ↦ hf <| by
    have hx : g (f x) = 0 := hfg.apply_apply_eq_zero x
    simp [τ, π, hx]
  have hlt : τ.lTensor k ∘ₗ f.lTensor k = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, hτ, LinearMap.lTensor_id]
  exact HasLeftInverse.injective ⟨τ.lTensor k, fun z ↦ LinearMap.congr_fun hlt z⟩

section ChosenLattice

/-- Local `R`-module structure on an `FDRep K H` carrier via `algebraMap R K`. -/
local instance instModuleRFDRep {H : Type u} [Group H] (V : FDRep K H) : Module R V :=
  Module.compHom V (algebraMap R K)

/-- Local scalar tower `IsScalarTower R K V` on an `FDRep K H` carrier. -/
local instance instIsScalarTowerRKFDRep {H : Type u} [Group H] (V : FDRep K H) :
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
  have : L.toSubmodule.IsFullLattice K := hfull
  have : Module.IsTorsionFree R V := .trans_faithfulSMul R K V
  have : Module.Finite R L.toSubmodule := Submodule.IsLattice.finite K L.toSubmodule
  exact ⟨hfull, inferInstance, inferInstance, ⟨L.rationalizationEquiv⟩⟩

/-- Any finite-dimensional representation admits a free finite lattice, on a separate
carrier, whose scalar extension to `K` is equivalent to it. -/
private lemma exists_free_lattice_equiv (V : FDRep K G) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L) (_ : Module.Finite R L)
      (_ : Module.Free R L) (_ : Module.IsTorsionFree R L) (ρL : _root_.Representation R G L),
      Nonempty ((_root_.Representation.baseChange K ρL).Equiv V.ρ) := by
  obtain ⟨-, hfin, hfree, ⟨eV⟩⟩ := fdRepChosenLattice_spec (R := R) V
  let L := fdRepChosenLattice (R := R) V
  let _ : Module.Finite R L.toSubmodule := hfin
  let _ : Module.Free R L.toSubmodule := hfree
  exact ⟨L.toSubmodule, inferInstance, inferInstance, hfin, hfree, inferInstance,
    L.toRepresentation, ⟨eV⟩⟩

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

/-- The subrepresentation obtained by pulling a lattice `L₂` in `V₂` back along an
intertwining map `f : V₁ →ₗ[K] V₂`. -/
private def fdRepShortExactComapLattice {V₁ V₂ : Type u} [AddCommGroup V₁] [Module K V₁]
    [Module R V₁] [IsScalarTower R K V₁] [AddCommGroup V₂] [Module K V₂] [Module R V₂]
    [IsScalarTower R K V₂]
    {ρ₁ : _root_.Representation K G V₁} {ρ₂ : _root_.Representation K G V₂}
    (f : V₁ →ₗ[K] V₂) (hf : ∀ (γ : G) (v : V₁), f (ρ₁ γ v) = ρ₂ γ (f v))
    (L₂ : Subrepresentation (_root_.Representation.restrictScalars R ρ₂)) :
    Subrepresentation (_root_.Representation.restrictScalars R ρ₁) where
  toSubmodule := L₂.toSubmodule.comap (f.restrictScalars R)
  apply_mem_toSubmodule := fun γ x hx ↦ by
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply] at hx
    rw [Submodule.mem_comap, _root_.Representation.restrictScalars_apply,
      LinearMap.restrictScalars_apply, hf]
    simpa using L₂.apply_mem_toSubmodule γ hx

/-- The subrepresentation obtained by pushing a lattice `L₂` in `V₂` forward along an
intertwining map `g : V₂ →ₗ[K] V₃`. -/
private def fdRepShortExactMapLattice {V₂ V₃ : Type u} [AddCommGroup V₂] [Module K V₂]
    [Module R V₂] [IsScalarTower R K V₂] [AddCommGroup V₃] [Module K V₃] [Module R V₃]
    [IsScalarTower R K V₃]
    {ρ₂ : _root_.Representation K G V₂} {ρ₃ : _root_.Representation K G V₃}
    (g : V₂ →ₗ[K] V₃) (hg : ∀ (γ : G) (v : V₂), g (ρ₂ γ v) = ρ₃ γ (g v))
    (L₂ : Subrepresentation (_root_.Representation.restrictScalars R ρ₂)) :
    Subrepresentation (_root_.Representation.restrictScalars R ρ₃) where
  toSubmodule := L₂.toSubmodule.map (g.restrictScalars R)
  apply_mem_toSubmodule := fun γ z hz ↦ by
    rcases Submodule.mem_map.mp hz with ⟨y, hy, rfl⟩
    rw [_root_.Representation.restrictScalars_apply, LinearMap.restrictScalars_apply]
    have h₂ : ρ₂ γ y ∈ L₂.toSubmodule := by
      simpa using L₂.apply_mem_toSubmodule γ hy
    exact Submodule.mem_map.mpr ⟨ρ₂ γ y, h₂, by
      rw [LinearMap.restrictScalars_apply, hg]⟩

omit [Finite G] in
/-- The pulled-back lattice is again a full lattice when the map is injective. -/
private lemma fdRepShortExactComapLattice_isFullLattice {V₁ V₂ : Type u}
    [AddCommGroup V₁] [Module K V₁] [Module R V₁] [IsScalarTower R K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module R V₂] [IsScalarTower R K V₂]
    {ρ₁ : _root_.Representation K G V₁} {ρ₂ : _root_.Representation K G V₂}
    (f : V₁ →ₗ[K] V₂) (hf : ∀ (γ : G) (v : V₁), f (ρ₁ γ v) = ρ₂ γ (f v))
    (hf_inj : Injective f)
    (L₂ : Subrepresentation (_root_.Representation.restrictScalars R ρ₂))
    [L₂.toSubmodule.IsFullLattice K] :
    (fdRepShortExactComapLattice f hf L₂).toSubmodule.IsFullLattice K :=
  Submodule.isFullLattice_comap L₂.toSubmodule f hf_inj

omit [IsDomain R] [IsDiscreteValuationRing R] [Finite G] in
/-- The pushed-forward lattice is again a full lattice when the map is surjective. -/
private lemma fdRepShortExactMapLattice_isFullLattice {V₂ V₃ : Type u}
    [AddCommGroup V₂] [Module K V₂] [Module R V₂] [IsScalarTower R K V₂]
    [AddCommGroup V₃] [Module K V₃] [Module R V₃] [IsScalarTower R K V₃]
    {ρ₂ : _root_.Representation K G V₂} {ρ₃ : _root_.Representation K G V₃}
    (g : V₂ →ₗ[K] V₃) (hg : ∀ (γ : G) (v : V₂), g (ρ₂ γ v) = ρ₃ γ (g v))
    (hg_surj : Surjective g)
    (L₂ : Subrepresentation (_root_.Representation.restrictScalars R ρ₂))
    [L₂.toSubmodule.IsFullLattice K] :
    (fdRepShortExactMapLattice g hg L₂).toSubmodule.IsFullLattice K :=
  Submodule.isFullLattice_map L₂.toSubmodule g hg_surj

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Finite G] in
/-- The intertwining maps between the pulled-back, chosen and pushed-forward lattices of a
short exact sequence, with their exactness over `R`. -/
private lemma fdRepShortExact_latticeMaps {V₁ V₂ V₃ : Type u}
    [AddCommGroup V₁] [Module K V₁] [Module R V₁] [IsScalarTower R K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module R V₂] [IsScalarTower R K V₂]
    [AddCommGroup V₃] [Module K V₃] [Module R V₃] [IsScalarTower R K V₃]
    {ρ₁ : _root_.Representation K G V₁} {ρ₂ : _root_.Representation K G V₂}
    {ρ₃ : _root_.Representation K G V₃}
    (f : V₁ →ₗ[K] V₂) (g : V₂ →ₗ[K] V₃)
    (hf : ∀ (γ : G) (v : V₁), f (ρ₁ γ v) = ρ₂ γ (f v))
    (hg : ∀ (γ : G) (v : V₂), g (ρ₂ γ v) = ρ₃ γ (g v))
    (hf_inj : Injective f) (hfg_ex : Exact f g)
    (L₂ : Subrepresentation (_root_.Representation.restrictScalars R ρ₂)) :
    ∃ (φ : IntertwiningMap (fdRepShortExactComapLattice f hf L₂).toRepresentation
        L₂.toRepresentation)
      (ψ : IntertwiningMap L₂.toRepresentation
        (fdRepShortExactMapLattice g hg L₂).toRepresentation),
      Injective φ ∧ Exact φ ψ ∧ Surjective ψ := by
  let L₁ := fdRepShortExactComapLattice f hf L₂
  let L₃ := fdRepShortExactMapLattice g hg L₂
  let fR : V₁ →ₗ[R] V₂ := f.restrictScalars R
  let gR : V₂ →ₗ[R] V₃ := g.restrictScalars R
  let φ : IntertwiningMap L₁.toRepresentation L₂.toRepresentation :=
    { toLinearMap := (fR.comp L₁.toSubmodule.subtype).codRestrict L₂.toSubmodule
        fun x ↦ Submodule.mem_comap.mp x.property
      isIntertwining' := fun γ ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
        simpa [fR, Subrepresentation.toRepresentation_apply] using hf γ x.val }
  have hψ_mem : ∀ c, (gR.comp L₂.toSubmodule.subtype) c ∈ L₃.toSubmodule :=
    fun x ↦ Submodule.mem_map.mpr ⟨x.val, x.property, rfl⟩
  let ψ : IntertwiningMap L₂.toRepresentation L₃.toRepresentation :=
    { toLinearMap := (gR.comp L₂.toSubmodule.subtype).codRestrict L₃.toSubmodule hψ_mem
      isIntertwining' := fun γ ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
        simp only [gR, LinearMap.comp_apply, LinearMap.codRestrict_apply,
          Submodule.coe_subtype, Subrepresentation.coe_toRepresentation_apply,
          _root_.Representation.restrictScalars_apply, LinearMap.restrictScalars_apply]
        exact hg γ x.val }
  have hφ_inj : Injective φ := fun a b hab ↦
    Subtype.ext (hf_inj (congrArg Subtype.val hab))
  have hψ_surj : Surjective ψ := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hφψ_ex : Exact φ ψ := fun x ↦ by
    constructor
    · intro hx
      have hg0 : g x.val = 0 := congrArg Subtype.val hx
      obtain ⟨v₁, hv₁⟩ := (hfg_ex x.val).mp hg0
      have hv₁_mem : v₁ ∈ L₁.toSubmodule := by
        -- `L₁` is the comap lattice along `f`, so membership of `v₁` in `L₁` is
        -- definitionally membership of `f v₁` in `L₂` (comap membership and the
        -- `restrictScalars` action are both definitional here); `change` exposes that
        -- form, which no rewrite lemma states directly.
        change f v₁ ∈ L₂.toSubmodule
        rw [hv₁]
        exact x.property
      exact ⟨⟨v₁, hv₁_mem⟩, Subtype.ext hv₁⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (hfg_ex.apply_apply_eq_zero y.val)
  exact ⟨φ, ψ, hφ_inj, hφψ_ex, hψ_surj⟩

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
    exact lTensor_injective_of_projective_quotient hφ_inj hφψ_ex hψ_surj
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
  rw [fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker S.X₁ L₁.toRepresentation e₁,
    fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker S.X₃ L₃.toRepresentation e₃,
    fdRepReductionObj_eq, exactK0_of_asModuleFG_baseChange, exactK0_of_asModuleFG_baseChange,
    reductionK0_def, reductionK0_def, reductionK0_def, exactK0_of_eq_range_add_range k[G]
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
  let L₁ := fdRepShortExactComapLattice fK hf_comm L₂
  let L₃ := fdRepShortExactMapLattice gK hg_comm L₂
  have hfull₁ : L₁.toSubmodule.IsFullLattice K :=
    fdRepShortExactComapLattice_isFullLattice fK hf_comm hf_inj L₂
  have hfull₃ : L₃.toSubmodule.IsFullLattice K :=
    fdRepShortExactMapLattice_isFullLattice gK hg_comm hg_surj L₂
  have : L₁.toSubmodule.IsFullLattice K := hfull₁
  have : L₃.toSubmodule.IsFullLattice K := hfull₃
  have : Module.IsTorsionFree R S.X₁ := .trans_faithfulSMul R K S.X₁
  have : Module.IsTorsionFree R S.X₃ := .trans_faithfulSMul R K S.X₃
  have : Module.Finite R L₁.toSubmodule := Submodule.IsLattice.finite K L₁.toSubmodule
  have : Module.Finite R L₃.toSubmodule := Submodule.IsLattice.finite K L₃.toSubmodule
  have : Module.Free R L₁.toSubmodule := Module.free_of_finite_type_torsion_free'
  have : Module.Free R L₃.toSubmodule := Module.free_of_finite_type_torsion_free'
  obtain ⟨φ, ψ, hφ_inj, hφψ_ex, hψ_surj⟩ :=
    fdRepShortExact_latticeMaps fK gK hf_comm hg_comm hf_inj hfg_ex L₂
  exact fdRepReductionObj_shortExact_of_latticeMaps hπ_surj hπ_ker L₁ L₃
    L₁.rationalizationEquiv L₃.rationalizationEquiv φ ψ hφ_inj hφψ_ex hψ_surj

omit [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Group G] [Finite G] in
/-- Base change commutes with the tensor product of representations. -/
private noncomputable def baseChangeTprodEquiv {A : Type u} [CommRing A] [Algebra R A]
    {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : _root_.Representation R G V) (σ : _root_.Representation R G W) :
    (_root_.Representation.baseChange A (ρ.tprod σ)).Equiv
      ((_root_.Representation.baseChange A ρ).tprod (_root_.Representation.baseChange A σ)) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.distribBaseChange R A V W
  isIntertwining' g := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a z
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      simp [_root_.Representation.tprod_apply, LinearMap.baseChange_tmul,
        TensorProduct.map_tmul, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

omit [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Group G] [Finite G] in
/-- Base change of the trivial representation is the trivial representation. -/
private noncomputable def baseChangeTrivialEquiv {A : Type u} [CommRing A] [Algebra R A] :
    (_root_.Representation.baseChange A (_root_.Representation.trivial R G R)).Equiv
      (_root_.Representation.trivial A G A) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.rid R A A
  isIntertwining' g := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a r
    simp

/-- The reduction class of the tensor unit is `1`. -/
private lemma fdRepReductionObj_tensorUnit
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    fdRepReductionObj (R := R) (k := k) (MonoidalCategoryStruct.tensorUnit (FDRep K G)) = 1 := by
  rw [exactK0_one_eq_of_trivial]
  have : Module.IsTorsionFree R R := inferInstance
  let _ : Module.Finite k[G]
      (_root_.Representation.baseChange k (_root_.Representation.trivial R G R)).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[G] (_root_.Representation.trivial k G k).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let htriv : (_root_.Representation.baseChange K
      (_root_.Representation.trivial R G R)).Equiv
      (MonoidalCategoryStruct.tensorUnit (FDRep K G)).ρ :=
    { toLinearEquiv := TensorProduct.AlgebraTensorModule.rid R K K
      isIntertwining' := fun g ↦ by
        rw [FDRep.tensorUnit_ρ]
        exact baseChangeTrivialEquiv.isIntertwining' g }
  rw [fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker
    (MonoidalCategoryStruct.tensorUnit (FDRep K G))
    (_root_.Representation.trivial R G R) htriv]
  let ek1 : (_root_.Representation.baseChange k
      (_root_.Representation.trivial R G R)).asModule ≃ₗ[k[G]]
      (_root_.Representation.trivial k G k).asModule :=
    Representation.asModuleLinearEquivOfEquiv baseChangeTrivialEquiv
  exact ExactK0.of_congr (LinearEquiv.toFGModuleCatIso ek1)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Finite G] in
/-- Scalar extension of a tensor product of lattices: the equivalence over `K` used for
multiplicativity of the reduction class. -/
private lemma baseChange_tprod_equiv_tensorObj (X Y : FDRep K G)
    {LX LY : Type u} [AddCommGroup LX] [Module R LX] [AddCommGroup LY] [Module R LY]
    (ρX : _root_.Representation R G LX) (ρY : _root_.Representation R G LY)
    (eX : (_root_.Representation.baseChange K ρX).Equiv X.ρ)
    (eY : (_root_.Representation.baseChange K ρY).Equiv Y.ρ) :
    Nonempty ((_root_.Representation.baseChange K (ρX.tprod ρY)).Equiv
      (MonoidalCategoryStruct.tensorObj X Y).ρ) :=
  ⟨baseChangeTprodEquiv ρX ρY |>.trans
    { toLinearEquiv := TensorProduct.congr eX.toLinearEquiv eY.toLinearEquiv
      isIntertwining' := fun g ↦ by
        apply TensorProduct.ext'
        intro u v
        rw [LinearMap.comp_apply, LinearMap.comp_apply, FDRep.tensor_ρ,
          _root_.Representation.tprod_apply]
        -- The bundled `TensorProduct.congr` equivalence acts on pure tensors as
        -- `TensorProduct.map` of the underlying linear maps by definition; `change`
        -- exposes that definitional form so that `TensorProduct.map_tmul` can rewrite it.
        change TensorProduct.map eX.toLinearMap eY.toLinearMap
            (_root_.Representation.baseChange K ρX g u ⊗ₜ[K]
              _root_.Representation.baseChange K ρY g v) =
          TensorProduct.map (X.ρ g) (Y.ρ g) (eX u ⊗ₜ[K] eY v)
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
        congr 1
        · exact IntertwiningMap.isIntertwining _ _ eX.toIntertwiningMap g u
        · exact IntertwiningMap.isIntertwining _ _ eY.toIntertwiningMap g v }⟩

/-- The reduction class is multiplicative for the tensor product of representations. -/
private lemma fdRepReductionObj_tensorObj
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (X Y : FDRep K G) :
    fdRepReductionObj (R := R) (k := k) (MonoidalCategoryStruct.tensorObj X Y) =
      fdRepReductionObj (R := R) (k := k) X * fdRepReductionObj (R := R) (k := k) Y := by
  obtain ⟨LX, _, _, _, _, _, ρX, ⟨eX⟩⟩ := exists_free_lattice_equiv (R := R) X
  obtain ⟨LY, _, _, _, _, _, ρY, ⟨eY⟩⟩ := exists_free_lattice_equiv (R := R) Y
  let bXY := (Module.Free.chooseBasis R LX).tensorProduct (Module.Free.chooseBasis R LY)
  let _ : Module.Free R (LX ⊗[R] LY) := .of_basis bXY
  let _ : Module.Finite R (LX ⊗[R] LY) := .of_basis bXY
  have : Module.IsTorsionFree R (LX ⊗[R] LY) := inferInstance
  obtain ⟨eXY⟩ := baseChange_tprod_equiv_tensorObj (R := R) X Y ρX ρY eX eY
  let WX : FDRep R G := FDRep.of ρX
  let WY : FDRep R G := FDRep.of ρY
  let iso_k : FDRep.of (_root_.Representation.baseChange k
      (MonoidalCategoryStruct.tensorObj WX WY).ρ) ≅
      MonoidalCategoryStruct.tensorObj
        (FDRep.of (_root_.Representation.baseChange k WX.ρ))
        (FDRep.of (_root_.Representation.baseChange k WY.ρ)) :=
    baseChangeFDRepTensorIso k WX WY
  have hXY_eq : fdRepReductionObj (R := R) (k := k) (MonoidalCategoryStruct.tensorObj X Y) =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of (_root_.Representation.baseChange k
        (MonoidalCategoryStruct.tensorObj WX WY).ρ))) := by
    rw [fdRepK0RingEquiv_of]
    exact fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker _ (ρX.tprod ρY) eXY
  have hX_eq : fdRepReductionObj (R := R) (k := k) X =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of (_root_.Representation.baseChange k WX.ρ))) := by
    rw [fdRepK0RingEquiv_of]
    exact fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker X ρX eX
  have hY_eq : fdRepReductionObj (R := R) (k := k) Y =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of (_root_.Representation.baseChange k WY.ρ))) := by
    rw [fdRepK0RingEquiv_of]
    exact fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker Y ρY eY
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

/-- The class of a bundled representation agrees under `Representation.asModuleFG` and under
`TauCeti.fdRepK0RingEquiv`. -/
private lemma exactK0_of_asModuleFG_eq_fdRep {F M W : Type u} [Field F] [Group M] [Finite M]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (ρ : _root_.Representation F M W) :
    (ExactK0.of (_root_.Representation.asModuleFG ρ) : ExactK0 (finiteModulesExactStructure F[M])) =
      fdRepK0RingEquiv F M (ExactK0.of (FDRep.of ρ)) := by
  rw [fdRepK0RingEquiv_of]; rfl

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
      ExactK0.of (_root_.Representation.asModuleFG (_root_.Representation.baseChange k ρL)) := by
  rw [exactK0_of_asModuleFG_eq_fdRep, decompositionMapK0, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply,
    decompositionMapFDRep, ExactK0.liftRingHom_of]
  exact fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker (FDRep.of ρ) ρL e

/-- **Explicit equation for `TauCeti.decompositionMapK0` via `TauCeti.fdRepK0RingEquiv`.** -/
theorem decompositionMapK0_fdRepK0RingEquiv_of
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (V : FDRep K G)
    {L : Type u} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.IsTorsionFree R L]
    (ρL : _root_.Representation R G L)
    (e : (_root_.Representation.baseChange K ρL).Equiv V.ρ) :
    decompositionMapK0 hπ_surj hπ_ker (fdRepK0RingEquiv K G (ExactK0.of V)) =
      ExactK0.of (_root_.Representation.asModuleFG (_root_.Representation.baseChange k ρL)) := by
  rw [fdRepK0RingEquiv_of]
  exact decompositionMapK0_of_lattice hπ_surj hπ_ker V.ρ ρL e

end ChosenLattice

end DecompositionMap

end TauCeti
