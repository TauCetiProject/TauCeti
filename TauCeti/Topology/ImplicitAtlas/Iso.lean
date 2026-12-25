/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Basic

/-!
# Isomorphisms of implicit atlases

Two implicit atlases `𝒜` and `𝒜'` on the same space `X`, indexed by the same set `A`, are
*isomorphic* when their data correspond under identifications of all the pieces
(`TauCeti.ImplicitAtlas.Core.Iso`):

* group isomorphisms `σ_α : Γ_α ≃* Γ'_α` and linear isomorphisms `L_α : E_α ≃ E'_α` intertwining
  the obstruction representations, `L_α (ρ_α(g) v) = ρ'_α(σ_α g) (L_α v)`;
* homeomorphisms `Φ_I : X_I ≃ₜ X'_I` of the thickenings, equivariant along the products
  `Γ_I ≃* Γ'_I` of the `σ_α`, over the identity of `X` at `I = ∅`;
* carrying the Kuranishi maps to the Kuranishi maps, `s'_α ∘ Φ_I = L_α ∘ s_α`, the regular loci to
  the regular loci, and the footprint maps to the footprint maps, `ψ'_IJ ∘ Φ_J = Φ_I ∘ ψ_IJ` on the
  zero sets `Z_IJ`, which `Φ_J` carries onto `Z'_IJ`
  (`TauCeti.ImplicitAtlas.Core.Iso.thickeningHomeomorph_mem_kuranishiZeroSet_iff`).

Isomorphisms are among the refinements of Pardon, Section 5.2, under which the virtual fundamental
class is to be compared; that comparison is not treated here. The local product model of an implicit
atlas over its regular locus is not part of the data compared: isomorphisms are defined for
`TauCeti.ImplicitAtlas.Core`, so the same notion applies to implicit atlases
(through `TauCeti.ImplicitAtlas.toCore`) and to implicit atlases with boundary.

Isomorphisms form a groupoid: they have identities (`TauCeti.ImplicitAtlas.Core.Iso.refl`),
inverses (`TauCeti.ImplicitAtlas.Core.Iso.symm`) and composites
(`TauCeti.ImplicitAtlas.Core.Iso.trans`), subject to the unit, associativity and inverse laws
(`TauCeti.ImplicitAtlas.Core.Iso.refl_trans`, `TauCeti.ImplicitAtlas.Core.Iso.trans_refl`,
`TauCeti.ImplicitAtlas.Core.Iso.trans_assoc`,
`TauCeti.ImplicitAtlas.Core.Iso.self_trans_symm`,
`TauCeti.ImplicitAtlas.Core.Iso.symm_trans_self`). Isomorphic atlases have the same regular
footprints `V_I ⊆ X` (`TauCeti.ImplicitAtlas.Core.Iso.footprint_eq`). The relabellings of
`TauCeti.Topology.ImplicitAtlas.Subatlas` are functorial in isomorphisms and compose up to
isomorphism.

## Main definitions

* `TauCeti.ImplicitAtlas.Core.Iso`: an isomorphism of implicit atlases on `X` indexed by `A`.
* `TauCeti.ImplicitAtlas.Core.Iso.refl`, `TauCeti.ImplicitAtlas.Core.Iso.symm`,
  `TauCeti.ImplicitAtlas.Core.Iso.trans`: the identity, inverse and composite isomorphisms.

## Main results

* `TauCeti.ImplicitAtlas.Core.Iso.thickeningHomeomorph_mem_kuranishiZeroSet_iff`: an isomorphism
  carries the zero sets `Z_IJ` onto the zero sets `Z'_IJ`.
* `TauCeti.ImplicitAtlas.Core.Iso.footprint_eq`: isomorphic atlases have the same regular
  footprints.
* `TauCeti.ImplicitAtlas.Core.Iso.trans_assoc`, `TauCeti.ImplicitAtlas.Core.Iso.self_trans_symm`
  and the other groupoid laws.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 and Section 5.2.
-/

public section

open Set

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {Γ' : A → Type*} [∀ α, Group (Γ' α)] [∀ α, Finite (Γ' α)]
  {E' : A → Type*} [∀ α, NormedAddCommGroup (E' α)] [∀ α, NormedSpace ℝ (E' α)]
  [∀ α, FiniteDimensional ℝ (E' α)] {ρ' : ∀ α, Representation ℝ (Γ' α) (E' α)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ' α) →* (T' I ≃ₜ T' I)}
  {Γ'' : A → Type*} [∀ α, Group (Γ'' α)] [∀ α, Finite (Γ'' α)]
  {E'' : A → Type*} [∀ α, NormedAddCommGroup (E'' α)] [∀ α, NormedSpace ℝ (E'' α)]
  [∀ α, FiniteDimensional ℝ (E'' α)] {ρ'' : ∀ α, Representation ℝ (Γ'' α) (E'' α)}
  {T'' : Finset A → Type*} [∀ I, TopologicalSpace (T'' I)] [∀ I, T2Space (T'' I)]
  {act'' : ∀ I : Finset A, ((α : I) → Γ'' α) →* (T'' I ≃ₜ T'' I)}
  {Γ''' : A → Type*} [∀ α, Group (Γ''' α)] [∀ α, Finite (Γ''' α)]
  {E''' : A → Type*} [∀ α, NormedAddCommGroup (E''' α)] [∀ α, NormedSpace ℝ (E''' α)]
  [∀ α, FiniteDimensional ℝ (E''' α)] {ρ''' : ∀ α, Representation ℝ (Γ''' α) (E''' α)}
  {T''' : Finset A → Type*} [∀ I, TopologicalSpace (T''' I)] [∀ I, T2Space (T''' I)]
  {act''' : ∀ I : Finset A, ((α : I) → Γ''' α) →* (T''' I ≃ₜ T''' I)}

/-- An **isomorphism of implicit atlases** `𝒜 ≅ 𝒜'` on the same space `X`, indexed by the same
set `A`: group isomorphisms `σ_α : Γ_α ≃* Γ'_α` and linear isomorphisms `L_α : E_α ≃ E'_α`
intertwining the obstruction representations, and homeomorphisms `Φ_I : X_I ≃ₜ X'_I` of the
thickenings, equivariant along the `σ_α` and over the identity of `X` at `I = ∅`, which carry the
Kuranishi maps, the regular loci and the footprint maps of `𝒜` to those of `𝒜'`. -/
@[ext]
structure Iso (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)
    (𝒜' : ImplicitAtlas.Core Γ' E' ρ' T' act' X) where
  /-- The isomorphism `σ_α : Γ_α ≃* Γ'_α` of the isotropy groups. -/
  groupEquiv (α : A) : Γ α ≃* Γ' α
  /-- The isomorphism `L_α : E_α ≃ E'_α` of the obstruction spaces. -/
  obstructionEquiv (α : A) : E α ≃ₗ[ℝ] E' α
  /-- `L_α` intertwines the obstruction representations along `σ_α`. -/
  obstructionEquiv_rep (α : A) (g : Γ α) (v : E α) :
    obstructionEquiv α (ρ α g v) = ρ' α (groupEquiv α g) (obstructionEquiv α v)
  /-- The homeomorphism `Φ_I : X_I ≃ₜ X'_I` of the thickenings. -/
  thickeningHomeomorph (I : Finset A) : T I ≃ₜ T' I
  /-- `Φ_I` is equivariant along the isomorphism `Γ_I ≃* Γ'_I` given by the `σ_α`. -/
  thickeningHomeomorph_act (I : Finset A) (g : (α : I) → Γ α) (x : T I) :
    thickeningHomeomorph I (act I g x) =
      act' I (fun α ↦ groupEquiv α (g α)) (thickeningHomeomorph I x)
  /-- `Φ_∅` lies over the identity of `X`. -/
  baseHomeomorph_thickeningHomeomorph (x : T ∅) :
    𝒜'.baseHomeomorph (thickeningHomeomorph ∅ x) = 𝒜.baseHomeomorph x
  /-- `s'_α ∘ Φ_I = L_α ∘ s_α`. -/
  kuranishi_thickeningHomeomorph (I : Finset A) (α : I) (x : T I) :
    𝒜'.kuranishi I α (thickeningHomeomorph I x) = obstructionEquiv α (𝒜.kuranishi I α x)
  /-- `Φ_I` carries the regular locus `X_I^reg` onto `X'_I^reg`. -/
  thickeningHomeomorph_mem_regLocus_iff (I : Finset A) (x : T I) :
    thickeningHomeomorph I x ∈ 𝒜'.regLocus I ↔ x ∈ 𝒜.regLocus I
  /-- `ψ'_IJ ∘ Φ_J = Φ_I ∘ ψ_IJ` on the zero set `Z_IJ`. -/
  footprintMap_thickeningHomeomorph ⦃I J : Finset A⦄ (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J)
    (hx : thickeningHomeomorph J x ∈ kuranishiZeroSet 𝒜'.kuranishi I J) :
    𝒜'.footprintMap h ⟨thickeningHomeomorph J x, hx⟩ =
      thickeningHomeomorph I (𝒜.footprintMap h x)

namespace Iso

attribute [simp] obstructionEquiv_rep thickeningHomeomorph_act baseHomeomorph_thickeningHomeomorph
  kuranishi_thickeningHomeomorph thickeningHomeomorph_mem_regLocus_iff

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ' E' ρ' T' act' X}
  {𝒜'' : ImplicitAtlas.Core Γ'' E'' ρ'' T'' act'' X}
  {𝒜''' : ImplicitAtlas.Core Γ''' E''' ρ''' T''' act''' X}

/-- An isomorphism carries the zero set `Z_IJ` of `𝒜` onto the zero set `Z'_IJ` of `𝒜'`. -/
theorem thickeningHomeomorph_mem_kuranishiZeroSet_iff (Φ : 𝒜.Iso 𝒜') {I J : Finset A}
    {x : T J} :
    Φ.thickeningHomeomorph J x ∈ kuranishiZeroSet 𝒜'.kuranishi I J ↔
      x ∈ kuranishiZeroSet 𝒜.kuranishi I J := by
  simp only [mem_kuranishiZeroSet, Φ.kuranishi_thickeningHomeomorph,
    LinearEquiv.map_eq_zero_iff]

/-- `ψ'_IJ ∘ Φ_J = Φ_I ∘ ψ_IJ`, with the domain of `ψ'_IJ` supplied by
`TauCeti.ImplicitAtlas.Core.Iso.thickeningHomeomorph_mem_kuranishiZeroSet_iff`. -/
@[simp]
theorem footprintMap_thickeningHomeomorph_mk (Φ : 𝒜.Iso 𝒜') {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) :
    𝒜'.footprintMap h
        ⟨Φ.thickeningHomeomorph J x, Φ.thickeningHomeomorph_mem_kuranishiZeroSet_iff.2 x.property⟩ =
      Φ.thickeningHomeomorph I (𝒜.footprintMap h x) :=
  Φ.footprintMap_thickeningHomeomorph h x _

variable (𝒜) in
/-- The identity isomorphism of an implicit atlas. -/
def refl : 𝒜.Iso 𝒜 where
  groupEquiv _ := MulEquiv.refl _
  obstructionEquiv _ := LinearEquiv.refl ℝ _
  obstructionEquiv_rep _ _ _ := rfl
  thickeningHomeomorph _ := Homeomorph.refl _
  thickeningHomeomorph_act _ _ _ := rfl
  baseHomeomorph_thickeningHomeomorph _ := rfl
  kuranishi_thickeningHomeomorph _ _ _ := rfl
  thickeningHomeomorph_mem_regLocus_iff _ _ := Iff.rfl
  footprintMap_thickeningHomeomorph _ _ _ _ _ := rfl

variable (𝒜) in
@[simp]
theorem refl_groupEquiv (α : A) : (refl 𝒜).groupEquiv α = MulEquiv.refl _ :=
  (rfl)

variable (𝒜) in
@[simp]
theorem refl_obstructionEquiv (α : A) : (refl 𝒜).obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  (rfl)

variable (𝒜) in
@[simp]
theorem refl_thickeningHomeomorph (I : Finset A) :
    (refl 𝒜).thickeningHomeomorph I = Homeomorph.refl _ :=
  (rfl)

/-- The inverse of an isomorphism of implicit atlases. -/
def symm (Φ : 𝒜.Iso 𝒜') : 𝒜'.Iso 𝒜 where
  groupEquiv α := (Φ.groupEquiv α).symm
  obstructionEquiv α := (Φ.obstructionEquiv α).symm
  obstructionEquiv_rep α g v := (Φ.obstructionEquiv α).injective <| by
    rw [LinearEquiv.apply_symm_apply, Φ.obstructionEquiv_rep, MulEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  thickeningHomeomorph I := (Φ.thickeningHomeomorph I).symm
  thickeningHomeomorph_act I g x := (Φ.thickeningHomeomorph I).injective <| by
    simp only [Homeomorph.apply_symm_apply, Φ.thickeningHomeomorph_act, MulEquiv.apply_symm_apply]
  baseHomeomorph_thickeningHomeomorph x := by
    rw [← Φ.baseHomeomorph_thickeningHomeomorph, Homeomorph.apply_symm_apply]
  kuranishi_thickeningHomeomorph I α x := (Φ.obstructionEquiv α).injective <| by
    rw [← Φ.kuranishi_thickeningHomeomorph, Homeomorph.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [← Φ.thickeningHomeomorph_mem_regLocus_iff, Homeomorph.apply_symm_apply]
  footprintMap_thickeningHomeomorph I J h x hx := (Φ.thickeningHomeomorph I).injective <| by
    rw [Homeomorph.apply_symm_apply,
      ← Φ.footprintMap_thickeningHomeomorph h ⟨_, hx⟩
        (by rw [Homeomorph.apply_symm_apply]; exact x.property)]
    exact congrArg (𝒜'.footprintMap h) (Subtype.ext (by simp))

@[simp]
theorem symm_groupEquiv (Φ : 𝒜.Iso 𝒜') (α : A) :
    Φ.symm.groupEquiv α = (Φ.groupEquiv α).symm :=
  (rfl)

@[simp]
theorem symm_obstructionEquiv (Φ : 𝒜.Iso 𝒜') (α : A) :
    Φ.symm.obstructionEquiv α = (Φ.obstructionEquiv α).symm :=
  (rfl)

@[simp]
theorem symm_thickeningHomeomorph (Φ : 𝒜.Iso 𝒜') (I : Finset A) :
    Φ.symm.thickeningHomeomorph I = (Φ.thickeningHomeomorph I).symm :=
  (rfl)

/-- The composite of two isomorphisms of implicit atlases. -/
def trans (Φ : 𝒜.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜'') : 𝒜.Iso 𝒜'' where
  groupEquiv α := (Φ.groupEquiv α).trans (Ψ.groupEquiv α)
  obstructionEquiv α := (Φ.obstructionEquiv α).trans (Ψ.obstructionEquiv α)
  obstructionEquiv_rep α g v := by
    simp only [LinearEquiv.trans_apply, MulEquiv.trans_apply, Φ.obstructionEquiv_rep,
      Ψ.obstructionEquiv_rep]
  thickeningHomeomorph I := (Φ.thickeningHomeomorph I).trans (Ψ.thickeningHomeomorph I)
  thickeningHomeomorph_act I g x := by
    simp only [Homeomorph.trans_apply, Φ.thickeningHomeomorph_act, Ψ.thickeningHomeomorph_act,
      MulEquiv.trans_apply]
  baseHomeomorph_thickeningHomeomorph x := by
    rw [Homeomorph.trans_apply, Ψ.baseHomeomorph_thickeningHomeomorph,
      Φ.baseHomeomorph_thickeningHomeomorph]
  kuranishi_thickeningHomeomorph I α x := by
    rw [Homeomorph.trans_apply, Ψ.kuranishi_thickeningHomeomorph,
      Φ.kuranishi_thickeningHomeomorph, LinearEquiv.trans_apply]
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [Homeomorph.trans_apply, Ψ.thickeningHomeomorph_mem_regLocus_iff,
      Φ.thickeningHomeomorph_mem_regLocus_iff]
  footprintMap_thickeningHomeomorph I J h x hx :=
    (Ψ.footprintMap_thickeningHomeomorph h
      ⟨_, Φ.thickeningHomeomorph_mem_kuranishiZeroSet_iff.2 x.property⟩ hx).trans
      (congrArg (Ψ.thickeningHomeomorph I) (Φ.footprintMap_thickeningHomeomorph_mk h x))

@[simp]
theorem trans_groupEquiv (Φ : 𝒜.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜'') (α : A) :
    (Φ.trans Ψ).groupEquiv α = (Φ.groupEquiv α).trans (Ψ.groupEquiv α) :=
  (rfl)

@[simp]
theorem trans_obstructionEquiv (Φ : 𝒜.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜'') (α : A) :
    (Φ.trans Ψ).obstructionEquiv α = (Φ.obstructionEquiv α).trans (Ψ.obstructionEquiv α) :=
  (rfl)

@[simp]
theorem trans_thickeningHomeomorph (Φ : 𝒜.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜'') (I : Finset A) :
    (Φ.trans Ψ).thickeningHomeomorph I =
      (Φ.thickeningHomeomorph I).trans (Ψ.thickeningHomeomorph I) :=
  (rfl)

@[simp]
theorem symm_symm (Φ : 𝒜.Iso 𝒜') : Φ.symm.symm = Φ :=
  (rfl)

variable (𝒜) in
@[simp]
theorem refl_symm : (refl 𝒜).symm = refl 𝒜 :=
  (rfl)

@[simp]
theorem refl_trans (Φ : 𝒜.Iso 𝒜') : (refl 𝒜).trans Φ = Φ :=
  (rfl)

@[simp]
theorem trans_refl (Φ : 𝒜.Iso 𝒜') : Φ.trans (refl 𝒜') = Φ :=
  (rfl)

theorem trans_assoc (Φ : 𝒜.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜'') (Χ : 𝒜''.Iso 𝒜''') :
    (Φ.trans Ψ).trans Χ = Φ.trans (Ψ.trans Χ) :=
  (rfl)

@[simp]
theorem self_trans_symm (Φ : 𝒜.Iso 𝒜') : Φ.trans Φ.symm = refl 𝒜 := by
  ext <;> simp

@[simp]
theorem symm_trans_self (Φ : 𝒜.Iso 𝒜') : Φ.symm.trans Φ = refl 𝒜' := by
  ext <;> simp

/-- The regular footprint `V_I` of `𝒜` lies in that of an isomorphic atlas. -/
theorem footprint_subset (Φ : 𝒜.Iso 𝒜') (I : Finset A) : 𝒜.footprint I ⊆ 𝒜'.footprint I := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := 𝒜.mem_footprint.1 hy
  refine 𝒜'.mem_footprint.2 ⟨⟨Φ.thickeningHomeomorph I x,
    Φ.thickeningHomeomorph_mem_kuranishiZeroSet_iff.2 x.property⟩,
    (Φ.thickeningHomeomorph_mem_regLocus_iff I x).2 hx, ?_⟩
  rw [Φ.footprintMap_thickeningHomeomorph_mk, Φ.baseHomeomorph_thickeningHomeomorph]

/-- **Isomorphic atlases have the same regular footprints**: `V'_I = V_I ⊆ X`. -/
theorem footprint_eq (Φ : 𝒜.Iso 𝒜') (I : Finset A) : 𝒜'.footprint I = 𝒜.footprint I :=
  (Φ.symm.footprint_subset I).antisymm (Φ.footprint_subset I)

/-- Footprints `V_(s i)` that cover `X` for `𝒜` cover `X` for an isomorphic atlas. -/
theorem iUnion_footprint_eq_univ (Φ : 𝒜.Iso 𝒜') {ι : Type*} {s : ι → Finset A}
    (h : ⋃ i, 𝒜.footprint (s i) = univ) : ⋃ i, 𝒜'.footprint (s i) = univ := by
  simpa only [Φ.footprint_eq] using h

end Iso

end TauCeti.ImplicitAtlas.Core
