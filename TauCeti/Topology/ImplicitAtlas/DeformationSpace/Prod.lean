/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Basic
public import TauCeti.Topology.ImplicitAtlas.Prod

/-!
# The deformation spaces of a product of implicit atlases

Let `𝒜₁` and `𝒜₂` be the cores of implicit atlases on `X₁` and `X₂`, indexed by `A₁` and `A₂`, and
let `𝒜₁.prod 𝒜₂` be the core of their product on `X₁ × X₂`, indexed by `A₁ ⊕ A₂`
(`TauCeti.ImplicitAtlas.Core.prod`). A finite set `I ⊆ A₁ ⊕ A₂` is the pair of its left part
`I₁ = I.toLeft` and its right part `I₂ = I.toRight`. This file proves that Pardon's deformation
spaces (`TauCeti.ImplicitAtlas.Core.deformationSpace`) of the product atlas are the products of
those of the factors:

`D_(I,J,B) ≃ D¹_(I₁,J₁,B₁) × D²_(I₂,J₂,B₂)`

(`TauCeti.ImplicitAtlas.Core.deformationSpaceProdHomeomorph`). A point `(e, t, x)` of
`E_B × ℝ^B × X_J` is split into its left part `(e₁, t₁, x₁)` and its right part `(e₂, t₂, x₂)`:
the obstruction coordinates and the parameters are split by `Equiv.piFinsetSum`, and the
thickening `X_J` of the product atlas is `X₁_(J₁) × X₂_(J₂)`. Every condition defining `D_(I,J,B)`
splits in the same way (`TauCeti.ImplicitAtlas.Core.mem_deformationSpace_prod_iff`):

* `t ≥ 0`, `t_α = 0` off `I` and the equations `s_α(x) = t_α e_α` hold for the indices of each
  factor separately;
* the set `S = {α | t_α > 0}` has left part `S₁ = {a | (t₁)_a > 0}` and right part
  `S₂ = {b | (t₂)_b > 0}` (`TauCeti.ImplicitAtlas.toLeft_positiveIndices`,
  `TauCeti.ImplicitAtlas.toRight_positiveIndices`), the regular locus `X_S^reg` of the product is
  `X₁_(S₁)^reg × X₂_(S₂)^reg` and its footprint map `ψ_SJ` is `ψ₁_(S₁J₁) × ψ₂_(S₂J₂)`, so the
  regularity condition `ψ_SJ(x) ∈ X_S^reg` holds exactly when it holds in both factors.

The splitting carries the rest of the structure that the virtual cochain complexes are built
from.

* **Equivariance.** Under `Γ_B = Γ₁_(B₁) × Γ₂_(B₂)` (`MulEquiv.piFinsetSum`), the action of `Γ_B` on
  `D_(I,J,B)` (`TauCeti.ImplicitAtlas.Core.deformationAction`) is the product of the actions of
  `Γ₁_(B₁)` and `Γ₂_(B₂)` on the factors
  (`TauCeti.ImplicitAtlas.Core.deformationSpaceProdHomeomorph_deformationAction`).
* **Supports.** For `K₁ ⊆ X₁` and `K₂ ⊆ X₂`, a point lies in the support `Z_(K₁ × K₂)`
  (`TauCeti.ImplicitAtlas.Core.deformationSupport`) exactly when its two parts lie in `Z_(K₁)` and
  `Z_(K₂)` (`TauCeti.ImplicitAtlas.Core.mem_deformationSupport_prod_iff`): the obstruction
  coordinate vanishes exactly when both parts do, and the footprint `ψ_∅J(x)` is the pair of the
  footprints of the parts. So the deformation pair `(D, D \ Z_(K₁ × K₂))` is the product of pairs
  `(D¹, D¹ \ Z_(K₁)) × (D², D² \ Z_(K₂))`, whose complement
  `(D¹ \ Z_(K₁)) × D² ∪ D¹ × (D² \ Z_(K₂))` is the subspace of the relative Eilenberg–Zilber map
  behind the product of virtual cochain complexes (Pardon, Definition 6.3.2).
* **Comparison maps.** The comparison maps `D_(I,J,B) × E_(B' \ B) → D_(I',J',B')`
  (`TauCeti.ImplicitAtlas.Core.deformationMap`), which give the interval arrows of the virtual
  complexes and the comparison of a finite subatlas with a larger one, are the products of those
  of the factors (`TauCeti.ImplicitAtlas.Core.deformationSpaceProdHomeomorph_deformationMap`): the
  new obstruction coordinates `e' ∈ E_(B' \ B)` are split into their parts on
  `B'₁ \ B₁` and `B'₂ \ B₂`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1 (deformation
  spaces) and Definitions 6.3.1–6.3.2 (product implicit atlases and the product of their virtual
  cochain complexes).
-/

public section

open Set Topology
open Finset hiding range

namespace TauCeti.ImplicitAtlas

universe u v

variable {A₁ A₂ : Type*}

/-- The indices at which a parameter `t ∈ ℝ^B`, for a finite `B ⊆ A₁ ⊕ A₂`, is positive have as
left part the indices at which the left part of `t` is positive. -/
theorem toLeft_positiveIndices {B : Finset (A₁ ⊕ A₂)} (t : B → ℝ) :
    (positiveIndices t).toLeft =
      positiveIndices ((Equiv.piFinsetSum (fun _ ↦ ℝ) B B.toLeft B.toRight) t).1 := by
  ext a
  simp only [mem_toLeft, mem_positiveIndices, Equiv.piFinsetSum_apply_fst]

/-- The indices at which a parameter `t ∈ ℝ^B`, for a finite `B ⊆ A₁ ⊕ A₂`, is positive have as
right part the indices at which the right part of `t` is positive. -/
theorem toRight_positiveIndices {B : Finset (A₁ ⊕ A₂)} (t : B → ℝ) :
    (positiveIndices t).toRight =
      positiveIndices ((Equiv.piFinsetSum (fun _ ↦ ℝ) B B.toLeft B.toRight) t).2 := by
  ext b
  simp only [mem_toRight, mem_positiveIndices, Equiv.piFinsetSum_apply_snd]

variable [DecidableEq A₁] [DecidableEq A₂]
  {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)] [∀ a, Finite (Γ₁ a)]
  {E₁ : A₁ → Type v} [∀ a, NormedAddCommGroup (E₁ a)] [∀ a, NormedSpace ℝ (E₁ a)]
  [∀ a, FiniteDimensional ℝ (E₁ a)] {ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a)}
  {T₁ : Finset A₁ → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I)}
  {X₁ : Type*} [TopologicalSpace X₁]
  {Γ₂ : A₂ → Type u} [∀ b, Group (Γ₂ b)] [∀ b, Finite (Γ₂ b)]
  {E₂ : A₂ → Type v} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
  [∀ b, FiniteDimensional ℝ (E₂ b)] {ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b)}
  {T₂ : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)}
  {X₂ : Type*} [TopologicalSpace X₂]

namespace Core

variable (𝒜₁ : ImplicitAtlas.Core Γ₁ E₁ ρ₁ T₁ act₁ X₁) (𝒜₂ : ImplicitAtlas.Core Γ₂ E₂ ρ₂ T₂ act₂ X₂)

/-- The regularity condition `ψ_SJ(x) ∈ X_S^reg` of the product atlas holds exactly when it holds
in both factors, for the left and right parts of `S`. -/
private theorem exists_footprintMap_mem_regLocus_prod_iff {S J : Finset (A₁ ⊕ A₂)}
    (x : T₁ J.toLeft × T₂ J.toRight) :
    (∃ (h : S ⊆ J) (hx : x ∈ kuranishiZeroSet (𝒜₁.prod 𝒜₂).kuranishi S J),
        (𝒜₁.prod 𝒜₂).footprintMap h ⟨x, hx⟩ ∈ (𝒜₁.prod 𝒜₂).regLocus S) ↔
      (∃ (h : S.toLeft ⊆ J.toLeft) (hx : x.1 ∈ kuranishiZeroSet 𝒜₁.kuranishi S.toLeft J.toLeft),
          𝒜₁.footprintMap h ⟨x.1, hx⟩ ∈ 𝒜₁.regLocus S.toLeft) ∧
        ∃ (h : S.toRight ⊆ J.toRight)
          (hx : x.2 ∈ kuranishiZeroSet 𝒜₂.kuranishi S.toRight J.toRight),
          𝒜₂.footprintMap h ⟨x.2, hx⟩ ∈ 𝒜₂.regLocus S.toRight := by
  constructor
  · rintro ⟨h, hx, hreg⟩
    rw [footprintMap_prod, regLocus_prod] at hreg
    have hx' := (𝒜₁.kuranishiZeroSet_prod 𝒜₂ S J).subset hx
    exact ⟨⟨toLeft_subset_toLeft h, hx'.1, hreg.1⟩, toRight_subset_toRight h, hx'.2, hreg.2⟩
  · rintro ⟨⟨h₁, hx₁, hreg₁⟩, h₂, hx₂, hreg₂⟩
    have h : S ⊆ J := by
      rintro (a | b) hα
      · exact mem_toLeft.1 (h₁ (mem_toLeft.2 hα))
      · exact mem_toRight.1 (h₂ (mem_toRight.2 hα))
    refine ⟨h, (𝒜₁.kuranishiZeroSet_prod 𝒜₂ S J).symm.subset ⟨hx₁, hx₂⟩, ?_⟩
    rw [footprintMap_prod, regLocus_prod]
    exact ⟨hreg₁, hreg₂⟩

/-- **Membership in a deformation space of a product atlas.** A point `(e, t, x)` of
`E_B × ℝ^B × X_J`, for finite `I`, `J ⊆ B` in `A₁ ⊕ A₂`, lies in `D_(I,J,B)` exactly when its left
part lies in `D¹_(I₁,J₁,B₁)` and its right part in `D²_(I₂,J₂,B₂)`. -/
theorem mem_deformationSpace_prod_iff {I J B : Finset (A₁ ⊕ A₂)} {hJB : J ⊆ B}
    {p : ((α : B) → Sum.elim E₁ E₂ α) × (B → ℝ) × (T₁ J.toLeft × T₂ J.toRight)} :
    p ∈ (𝒜₁.prod 𝒜₂).deformationSpace I hJB ↔
      (((Equiv.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight) p.1).1,
          ((Equiv.piFinsetSum (fun _ ↦ ℝ) B B.toLeft B.toRight) p.2.1).1, p.2.2.1) ∈
        𝒜₁.deformationSpace I.toLeft (toLeft_subset_toLeft hJB) ∧
      (((Equiv.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight) p.1).2,
          ((Equiv.piFinsetSum (fun _ ↦ ℝ) B B.toLeft B.toRight) p.2.1).2, p.2.2.2) ∈
        𝒜₂.deformationSpace I.toRight (toRight_subset_toRight hJB) := by
  refine mem_deformationSpace.trans (Iff.trans ?_
    (and_congr mem_deformationSpace.symm mem_deformationSpace.symm))
  rw [exists_footprintMap_mem_regLocus_prod_iff, toLeft_positiveIndices, toRight_positiveIndices]
  constructor
  · rintro ⟨ht, htI, hs, hreg₁, hreg₂⟩
    refine ⟨⟨fun a ↦ ht _, fun a ha ↦ htI _ (by simpa using ha), fun a ↦ ?_, hreg₁⟩,
      fun b ↦ ht _, fun b hb ↦ htI _ (by simpa using hb), fun b ↦ ?_, hreg₂⟩
    · have h := hs ⟨.inl a, mem_toLeft.1 a.property⟩
      rw [kuranishi_prod, prodKuranishi_inl] at h
      exact h
    · have h := hs ⟨.inr b, mem_toRight.1 b.property⟩
      rw [kuranishi_prod, prodKuranishi_inr] at h
      exact h
  · rintro ⟨⟨ht₁, htI₁, hs₁, hreg₁⟩, ht₂, htI₂, hs₂, hreg₂⟩
    refine ⟨?_, ?_, ?_, hreg₁, hreg₂⟩
    · rintro ⟨a | b, h⟩
      exacts [ht₁ ⟨a, mem_toLeft.2 h⟩, ht₂ ⟨b, mem_toRight.2 h⟩]
    · rintro ⟨a | b, h⟩ hI
      exacts [htI₁ ⟨a, mem_toLeft.2 h⟩ (by simpa using hI),
        htI₂ ⟨b, mem_toRight.2 h⟩ (by simpa using hI)]
    · rintro ⟨a | b, h⟩
      · rw [kuranishi_prod, prodKuranishi_inl]
        exact hs₁ ⟨a, mem_toLeft.2 h⟩
      · rw [kuranishi_prod, prodKuranishi_inr]
        exact hs₂ ⟨b, mem_toRight.2 h⟩

/-- The coordinates `E_B × ℝ^B × X_J` of the deformation spaces of a product atlas, split into
their left parts `E₁_(B₁) × ℝ^(B₁) × X₁_(J₁)` and their right parts `E₂_(B₂) × ℝ^(B₂) × X₂_(J₂)`. -/
private def coordProdHomeomorph (B J : Finset (A₁ ⊕ A₂)) :
    ((α : B) → Sum.elim E₁ E₂ α) × (B → ℝ) × (T₁ J.toLeft × T₂ J.toRight) ≃ₜ
      (((a : B.toLeft) → E₁ a) × (B.toLeft → ℝ) × T₁ J.toLeft) ×
        (((b : B.toRight) → E₂ b) × (B.toRight → ℝ) × T₂ J.toRight) :=
  -- `E × (ℝ × (T₁ × T₂))` to `(E₁ × E₂) × ((ℝ₁ × ℝ₂) × (T₁ × T₂))` to
  -- `(E₁ × E₂) × ((ℝ₁ × T₁) × (ℝ₂ × T₂))` to `(E₁ × (ℝ₁ × T₁)) × (E₂ × (ℝ₂ × T₂))`.
  ((Homeomorph.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight).prodCongr
      ((Homeomorph.piFinsetSum (fun _ ↦ ℝ) B B.toLeft B.toRight).prodCongr
        (Homeomorph.refl _))).trans <|
    ((Homeomorph.refl _).prodCongr (Homeomorph.prodProdProdComm _ _ _ _)).trans
      (Homeomorph.prodProdProdComm _ _ _ _)

section CoordProd

omit [DecidableEq A₁] [DecidableEq A₂] [∀ a, NormedSpace ℝ (E₁ a)] [∀ a, FiniteDimensional ℝ (E₁ a)]
  [∀ I, T2Space (T₁ I)] [∀ b, NormedSpace ℝ (E₂ b)] [∀ b, FiniteDimensional ℝ (E₂ b)]
  [∀ I, T2Space (T₂ I)]

/-- `coordProdHomeomorph` splits the obstruction coordinates and the parameters by
`Equiv.piFinsetSum`. -/
private theorem coordProdHomeomorph_apply (B J : Finset (A₁ ⊕ A₂))
    (p : ((α : B) → Sum.elim E₁ E₂ α) × (B → ℝ) × (T₁ J.toLeft × T₂ J.toRight)) :
    coordProdHomeomorph B J p =
      ((((Equiv.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight) p.1).1,
          ((Equiv.piFinsetSum (fun _ ↦ ℝ) B B.toLeft B.toRight) p.2.1).1, p.2.2.1),
        (((Equiv.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight) p.1).2,
          ((Equiv.piFinsetSum (fun _ ↦ ℝ) B B.toLeft B.toRight) p.2.1).2, p.2.2.2)) := by
  simp only [coordProdHomeomorph, Homeomorph.trans_apply, Homeomorph.coe_prodCongr,
    Homeomorph.coe_piFinsetSum, Homeomorph.refl_apply]
  -- `Homeomorph.prodProdProdComm` rearranges the factors by definition.
  rfl

/-- The inverse of `coordProdHomeomorph` glues the obstruction coordinates and the parameters by
the inverse of `Equiv.piFinsetSum`. -/
private theorem coordProdHomeomorph_symm_apply (B J : Finset (A₁ ⊕ A₂))
    (q : (((a : B.toLeft) → E₁ a) × (B.toLeft → ℝ) × T₁ J.toLeft) ×
      (((b : B.toRight) → E₂ b) × (B.toRight → ℝ) × T₂ J.toRight)) :
    (coordProdHomeomorph B J).symm q =
      ((Equiv.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight).symm (q.1.1, q.2.1),
        (Equiv.piFinsetSum (fun _ ↦ ℝ) B B.toLeft B.toRight).symm (q.1.2.1, q.2.2.1),
        q.1.2.2, q.2.2.2) := by
  simp only [coordProdHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.prodCongr_symm,
    Homeomorph.coe_prodCongr, Homeomorph.coe_piFinsetSum_symm, Homeomorph.refl_symm,
    Homeomorph.refl_apply]
  -- `Homeomorph.prodProdProdComm` rearranges the factors by definition.
  rfl

end CoordProd

/-- **The deformation spaces of a product atlas are products** (Pardon, Definitions 4.2.1 and
6.3.1): for finite `I`, `J ⊆ B` in `A₁ ⊕ A₂`, splitting a point `(e, t, x)` into its left and
right parts is a homeomorphism `D_(I,J,B) ≃ D¹_(I₁,J₁,B₁) × D²_(I₂,J₂,B₂)` onto the product of
the deformation spaces of the factors at the left parts `I₁`, `J₁`, `B₁` and the right parts `I₂`,
`J₂`, `B₂`. -/
def deformationSpaceProdHomeomorph (I : Finset (A₁ ⊕ A₂)) {J B : Finset (A₁ ⊕ A₂)}
    (hJB : J ⊆ B) :
    (𝒜₁.prod 𝒜₂).deformationSpace I hJB ≃ₜ
      𝒜₁.deformationSpace I.toLeft (toLeft_subset_toLeft hJB) ×
        𝒜₂.deformationSpace I.toRight (toRight_subset_toRight hJB) :=
  ((coordProdHomeomorph B J).subtype fun p ↦ (𝒜₁.mem_deformationSpace_prod_iff 𝒜₂).trans
    (Iff.of_eq (congrArg (· ∈ _ ×ˢ _) (coordProdHomeomorph_apply B J p))).symm).trans
    (Homeomorph.Set.prod _ _)

variable {𝒜₁ 𝒜₂}

section Homeomorph

variable {I J B : Finset (A₁ ⊕ A₂)} {hJB : J ⊆ B}

/-- The left part of a point of a deformation space of a product atlas: the left parts of its
obstruction coordinates and of its parameters, and the first coordinate of its point of
`X₁_(J₁) × X₂_(J₂)`. -/
@[simp]
theorem val_deformationSpaceProdHomeomorph_apply_fst (p : (𝒜₁.prod 𝒜₂).deformationSpace I hJB) :
    ((𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB p).1 :
        ((a : B.toLeft) → E₁ a) × (B.toLeft → ℝ) × T₁ J.toLeft) =
      (((Equiv.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight) p.val.1).1,
        ((Equiv.piFinsetSum (fun _ ↦ ℝ) B B.toLeft B.toRight) p.val.2.1).1, p.val.2.2.1) :=
  congrArg Prod.fst (coordProdHomeomorph_apply B J p.val)

/-- The right part of a point of a deformation space of a product atlas: the right parts of its
obstruction coordinates and of its parameters, and the second coordinate of its point of
`X₁_(J₁) × X₂_(J₂)`. -/
@[simp]
theorem val_deformationSpaceProdHomeomorph_apply_snd (p : (𝒜₁.prod 𝒜₂).deformationSpace I hJB) :
    ((𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB p).2 :
        ((b : B.toRight) → E₂ b) × (B.toRight → ℝ) × T₂ J.toRight) =
      (((Equiv.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight) p.val.1).2,
        ((Equiv.piFinsetSum (fun _ ↦ ℝ) B B.toLeft B.toRight) p.val.2.1).2, p.val.2.2.2) :=
  congrArg Prod.snd (coordProdHomeomorph_apply B J p.val)

/-- The inverse of `TauCeti.ImplicitAtlas.Core.deformationSpaceProdHomeomorph` glues the
obstruction coordinates and the parameters of the two parts and pairs their points of `X₁_(J₁)`
and `X₂_(J₂)`. -/
@[simp]
theorem val_deformationSpaceProdHomeomorph_symm_apply
    (q : 𝒜₁.deformationSpace I.toLeft (toLeft_subset_toLeft hJB) ×
      𝒜₂.deformationSpace I.toRight (toRight_subset_toRight hJB)) :
    ((𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB).symm q).val =
      ((Equiv.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight).symm (q.1.val.1, q.2.val.1),
        (Equiv.piFinsetSum (fun _ ↦ ℝ) B B.toLeft B.toRight).symm (q.1.val.2.1, q.2.val.2.1),
        q.1.val.2.2, q.2.val.2.2) :=
  coordProdHomeomorph_symm_apply B J (q.1.val, q.2.val)

/-- **The splitting of a deformation space of a product atlas is equivariant**: under
`Γ_B = Γ₁_(B₁) × Γ₂_(B₂)` (`Equiv.piFinsetSum`), the element of `Γ_B` glued from `g₁ ∈ Γ₁_(B₁)`
and `g₂ ∈ Γ₂_(B₂)` acts on `D_(I,J,B)` as `g₁` acts on `D¹_(I₁,J₁,B₁)` and `g₂` on
`D²_(I₂,J₂,B₂)`. -/
theorem deformationSpaceProdHomeomorph_deformationAction (g₁ : (a : B.toLeft) → Γ₁ a)
    (g₂ : (b : B.toRight) → Γ₂ b) (p : (𝒜₁.prod 𝒜₂).deformationSpace I hJB) :
    𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB ((𝒜₁.prod 𝒜₂).deformationAction I hJB
        ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) B B.toLeft B.toRight).symm (g₁, g₂)) p) =
      (𝒜₁.deformationAction I.toLeft (toLeft_subset_toLeft hJB) g₁
          (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB p).1,
        𝒜₂.deformationAction I.toRight (toRight_subset_toRight hJB) g₂
          (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB p).2) := by
  -- On each part, the obstruction coordinates are acted on through `sumElimRep`, which is the
  -- representation of the factor, and the thickening coordinate through `prodAct`, whose
  -- restriction to `J` commutes with splitting (`Equiv.piFinsetSum_restrict₂`).
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
  simp only [val_deformationSpaceProdHomeomorph_apply_fst,
    val_deformationSpaceProdHomeomorph_apply_snd, val_deformationAction_apply, prodAct_apply,
    Equiv.piFinsetSum_restrict₂, Equiv.apply_symm_apply] <;>
  refine Prod.ext (funext fun c ↦ ?_) rfl
  · exact congrArg (fun r : Representation ℝ (Γ₁ c) (E₁ c) ↦ r (g₁ c) _) (sumElimRep_inl ρ₁ ρ₂ c)
  · exact congrArg (fun r : Representation ℝ (Γ₂ c) (E₂ c) ↦ r (g₂ c) _) (sumElimRep_inr ρ₁ ρ₂ c)

/-- **The supports of a product atlas are products**: for `K₁ ⊆ X₁` and `K₂ ⊆ X₂`, a point of
`D_(I,J,B)` lies in the support `Z_(K₁ × K₂)` exactly when its left part lies in the support
`Z_(K₁) ⊆ D¹_(I₁,J₁,B₁)` and its right part in `Z_(K₂) ⊆ D²_(I₂,J₂,B₂)`. -/
theorem mem_deformationSupport_prod_iff {K₁ : Set X₁} {K₂ : Set X₂}
    {p : (𝒜₁.prod 𝒜₂).deformationSpace I hJB} :
    p ∈ (𝒜₁.prod 𝒜₂).deformationSupport I hJB (K₁ ×ˢ K₂) ↔
      (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB p).1 ∈
          𝒜₁.deformationSupport I.toLeft (toLeft_subset_toLeft hJB) K₁ ∧
        (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB p).2 ∈
          𝒜₂.deformationSupport I.toRight (toRight_subset_toRight hJB) K₂ := by
  simp only [mem_deformationSupport, val_deformationSpaceProdHomeomorph_apply_fst,
    val_deformationSpaceProdHomeomorph_apply_snd]
  -- The obstruction coordinate vanishes exactly when both of its parts do.
  have he : p.val.1 = 0 ↔
      ((Equiv.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight) p.val.1).1 = 0 ∧
        ((Equiv.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight) p.val.1).2 = 0 := by
    rw [← map_eq_zero_iff (AddEquiv.piFinsetSum (Sum.elim E₁ E₂) B B.toLeft B.toRight)
      (EquivLike.injective _), AddEquiv.coe_piFinsetSum, Prod.ext_iff, Prod.fst_zero,
      Prod.snd_zero]
  rw [he]
  constructor
  · rintro ⟨⟨he₁, he₂⟩, hx, hK⟩
    rw [footprintMap_prod, baseHomeomorph_prod] at hK
    have hx' := (𝒜₁.kuranishiZeroSet_prod 𝒜₂ ∅ J).subset hx
    exact ⟨⟨he₁, hx'.1, hK.1⟩, he₂, hx'.2, hK.2⟩
  · rintro ⟨⟨he₁, hx₁, hK₁⟩, he₂, hx₂, hK₂⟩
    refine ⟨⟨he₁, he₂⟩, (𝒜₁.kuranishiZeroSet_prod 𝒜₂ ∅ J).symm.subset ⟨hx₁, hx₂⟩, ?_⟩
    rw [footprintMap_prod, baseHomeomorph_prod]
    exact ⟨hK₁, hK₂⟩

/-- **The comparison maps of a product atlas are products**: for `I ⊆ I'`, `I ⊆ J'` and
`J' ⊆ J ⊆ B ⊆ B'`, the comparison map `D_(I,J,B) × E_(B' \ B) → D_(I',J',B')`
(`TauCeti.ImplicitAtlas.Core.deformationMap`) applied to the new obstruction coordinates glued
from `e₁ ∈ E₁_(B'₁ \ B₁)` and `e₂ ∈ E₂_(B'₂ \ B₂)` is the pair of the comparison maps of the
factors applied to `e₁` and to `e₂`. -/
theorem deformationSpaceProdHomeomorph_deformationMap {I I' J J' B B' : Finset (A₁ ⊕ A₂)}
    {hII' : I ⊆ I'} {hIJ' : I ⊆ J'} {hJ'J : J' ⊆ J} {hJB : J ⊆ B} {hBB' : B ⊆ B'}
    (p : (𝒜₁.prod 𝒜₂).deformationSpace I hJB) (e₁ : (a : ↥(B'.toLeft \ B.toLeft)) → E₁ a)
    (e₂ : (b : ↥(B'.toRight \ B.toRight)) → E₂ b) :
    𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I' (hJ'J.trans (hJB.trans hBB'))
        ((𝒜₁.prod 𝒜₂).deformationMap hII' hIJ' hJ'J hJB hBB' p
          ((Equiv.piFinsetSum (Sum.elim E₁ E₂) (B' \ B) (B'.toLeft \ B.toLeft)
            (B'.toRight \ B.toRight)).symm (e₁, e₂))) =
      (𝒜₁.deformationMap (toLeft_subset_toLeft hII') (toLeft_subset_toLeft hIJ')
          (toLeft_subset_toLeft hJ'J) (toLeft_subset_toLeft hJB) (toLeft_subset_toLeft hBB')
          (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB p).1 e₁,
        𝒜₂.deformationMap (toRight_subset_toRight hII') (toRight_subset_toRight hIJ')
          (toRight_subset_toRight hJ'J) (toRight_subset_toRight hJB) (toRight_subset_toRight hBB')
          (𝒜₁.deformationSpaceProdHomeomorph 𝒜₂ I hJB p).2 e₂) := by
  refine Prod.ext (Subtype.ext (Prod.ext (funext fun a ↦ ?_) (Prod.ext (funext fun a ↦ ?_) ?_)))
    (Subtype.ext (Prod.ext (funext fun b ↦ ?_) (Prod.ext (funext fun b ↦ ?_) ?_)))
  · by_cases ha : a.val ∈ B.toLeft
    · simp only [val_deformationSpaceProdHomeomorph_apply_fst, Equiv.piFinsetSum_apply_fst,
        val_deformationMap_fst_of_mem _ _ ⟨_, _⟩ (mem_toLeft.1 ha),
        val_deformationMap_fst_of_mem _ _ _ ha]
      -- Both sides are the same obstruction coordinate, read in `E₁ a` and in
      -- `Sum.elim E₁ E₂ (.inl a)`, which agree by definition.
      rfl
    · simp only [val_deformationSpaceProdHomeomorph_apply_fst, Equiv.piFinsetSum_apply_fst,
        val_deformationMap_fst_of_notMem _ _ ⟨_, _⟩ (mt mem_toLeft.2 ha),
        val_deformationMap_fst_of_notMem _ _ _ ha, Equiv.piFinsetSum_symm_apply_inl]
  · by_cases ha : a.val ∈ B.toLeft
    · simp only [val_deformationSpaceProdHomeomorph_apply_fst, Equiv.piFinsetSum_apply_fst,
        val_deformationMap_snd_fst_of_mem _ _ ⟨_, _⟩ (mem_toLeft.1 ha),
        val_deformationMap_snd_fst_of_mem _ _ _ ha]
    · simp only [val_deformationSpaceProdHomeomorph_apply_fst, Equiv.piFinsetSum_apply_fst,
        val_deformationMap_snd_fst_of_notMem _ _ ⟨_, _⟩ (mt mem_toLeft.2 ha),
        val_deformationMap_snd_fst_of_notMem _ _ _ ha]
  · simp only [val_deformationSpaceProdHomeomorph_apply_fst, val_deformationMap_snd_snd,
      footprintMap_prod]
  · by_cases hb : b.val ∈ B.toRight
    · simp only [val_deformationSpaceProdHomeomorph_apply_snd, Equiv.piFinsetSum_apply_snd,
        val_deformationMap_fst_of_mem _ _ ⟨_, _⟩ (mem_toRight.1 hb),
        val_deformationMap_fst_of_mem _ _ _ hb]
      -- Both sides are the same obstruction coordinate, read in `E₂ b` and in
      -- `Sum.elim E₁ E₂ (.inr b)`, which agree by definition.
      rfl
    · simp only [val_deformationSpaceProdHomeomorph_apply_snd, Equiv.piFinsetSum_apply_snd,
        val_deformationMap_fst_of_notMem _ _ ⟨_, _⟩ (mt mem_toRight.2 hb),
        val_deformationMap_fst_of_notMem _ _ _ hb, Equiv.piFinsetSum_symm_apply_inr]
  · by_cases hb : b.val ∈ B.toRight
    · simp only [val_deformationSpaceProdHomeomorph_apply_snd, Equiv.piFinsetSum_apply_snd,
        val_deformationMap_snd_fst_of_mem _ _ ⟨_, _⟩ (mem_toRight.1 hb),
        val_deformationMap_snd_fst_of_mem _ _ _ hb]
    · simp only [val_deformationSpaceProdHomeomorph_apply_snd, Equiv.piFinsetSum_apply_snd,
        val_deformationMap_snd_fst_of_notMem _ _ ⟨_, _⟩ (mt mem_toRight.2 hb),
        val_deformationMap_snd_fst_of_notMem _ _ _ hb]
  · simp only [val_deformationSpaceProdHomeomorph_apply_snd, val_deformationMap_snd_snd,
      footprintMap_prod]

end Homeomorph

end Core

end TauCeti.ImplicitAtlas
