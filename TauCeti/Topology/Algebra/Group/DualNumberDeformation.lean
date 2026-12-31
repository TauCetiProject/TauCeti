/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.TrivSqZeroExt
public import TauCeti.Algebra.DualNumber.Character
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Submodule
public import TauCeti.Topology.Algebra.Group.SmoothCharacter

/-!
# Continuous and smooth first-order deformations of characters

Let `G` be a topological monoid, `R` a topological commutative ring, and give the dual numbers
`R[ε]` the product topology and their units the topology of `Units`. For a character
`δ : G →* Rˣ` and an additive character `ψ : G → R`, this file compares the first-order deformation
`δ (1 + ε ψ)` (`MonoidHom.dualNumberDeformation`) with the pair `(δ, ψ)`:

* `δ (1 + ε ψ)` is continuous exactly when `δ` and `ψ` are
  (`MonoidHom.continuous_dualNumberDeformation_iff`);
* it is locally constant exactly when `δ` and `ψ` are
  (`MonoidHom.isLocallyConstant_dualNumberDeformation_iff`), so for a topological group it is
  smooth exactly when `δ` is smooth and `ψ` is locally constant
  (`MonoidHom.isSmoothCharacter_dualNumberDeformation_iff`).

Consequently the continuous first-order deformations of a continuous character `δ` are
parametrized by the continuous additive characters `Hom(G, R)`
(`MonoidHom.continuousDualNumberDeformationEquiv`). For a `p`-adic field `K` and `G = Kˣ` or the
diagonal torus `T(K)`, these are the spaces `Hom(Kˣ, E)` and `Hom(T(K), E)` of
`TauCeti.continuousAddHom`: the tangent spaces of the deformation problems of characters.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025), §2.3.1, (2.11), and §3.2.2.
-/

public section

noncomputable section

open TrivSqZeroExt TauCeti

namespace MonoidHom

variable {G R : Type*} [Monoid G] [TopologicalSpace G] [CommRing R]

/-- **Local constancy of first-order deformations.** `δ (1 + ε ψ)` is locally constant exactly
when both `δ` and `ψ` are. -/
theorem isLocallyConstant_dualNumberDeformation_iff {δ : G →* Rˣ} {ψ : Additive G →+ R} :
    IsLocallyConstant (δ.dualNumberDeformation ψ) ↔ IsLocallyConstant δ ∧ IsLocallyConstant ψ := by
  -- `δ (1 + ε ψ)` is the pair `(δ, ψ)` followed by the bijection `(a, b) ↦ a (1 + ε b)`.
  have h : ⇑(δ.dualNumberDeformation ψ) = (dualNumberUnitsMulEquiv R).symm ∘
      fun g ↦ (δ g, Multiplicative.ofAdd (ψ (Additive.ofMul g))) := by
    ext1 g
    rw [Function.comp_apply, MulEquiv.eq_symm_apply,
      dualNumberUnitsMulEquiv_dualNumberDeformation_apply]
  rw [h]
  constructor
  · intro hc
    have hp := hc.desc _ _ (dualNumberUnitsMulEquiv R).symm.injective
    refine ⟨hp.comp Prod.fst, ?_⟩
    exact (hp.comp fun x ↦ x.2.toAdd).comp Additive.toMul
  · rintro ⟨hδ, hψ⟩
    exact (hδ.prodMk ((hψ.comp Additive.ofMul).comp Multiplicative.ofAdd)).comp _

/-- **Smoothness of first-order deformations.** A deformation `δ (1 + ε ψ)` of a character of a
topological group is smooth exactly when `δ` is smooth and `ψ` is locally constant. -/
theorem isSmoothCharacter_dualNumberDeformation_iff {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {δ : G →* Rˣ} {ψ : Additive G →+ R} :
    IsSmoothCharacter (δ.dualNumberDeformation ψ) ↔ IsSmoothCharacter δ ∧ IsLocallyConstant ψ := by
  rw [isSmoothCharacter_iff_isLocallyConstant, isSmoothCharacter_iff_isLocallyConstant,
    isLocallyConstant_dualNumberDeformation_iff]

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- **Continuity of first-order deformations.** `δ (1 + ε ψ)` is continuous exactly when both the
character `δ` and the additive character `ψ` are. -/
theorem continuous_dualNumberDeformation_iff {δ : G →* Rˣ}
    {ψ : Additive G →+ R} :
    Continuous (δ.dualNumberDeformation ψ) ↔ Continuous δ ∧ Continuous ψ := by
  constructor
  · intro h
    have hδ : Continuous δ := by
      rw [← unitsMap_fstHom_comp_dualNumberDeformation δ ψ]
      exact (Continuous.units_map _ TrivSqZeroExt.continuous_fst).comp h
    refine ⟨hδ, ?_⟩
    -- Recover `ψ` as `δ⁻¹` times the `ε`-part of the deformation.
    have hψ : ⇑ψ = fun x ↦
        ((δ x.toMul)⁻¹ : Rˣ) * (δ.dualNumberDeformation ψ x.toMul : DualNumber R).snd := by
      ext x
      simp
    rw [hψ]
    exact ((Units.continuous_coe_inv.comp hδ).mul
      (TrivSqZeroExt.continuous_snd.comp (Units.continuous_val.comp h))).comp continuous_toMul
  · rintro ⟨hδ, hψ⟩
    have hψ' : Continuous fun g : G ↦ ψ (Additive.ofMul g) := hψ.comp continuous_ofMul
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · have : Units.val ∘ δ.dualNumberDeformation ψ = fun g ↦
          TrivSqZeroExt.inl (δ g : R) * (1 + TrivSqZeroExt.inr (ψ (Additive.ofMul g))) := by
        ext g <;> simp
      rw [this]
      exact (TrivSqZeroExt.continuous_inl.comp (Units.continuous_val.comp hδ)).mul
        (continuous_const.add (TrivSqZeroExt.continuous_inr.comp hψ'))
    · have : (fun g ↦ ((δ.dualNumberDeformation ψ g)⁻¹ : (DualNumber R)ˣ).val) =
          fun g ↦ TrivSqZeroExt.inl ((δ g)⁻¹ : Rˣ).val *
            (1 - TrivSqZeroExt.inr (ψ (Additive.ofMul g))) := by
        ext g
        · simp [dualNumberDeformation_apply, algebraMap_eq_inl]
        · simp [dualNumberDeformation_apply, algebraMap_eq_inl, mul_comm]
      rw [this]
      exact (TrivSqZeroExt.continuous_inl.comp (Units.continuous_coe_inv.comp hδ)).mul
        (continuous_const.sub (TrivSqZeroExt.continuous_inr.comp hψ'))

/-- **The continuous first-order deformations of a continuous character `δ` are parametrized by the
continuous additive characters**: `ψ ↦ δ (1 + ε ψ)` is a bijection from `Hom(G, R)` onto the
continuous characters `G →* R[ε]ˣ` reducing to `δ` modulo `ε`. -/
def continuousDualNumberDeformationEquiv {δ : G →* Rˣ} (hδ : Continuous δ) :
    continuousAddHom (Additive G) R R ≃
      {δ' : G →* (DualNumber R)ˣ //
        Continuous δ' ∧ (Units.map (fstHom R R R : DualNumber R →* R)).comp δ' = δ} where
  toFun ψ := ⟨δ.dualNumberDeformation ψ,
    continuous_dualNumberDeformation_iff.2 ⟨hδ, mem_continuousAddHom.1 ψ.property⟩,
    unitsMap_fstHom_comp_dualNumberDeformation δ ψ⟩
  invFun δ' := ⟨δ.dualNumberDeformationEquiv.symm ⟨δ'.val, δ'.property.right⟩,
    mem_continuousAddHom.2 (continuous_dualNumberDeformation_iff.1 (by
      rw [dualNumberDeformation_dualNumberDeformationEquiv_symm_apply]
      exact δ'.property.left)).2⟩
  left_inv ψ := Subtype.ext <| (Equiv.symm_apply_eq _).2 <|
    Subtype.ext (coe_dualNumberDeformationEquiv_apply δ ψ).symm
  right_inv δ' := Subtype.ext (by simp)

@[simp]
theorem coe_continuousDualNumberDeformationEquiv_apply {δ : G →* Rˣ}
    (hδ : Continuous δ) (ψ : continuousAddHom (Additive G) R R) :
    (continuousDualNumberDeformationEquiv hδ ψ : G →* (DualNumber R)ˣ) =
      δ.dualNumberDeformation ψ :=
  (rfl)

end MonoidHom
