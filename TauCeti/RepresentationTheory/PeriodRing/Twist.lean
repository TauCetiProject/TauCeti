/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.WeightSpace
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.RepresentationTheory.PeriodRing.ScalarCharacter

/-!
# Twists of period invariants and admissibility by scalar characters

Twisting by a character `χ : Γ →* Fˣ` scales the diagonal period action at `g` by `χ g`.
The χ-weight space is therefore the space of period invariants of the twist by `χ⁻¹`.
Neither identity requires a period unit.

If `χ : G → F` admits a period unit `u ∈ Bˣ` (`g • u = χ(g) · u`, e.g. Fontaine's cyclotomic
period `t ∈ B_crisˣ`) and `σ g v = χ g • ρ g v`, multiplication by `u⁻¹` intertwines the diagonal
actions on `B ⊗[F] V`, induces `D_B(ρ) ≃ₗ[E] D_B(σ)` (`periodInvariantsTwist`), and preserves
bijectivity of Fontaine's comparison map. Scalar-character representations with a period unit
(including integer powers `χ ^ c`) are `B`-admissible for every regular period ring.

## Main definitions and results

* `Representation.periodAction_charTwist`,
  `Representation.weightSpace_periodRepresentation_eq_periodInvariants_charTwist_inv`
* `Representation.periodAction_smul_of_twist`, `Representation.periodAction_smul_inv_of_twist`,
  `Representation.periodInvariantsTwist`, `Representation.coe_periodInvariantsTwist`,
  `Representation.coe_periodInvariantsTwist_symm`
* `Representation.periodComparison_lTensor_periodInvariantsTwist`,
  `Representation.periodComparison_bijective_iff_of_twist`,
  `Representation.periodComparison_bijective_iff_of_zpow_twist`,
  `Representation.periodComparison_surjective_of_smul`,
  `Representation.periodComparison_bijective_of_smul`,
  `Representation.periodComparison_bijective_of_zpow_smul`

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5;
  J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, Chapter 2.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Basic.lean` (`New.Period.IsAdmissible.tate_twist`,
  `New.Period.isAdmissible_of_cyclotomicGp_zpow`).
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

section CommSemiring

variable {F Γ V : Type*} [CommSemiring F] [Monoid Γ] [AddCommMonoid V] [Module F V]
  (C : Type*) [CommSemiring C] [Algebra F C] [MulSemiringAction Γ C] [SMulCommClass Γ F C]
  (χ : Γ →* Fˣ)

/-- Twisting the representation scales the diagonal period action by the character. -/
@[simp]
theorem periodAction_charTwist (ρ : Representation F Γ V) (g : Γ) (x : C ⊗[F] V) :
    (ρ.charTwist χ).periodAction C g x = (χ g : F) • ρ.periodAction C g x := by
  rw [periodAction_apply, periodAction_apply, charTwist_apply, TensorProduct.map_smul_right,
    LinearMap.smul_apply]

/-- The character space of the diagonal period action consists of the periods fixed
after twisting the original representation by the inverse character. -/
theorem weightSpace_periodRepresentation_eq_periodInvariants_charTwist_inv
    (ρ : Representation F Γ V) :
    (ρ.periodRepresentation C).weightSpace ((Units.coeHom F).comp χ) =
      (ρ.charTwist χ⁻¹).periodInvariants C F := by
  rw [weightSpace_coe_eq_weightSpace_charTwist_inv]
  ext x
  simp only [mem_weightSpace, mem_periodInvariants_iff, charTwist_apply_apply,
    periodRepresentation_apply, periodAction_charTwist, one_apply, one_smul]

end CommSemiring

variable {F G B V : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]

/-- Multiplication by `u` intertwines `σ.periodAction B g` with `ρ.periodAction B g`. -/
theorem periodAction_smul_of_twist (ρ σ : Representation F G V) {χ : G → F} {u : B}
    (hu : ∀ g : G, g • u = algebraMap F B (χ g) * u)
    (hσ : ∀ (g : G) (v : V), σ g v = χ g • ρ g v) (g : G) (x : B ⊗[F] V) :
    ρ.periodAction B g (u • x) = u • σ.periodAction B g x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [smul_tmul', periodAction_tmul, smul_mul', hu g, hσ g v, tmul_smul,
      ← algebraMap_smul B (χ g), smul_eq_mul]; rw [mul_left_comm u, mul_assoc]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

/-- Multiplication by `u⁻¹` intertwines `ρ.periodAction B g` with `σ.periodAction B g`. -/
theorem periodAction_smul_inv_of_twist (ρ σ : Representation F G V) {χ : G → F} {u : Bˣ}
    (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g) * u)
    (hσ : ∀ (g : G) (v : V), σ g v = χ g • ρ g v) (g : G) (x : B ⊗[F] V) :
    σ.periodAction B g ((u⁻¹ : Bˣ) • x) = (u⁻¹ : Bˣ) • ρ.periodAction B g x := by
  have h := periodAction_smul_of_twist ρ σ hu hσ g ((u⁻¹ : Bˣ) • x)
  rw [← Units.smul_def, smul_inv_smul] at h
  rw [← inv_smul_smul u (σ.periodAction B g _), Units.smul_def u, ← h]

section Invariants
variable (B) (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B]
  [SMulCommClass G E B]
section TwistEquiv
variable (ρ σ : Representation F G V) {χ : G → F} {u : Bˣ}
  (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g) * u)
  (hσ : ∀ (g : G) (v : V), σ g v = χ g • ρ g v)

/-- Multiplication by `u⁻¹` gives an `E`-linear equivalence `D_B(ρ) ≃ₗ[E] D_B(σ)`. -/
def periodInvariantsTwist : ρ.periodInvariants B E ≃ₗ[E] σ.periodInvariants B E where
  toFun x := ⟨(u⁻¹ : Bˣ) • (x : B ⊗[F] V), σ.mem_periodInvariants_iff.mpr fun g ↦ by
    rw [periodAction_smul_inv_of_twist ρ σ hu hσ, ρ.mem_periodInvariants_iff.mp x.property g]⟩
  invFun y := ⟨(u : Bˣ) • (y : B ⊗[F] V), ρ.mem_periodInvariants_iff.mpr fun g ↦ by
    rw [Units.smul_def, periodAction_smul_of_twist ρ σ hu hσ,
      σ.mem_periodInvariants_iff.mp y.property g]⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' e _ := Subtype.ext (by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, ← algebraMap_smul B e,
      Units.smul_def, smul_smul]; rw [mul_comm (u⁻¹ : Bˣ).val])
  left_inv x := Subtype.ext (smul_inv_smul u (x : B ⊗[F] V))
  right_inv y := Subtype.ext (inv_smul_smul u (y : B ⊗[F] V))

variable {B E}

@[simp] theorem coe_periodInvariantsTwist (x : ρ.periodInvariants B E) :
    (periodInvariantsTwist B E ρ σ hu hσ x : B ⊗[F] V) = (u⁻¹ : Bˣ) • (x : B ⊗[F] V) := by rfl

@[simp] theorem coe_periodInvariantsTwist_symm (y : σ.periodInvariants B E) :
    ((periodInvariantsTwist B E ρ σ hu hσ).symm y : B ⊗[F] V) = (u : Bˣ) • (y : B ⊗[F] V) := by rfl

/-- `periodInvariantsTwist` intertwines the comparison maps of `ρ` and `σ`. -/
theorem periodComparison_lTensor_periodInvariantsTwist (z : B ⊗[E] ρ.periodInvariants B E) :
    σ.periodComparison B E ((periodInvariantsTwist B E ρ σ hu hσ).toLinearMap.lTensor B z) =
      (u⁻¹ : Bˣ) • ρ.periodComparison B E z := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, periodComparison_tmul,
      coe_periodInvariantsTwist, Units.smul_def, smul_smul]; rw [mul_comm b]
  | add x y hx hy => simp [map_add, smul_add, hx, hy]

end TwistEquiv
variable {B E}

/-- Twisting by a character with a period unit preserves bijectivity of the comparison map. -/
theorem periodComparison_bijective_iff_of_twist (ρ σ : Representation F G V) {χ : G → F} {u : Bˣ}
    (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g) * u)
    (hσ : ∀ (g : G) (v : V), σ g v = χ g • ρ g v) :
    Function.Bijective (σ.periodComparison B E) ↔ Function.Bijective (ρ.periodComparison B E) := by
  let e := LinearEquiv.lTensor B (periodInvariantsTwist B E ρ σ hu hσ)
  have hcomp : σ.periodComparison B E ∘ e =
      (MulAction.toPerm (u⁻¹ : Bˣ)) ∘ ρ.periodComparison B E :=
    funext fun z ↦ by
      dsimp only [e, Function.comp_apply]
      rw [MulAction.toPerm_apply, ← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_lTensor]
      exact periodComparison_lTensor_periodInvariantsTwist ρ σ hu hσ z
  rw [← Function.Bijective.of_comp_iff _ e.bijective, hcomp,
    Function.Bijective.of_comp_iff' (MulAction.toPerm (u⁻¹ : Bˣ)).bijective]

/-- Twisting by `χ ^ c` preserves bijectivity of Fontaine's comparison map. -/
theorem periodComparison_bijective_iff_of_zpow_twist (ρ σ : Representation F G V) {χ : G → Fˣ}
    {t : Bˣ} (ht : ∀ g : G, g • (t : B) = algebraMap F B (χ g : F) * t) (c : ℤ)
    (hσ : ∀ (g : G) (v : V), σ g v = ((χ g ^ c : Fˣ) : F) • ρ g v) :
    Function.Bijective (σ.periodComparison B E) ↔ Function.Bijective (ρ.periodComparison B E) :=
  periodComparison_bijective_iff_of_twist ρ σ
    (fun g ↦ TauCeti.smul_val_zpow_eq_map_zpow_mul (algebraMap F B).toMonoidHom (ht g) c) hσ

/-- A scalar-character representation admitting a period unit has a surjective comparison map. -/
theorem periodComparison_surjective_of_smul (ρ : Representation F G V) {χ : G → F} {u : Bˣ}
    (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g) * u)
    (hρ : ∀ (g : G) (v : V), ρ g v = χ g • v) :
    Function.Surjective (ρ.periodComparison B E) := by
  refine periodComparison_surjective_of_smul_smul_eq B E (u⁻¹).isUnit hρ fun g ↦ ?_
  refine Units.eq_inv_of_mul_eq_one_left ?_
  rw [mul_smul_comm, ← smul_mul_assoc, Algebra.smul_def, ← hu, ← smul_mul', Units.mul_inv, smul_one]

end Invariants

/-- For a regular period ring `B`, a scalar-character representation with a period unit is
`B`-admissible. -/
theorem periodComparison_bijective_of_smul {E : Type*} [Field E] [Algebra E B] [SMulCommClass F E B]
    [SMulCommClass G E B] (ρ : Representation F G V) (h : TauCeti.IsRegularPeriodRing F E G B)
    {χ : G → F} {u : Bˣ} (hu : ∀ g : G, g • (u : B) = algebraMap F B (χ g) * u)
    (hρ : ∀ (g : G) (v : V), ρ g v = χ g • v) : Function.Bijective (ρ.periodComparison B E) :=
  ⟨ρ.periodComparison_injective h, periodComparison_surjective_of_smul ρ hu hρ⟩

/-- For a regular period ring `B`, a representation acting through `χ ^ c` is `B`-admissible. -/
theorem periodComparison_bijective_of_zpow_smul {E : Type*} [Field E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] (ρ : Representation F G V)
    (h : TauCeti.IsRegularPeriodRing F E G B) {χ : G → Fˣ} {t : Bˣ}
    (ht : ∀ g : G, g • (t : B) = algebraMap F B (χ g : F) * t) (c : ℤ)
    (hρ : ∀ (g : G) (v : V), ρ g v = ((χ g ^ c : Fˣ) : F) • v) :
    Function.Bijective (ρ.periodComparison B E) :=
  periodComparison_bijective_of_smul ρ h
    (fun g ↦ TauCeti.smul_val_zpow_eq_map_zpow_mul (algebraMap F B).toMonoidHom (ht g) c) hρ

end Representation
