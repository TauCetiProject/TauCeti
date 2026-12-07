/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Restriction of period invariants and admissibility along monoid homomorphisms

For a monoid homomorphism `φ : G' →* G` compatible with actions on a period ring `B`
(`g' • b = φ g' • b`) and an `F`-representation `ρ` of `G` on `V`, `G`-invariant periods are
`G'`-invariant for `ρ.comp φ`, so surjectivity and (for regular `B`) bijectivity of Fontaine's
comparison map pass to `ρ.comp φ`. For compatible scalar rings `E → E' → B`, inclusion of
invariants induces `E' ⊗[E] D_B(ρ) →ₗ[E'] D_B(ρ.comp φ)`, which is injective when `B` is faithfully
flat over `E'` and regular for `G`, and surjective when `B` is regular for `G'` (`E'` a field)
and `ρ` has surjective comparison map.

## Main definitions and results

* `Representation.periodAction_comp`, `Representation.mem_periodInvariants_comp_of_mem`,
  `Representation.periodInvariants_comp_of_surjective`: diagonal action, inclusion, and equality
  (for surjective `φ`) of invariants under `ρ.comp φ`.
* `Representation.periodComparison_surjective_comp`,
  `Representation.periodComparison_bijective_comp`,
  `Representation.periodComparison_surjective_comp_iff_of_surjective`,
  `Representation.periodComparison_injective_comp_iff_of_surjective`,
  `Representation.periodComparison_bijective_comp_iff_of_surjective`: preservation and (for
  surjective `φ`) equivalence of surjectivity, injectivity, and bijectivity of Fontaine's
  comparison map under `ρ.comp φ`.
* `Representation.periodInvariantsCompBaseChange`,
  `Representation.coe_periodInvariantsCompBaseChange_tmul`,
  `Representation.periodComparison_lTensor_periodInvariantsCompBaseChange`,
  `Representation.periodInvariantsCompBaseChange_injective`,
  `Representation.periodInvariantsCompBaseChange_surjective`,
  `Representation.periodInvariantsCompBaseChangeEquiv`: base-change map and isomorphism
  `E' ⊗[E] D_B(ρ) ≃ₗ[E'] D_B(ρ.comp φ)`, intertwining, injectivity, and surjectivity.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Crystalline/Basic.lean` (`New.Period.isAdmissible_comp_iff`,
`New.Period.IsPotentiallyCrystalline.comp`), generalized to arbitrary period rings.
-/

public section

open TensorProduct
open scoped TensorProduct

namespace Representation

section Action

variable {F G G' B V : Type*} [CommRing F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [Monoid G'] [MulSemiringAction G' B] [SMulCommClass G' F B]
  (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)

include hφ

/-- The diagonal action of `g' : G'` for `ρ.comp φ` agrees with that of `φ g'` for `ρ`. -/
theorem periodAction_comp (g' : G') (x : B ⊗[F] V) :
    periodAction B (ρ.comp φ) g' x = ρ.periodAction B (φ g') x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [hφ]
  | add x y hx hy => simp [hx, hy]

/-- When `φ : G' →* G` is surjective and compatible with the action on `B`, the period invariants
of `ρ.comp φ` coincide with those of `ρ`. -/
theorem periodInvariants_comp_of_surjective (E : Type*) [CommSemiring E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] [SMulCommClass G' E B]
    (hφ_surj : Function.Surjective φ) :
    periodInvariants B (ρ.comp φ) E = ρ.periodInvariants B E := by
  ext x
  simp only [mem_periodInvariants_iff, periodAction_comp ρ φ hφ]
  exact (hφ_surj.forall (p := fun g ↦ ρ.periodAction B g x = x)).symm

end Action

variable {F G G' B V : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [Monoid G'] [MulSemiringAction G' B] [SMulCommClass G' F B]
  (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)

include hφ

section Invariants
variable (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- Every `G`-invariant period in `B ⊗[F] V` is `G'`-invariant for `ρ.comp φ`. -/
theorem mem_periodInvariants_comp_of_mem (E' : Type*) [CommSemiring E'] [Algebra E' B]
    [SMulCommClass F E' B] [SMulCommClass G' E' B] {x : B ⊗[F] V}
    (hx : x ∈ ρ.periodInvariants B E) : x ∈ periodInvariants B (ρ.comp φ) E' := by
  rw [mem_periodInvariants_iff] at hx ⊢
  exact fun g' ↦ by rw [periodAction_comp ρ φ hφ, hx]

/-- Restriction along `φ : G' →* G` preserves surjectivity of Fontaine's comparison map. -/
theorem periodComparison_surjective_comp (E' : Type*) [CommSemiring E'] [Algebra E' B]
    [SMulCommClass F E' B] [SMulCommClass G' E' B]
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (periodComparison B (ρ.comp φ) E') := by
  rintro y
  obtain ⟨z, rfl⟩ := hsurj y
  induction z using TensorProduct.inductionOn with
  | tmul b x => exact ⟨b ⊗ₜ ⟨x.val, mem_periodInvariants_comp_of_mem ρ φ hφ E E' x.prop⟩, by simp⟩
  | add _ _ hz₁ hz₂ =>
    exact hz₁.elim fun w₁ hw₁ ↦ hz₂.elim fun w₂ hw₂ ↦ ⟨w₁ + w₂, by simp [hw₁, hw₂]⟩

/-- For regular `B` over `G'` (invariants `E'`), restriction along `φ` preserves admissibility. -/
theorem periodComparison_bijective_comp {E' : Type*} [Field E'] [Algebra E' B]
    [SMulCommClass F E' B] [SMulCommClass G' E' B] (h' : TauCeti.IsRegularPeriodRing F E' G' B)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Bijective (periodComparison B (ρ.comp φ) E') :=
  ⟨periodComparison_injective (ρ := ρ.comp φ) h',
    periodComparison_surjective_comp ρ φ hφ E E' hsurj⟩

/-- When `φ : G' →* G` is surjective, surjectivity of Fontaine's comparison map is equivalent for
`ρ.comp φ` and `ρ`. -/
theorem periodComparison_surjective_comp_iff_of_surjective [SMulCommClass G' E B]
    (hφ_surj : Function.Surjective φ) :
    Function.Surjective (periodComparison B (ρ.comp φ) E) ↔
      Function.Surjective (ρ.periodComparison B E) := by
  simp only [← LinearMap.range_eq_top, range_periodComparison,
    periodInvariants_comp_of_surjective ρ φ hφ E hφ_surj]

/-- When `φ : G' →* G` is surjective, injectivity of Fontaine's comparison map is equivalent for
`ρ.comp φ` and `ρ`. -/
theorem periodComparison_injective_comp_iff_of_surjective [SMulCommClass G' E B]
    (hφ_surj : Function.Surjective φ) :
    Function.Injective (periodComparison B (ρ.comp φ) E) ↔
      Function.Injective (ρ.periodComparison B E) := by
  let e : B ⊗[E] periodInvariants B (ρ.comp φ) E ≃ₗ[B] B ⊗[E] ρ.periodInvariants B E :=
    AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (LinearEquiv.ofEq _ _ (periodInvariants_comp_of_surjective ρ φ hφ E hφ_surj))
  have hcomp : periodComparison B (ρ.comp φ) E = (ρ.periodComparison B E).comp e.toLinearMap :=
    AlgebraTensorModule.ext fun b x ↦ by simp [e]
  rw [hcomp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.injective_comp]

/-- When `φ : G' →* G` is surjective, bijectivity of Fontaine's comparison map is equivalent for
`ρ.comp φ` and `ρ`. -/
theorem periodComparison_bijective_comp_iff_of_surjective [SMulCommClass G' E B]
    (hφ_surj : Function.Surjective φ) :
    Function.Bijective (periodComparison B (ρ.comp φ) E) ↔
      Function.Bijective (ρ.periodComparison B E) :=
  and_congr (periodComparison_injective_comp_iff_of_surjective ρ φ hφ E hφ_surj)
    (periodComparison_surjective_comp_iff_of_surjective ρ φ hφ E hφ_surj)
end Invariants

section BaseChange
variable (B) (E E' : Type*) [CommSemiring E] [CommSemiring E'] [Algebra E E'] [Algebra E B]
  [Algebra E' B] [IsScalarTower E E' B] [SMulCommClass F E B] [SMulCommClass G E B]
  [SMulCommClass F E' B] [SMulCommClass G' E' B]

/-- The canonical `E'`-linear base-change map `E' ⊗[E] D_B(ρ) →ₗ[E'] D_B(ρ.comp φ)`. -/
def periodInvariantsCompBaseChange :
    E' ⊗[E] ρ.periodInvariants B E →ₗ[E'] periodInvariants B (ρ.comp φ) E' :=
  LinearMap.liftBaseChange E'
    { toFun := fun x ↦ ⟨x.val, mem_periodInvariants_comp_of_mem ρ φ hφ E E' x.prop⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }

variable {B E E'} in
/-- Underlying element of `periodInvariantsCompBaseChange` on pure tensors. -/
@[simp]
theorem coe_periodInvariantsCompBaseChange_tmul (e' : E') (x : ρ.periodInvariants B E) :
    (periodInvariantsCompBaseChange B ρ φ hφ E E' (e' ⊗ₜ x) : B ⊗[F] V) =
      e' • (x : B ⊗[F] V) := by
  simp [periodInvariantsCompBaseChange]

/-- Base-changing `periodInvariantsCompBaseChange` to `B` intertwines the comparison maps. -/
theorem periodComparison_lTensor_periodInvariantsCompBaseChange
    (z : B ⊗[E'] (E' ⊗[E] ρ.periodInvariants B E)) :
    periodComparison B (ρ.comp φ) E'
        ((periodInvariantsCompBaseChange B ρ φ hφ E E').lTensor B z) =
      ρ.periodComparison B E
        (AlgebraTensorModule.cancelBaseChange E E' B B (ρ.periodInvariants B E) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b w =>
    induction w using TensorProduct.inductionOn with
    | tmul e' x =>
      simp only [LinearMap.lTensor_tmul, periodComparison_tmul,
        coe_periodInvariantsCompBaseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul,
        Algebra.smul_def]
      rw [← algebraMap_smul B e', smul_smul, mul_comm]
    | add _ _ hw₁ hw₂ => simp only [tmul_add, map_add, hw₁, hw₂]
  | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]
end BaseChange

section BaseChangeRegular
variable {E E' : Type*}

/-- Injectivity of `E' ⊗[E] D_B(ρ) →ₗ[E'] D_B(ρ.comp φ)` for faithfully flat `B` over `E'`
regular for `G`. -/
theorem periodInvariantsCompBaseChange_injective [Field E] [CommRing E'] [Algebra E E']
    [Algebra E B] [Algebra E' B] [IsScalarTower E E' B] [SMulCommClass F E B] [SMulCommClass G E B]
    [SMulCommClass F E' B] [SMulCommClass G' E' B] [Module.FaithfullyFlat E' B]
    (h : TauCeti.IsRegularPeriodRing F E G B) :
    Function.Injective (periodInvariantsCompBaseChange B ρ φ hφ E E') := by
  refine (Module.FaithfullyFlat.lTensor_injective_iff_injective E' B
    (N := E' ⊗[E] ρ.periodInvariants B E) (N' := periodInvariants B (ρ.comp φ) E') _).mp ?_
  refine Function.Injective.of_comp (f := periodComparison B (ρ.comp φ) E') ?_
  have hcomp : ⇑(periodComparison B (ρ.comp φ) E') ∘
      ⇑((periodInvariantsCompBaseChange B ρ φ hφ E E').lTensor B) =
    ⇑(ρ.periodComparison B E) ∘ ⇑(AlgebraTensorModule.cancelBaseChange E E' B B _) :=
    funext (periodComparison_lTensor_periodInvariantsCompBaseChange B ρ φ hφ E E')
  rw [hcomp]
  exact (ρ.periodComparison_injective h).comp (AlgebraTensorModule.cancelBaseChange ..).injective

/-- Surjectivity of `E' ⊗[E] D_B(ρ) →ₗ[E'] D_B(ρ.comp φ)` for `B` regular over `G'` and `ρ`
having surjective comparison map. -/
theorem periodInvariantsCompBaseChange_surjective [CommSemiring E] [Field E'] [Algebra E E']
    [Algebra E B] [Algebra E' B] [IsScalarTower E E' B] [SMulCommClass F E B] [SMulCommClass G E B]
    [SMulCommClass F E' B] [SMulCommClass G' E' B] (h' : TauCeti.IsRegularPeriodRing F E' G' B)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (periodInvariantsCompBaseChange B ρ φ hφ E E') := by
  have := h'.isDomain
  have : Module.Free E' B := .of_divisionRing E' B
  refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective E' B
    (N := E' ⊗[E] ρ.periodInvariants B E) (N' := periodInvariants B (ρ.comp φ) E') _).mp fun w ↦ ?_
  obtain ⟨u, hu⟩ := hsurj (periodComparison B (ρ.comp φ) E' w)
  refine ⟨(AlgebraTensorModule.cancelBaseChange E E' B B _).symm u, ?_⟩
  apply periodComparison_injective (ρ := ρ.comp φ) h'
  rw [periodComparison_lTensor_periodInvariantsCompBaseChange B ρ φ hφ E E']
  simpa using hu

/-- The canonical `E'`-linear base-change isomorphism `E' ⊗[E] D_B(ρ) ≃ₗ[E'] D_B(ρ.comp φ)` when
`B` is regular for both `G` and `G'` and `ρ` has surjective comparison map. -/
noncomputable def periodInvariantsCompBaseChangeEquiv [Field E] [Field E'] [Algebra E E']
    [Algebra E B] [Algebra E' B] [IsScalarTower E E' B] [SMulCommClass F E B] [SMulCommClass G E B]
    [SMulCommClass F E' B] [SMulCommClass G' E' B] (h : TauCeti.IsRegularPeriodRing F E G B)
    (h' : TauCeti.IsRegularPeriodRing F E' G' B)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    E' ⊗[E] ρ.periodInvariants B E ≃ₗ[E'] periodInvariants B (ρ.comp φ) E' :=
  LinearEquiv.ofBijective (periodInvariantsCompBaseChange B ρ φ hφ E E')
    ⟨have := h'.isDomain
     have : Module.Free E' B := .of_divisionRing E' B
     periodInvariantsCompBaseChange_injective ρ φ hφ h,
     periodInvariantsCompBaseChange_surjective ρ φ hφ h' hsurj⟩

/-- Evaluation of `periodInvariantsCompBaseChangeEquiv` agrees with
`periodInvariantsCompBaseChange`. -/
@[simp]
theorem periodInvariantsCompBaseChangeEquiv_apply [Field E] [Field E'] [Algebra E E']
    [Algebra E B] [Algebra E' B] [IsScalarTower E E' B] [SMulCommClass F E B] [SMulCommClass G E B]
    [SMulCommClass F E' B] [SMulCommClass G' E' B] (h : TauCeti.IsRegularPeriodRing F E G B)
    (h' : TauCeti.IsRegularPeriodRing F E' G' B)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) (z : E' ⊗[E] ρ.periodInvariants B E) :
    periodInvariantsCompBaseChangeEquiv ρ φ hφ h h' hsurj z =
      periodInvariantsCompBaseChange B ρ φ hφ E E' z := by
  rfl
end BaseChangeRegular

end Representation
