/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Local.Extension
public import TauCeti.RepresentationTheory.WeilDeligne.Restriction

/-!
# Restriction of local Weil–Deligne parameters: functoriality and the operations

Let `L/K` be a finite extension of nonarchimedean local fields embedded by `ι`, and
`TauCeti.LocalWeilDeligneParameter.restrict ι` the restriction of local Weil–Deligne parameters
of `K` to `L` along the Weil transfer. This file gives the local forms of the functoriality of
the raw restriction (`TauCeti.WeilDeligneParameter.Hom.restrict`) and of its compatibility with
the operations on raw parameters (`TauCeti.WeilDeligneParameter.restrict_prod` and its siblings):
the restriction to `L` of a direct sum, dual, twist, tensor product, determinant, rank-one
parameter or `Sp(n)` of `K` is the same operation applied to the restrictions, with the
characters composed with the Weil transfer and `q_K` replaced by `q_L`.

## Main definitions

* `TauCeti.LocalWeilDeligneParameter.Hom.restrict`,
  `TauCeti.LocalWeilDeligneParameter.Iso.restrict`: restriction of morphisms and isomorphisms of
  local parameters.

## Main results

* `TauCeti.LocalWeilDeligneParameter.Hom.restrict_id`, `Hom.restrict_comp`, `Iso.restrict_refl`,
  `Iso.restrict_trans`, `Iso.restrict_symm`: restriction is functorial.
* `TauCeti.LocalWeilDeligneParameter.restrict_prod`, `restrict_dual`, `restrict_twist`,
  `restrict_tensor`, `restrict_det`, `detChar_restrict`, `restrict_ofCharacter`,
  `restrict_special`: restriction commutes with the operations.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568.
-/

public section

noncomputable section

open _root_.ValuativeRel

namespace TauCeti

namespace LocalWeilDeligneParameter

open ClassFieldTheory WeilDeligneParameter

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  (ι : L →ₐ[K] SeparableClosure K) {E V V' V'' : Type*} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup V'] [Module E V'] [AddCommGroup V''] [Module E V'']

/-! ### Functoriality -/

section Functoriality

variable {D₁ : LocalWeilDeligneParameter K E V} {D₂ : LocalWeilDeligneParameter K E V'}
  {D₃ : LocalWeilDeligneParameter K E V''}

/-- The restriction to `L` of a morphism of local parameters of `K`: the same linear map. -/
def Hom.restrict (g : WeilDeligneParameter.Hom D₁ D₂) :
    WeilDeligneParameter.Hom (restrict ι D₁) (restrict ι D₂) where
  toLinearMap := g.toLinearMap
  isIntertwining' w := by simpa using g.comp_r (weilTransfer K L ι w)
  comp_N := by simpa using g.comp_N

@[simp]
theorem Hom.restrict_toLinearMap (g : WeilDeligneParameter.Hom D₁ D₂) :
    (Hom.restrict ι g).toLinearMap = g.toLinearMap :=
  (rfl)

@[simp]
theorem Hom.restrict_apply (g : WeilDeligneParameter.Hom D₁ D₂) (v : V) :
    Hom.restrict ι g v = g v :=
  (rfl)

@[simp]
theorem Hom.restrict_id : Hom.restrict ι (WeilDeligneParameter.Hom.id D₁) = .id _ := by
  ext1
  simp

@[simp]
theorem Hom.restrict_comp (g : WeilDeligneParameter.Hom D₂ D₃)
    (g' : WeilDeligneParameter.Hom D₁ D₂) :
    Hom.restrict ι (g.comp g') = (Hom.restrict ι g).comp (Hom.restrict ι g') := by
  ext1
  simp

/-- The restriction to `L` of an isomorphism of local parameters of `K`: the same linear
equivalence. -/
def Iso.restrict (g : WeilDeligneParameter.Iso D₁ D₂) :
    WeilDeligneParameter.Iso (restrict ι D₁) (restrict ι D₂) where
  toLinearEquiv := g.toLinearEquiv
  isIntertwining' w := by simpa using g.comp_r (weilTransfer K L ι w)
  comp_N := by simpa using g.comp_N

@[simp]
theorem Iso.restrict_apply (g : WeilDeligneParameter.Iso D₁ D₂) (v : V) :
    Iso.restrict ι g v = g v :=
  (rfl)

@[simp]
theorem Iso.toHom_restrict (g : WeilDeligneParameter.Iso D₁ D₂) :
    (Iso.restrict ι g).toHom = Hom.restrict ι g.toHom :=
  WeilDeligneParameter.Hom.ext (LinearMap.ext fun v ↦ by simp)

@[simp]
theorem Iso.restrict_refl : Iso.restrict ι (WeilDeligneParameter.Iso.refl D₁) = .refl _ :=
  WeilDeligneParameter.Iso.ext (LinearEquiv.ext fun v ↦ by simp)

@[simp]
theorem Iso.restrict_trans (g : WeilDeligneParameter.Iso D₁ D₂)
    (g' : WeilDeligneParameter.Iso D₂ D₃) :
    Iso.restrict ι (g.trans g') = (Iso.restrict ι g).trans (Iso.restrict ι g') :=
  WeilDeligneParameter.Iso.ext (LinearEquiv.ext fun v ↦ by simp)

@[simp]
theorem Iso.restrict_symm (g : WeilDeligneParameter.Iso D₁ D₂) :
    (Iso.restrict ι g).symm = Iso.restrict ι g.symm :=
  WeilDeligneParameter.Iso.ext (LinearEquiv.ext fun v ↦
    (Iso.restrict ι g).injective (((Iso.restrict ι g).apply_symm_apply v).trans (by simp)))

end Functoriality

/-! ### The operations -/

/-- The restriction of the rank-one parameter of `χ` is the rank-one parameter of
`χ ∘ weilTransfer`. -/
@[simp]
theorem restrict_ofCharacter (χ : WeilGroup K →* Eˣ) (hχ : IsOpen (χ.ker : Set (WeilGroup K))) :
    restrict ι (ofCharacter (weilDegree K) (Nat.card 𝓀[K]) χ hχ) =
      ofCharacter (weilDegree L) (Nat.card 𝓀[L]) (χ.comp (weilTransfer K L ι))
        (isOpen_ker_comp hχ (continuous_weilTransfer K L ι)) := by
  ext w <;> simp

/-- Restriction commutes with direct sums. -/
@[simp]
theorem restrict_prod (D : LocalWeilDeligneParameter K E V)
    (D' : LocalWeilDeligneParameter K E V') :
    restrict ι (D.prod D') = (restrict ι D).prod (restrict ι D') := by
  ext w x <;> simp

/-- Restriction commutes with duals. -/
@[simp]
theorem restrict_dual (D : LocalWeilDeligneParameter K E V) :
    restrict ι D.dual = (restrict ι D).dual := by
  ext w φ <;> simp [Representation.dual_apply]

/-- Restriction commutes with determinant characters. -/
@[simp]
theorem detChar_restrict (D : LocalWeilDeligneParameter K E V) :
    (restrict ι D).detChar = D.detChar.comp (weilTransfer K L ι) := by
  ext w
  simp

/-- Restriction commutes with twists: the twist by `χ` restricts to the twist by
`χ ∘ weilTransfer`. -/
@[simp]
theorem restrict_twist (D : LocalWeilDeligneParameter K E V) (χ : WeilGroup K →* Eˣ)
    (hχ : IsOpen (χ.ker : Set (WeilGroup K))) :
    restrict ι (D.twist χ hχ) =
      (restrict ι D).twist (χ.comp (weilTransfer K L ι))
        (isOpen_ker_comp hχ (continuous_weilTransfer K L ι)) := by
  ext w x <;> simp [Representation.charTwist_apply]

/-- Restriction commutes with tensor products. -/
@[simp]
theorem restrict_tensor (D : LocalWeilDeligneParameter K E V)
    (D' : LocalWeilDeligneParameter K E V') :
    restrict ι (D.tensor D') = (restrict ι D).tensor (restrict ι D') := by
  ext w x <;> simp

/-- Restriction commutes with determinants. -/
@[simp]
theorem restrict_det (D : LocalWeilDeligneParameter K E V) :
    restrict ι D.det = (restrict ι D).det := by
  ext w <;> simp

/-- The restriction of `Sp(n)` of `K` is `Sp(n)` of `L`. -/
@[simp]
theorem restrict_special (hq : (Nat.card 𝓀[K] : E) ≠ 0) (hq' : (Nat.card 𝓀[L] : E) ≠ 0)
    (n : ℕ) :
    restrict ι (special (Nat.card 𝓀[K]) n (continuous_weilDegree K) hq) =
      special (Nat.card 𝓀[L]) n (continuous_weilDegree L) hq' := by
  ext w v i
  · simp [natCard_residueField K L, Nat.cast_pow, ← zpow_natCast, ← zpow_mul, mul_assoc]
  · simp

end LocalWeilDeligneParameter

end TauCeti
