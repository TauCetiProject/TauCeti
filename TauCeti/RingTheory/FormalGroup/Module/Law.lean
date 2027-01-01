/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
public import TauCeti.RingTheory.FormalGroup.Module.Basic

/-!
# Formal module laws and changes of coordinate

A *formal `A`-module law* over an `A`-algebra `R` (`TauCeti.FormalModuleLaw A R`) is a formal
group law `F` over `R` together with a formal `A`-module structure on it: the law and all the
action series `[a]`, written in one formal parameter. Changing the parameter by a formal
coordinate `φ = u X + ⋯` transports both, to the law `φ • F` and the action series
`φ ∘ [a] ∘ φ⁻¹`. This is a left action of the group of formal coordinates
(`TauCeti.FormalModuleLaw.instMulActionFormalCoordinate`), extending the action on formal group
laws of `TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic`, and it commutes with base change
of the coefficient algebra.

Two formal module laws lie in the same orbit exactly when they are isomorphic formal modules:
`φ • L = L'` precisely when the series of `φ` is a homomorphism of formal `A`-modules from `L` to
`L'` (`TauCeti.FormalModuleLaw.smul_eq_iff_exists_hom`). In particular the stabilizer of `L` is
its group of automorphisms as a formal `A`-module, written as coordinates
(`TauCeti.FormalModuleLaw.mem_stabilizer_iff_exists_hom`). Formal module laws
and this action are the setting of the deformation theory of formal modules, in which the special
fibre of a lift is marked by a coordinate change over the residue ring.

## Main definitions

* `TauCeti.FormalModuleLaw A R`: a formal group law over `R` with a formal `A`-module structure.
* `TauCeti.FormalModuleLaw.map`: base change along a homomorphism of `A`-algebras.
* `TauCeti.FormalModuleLaw.instMulActionFormalCoordinate`: the action of formal coordinates.
* `TauCeti.FormalModuleLaw.smulHom`: the isomorphism of formal modules `φ : L → φ • L`.
* `TauCeti.FormalModuleLaw.homOfSMulEq`: the homomorphism `L → L'` given by `φ` when
  `φ • L = L'`.

## Main results

* `TauCeti.FormalModuleLaw.act_smul_toPowerSeries`: the action series of `φ • L` are
  `φ ∘ [a] ∘ φ⁻¹`.
* `TauCeti.FormalModuleLaw.map_smul`: changing coordinates commutes with base change.
* `TauCeti.FormalModuleLaw.smul_eq_iff_exists_hom`: `φ • L = L'` exactly when `φ` underlies a
  homomorphism of formal modules from `L` to `L'`.
* `TauCeti.FormalModuleLaw.mem_stabilizer_iff_exists_hom`: the stabilizer of `L` consists of its
  automorphisms as a formal module.

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups*, Bull. Soc. Math.
  France 94 (1966), 49–59, §1.
* E. Viehmann and K. Ziegler, *Formal moduli of formal `O_K`-modules*, Astérisque 312 (2007),
  57–66, §1.
-/

public section

noncomputable section

open PowerSeries

namespace TauCeti

/-- A *formal `A`-module law* over an `A`-algebra `R`: a formal group law over `R`, in a fixed
formal parameter, together with a formal `A`-module structure on it. -/
structure FormalModuleLaw (A R : Type*) [CommRing A] [CommRing R] [Algebra A R] where
  /-- The formal group law. -/
  formalGroup : FormalGroup R
  /-- The formal `A`-module structure on the law. -/
  formalModule : FormalModule A formalGroup

namespace FormalModuleLaw

variable {A R S T : Type*} [CommRing A] [CommRing R] [Algebra A R] [CommRing S] [Algebra A S]
  [CommRing T] [Algebra A T]

/-- A formal module law is determined by its group law and its action series. -/
@[ext]
theorem ext {L L' : FormalModuleLaw A R} (h : L.formalGroup = L'.formalGroup)
    (h' : ∀ a, (L.formalModule.act a).toPowerSeries = (L'.formalModule.act a).toPowerSeries) :
    L = L' := by
  obtain ⟨F, ρ⟩ := L
  obtain ⟨F', ρ'⟩ := L'
  obtain rfl : F = F' := h
  obtain rfl : ρ = ρ' := FormalModule.ext h'
  rfl

/-! ### Base change -/

section Map

/-- Base change of a formal module law along a homomorphism `f : R →ₐ[A] S` of `A`-algebras:
the law and every action series are mapped by `f`. -/
def map (L : FormalModuleLaw A R) (f : R →ₐ[A] S) : FormalModuleLaw A S :=
  ⟨L.formalGroup.map f, L.formalModule.map f⟩

@[simp]
theorem formalGroup_map (L : FormalModuleLaw A R) (f : R →ₐ[A] S) :
    (L.map f).formalGroup = L.formalGroup.map f := (rfl)

@[simp]
theorem act_map_toPowerSeries (L : FormalModuleLaw A R) (f : R →ₐ[A] S) (a : A) :
    ((L.map f).formalModule.act a).toPowerSeries =
      (L.formalModule.act a).toPowerSeries.map (f : R →+* S) := by
  simp [map]

/-- Base change along the identity does nothing. -/
@[simp]
theorem map_id (L : FormalModuleLaw A R) : L.map (AlgHom.id A R) = L := by
  refine ext ?_ fun a ↦ ?_ <;> simp

/-- Successive base changes agree with base change along the composite. -/
@[simp]
theorem map_map (L : FormalModuleLaw A R) (f : R →ₐ[A] S) (g : S →ₐ[A] T) :
    (L.map f).map g = L.map (g.comp f) := by
  refine ext ?_ fun a ↦ ?_
  · simp [FormalGroup.map_comp, AlgHom.comp_toRingHom]
  · simp [AlgHom.comp_toRingHom, PowerSeries.map_comp]

end Map

/-! ### Descent along jointly injective maps -/

section Descent

variable {T₁ T₂ : Type*} [CommRing T₁] [Algebra A T₁] [CommRing T₂] [Algebra A T₂]
  {f₁ : R →ₐ[A] T₁} {f₂ : R →ₐ[A] T₂}

/-- Series over `R` are determined by their coefficient extensions along a jointly injective
pair of maps. -/
private theorem mvPowerSeries_eq_of_map_eq {σ : Type*}
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y) {P Q : MvPowerSeries σ R}
    (h₁ : P.map (f₁ : R →+* T₁) = Q.map (f₁ : R →+* T₁))
    (h₂ : P.map (f₂ : R →+* T₂) = Q.map (f₂ : R →+* T₂)) : P = Q := by
  ext d
  exact hf _ _ (by simpa using congrArg (MvPowerSeries.coeff d) h₁)
    (by simpa using congrArg (MvPowerSeries.coeff d) h₂)

/-- One-variable series over `R` are determined by their coefficient extensions along a jointly
injective pair of maps. -/
private theorem powerSeries_eq_of_map_eq (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y)
    {P Q : PowerSeries R} (h₁ : P.map (f₁ : R →+* T₁) = Q.map (f₁ : R →+* T₁))
    (h₂ : P.map (f₂ : R →+* T₂) = Q.map (f₂ : R →+* T₂)) : P = Q := by
  ext n
  exact hf _ _ (by simpa using congrArg (coeff n) h₁) (by simpa using congrArg (coeff n) h₂)

/-- Coefficient extension of the two sides of the associativity equation of a series `g` with
zero constant coefficient. -/
private theorem map_subst_assoc {T : Type*} [CommRing T] (f : R →+* T)
    {g : MvPowerSeries (Fin 2) R} (h₀ : MvPowerSeries.constantCoeff g = 0) :
    ((g.subst ![g.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1], MvPowerSeries.X 2]).map f :
        MvPowerSeries (Fin 3) T) =
      (g.map f).subst ![(g.map f).subst ![MvPowerSeries.X 0, MvPowerSeries.X 1],
        MvPowerSeries.X 2] ∧
    ((g.subst ![MvPowerSeries.X 0, g.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]]).map f :
        MvPowerSeries (Fin 3) T) =
      (g.map f).subst ![MvPowerSeries.X 0,
        (g.map f).subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]] := by
  have hv (a b : MvPowerSeries (Fin 3) R) :
      (fun i ↦ (![a, b] i).map f) = ![a.map f, b.map f] := by
    funext i
    fin_cases i <;> rfl
  constructor <;>
  simp only [MvPowerSeries.map_subst
      (MvPowerSeries.HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 h₀),
    MvPowerSeries.map_subst (MvPowerSeries.HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 h₀),
    hv, MvPowerSeries.map_subst MvPowerSeries.HasSubst.X_X, MvPowerSeries.map_X]

/-- Coefficient extension of the series `g(Y, X)`. -/
private theorem map_subst_swap {T : Type*} [CommRing T] (f : R →+* T)
    (g : MvPowerSeries (Fin 2) R) :
    (g.subst ![(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 0]).map f =
      (g.map f).subst ![(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) T), MvPowerSeries.X 0] := by
  rw [MvPowerSeries.map_subst MvPowerSeries.HasSubst.X_X]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Coefficient extension of the pair `![x, y]` of one-variable series. -/
private theorem map_vecCons_two {T : Type*} [CommRing T] (f : R →+* T) (x y : PowerSeries R) :
    (fun i ↦ MvPowerSeries.map f ((![x, y] : Fin 2 → MvPowerSeries Unit R) i)) =
      ![PowerSeries.map f x, PowerSeries.map f y] := by
  funext i
  fin_cases i <;> rfl

variable (f₁ f₂) in
/-- **Descent of formal group laws along a jointly injective pair of maps**: a series over `R`
whose coefficient extensions along `f₁` and `f₂` are formal group laws is a formal group law. -/
private def formalGroupOfJointlyInjective (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y)
    (F₁ : FormalGroup T₁) (F₂ : FormalGroup T₂) (g : MvPowerSeries (Fin 2) R)
    (hg₁ : g.map (f₁ : R →+* T₁) = F₁.toPowerSeries)
    (hg₂ : g.map (f₂ : R →+* T₂) = F₂.toPowerSeries) : FormalGroup R where
  toPowerSeries := g
  zero_constantCoeff := hf _ _
    (by simpa [← hg₁] using F₁.zero_constantCoeff)
    (by simpa [← hg₂] using F₂.zero_constantCoeff)
  lin_coeff_X := hf _ _ (by simpa [← hg₁] using F₁.lin_coeff_X)
    (by simpa [← hg₂] using F₂.lin_coeff_X)
  lin_coeff_Y := hf _ _ (by simpa [← hg₁] using F₁.lin_coeff_Y)
    (by simpa [← hg₂] using F₂.lin_coeff_Y)
  assoc := by
    have h₀ : MvPowerSeries.constantCoeff g = 0 := hf _ _
      (by simpa [← hg₁] using F₁.zero_constantCoeff)
      (by simpa [← hg₂] using F₂.zero_constantCoeff)
    refine mvPowerSeries_eq_of_map_eq hf ?_ ?_
    · rw [(map_subst_assoc _ h₀).1, (map_subst_assoc _ h₀).2, hg₁, F₁.assoc]
    · rw [(map_subst_assoc _ h₀).1, (map_subst_assoc _ h₀).2, hg₂, F₂.assoc]

private theorem toPowerSeries_formalGroupOfJointlyInjective
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y) (F₁ : FormalGroup T₁) (F₂ : FormalGroup T₂)
    (g : MvPowerSeries (Fin 2) R) (hg₁ hg₂) :
    (formalGroupOfJointlyInjective f₁ f₂ hf F₁ F₂ g hg₁ hg₂).toPowerSeries = g :=
  (rfl)

private theorem map_formalGroupOfJointlyInjective_left
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y) (F₁ : FormalGroup T₁) (F₂ : FormalGroup T₂)
    (g : MvPowerSeries (Fin 2) R) (hg₁ hg₂) :
    (formalGroupOfJointlyInjective f₁ f₂ hf F₁ F₂ g hg₁ hg₂).map (f₁ : R →+* T₁) = F₁ :=
  FormalGroup.ext hg₁

private theorem map_formalGroupOfJointlyInjective_right
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y) (F₁ : FormalGroup T₁) (F₂ : FormalGroup T₂)
    (g : MvPowerSeries (Fin 2) R) (hg₁ hg₂) :
    (formalGroupOfJointlyInjective f₁ f₂ hf F₁ F₂ g hg₁ hg₂).map (f₂ : R →+* T₂) = F₂ :=
  FormalGroup.ext hg₂

variable (f₁ f₂) in
/-- The descent of a series `ρ` whose coefficient extensions along `f₁` and `f₂` are
endomorphisms of formal group laws `F₁` and `F₂`, as an endomorphism of the descended law. -/
private def homOfJointlyInjective (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y)
    (F₁ : FormalGroup T₁) (F₂ : FormalGroup T₂) (g : MvPowerSeries (Fin 2) R) (hg₁ hg₂)
    (ρ : PowerSeries R) (e₁ : FormalGroupHom F₁ F₁) (e₂ : FormalGroupHom F₂ F₂)
    (hρ₁ : ρ.map (f₁ : R →+* T₁) = e₁.toPowerSeries)
    (hρ₂ : ρ.map (f₂ : R →+* T₂) = e₂.toPowerSeries) :
    FormalGroupHom (formalGroupOfJointlyInjective f₁ f₂ hf F₁ F₂ g hg₁ hg₂)
      (formalGroupOfJointlyInjective f₁ f₂ hf F₁ F₂ g hg₁ hg₂) where
  toPowerSeries := ρ
  zero_constantCoeff := hf _ _ (by simpa [← hρ₁] using e₁.zero_constantCoeff)
    (by simpa [← hρ₂] using e₂.zero_constantCoeff)
  hom := by
    have h₀ : PowerSeries.constantCoeff ρ = 0 := hf _ _
      (by simpa [← hρ₁] using e₁.zero_constantCoeff)
      (by simpa [← hρ₂] using e₂.zero_constantCoeff)
    rw [← FormalGroup.homDefect_eq_zero_iff]
    refine mvPowerSeries_eq_of_map_eq hf ?_ ?_
    · rw [FormalGroup.map_homDefect (hf := h₀), map_zero, hρ₁,
        map_formalGroupOfJointlyInjective_left, FormalGroupHom.homDefect_toPowerSeries]
    · rw [FormalGroup.map_homDefect (hf := h₀), map_zero, hρ₂,
        map_formalGroupOfJointlyInjective_right, FormalGroupHom.homDefect_toPowerSeries]

@[simp]
private theorem toPowerSeries_homOfJointlyInjective
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y) (F₁ : FormalGroup T₁) (F₂ : FormalGroup T₂)
    (g : MvPowerSeries (Fin 2) R) (hg₁ hg₂) (ρ : PowerSeries R) (e₁ : FormalGroupHom F₁ F₁)
    (e₂ : FormalGroupHom F₂ F₂) (hρ₁ hρ₂) :
    (homOfJointlyInjective f₁ f₂ hf F₁ F₂ g hg₁ hg₂ ρ e₁ e₂ hρ₁ hρ₂).toPowerSeries = ρ :=
  (rfl)

/-- The commutativity equation of a series `g` over `R`, extended along a map `f` over which `g`
becomes the law of a formal module law `L`. -/
private theorem map_subst_swap_eq {T : Type*} [CommRing T] [Algebra A T] (f : R →ₐ[A] T)
    (L : FormalModuleLaw A T) {g : MvPowerSeries (Fin 2) R}
    (hg : g.map (f : R →+* T) = L.formalGroup.toPowerSeries) :
    g.map (f : R →+* T) =
      (g.subst ![(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 0]).map
        (f : R →+* T) := by
  rw [map_subst_swap, hg]
  exact L.formalModule.isComm.comm

/-- The equation `[a b] = [a] ∘ [b]` of a family `ρ` of series over `R`, extended along a map `f`
over which `ρ` becomes the action of a formal module law `L`. -/
private theorem map_subst_mul_eq {T : Type*} [CommRing T] [Algebra A T] (f : R →ₐ[A] T)
    (L : FormalModuleLaw A T) {ρ : A → PowerSeries R}
    (hρ : ∀ a, (ρ a).map (f : R →+* T) = (L.formalModule.act a).toPowerSeries) (a b : A)
    (hb : PowerSeries.HasSubst (ρ b)) :
    (ρ (a * b)).map (f : R →+* T) = ((ρ a).subst (ρ b)).map (f : R →+* T) := by
  rw [hρ, L.formalModule.act_mul_toPowerSeries, ← hρ, ← hρ]
  exact (PowerSeries.map_subst hb (ρ a)).symm

/-- The equation `[a + b] = F([a], [b])` of series over `R`, extended along a map `f` over which
they become the law and the action of a formal module law `L`. -/
private theorem map_subst_add_eq {T : Type*} [CommRing T] [Algebra A T] (f : R →ₐ[A] T)
    (L : FormalModuleLaw A T) {g : MvPowerSeries (Fin 2) R} {ρ : A → PowerSeries R}
    (hg : g.map (f : R →+* T) = L.formalGroup.toPowerSeries)
    (hρ : ∀ a, (ρ a).map (f : R →+* T) = (L.formalModule.act a).toPowerSeries) (a b : A)
    (hab : MvPowerSeries.HasSubst ![ρ a, ρ b]) :
    (ρ (a + b)).map (f : R →+* T) = (g.subst ![ρ a, ρ b]).map (f : R →+* T) := by
  refine (hρ _).trans ((L.formalModule.act_add a b).trans ?_)
  -- `PowerSeries.map` is `MvPowerSeries.map` on the unit index type.
  refine Eq.symm ((MvPowerSeries.map_subst hab _).trans ?_)
  rw [map_vecCons_two, hg, ← hρ, ← hρ]

variable (f₁ f₂) in
/-- **Descent of formal module laws along a jointly injective pair of maps** `f₁ : R →ₐ[A] T₁`,
`f₂ : R →ₐ[A] T₂`: a series `g` and series `ρ a` over `R` whose coefficient extensions along `f₁`
and along `f₂` are the law and the action series of formal module laws `L₁` and `L₂` form a formal
module law over `R`. This glues two laws that agree over a common quotient to a law over the fibre
product, as in Schlessinger's criterion for deformation functors. -/
def ofJointlyInjective (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y)
    (L₁ : FormalModuleLaw A T₁) (L₂ : FormalModuleLaw A T₂) (g : MvPowerSeries (Fin 2) R)
    (ρ : A → PowerSeries R) (hg₁ : g.map (f₁ : R →+* T₁) = L₁.formalGroup.toPowerSeries)
    (hg₂ : g.map (f₂ : R →+* T₂) = L₂.formalGroup.toPowerSeries)
    (hρ₁ : ∀ a, (ρ a).map (f₁ : R →+* T₁) = (L₁.formalModule.act a).toPowerSeries)
    (hρ₂ : ∀ a, (ρ a).map (f₂ : R →+* T₂) = (L₂.formalModule.act a).toPowerSeries) :
    FormalModuleLaw A R where
  formalGroup := formalGroupOfJointlyInjective f₁ f₂ hf _ _ g hg₁ hg₂
  formalModule :=
    { isComm := ⟨mvPowerSeries_eq_of_map_eq hf (map_subst_swap_eq f₁ L₁ hg₁)
        (map_subst_swap_eq f₂ L₂ hg₂)⟩
      act a := homOfJointlyInjective f₁ f₂ hf _ _ g hg₁ hg₂ (ρ a) _ _ (hρ₁ a) (hρ₂ a)
      coeff_one_act a := hf _ _
        (by simpa [← hρ₁] using L₁.formalModule.coeff_one_act a)
        (by simpa [← hρ₂] using L₂.formalModule.coeff_one_act a)
      act_one := FormalGroupHom.ext <| powerSeries_eq_of_map_eq hf (by simp [hρ₁]) (by simp [hρ₂])
      act_mul a b := FormalGroupHom.ext <| by
        have hb : PowerSeries.HasSubst (ρ b) :=
          (homOfJointlyInjective f₁ f₂ hf _ _ g hg₁ hg₂ (ρ b) _ _ (hρ₁ b) (hρ₂ b)).hasSubst
        rw [FormalGroupHom.comp_toPowerSeries, toPowerSeries_homOfJointlyInjective,
          toPowerSeries_homOfJointlyInjective, toPowerSeries_homOfJointlyInjective]
        exact powerSeries_eq_of_map_eq hf (map_subst_mul_eq f₁ L₁ hρ₁ a b hb)
          (map_subst_mul_eq f₂ L₂ hρ₂ a b hb)
      act_add a b := by
        have hab : MvPowerSeries.HasSubst ![ρ a, ρ b] := MvPowerSeries.hasSubst_finTwo
          (homOfJointlyInjective f₁ f₂ hf _ _ g hg₁ hg₂ (ρ a) _ _ (hρ₁ a) (hρ₂ a)).hasSubst
          (homOfJointlyInjective f₁ f₂ hf _ _ g hg₁ hg₂ (ρ b) _ _ (hρ₁ b) (hρ₂ b)).hasSubst
        exact powerSeries_eq_of_map_eq hf (map_subst_add_eq f₁ L₁ hg₁ hρ₁ a b hab)
          (map_subst_add_eq f₂ L₂ hg₂ hρ₂ a b hab) }

@[simp]
theorem formalGroup_ofJointlyInjective_toPowerSeries
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y) (L₁ : FormalModuleLaw A T₁)
    (L₂ : FormalModuleLaw A T₂) (g : MvPowerSeries (Fin 2) R) (ρ : A → PowerSeries R) (hg₁ hg₂)
    (hρ₁ hρ₂) :
    (ofJointlyInjective f₁ f₂ hf L₁ L₂ g ρ hg₁ hg₂ hρ₁ hρ₂).formalGroup.toPowerSeries = g :=
  (rfl)

@[simp]
theorem act_ofJointlyInjective_toPowerSeries
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y) (L₁ : FormalModuleLaw A T₁)
    (L₂ : FormalModuleLaw A T₂) (g : MvPowerSeries (Fin 2) R) (ρ : A → PowerSeries R) (hg₁ hg₂)
    (hρ₁ hρ₂) (a : A) :
    ((ofJointlyInjective f₁ f₂ hf L₁ L₂ g ρ hg₁ hg₂ hρ₁ hρ₂).formalModule.act a).toPowerSeries =
      ρ a :=
  (rfl)

/-- The descended law extends along `f₁` to `L₁`. -/
@[simp]
theorem map_ofJointlyInjective_left
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y) (L₁ : FormalModuleLaw A T₁)
    (L₂ : FormalModuleLaw A T₂) (g : MvPowerSeries (Fin 2) R) (ρ : A → PowerSeries R) (hg₁ hg₂)
    (hρ₁ hρ₂) : (ofJointlyInjective f₁ f₂ hf L₁ L₂ g ρ hg₁ hg₂ hρ₁ hρ₂).map f₁ = L₁ :=
  ext (FormalGroup.ext hg₁) fun a ↦ by simpa using hρ₁ a

/-- The descended law extends along `f₂` to `L₂`. -/
@[simp]
theorem map_ofJointlyInjective_right
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y) (L₁ : FormalModuleLaw A T₁)
    (L₂ : FormalModuleLaw A T₂) (g : MvPowerSeries (Fin 2) R) (ρ : A → PowerSeries R) (hg₁ hg₂)
    (hρ₁ hρ₂) : (ofJointlyInjective f₁ f₂ hf L₁ L₂ g ρ hg₁ hg₂ hρ₁ hρ₂).map f₂ = L₂ :=
  ext (FormalGroup.ext hg₂) fun a ↦ by simpa using hρ₂ a

end Descent

/-! ### Change of coordinate -/

section Smul

/-- Change of coordinate on a formal module law: the law becomes `φ • F` and each action series
becomes `φ ∘ [a] ∘ φ⁻¹`, the transport of the structure along the isomorphism `φ : F ≅ φ • F`. -/
instance : SMul (FormalCoordinate R) (FormalModuleLaw A R) where
  smul φ L := ⟨φ • L.formalGroup, L.formalModule.conj (FormalGroup.smulIso φ L.formalGroup)⟩

private theorem smul_def (φ : FormalCoordinate R) (L : FormalModuleLaw A R) :
    φ • L = ⟨φ • L.formalGroup, L.formalModule.conj (FormalGroup.smulIso φ L.formalGroup)⟩ :=
  (rfl)

@[simp]
theorem formalGroup_smul (φ : FormalCoordinate R) (L : FormalModuleLaw A R) :
    (φ • L).formalGroup = φ • L.formalGroup := (rfl)

/-- The action series of `φ • L` are `φ ∘ [a] ∘ φ⁻¹`. -/
theorem act_smul_toPowerSeries (φ : FormalCoordinate R) (L : FormalModuleLaw A R) (a : A) :
    ((φ • L).formalModule.act a).toPowerSeries =
      subst (subst φ⁻¹.toPowerSeries (L.formalModule.act a).toPowerSeries) φ.toPowerSeries := by
  rw [smul_def]
  simp

/-- The coordinate `φ` as a homomorphism of formal modules from `L` to `φ • L`; it is an
isomorphism, with inverse series `φ⁻¹`. -/
def smulHom (φ : FormalCoordinate R) (L : FormalModuleLaw A R) :
    FormalModule.Hom L.formalModule (φ • L).formalModule :=
  L.formalModule.conjHom (FormalGroup.smulIso φ L.formalGroup)

@[simp]
theorem smulHom_toPowerSeries (φ : FormalCoordinate R) (L : FormalModuleLaw A R) :
    (smulHom φ L).toPowerSeries = φ.toPowerSeries := by
  simp [smulHom]

/-- If `φ • L = L'`, the series of `φ` is a homomorphism of formal modules from `L` to `L'`. -/
def homOfSMulEq {φ : FormalCoordinate R} {L L' : FormalModuleLaw A R} (h : φ • L = L') :
    FormalModule.Hom L.formalModule L'.formalModule :=
  h ▸ smulHom φ L

@[simp]
theorem homOfSMulEq_toPowerSeries {φ : FormalCoordinate R} {L L' : FormalModuleLaw A R}
    (h : φ • L = L') : (homOfSMulEq h).toPowerSeries = φ.toPowerSeries := by
  subst h
  exact smulHom_toPowerSeries φ L

/-- **Coordinate changes are the isomorphisms of formal modules**: `φ • L = L'` exactly when the
series of `φ` underlies a homomorphism of formal `A`-modules from `L` to `L'`. -/
theorem smul_eq_iff_exists_hom {φ : FormalCoordinate R} {L L' : FormalModuleLaw A R} :
    φ • L = L' ↔
      ∃ e : FormalModule.Hom L.formalModule L'.formalModule, e.toPowerSeries = φ.toPowerSeries := by
  refine ⟨fun h ↦ ⟨homOfSMulEq h, homOfSMulEq_toPowerSeries h⟩, fun ⟨e, he⟩ ↦ ?_⟩
  obtain ⟨F, ρ⟩ := L
  obtain ⟨F', ρ'⟩ := L'
  obtain rfl : φ • F = F' := e.toFormalGroupHom.smul_eq he
  have hφ : (FormalGroup.smulIso φ F).toHom = e.toFormalGroupHom :=
    FormalGroupHom.ext (by simp [he])
  -- the transported structure is the only one with which `φ` commutes
  obtain rfl : ρ' = ρ.conj (FormalGroup.smulIso φ F) :=
    (ρ.eq_conj_iff _ ρ').mpr fun a ↦ by rw [hφ]; exact e.comp_act a
  exact smul_def φ _

/-- Formal coordinates act on formal module laws by change of coordinate. -/
instance instMulActionFormalCoordinate : MulAction (FormalCoordinate R) (FormalModuleLaw A R) where
  one_smul L := smul_eq_iff_exists_hom.mpr ⟨FormalModule.Hom.id L.formalModule, by simp⟩
  mul_smul φ ψ L := smul_eq_iff_exists_hom.mpr
    ⟨(smulHom φ (ψ • L)).comp (smulHom ψ L), by simp⟩

/-- The stabilizer of `L` consists of its automorphisms as a formal `A`-module: `φ` fixes `L`
exactly when the series of `φ` underlies an endomorphism of formal modules of `L`. -/
theorem mem_stabilizer_iff_exists_hom {φ : FormalCoordinate R} {L : FormalModuleLaw A R} :
    φ ∈ MulAction.stabilizer (FormalCoordinate R) L ↔
      ∃ e : FormalModule.Hom L.formalModule L.formalModule, e.toPowerSeries = φ.toPowerSeries :=
  MulAction.mem_stabilizer_iff.trans smul_eq_iff_exists_hom

/-- Changing coordinates commutes with base change: for `f : R →ₐ[A] S`, the base change of
`φ • L` is the base change of `φ` acting on the base change of `L`. -/
theorem map_smul (f : R →ₐ[A] S) (φ : FormalCoordinate R) (L : FormalModuleLaw A R) :
    (φ • L).map f = FormalCoordinate.map (f : R →+* S) φ • L.map f := by
  -- base change of `smulHom φ L` is a homomorphism of formal modules with series `φ.map f`
  refine (smul_eq_iff_exists_hom.mpr ⟨
    { toFormalGroupHom := (smulHom φ L).toFormalGroupHom.map (f : R →+* S)
      comp_act := fun a ↦ by
        simpa only [FormalGroupHom.map_comp, map, FormalModule.map_act] using
          congrArg (·.map (f : R →+* S)) ((smulHom φ L).comp_act a) }, ?_⟩).symm
  simp

end Smul

end FormalModuleLaw

end TauCeti
