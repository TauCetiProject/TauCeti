/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Base change of formal group laws

Mathlib constructs the base change `F.map f` of a formal group law by applying `f` to every
coefficient. This file supplies its basic functorial API: identity and composition laws,
preservation and reflection of commutativity, descent along jointly injective families of
coefficient maps, and compatibility with the additive and multiplicative formal group laws.

Descent along a jointly injective family glues formal group laws over the targets that come from a
common series over `R`; for a pair of maps out of a fibre product this is the gluing step of
Schlessinger's criterion for deformation functors. Descent along a single injective map is the
case of a one-element family.

## Main definitions and results

* `FormalGroup.map_id` and `FormalGroup.map_comp`: base change is functorial.
* `FormalGroup.map_injective`: base change along an injective homomorphism is injective.
* `FormalGroup.isComm_map` and `FormalGroup.isComm_of_map`: preservation and reflection of
  commutativity.
* `MvPowerSeries.eq_of_forall_map_eq` and `PowerSeries.eq_of_forall_map_eq`: series are
  determined by their coefficient extensions along a jointly injective family of maps.
* `FormalGroup.ofJointlyInjective`: descend a series whose coefficient extensions along a jointly
  injective family of maps are formal group laws.
* `FormalGroup.ofMap`: descend a law whose coefficients lift along an injective map.
* `FormalGroup.map_𝔾ₐ` and `FormalGroup.map_𝔾ₘ`: the standard laws are stable under base change.
* `FormalGroup.subst_map_toPowerSeries_map`: a power series additive along `F` stays additive along
  `F` after base change.
* `FormalGroup.mapPointHom`: base change of power-series points as an additive monoid homomorphism
  `F.Point σ →+ (F.map f).Point σ`.
-/

public section

open MvPowerSeries

namespace FormalGroup

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Base change along an injective coefficient homomorphism is injective. -/
theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (fun F : FormalGroup R ↦ F.map f) := by
  intro F G h
  apply FormalGroup.ext
  ext1 d
  apply hf
  simpa only [map_toPowerSeries, coeff_map] using
    congrArg (fun K ↦ coeff d K.toPowerSeries) h

/-- Base-changing a formal group law along the identity homomorphism changes nothing. -/
@[simp]
theorem map_id (F : FormalGroup R) : F.map (RingHom.id R) = F := by
  ext
  simp

/-- Successive base changes of a formal group law agree with base change along the composite. -/
@[simp]
theorem map_comp (F : FormalGroup R) (f : R →+* S) (g : S →+* T) :
    (F.map f).map g = F.map (g.comp f) := by
  ext
  simp

/-- A base change of a commutative formal group law is commutative. -/
instance isComm_map (F : FormalGroup R) [F.IsComm] (f : R →+* S) : (F.map f).IsComm where
  comm := by
    have h := congrArg (MvPowerSeries.map f) (IsComm.comm (F := F))
    rwa [map_subst_finTwo f HasSubst.X_X, map_X, map_X] at h

/-- An injective coefficient map reflects commutativity. -/
theorem isComm_of_map {F : FormalGroup R} {f : R →+* S} (hf : Function.Injective f)
    [(F.map f).IsComm] : F.IsComm where
  comm := by
    ext d
    apply hf
    have h := congrArg (coeff d) (IsComm.comm (F := F.map f))
    rwa [map_toPowerSeries, ← map_X f 1, ← map_X f 0, ← map_subst_finTwo f HasSubst.X_X,
      coeff_map, coeff_map] at h

section JointlyInjective

variable {ι : Type*} {S' : ι → Type*} [∀ i, CommRing (S' i)]

/-- Series over `R` are determined by their coefficient extensions along a jointly injective
family of maps. -/
theorem _root_.MvPowerSeries.eq_of_forall_map_eq {σ A : Type*} [Semiring A] {B : ι → Type*}
    [∀ i, Semiring (B i)] {f : ∀ i, A →+* B i} (hf : Function.Injective (RingHom.pi f))
    {P Q : MvPowerSeries σ A} (h : ∀ i, P.map (f i) = Q.map (f i)) : P = Q := by
  ext d
  exact hf (funext fun i ↦ by simpa using congrArg (coeff d) (h i))

/-- One-variable series over `R` are determined by their coefficient extensions along a jointly
injective family of maps. -/
theorem _root_.PowerSeries.eq_of_forall_map_eq {A : Type*} [Semiring A] {B : ι → Type*}
    [∀ i, Semiring (B i)] {f : ∀ i, A →+* B i} (hf : Function.Injective (RingHom.pi f))
    {P Q : PowerSeries A} (h : ∀ i, P.map (f i) = Q.map (f i)) : P = Q := by
  ext n
  exact hf (funext fun i ↦ by simpa using congrArg (PowerSeries.coeff n) (h i))

/-- **Descent of formal group laws along a jointly injective family of maps** `f i : R →+* S' i`:
a series `g` over `R` whose coefficient extension along every `f i` is a formal group law `F i`
is a formal group law over `R`. For a pair of maps out of a fibre product, this glues two laws
that agree over the common quotient. -/
def ofJointlyInjective (f : ∀ i, R →+* S' i) (hf : Function.Injective (RingHom.pi f))
    (g : MvPowerSeries (Fin 2) R) (F : ∀ i, FormalGroup (S' i))
    (hg : ∀ i, g.map (f i) = (F i).toPowerSeries) : FormalGroup R where
  toPowerSeries := g
  zero_constantCoeff := hf (funext fun i ↦ by simpa [← hg] using (F i).zero_constantCoeff)
  lin_coeff_X := hf (funext fun i ↦ by simpa [← hg] using (F i).lin_coeff_X)
  lin_coeff_Y := hf (funext fun i ↦ by simpa [← hg] using (F i).lin_coeff_Y)
  assoc := by
    have h₀ : constantCoeff g = 0 :=
      hf (funext fun i ↦ by simpa [← hg] using (F i).zero_constantCoeff)
    refine MvPowerSeries.eq_of_forall_map_eq hf fun i ↦ ?_
    simp only [map_subst_finTwo (f i) (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 h₀),
      map_subst_finTwo (f i) (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 h₀),
      map_subst_finTwo (f i) HasSubst.X_X, map_X, hg, (F i).assoc]

/-- The underlying series of the descended formal group is the given series. -/
@[simp]
theorem ofJointlyInjective_toPowerSeries (f : ∀ i, R →+* S' i)
    (hf : Function.Injective (RingHom.pi f)) (g : MvPowerSeries (Fin 2) R)
    (F : ∀ i, FormalGroup (S' i)) (hg : ∀ i, g.map (f i) = (F i).toPowerSeries) :
    (ofJointlyInjective f hf g F hg).toPowerSeries = g := (rfl)

/-- Extending coefficients of the descended formal group along `f i` recovers `F i`. -/
@[simp]
theorem map_ofJointlyInjective (f : ∀ i, R →+* S' i) (hf : Function.Injective (RingHom.pi f))
    (g : MvPowerSeries (Fin 2) R) (F : ∀ i, FormalGroup (S' i))
    (hg : ∀ i, g.map (f i) = (F i).toPowerSeries) (i : ι) :
    (ofJointlyInjective f hf g F hg).map (f i) = F i := FormalGroup.ext (hg i)

end JointlyInjective

/-- Descend a formal group law along an injective coefficient map, given a power series
whose coefficient extension is that law: the case of `FormalGroup.ofJointlyInjective` for a
one-element family. -/
def ofMap (f : R →+* S) (hf : Function.Injective f) (g : MvPowerSeries (Fin 2) R)
    (F : FormalGroup S) (hg : g.map f = F.toPowerSeries) : FormalGroup R :=
  ofJointlyInjective (fun _ : Unit ↦ f) (fun _ _ h ↦ hf (congrFun h ())) g (fun _ ↦ F)
    fun _ ↦ hg

/-- The underlying series of the descended formal group is the given series. -/
@[simp]
theorem ofMap_toPowerSeries (f : R →+* S) (hf : Function.Injective f)
    (g : MvPowerSeries (Fin 2) R) (F : FormalGroup S) (hg : g.map f = F.toPowerSeries) :
    (ofMap f hf g F hg).toPowerSeries = g := (rfl)

/-- Extending coefficients of the descended formal group recovers the original law. -/
@[simp]
theorem map_ofMap (f : R →+* S) (hf : Function.Injective f)
    (g : MvPowerSeries (Fin 2) R) (F : FormalGroup S) (hg : g.map f = F.toPowerSeries) :
    (ofMap f hf g F hg).map f = F := FormalGroup.ext hg

/-- The additive formal group law is unchanged by base change. -/
@[simp]
theorem map_𝔾ₐ (f : R →+* S) : (𝔾ₐ (R := R)).map f = 𝔾ₐ := by
  ext
  simp [FormalGroup.𝔾ₐ]

/-- The multiplicative formal group law is unchanged by base change. -/
@[simp]
theorem map_𝔾ₘ (f : R →+* S) : (𝔾ₘ (R := R)).map f = 𝔾ₘ := by
  ext
  simp [FormalGroup.𝔾ₘ]

/-- A power series additive along `F` stays additive along `F` after base change. -/
theorem subst_map_toPowerSeries_map (F : FormalGroup R) (f : R →+* S) {g : PowerSeries R}
    (hg : PowerSeries.subst F.toPowerSeries g =
      PowerSeries.subst (X 0) g + PowerSeries.subst (X 1) g) :
    PowerSeries.subst (F.map f).toPowerSeries (g.map f) =
      PowerSeries.subst (X 0) (g.map f) + PowerSeries.subst (X 1) (g.map f) := by
  have := congrArg (MvPowerSeries.map f) hg
  rwa [map_add, PowerSeries.map_subst (.of_constantCoeff_zero F.zero_constantCoeff),
    PowerSeries.map_subst (.X 0), PowerSeries.map_subst (.X 1), map_X, map_X,
    ← map_toPowerSeries] at this

/-- Base change of power-series points along a ring homomorphism `f : R →+* S`. -/
noncomputable def mapPointHom (F : FormalGroup R) (f : R →+* S) (σ : Type*) :
    F.Point σ →+ (F.map f).Point σ where
  toFun x := ⟨MvPowerSeries.map f x.val, by
    rw [PowerSeries.HasSubst, constantCoeff_map]
    exact x.prop.map f⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext <| by
    have hxy : HasSubst ![x.val, y.val] :=
      hasSubst_of_constantCoeff_nilpotent (Fin.forall_fin_two.mpr ⟨x.prop, y.prop⟩)
    simp only [add_apply, MvPowerSeries.map_subst hxy]
    congr 1
    exact funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp]
theorem val_mapPointHom (F : FormalGroup R) (f : R →+* S) {σ : Type*} (x : F.Point σ) :
    (F.mapPointHom f σ x).val = MvPowerSeries.map f x.val := (rfl)

end FormalGroup
