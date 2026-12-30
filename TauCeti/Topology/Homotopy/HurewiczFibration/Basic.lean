/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.SerreFibration.Basic

/-!
# Hurewicz fibrations

A map `p : E → B` is a **Hurewicz fibration** when it is continuous and has the homotopy lifting
property (`TauCeti.HasHomotopyLiftingProperty`) with respect to every space.  A proposition cannot
quantify over the spaces of all universes, so `TauCeti.IsHurewiczFibration.{w} p` asks for the
homotopy lifting property with respect to every space in the universe `w`; the property for a
universe implies it for every smaller one (`TauCeti.IsHurewiczFibration.down`), since the homotopy
lifting property depends on the space only up to homeomorphism.

Every Hurewicz fibration is a Serre fibration (`TauCeti.IsHurewiczFibration.mem_serreFibrations`),
since the cubes are test spaces.  Homeomorphisms, the identity, product projections and maps to a
subsingleton are Hurewicz fibrations, and Hurewicz fibrations are closed under composition,
products and base change.

## Main definitions

* `TauCeti.IsHurewiczFibration.{w} p`: continuity and the homotopy lifting property with respect
  to every space in the universe `w`.

## Main results

* `TauCeti.isHurewiczFibration_iff`: the characterization by the homotopy lifting property.
* `TauCeti.IsHurewiczFibration.mem_serreFibrations`: a Hurewicz fibration is a Serre fibration.
* `TauCeti.IsHurewiczFibration.comp`: Hurewicz fibrations are closed under composition.
* `TauCeti.IsHurewiczFibration.prodMap`: the product of two Hurewicz fibrations is one.
* `TauCeti.IsHurewiczFibration.pullback`: the base change of a Hurewicz fibration along any map is
  a Hurewicz fibration.
* `TauCeti.IsHurewiczFibration.comp_subtypeVal`: the restriction of a Hurewicz fibration to a
  subset of the total space closed under joining by paths is a Hurewicz fibration.
* `TauCeti.IsHurewiczFibration.codRestrict`: the corestriction of a Hurewicz fibration to a subset
  of the base containing its range is a Hurewicz fibration.
* `TauCeti.IsHurewiczFibration.restrictPreimage_subtypeVal_comp`: a Hurewicz fibration over a
  subset `W` of `X` restricts to a Hurewicz fibration over each subset of `X` whose paths do not
  leave `W`.
* `Homeomorph.isHurewiczFibration`, `TauCeti.isHurewiczFibration_id`,
  `TauCeti.isHurewiczFibration_fst`, `TauCeti.isHurewiczFibration_of_subsingleton`:
  homeomorphisms, the identity, product projections and maps to a subsingleton are Hurewicz
  fibrations.
* `TauCeti.not_isHurewiczFibration_const_unit`: the inclusion of a point is not a Hurewicz
  fibration when a path leaves the point.

## References

* W. Hurewicz, *On the concept of fiber space*, Proc. Nat. Acad. Sci. 41 (1955), 956–961.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter I.7.
-/

public section

open unitInterval

universe w w' u v u' v'

namespace TauCeti

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  {A : Type w} [TopologicalSpace A]

/-- A map `p : E → B` is a **Hurewicz fibration**, for test spaces in the universe `w`, when it is
continuous and has the homotopy lifting property with respect to every space in `Type w`. -/
def IsHurewiczFibration.{w₀, u₀, v₀} {E : Type u₀} {B : Type v₀} [TopologicalSpace E]
    [TopologicalSpace B] (p : E → B) : Prop :=
  Continuous p ∧ ∀ (A : Type w₀) [TopologicalSpace A], HasHomotopyLiftingProperty p A

/-- A map is a Hurewicz fibration, for test spaces in the universe `w`, if and only if it is
continuous and has the homotopy lifting property with respect to every space in `Type w`. -/
theorem isHurewiczFibration_iff :
    IsHurewiczFibration.{w} p ↔
      Continuous p ∧ ∀ (A : Type w) [TopologicalSpace A], HasHomotopyLiftingProperty p A :=
  Iff.rfl

/-- A homeomorphism is a Hurewicz fibration. -/
theorem _root_.Homeomorph.isHurewiczFibration (e : E ≃ₜ B) : IsHurewiczFibration.{w} e :=
  ⟨e.continuous, fun A _ ↦ e.hasHomotopyLiftingProperty A⟩

namespace IsHurewiczFibration

/-- A Hurewicz fibration is continuous. -/
theorem continuous (h : IsHurewiczFibration.{w} p) : Continuous p :=
  h.1

/-- A Hurewicz fibration has the homotopy lifting property with respect to each test space. -/
theorem hasHomotopyLiftingProperty (h : IsHurewiczFibration.{w} p) (A : Type w)
    [TopologicalSpace A] : HasHomotopyLiftingProperty p A :=
  h.2 A

/-- A Hurewicz fibration for test spaces in a universe is one for every smaller universe. -/
theorem down (h : IsHurewiczFibration.{max w w'} p) : IsHurewiczFibration.{w} p :=
  ⟨h.1, fun A _ ↦ (Homeomorph.ulift.{w'} : ULift A ≃ₜ A).hasHomotopyLiftingProperty_iff.1
    (h.2 (ULift.{w'} A))⟩

/-- A Hurewicz fibration is a Serre fibration: the cubes `Iⁿ` are among the test spaces. -/
theorem mem_serreFibrations {E B : _root_.TopCat.{u}} {p : E ⟶ B}
    (h : IsHurewiczFibration.{w} p) : TopCat.serreFibrations p :=
  TopCat.mem_serreFibrations_iff_cube.2 fun n ↦
    (h.down : IsHurewiczFibration.{0} p).hasHomotopyLiftingProperty (Fin n → I)

/-- Hurewicz fibrations are closed under composition. -/
theorem comp {C : Type v'} [TopologicalSpace C] {q : B → C} (hq : IsHurewiczFibration.{w} q)
    (hp : IsHurewiczFibration.{w} p) : IsHurewiczFibration.{w} (q ∘ p) :=
  ⟨hq.1.comp hp.1, fun A _ ↦ (hq.2 A).comp (hp.2 A) hp.1⟩

/-- The product of two Hurewicz fibrations is a Hurewicz fibration. -/
theorem prodMap {E' : Type u'} {B' : Type v'} [TopologicalSpace E'] [TopologicalSpace B']
    {q : E' → B'} (hp : IsHurewiczFibration.{w} p) (hq : IsHurewiczFibration.{w} q) :
    IsHurewiczFibration.{w} (Prod.map p q) :=
  ⟨hp.1.prodMap hq.1, fun A _ ↦ (hp.2 A).prodMap (hq.2 A)⟩

/-- The base change of a Hurewicz fibration along any continuous map is a Hurewicz fibration. -/
theorem pullback {B' : Type v'} [TopologicalSpace B'] (hp : IsHurewiczFibration.{w} p)
    (g : C(B', B)) :
    IsHurewiczFibration.{w} (fun x : {x : B' × E // g x.1 = p x.2} ↦ x.val.1) :=
  ⟨by fun_prop, fun A _ ↦ (hp.2 A).pullback g⟩

/-- Precomposing a Hurewicz fibration with a homeomorphism gives a Hurewicz fibration. -/
theorem comp_homeomorph {E' : Type u'} [TopologicalSpace E'] (hp : IsHurewiczFibration.{w} p)
    (e : E' ≃ₜ E) : IsHurewiczFibration.{w} (p ∘ e) :=
  hp.comp e.isHurewiczFibration

/-- The restriction of a Hurewicz fibration to a subset of the total space that is closed under
joining by paths, for instance a union of path components, is a Hurewicz fibration. -/
theorem comp_subtypeVal (hp : IsHurewiczFibration.{w} p) {S : Set E}
    (hS : ∀ ⦃e e' : E⦄, e ∈ S → Joined e e' → e' ∈ S) :
    IsHurewiczFibration.{w} (p ∘ Subtype.val : S → B) :=
  ⟨hp.1.comp continuous_subtypeVal,
    fun A _ ↦ HasHomotopyLiftingProperty.comp_subtypeVal (hp.2 A) hS⟩

/-- The corestriction of a Hurewicz fibration to a subset of the base containing its range, for
instance a path component of the base containing the range, is a Hurewicz fibration. -/
theorem codRestrict (hp : IsHurewiczFibration.{w} p) {S : Set B} (hS : ∀ e, p e ∈ S) :
    IsHurewiczFibration.{w} (Set.codRestrict p S hS) :=
  ⟨hp.1.codRestrict hS, fun A _ ↦ (hp.2 A).codRestrict hS⟩

/-- **A fibration over a subset, restricted over a subset of the ambient space.** Let `p : E → W` be
a Hurewicz fibration over a subset `W` of `X`, and `S` a subset of `X` such that a path in `S`
starting in `W` stays in `W`. Then the map from the part of `E` over `S` to `S` is a Hurewicz
fibration, although `E → X` need not be one. -/
theorem restrictPreimage_subtypeVal_comp {X : Type v} [TopologicalSpace X] {W : Set X} {p : E → W}
    (hp : IsHurewiczFibration.{w} p) {S : Set X}
    (hS : ∀ ⦃a b : S⦄, (a : X) ∈ W → Joined a b → (b : X) ∈ W) :
    IsHurewiczFibration.{w} (S.restrictPreimage (Subtype.val ∘ p)) := by
  -- It is the pullback of `p` to `S ∩ W`, followed by the inclusion of `S ∩ W` into `S`.
  have hincl : IsHurewiczFibration.{w} (Subtype.val : {a : S | (a : X) ∈ W} → S) :=
    (Homeomorph.refl S).isHurewiczFibration.comp_subtypeVal hS
  let g : C({a : S | (a : X) ∈ W}, W) := ⟨fun a ↦ ⟨a.val.val, a.property⟩, by fun_prop⟩
  have hmem (x : {x : {a : S | (a : X) ∈ W} × E // g x.1 = p x.2}) :
      x.val.2 ∈ Subtype.val ∘ p ⁻¹' S := by
    rw [Set.mem_preimage, Function.comp_apply, ← x.property]
    exact x.val.1.val.property
  let e : (Subtype.val ∘ p ⁻¹' S : Set E) ≃ₜ
      {x : {a : S | (a : X) ∈ W} × E // g x.1 = p x.2} :=
    { toFun x := ⟨(⟨⟨p x.val, x.property⟩, (p x.val).property⟩, x.val), rfl⟩
      invFun x := ⟨x.val.2, hmem x⟩
      left_inv _ := rfl
      right_inv x := Subtype.ext (Prod.ext
        (Subtype.ext (Subtype.ext (congrArg Subtype.val x.property).symm)) rfl)
      continuous_toFun := ((((continuous_subtypeVal.comp (hp.continuous.comp
        continuous_subtypeVal)).subtype_mk _).subtype_mk _).prodMk
          continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_snd.comp continuous_subtypeVal).subtype_mk hmem }
  exact hincl.comp (IsHurewiczFibration.comp_homeomorph (hp.pullback g) e)

end IsHurewiczFibration

/-- The identity of a space is a Hurewicz fibration. -/
theorem isHurewiczFibration_id : IsHurewiczFibration.{w} (id : B → B) :=
  (Homeomorph.refl B).isHurewiczFibration

/-- A map to a subsingleton space is a Hurewicz fibration. -/
theorem isHurewiczFibration_of_subsingleton [Subsingleton B] : IsHurewiczFibration.{w} p :=
  ⟨continuous_of_const fun _ _ ↦ Subsingleton.elim _ _,
    fun A _ ↦ hasHomotopyLiftingProperty_of_subsingleton A⟩

/-- The projection `B × F → B` is a Hurewicz fibration. -/
theorem isHurewiczFibration_fst (F : Type u') [TopologicalSpace F] :
    IsHurewiczFibration.{w} (Prod.fst : B × F → B) :=
  ⟨continuous_fst, fun A _ ↦ hasHomotopyLiftingProperty_fst F A⟩

/-- **The inclusion of a point `x` is not a Hurewicz fibration** as soon as a path leaves `x`: a
path from `x` to `y ≠ x` does not lift to the point. -/
theorem not_isHurewiczFibration_const_unit {x y : B} (hxy : Joined x y) (hy : y ≠ x) :
    ¬ IsHurewiczFibration.{w} (fun _ : Unit ↦ x) := fun h ↦ by
  obtain ⟨⟨u, hu⟩, -⟩ := (h.hasHomotopyLiftingProperty PUnit).exists_joined_of_joined (y := ()) hxy
  exact hy hu.symm

end TauCeti
