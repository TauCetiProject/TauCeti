/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import Mathlib.Topology.Sheaves.Stalks
import TauCeti.Order.Filter.Germ

/-!
# Stalks of the pushforward of a sheaf of dependent functions

Let `f : X ⟶ Y` be a continuous map and `A x` a family of types on `X`. The
pushforward along `f` of the sheaf of dependent functions has, over an open set `V`, the families
`s x : A x` indexed by the `x` with `f x ∈ V`. This file computes its stalks: two germs at `y`
agree exactly when the families agree on a set of the filter `comap f (𝓝 y)`, and if every `A x`
is inhabited then the stalk is the reduced product `Filter.Product` along that filter.

## Main declarations

* `TopCat.germ_pushforward_toTypes_eq_germ_iff`: equality of germs.
* `TopCat.pushforwardToTypesStalkEquivProduct`: the stalk at `y` is `(comap f (𝓝 y)).Product A`.

## References

* B. Bhatt, A. Mathew, *The arc-topology*, Construction 3.13.
-/

public section

open CategoryTheory TopologicalSpace Filter Topology

universe u v

namespace TopCat

variable {X Y : TopCat.{max u v}} (f : X ⟶ Y) (A : X → Type v)

/-- Two sections of the pushforward along `f` of the dependent functions have
the same germ at `y` if and only if they agree on a set of `comap f (𝓝 y)`. -/
theorem germ_pushforward_toTypes_eq_germ_iff (y : Y) {V W : Opens Y} (hV : y ∈ V) (hW : y ∈ W)
    (s : ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A)).obj (.op V))
    (t : ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A)).obj (.op W)) :
    Presheaf.germ ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A)) V y hV s =
      Presheaf.germ ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A))
        W y hW t ↔
      ∀ᶠ x in comap f (𝓝 y), ∀ (hxV : f x ∈ V) (hxW : f x ∈ W), s ⟨x, hxV⟩ = t ⟨x, hxW⟩ := by
  constructor
  · intro h
    obtain ⟨O, hO, iV, iW, hres⟩ := Presheaf.germ_eq
      ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A)) y hV hW s t h
    filter_upwards [preimage_mem_comap (O.isOpen.mem_nhds hO)] with x hx _ _
    exact congr_fun hres ⟨x, hx⟩
  · intro h
    obtain ⟨N, hN, hNs⟩ := mem_comap.1 h
    obtain ⟨O, hON, hO, hyO⟩ := mem_nhds_iff.1 hN
    refine Presheaf.germ_ext _ (⟨O, hO⟩ ⊓ V ⊓ W) (⟨⟨hyO, hV⟩, hW⟩ : y ∈ (⟨O, hO⟩ : Opens Y) ⊓ V ⊓ W)
      (homOfLE (inf_le_left.trans inf_le_right)) (homOfLE inf_le_right) ?_
    funext ⟨x, hx⟩
    exact hNs (hON hx.1.1) hx.1.2 hx.2

variable [∀ x, Nonempty (A x)]

/-- For inhabited factors, the stalk at `y` of the pushforward along `f` of the dependent functions
is the reduced product of the factors along `comap f (𝓝 y)`. -/
noncomputable def pushforwardToTypesStalkEquivProduct (y : Y) :
    Presheaf.stalk ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A)) y ≃
      (comap f (𝓝 y)).Product A :=
  (Equiv.ofBijective
    (Quotient.lift (s := (comap f (𝓝 y)).productSetoid A)
      (fun g => Presheaf.germ ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A))
        ⊤ y True.intro (fun x => g x.val))
      fun g g' h => (germ_pushforward_toTypes_eq_germ_iff f A y _ _ _ _).2 <| by
        filter_upwards [(productSetoid_apply _ g g').1 h] with x hx _ _ using hx)
    ⟨by
      rintro ⟨g⟩ ⟨g'⟩ h
      refine Quotient.sound (s := (comap f (𝓝 y)).productSetoid A)
        ((productSetoid_apply _ g g').2 ?_)
      filter_upwards [(germ_pushforward_toTypes_eq_germ_iff f A y _ _ _ _).1 h] with x hx
        using hx True.intro True.intro, fun z => by
      classical
      obtain ⟨V, hV, s, rfl⟩ := Presheaf.exists_germ_eq
        ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A)) (x := y) z
      let g : ∀ x, A x := fun x =>
        if hx : f x ∈ V then s ⟨x, hx⟩ else Classical.arbitrary (A x)
      refine ⟨(g : (comap f (𝓝 y)).Product A),
        (germ_pushforward_toTypes_eq_germ_iff f A y _ _ _ _).2 ?_⟩
      filter_upwards [preimage_mem_comap (V.isOpen.mem_nhds hV)] with x hx _ _
      exact dite_eq_left hx⟩).symm

/-- The inverse of `pushforwardToTypesStalkEquivProduct` sends the class of a family to the germ of
the corresponding global section. -/
@[simp]
theorem pushforwardToTypesStalkEquivProduct_symm_coe (y : Y) (g : ∀ x, A x) :
    (pushforwardToTypesStalkEquivProduct f A y).symm (g : (comap f (𝓝 y)).Product A) =
      Presheaf.germ ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A))
        ⊤ y True.intro (fun x => g x.val) :=
  (rfl)

/-- `pushforwardToTypesStalkEquivProduct` sends the germ of a section to the class of any family
that extends it. -/
theorem pushforwardToTypesStalkEquivProduct_germ (y : Y) {V : Opens Y} (hV : y ∈ V)
    (s : ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A)).obj (.op V))
    (g : ∀ x, A x) (hg : ∀ (x) (hx : f x ∈ V), s ⟨x, hx⟩ = g x) :
    pushforwardToTypesStalkEquivProduct f A y
        (Presheaf.germ ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A))
          V y hV s) =
      (g : (comap f (𝓝 y)).Product A) := by
  refine (Equiv.eq_symm_apply _).1 ?_
  rw [pushforwardToTypesStalkEquivProduct_symm_coe]
  exact (germ_pushforward_toTypes_eq_germ_iff f A y hV _ s _).2
    (Eventually.of_forall fun x hx _ => hg x hx)

/-- `pushforwardToTypesStalkEquivProduct` sends the germ of a global section to its class. -/
@[simp]
theorem pushforwardToTypesStalkEquivProduct_germ_top (y : Y) (g : ∀ x, A x) :
    pushforwardToTypesStalkEquivProduct f A y
        (ConcreteCategory.hom (C := Type max u v) (X := ∀ x : (⊤ : Opens X), A x.val)
          (Presheaf.germ ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A))
            ⊤ y True.intro) (fun x => g x.val)) =
      (g : (comap f (𝓝 y)).Product A) :=
  pushforwardToTypesStalkEquivProduct_germ f A y _ _ g fun _ _ => rfl

end TopCat
