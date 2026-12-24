/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Stalks of a product family on the space of ultrafilters

Let `f : X ⟶ Y` be a continuous map and `A x` a family of types on `X`. The
pushforward along `f` of the sheaf of dependent functions has, over an open set `V`, the families
`s x : A x` indexed by the `x` with `f x ∈ V`. This file computes its stalks: two germs at `y`
agree exactly when the families agree on a set of the filter `comap f (𝓝 y)`, and if every `A x`
is inhabited then the stalk is the reduced product `Filter.Product` along that filter.

For `pure : I → Ultrafilter I` this is the presheaf `TopCat.productPresheaf A` on the space of
ultrafilters, and its stalk at `U` is the ultraproduct along `U`.

## Main declarations

* `TopCat.germ_pushforward_eq_germ_iff`: equality of germs of the pushforward along `f`.
* `TopCat.stalkPushforwardEquivProduct`: the stalk at `y` is `(comap f (𝓝 y)).Product A`.
* `TopCat.productPresheaf`, `TopCat.productPresheaf_isSheaf`: the sheaf of products on
  `Ultrafilter I`.
* `TopCat.ultrafilterStalkEquivProduct`: its stalk at `U` is `(U : Filter I).Product A`.

## References

* B. Bhatt, A. Mathew, *The arc-topology*, Construction 3.13.
-/

public section

open CategoryTheory TopologicalSpace Filter Topology

universe u v

/-- The neighbourhoods of an ultrafilter `U` pull back along `pure` to `U` itself. -/
theorem Ultrafilter.comap_pure_nhds {I : Type*} (U : Ultrafilter I) :
    Filter.comap (pure : I → Ultrafilter I) (𝓝 U) = (U : Filter I) :=
  le_antisymm (ultrafilter_comap_pure_nhds U) U.tendsto_pure_self.le_comap

namespace TopCat

/-- Unfolds the relation of the reduced product, which has no membership lemma in Mathlib. -/
private theorem productSetoid_rel_iff {I : Type*} {A : I → Type*} (l : Filter I)
    (f g : ∀ i, A i) : l.productSetoid A f g ↔ ∀ᶠ i in l, f i = g i :=
  Iff.rfl

section Pushforward

variable {X Y : TopCat.{max u v}} (f : X ⟶ Y) (A : X → Type v)

/-- Two sections of the pushforward along `f` of the dependent functions have
the same germ at `y` if and only if they agree on a set of `comap f (𝓝 y)`. -/
theorem germ_pushforward_eq_germ_iff (y : Y) {V W : Opens Y} (hV : y ∈ V) (hW : y ∈ W)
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
noncomputable def stalkPushforwardEquivProduct (y : Y) :
    Presheaf.stalk ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A)) y ≃
      (comap f (𝓝 y)).Product A :=
  (Equiv.ofBijective
    (Quotient.lift (s := (comap f (𝓝 y)).productSetoid A)
      (fun g => Presheaf.germ ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A))
        ⊤ y True.intro (fun x => g x.val))
      fun g g' h => (germ_pushforward_eq_germ_iff f A y _ _ _ _).2 <| by
        filter_upwards [(productSetoid_rel_iff _ g g').1 h] with x hx _ _ using hx)
    ⟨by
      rintro ⟨g⟩ ⟨g'⟩ h
      refine Quotient.sound (s := (comap f (𝓝 y)).productSetoid A)
        ((productSetoid_rel_iff _ g g').2 ?_)
      filter_upwards [(germ_pushforward_eq_germ_iff f A y _ _ _ _).1 h] with x hx
        using hx True.intro True.intro, fun z => by
      classical
      obtain ⟨V, hV, s, rfl⟩ := Presheaf.exists_germ_eq
        ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A)) (x := y) z
      let g : ∀ x, A x := fun x =>
        if hx : f x ∈ V then s ⟨x, hx⟩ else Classical.arbitrary (A x)
      refine ⟨(g : (comap f (𝓝 y)).Product A),
        (germ_pushforward_eq_germ_iff f A y _ _ _ _).2 ?_⟩
      filter_upwards [preimage_mem_comap (V.isOpen.mem_nhds hV)] with x hx _ _
      exact dite_eq_left hx⟩).symm

/-- The inverse of `stalkPushforwardEquivProduct` sends the class of a family to the germ of the
corresponding global section. -/
@[simp]
theorem stalkPushforwardEquivProduct_symm_coe (y : Y) (g : ∀ x, A x) :
    (stalkPushforwardEquivProduct f A y).symm (g : (comap f (𝓝 y)).Product A) =
      Presheaf.germ ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A))
        ⊤ y True.intro (fun x => g x.val) :=
  (rfl)

/-- `stalkPushforwardEquivProduct` sends the germ of a section to the class of any family that
extends it. -/
theorem stalkPushforwardEquivProduct_germ (y : Y) {V : Opens Y} (hV : y ∈ V)
    (s : ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A)).obj (.op V))
    (g : ∀ x, A x) (hg : ∀ (x) (hx : f x ∈ V), s ⟨x, hx⟩ = g x) :
    stalkPushforwardEquivProduct f A y
        (Presheaf.germ ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A))
          V y hV s) =
      (g : (comap f (𝓝 y)).Product A) := by
  refine (Equiv.eq_symm_apply _).1 ?_
  rw [stalkPushforwardEquivProduct_symm_coe]
  exact (germ_pushforward_eq_germ_iff f A y hV _ s _).2
    (Eventually.of_forall fun x hx _ => hg x hx)

/-- `stalkPushforwardEquivProduct` sends the germ of a global section to its class. -/
@[simp]
theorem stalkPushforwardEquivProduct_germ_top (y : Y) (g : ∀ x, A x) :
    stalkPushforwardEquivProduct f A y
        (ConcreteCategory.hom (C := Type max u v) (X := ∀ x : (⊤ : Opens X), A x.val)
          (Presheaf.germ ((Presheaf.pushforward (Type max u v) f).obj (presheafToTypes X A))
            ⊤ y True.intro) (fun x => g x.val)) =
      (g : (comap f (𝓝 y)).Product A) :=
  stalkPushforwardEquivProduct_germ f A y _ _ g fun _ _ => rfl

end Pushforward

section Ultrafilter

variable {I : Type (max u v)} [TopologicalSpace I] [DiscreteTopology I] (A : I → Type v)

/-- The presheaf of products `J ↦ ∏_{i ∈ J} A i` on the space of ultrafilters on `I`: the
pushforward along `pure` of the dependent functions on `I`. -/
@[expose]
def productPresheaf : (TopCat.of (Ultrafilter I)).Presheaf (Type max u v) :=
  (Presheaf.pushforward (Type max u v)
    (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
      (presheafToTypes (TopCat.of I) A)

/-- `productPresheaf A` is a sheaf. -/
theorem productPresheaf_isSheaf : (productPresheaf A).IsSheaf :=
  Sheaf.pushforward_sheaf_of_sheaf _ (Presheaf.toTypes_isSheaf _ _)

/-- Restriction in `productPresheaf A` forgets the factors outside the smaller open set. -/
@[simp]
theorem productPresheaf_map_apply {V W : (Opens (TopCat.of (Ultrafilter I)))ᵒᵖ} (h : V ⟶ W)
    (s : (productPresheaf A).obj V) (i : {i : I // (pure i : Ultrafilter I) ∈ W.unop}) :
    (productPresheaf A).map h s i = s ⟨i.val, leOfHom h.unop i.property⟩ :=
  (rfl)

/-- Two sections of `productPresheaf A` have the same germ at the ultrafilter `U` if and only if
they agree on a set belonging to `U`. -/
theorem germ_productPresheaf_eq_germ_iff (U : Ultrafilter I)
    {V W : Opens (TopCat.of (Ultrafilter I))} (hV : U ∈ V) (hW : U ∈ W)
    (s : (productPresheaf A).obj (.op V)) (t : (productPresheaf A).obj (.op W)) :
    Presheaf.germ (productPresheaf A) V U hV s = Presheaf.germ (productPresheaf A) W U hW t ↔
      ∀ᶠ i in (U : Filter I), ∀ (hiV : (pure i : Ultrafilter I) ∈ V)
        (hiW : (pure i : Ultrafilter I) ∈ W), s ⟨i, hiV⟩ = t ⟨i, hiW⟩ := by
  conv_rhs => rw [← U.comap_pure_nhds]
  exact germ_pushforward_eq_germ_iff _ A (X := TopCat.of I) U hV hW s t

variable [∀ i, Nonempty (A i)]

/-- For inhabited factors, the stalk of `productPresheaf A` at the ultrafilter `U` is the
ultraproduct of the factors along `U`. -/
noncomputable def ultrafilterStalkEquivProduct (U : Ultrafilter I) :
    Presheaf.stalk (productPresheaf A) U ≃ (U : Filter I).Product A :=
  (stalkPushforwardEquivProduct (X := TopCat.of I) (Y := TopCat.of (Ultrafilter I))
    (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩) A U).trans
    (Quotient.congrRight fun g g' => by
      rw [productSetoid_rel_iff, productSetoid_rel_iff, ← U.comap_pure_nhds]
      rfl)

/-- The inverse of `ultrafilterStalkEquivProduct` sends the class of a family to the germ of the
corresponding global section. -/
@[simp]
theorem ultrafilterStalkEquivProduct_symm_coe (U : Ultrafilter I) (g : ∀ i, A i) :
    (ultrafilterStalkEquivProduct A U).symm (g : (U : Filter I).Product A) =
      Presheaf.germ (productPresheaf A) ⊤ U True.intro (fun i => g i.val) :=
  (rfl)

/-- `ultrafilterStalkEquivProduct` sends the germ of a section to the class of any family that
extends it. -/
theorem ultrafilterStalkEquivProduct_germ (U : Ultrafilter I)
    {V : Opens (TopCat.of (Ultrafilter I))} (hV : U ∈ V) (s : (productPresheaf A).obj (.op V))
    (g : ∀ i, A i) (hg : ∀ (i) (hi : (pure i : Ultrafilter I) ∈ V), s ⟨i, hi⟩ = g i) :
    ultrafilterStalkEquivProduct A U (Presheaf.germ (productPresheaf A) V U hV s) =
      (g : (U : Filter I).Product A) := by
  refine (Equiv.eq_symm_apply _).1 ?_
  rw [ultrafilterStalkEquivProduct_symm_coe]
  exact (germ_productPresheaf_eq_germ_iff A U hV _ s _).2
    (Eventually.of_forall fun i hi _ => hg i hi)

/-- `ultrafilterStalkEquivProduct` sends the germ of a global section to its class. -/
@[simp]
theorem ultrafilterStalkEquivProduct_germ_top (U : Ultrafilter I) (g : ∀ i, A i) :
    ultrafilterStalkEquivProduct A U
        (Presheaf.germ (productPresheaf A) ⊤ U True.intro
          (fun i : (Opens.map (ofHom (X := I) (Y := Ultrafilter I)
            ⟨pure, continuous_of_discreteTopology⟩)).obj ⊤ => g i.val)) =
      (g : (U : Filter I).Product A) :=
  ultrafilterStalkEquivProduct_germ A U _ _ g fun _ _ => rfl

end Ultrafilter

end TopCat
