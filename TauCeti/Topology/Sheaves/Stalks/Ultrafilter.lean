/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import TauCeti.Topology.Sheaves.Stalks.DependentFunctions
import TauCeti.Order.Filter.Germ
import TauCeti.Topology.Compactification.StoneCech

/-!
# Stalks of a product family on the space of ultrafilters

Let `A i` be a family of types indexed by `I`, and give `I` the discrete topology. The pushforward
of the sheaf of dependent functions along `pure : I → Ultrafilter I` is the presheaf
`TopCat.ultrafilterProductPresheaf A` on the space of ultrafilters. Its stalk at `U` is the
quotient of the partial sections, that is, the families on a set of `U`, by agreement on a set of
`U`. If every `A i` is inhabited, this is the ultraproduct along `U`.

## Main declarations

* `TopCat.ultrafilterProductPresheaf`, `TopCat.ultrafilterProductPresheaf_isSheaf`: the sheaf of
  products on `Ultrafilter I`.
* `TopCat.ultrafilterProductPresheafStalkEquivPartialSections`: its stalk at `U` is the quotient of
  the partial sections, for arbitrary factors.
* `TopCat.ultrafilterProductPresheafStalkEquiv`: its stalk at `U` is `(U : Filter I).Product A`.

## References

* B. Bhatt, A. Mathew, *The arc-topology*, Construction 3.13.
-/

public section

open CategoryTheory TopologicalSpace Filter Topology

universe u v

namespace TopCat

variable {I : Type u} (A : I → Type v)

/-- The presheaf of products `J ↦ ∏_{i ∈ J} A i` on the space of ultrafilters on `I`: the
pushforward along `pure` of the dependent functions on `I`. -/
@[expose]
def ultrafilterProductPresheaf : (TopCat.of (Ultrafilter I)).Presheaf (Type max u v) :=
  (Presheaf.pushforward (Type max u v)
    (ofHom (X := TopCat.discrete.obj I) (Y := Ultrafilter I)
      ⟨pure, continuous_of_discreteTopology⟩)).obj
      (presheafToTypes (TopCat.discrete.obj I) A)

/-- The sections of `ultrafilterProductPresheaf A` over `V` are the families on the indices whose
principal ultrafilter lies in `V`. -/
@[simp]
theorem ultrafilterProductPresheaf_obj (V : (Opens (TopCat.of (Ultrafilter I)))ᵒᵖ) :
    (ultrafilterProductPresheaf A).obj V =
      ((i : {i : I // (pure i : Ultrafilter I) ∈ V.unop}) → A i.val) :=
  (rfl)

/-- `ultrafilterProductPresheaf A` is a sheaf. -/
theorem ultrafilterProductPresheaf_isSheaf : (ultrafilterProductPresheaf A).IsSheaf :=
  Sheaf.pushforward_sheaf_of_sheaf _ (Presheaf.toTypes_isSheaf _ _)

/-- Restriction in `ultrafilterProductPresheaf A` forgets the factors outside the smaller open
set. -/
@[simp]
theorem ultrafilterProductPresheaf_map_apply {V W : (Opens (TopCat.of (Ultrafilter I)))ᵒᵖ}
    (h : V ⟶ W) (s : (ultrafilterProductPresheaf A).obj V)
    (i : {i : I // (pure i : Ultrafilter I) ∈ W.unop}) :
    (ultrafilterProductPresheaf A).map h s i = s ⟨i.val, leOfHom h.unop i.property⟩ :=
  (rfl)

end TopCat

namespace TopCat

variable {I : Type (max u v)} (A : I → Type v)

/-- Two sections of `ultrafilterProductPresheaf A` have the same germ at the ultrafilter `U` if and
only if they agree on a set belonging to `U`. -/
theorem germ_ultrafilterProductPresheaf_eq_germ_iff (U : Ultrafilter I)
    {V W : Opens (TopCat.of (Ultrafilter I))} (hV : U ∈ V) (hW : U ∈ W)
    (s : (ultrafilterProductPresheaf A).obj (.op V))
    (t : (ultrafilterProductPresheaf A).obj (.op W)) :
    Presheaf.germ (ultrafilterProductPresheaf A) V U hV s =
        Presheaf.germ (ultrafilterProductPresheaf A) W U hW t ↔
      ∀ᶠ i in (U : Filter I), ∀ (hiV : (pure i : Ultrafilter I) ∈ V)
        (hiW : (pure i : Ultrafilter I) ∈ W), s ⟨i, hiV⟩ = t ⟨i, hiW⟩ := by
  conv_rhs => rw [← U.comap_pure_nhds]
  exact germ_pushforward_toTypes_eq_germ_iff _ A (X := TopCat.discrete.obj I) U hV hW s t

/-- Agreement on a set of `U`, as an equivalence relation on the partial sections of `A`, that is,
on the families defined on a set belonging to `U`. -/
def ultrafilterPartialSectionSetoid (U : Ultrafilter I) :
    Setoid (Σ J : {J : Set I // J ∈ U}, ∀ i : J.val, A i.val) where
  r s t := ∀ᶠ i in (U : Filter I), ∀ (hs : i ∈ s.1.val) (ht : i ∈ t.1.val),
    s.2 ⟨i, hs⟩ = t.2 ⟨i, ht⟩
  iseqv :=
    { refl := fun _ => Eventually.of_forall fun _ _ _ => rfl
      symm := fun h => h.mono fun _ hi ht hs => (hi hs ht).symm
      trans := fun {_ t _} h h' => by
        filter_upwards [h, h', t.1.property] with i hi hi' ht hs hr
        exact (hi hs ht).trans (hi' ht hr) }

/-- Two partial sections are related exactly when they agree on a set of `U`. -/
@[simp]
theorem ultrafilterPartialSectionSetoid_apply (U : Ultrafilter I)
    (s t : Σ J : {J : Set I // J ∈ U}, ∀ i : J.val, A i.val) :
    ultrafilterPartialSectionSetoid A U s t ↔
      ∀ᶠ i in (U : Filter I), ∀ (hs : i ∈ s.1.val) (ht : i ∈ t.1.val),
        s.2 ⟨i, hs⟩ = t.2 ⟨i, ht⟩ :=
  Iff.rfl

/-- The stalk of `ultrafilterProductPresheaf A` at the ultrafilter `U` is the quotient of the
partial sections of `A` by agreement on a set of `U`. The factors may be empty. -/
noncomputable def ultrafilterProductPresheafStalkEquivPartialSections (U : Ultrafilter I) :
    Presheaf.stalk (ultrafilterProductPresheaf A) U ≃
      Quotient (ultrafilterPartialSectionSetoid A U) :=
  (Equiv.ofBijective
    (Quotient.lift (s := ultrafilterPartialSectionSetoid A U)
      (fun s => Presheaf.germ (ultrafilterProductPresheaf A)
        ⟨{W | s.1.val ∈ W}, ultrafilter_isOpen_basic s.1.val⟩ U s.1.property
        (fun i => s.2 ⟨i.val, i.property⟩))
      fun _ _ h => (germ_ultrafilterProductPresheaf_eq_germ_iff A U _ _ _ _).2 h)
    ⟨by
      rintro ⟨s⟩ ⟨t⟩ h
      exact Quotient.sound ((germ_ultrafilterProductPresheaf_eq_germ_iff A U _ _ _ _).1 h),
    fun z => by
      obtain ⟨V, hV, s, rfl⟩ := Presheaf.exists_germ_eq (ultrafilterProductPresheaf A) (x := U) z
      have hJ : {i : I | (pure i : Ultrafilter I) ∈ V} ∈ U := by
        rw [← Ultrafilter.mem_coe, ← U.comap_pure_nhds]
        exact preimage_mem_comap (V.isOpen.mem_nhds hV)
      refine ⟨Quotient.mk _ ⟨⟨_, hJ⟩, fun i => s ⟨i.val, i.property⟩⟩,
        (germ_ultrafilterProductPresheaf_eq_germ_iff A U _ _ _ _).2 ?_⟩
      exact Eventually.of_forall fun _ _ _ => rfl⟩).symm

/-- The inverse of `ultrafilterProductPresheafStalkEquivPartialSections` sends the class of a
partial section on `J` to the germ of the section over the basic open set of `J`. -/
@[simp]
theorem ultrafilterProductPresheafStalkEquivPartialSections_symm_mk (U : Ultrafilter I)
    (s : Σ J : {J : Set I // J ∈ U}, ∀ i : J.val, A i.val) :
    (ultrafilterProductPresheafStalkEquivPartialSections A U).symm (Quotient.mk _ s) =
      Presheaf.germ (ultrafilterProductPresheaf A)
        ⟨{W | s.1.val ∈ W}, ultrafilter_isOpen_basic s.1.val⟩ U s.1.property
        (fun i => s.2 ⟨i.val, i.property⟩) :=
  (rfl)

/-- `ultrafilterProductPresheafStalkEquivPartialSections` sends the germ of a section over `V` to
the class of the partial section on the indices whose principal ultrafilter lies in `V`. -/
theorem ultrafilterProductPresheafStalkEquivPartialSections_germ (U : Ultrafilter I)
    {V : Opens (TopCat.of (Ultrafilter I))} (hV : U ∈ V)
    (s : (ultrafilterProductPresheaf A).obj (.op V))
    (hJ : {i : I | (pure i : Ultrafilter I) ∈ V} ∈ U) :
    ultrafilterProductPresheafStalkEquivPartialSections A U
        (Presheaf.germ (ultrafilterProductPresheaf A) V U hV s) =
      Quotient.mk _ ⟨⟨_, hJ⟩, fun i => s ⟨i.val, i.property⟩⟩ := by
  refine (Equiv.eq_symm_apply _).1 ?_
  rw [ultrafilterProductPresheafStalkEquivPartialSections_symm_mk]
  exact (germ_ultrafilterProductPresheaf_eq_germ_iff A U _ _ _ _).2
    (Eventually.of_forall fun _ _ _ => rfl)

variable [∀ i, Nonempty (A i)]

/-- For inhabited factors, the stalk of `ultrafilterProductPresheaf A` at the ultrafilter `U` is the
ultraproduct of the factors along `U`. -/
noncomputable def ultrafilterProductPresheafStalkEquiv (U : Ultrafilter I) :
    Presheaf.stalk (ultrafilterProductPresheaf A) U ≃ (U : Filter I).Product A :=
  -- the instance on the factors, for the points of the discrete space
  have : ∀ x : TopCat.discrete.obj I, Nonempty (A x) := ‹∀ i, Nonempty (A i)›
  (pushforwardToTypesStalkEquivProduct (X := TopCat.discrete.obj I) (Y := TopCat.of (Ultrafilter I))
    (ofHom (X := TopCat.discrete.obj I) (Y := Ultrafilter I)
      ⟨pure, continuous_of_discreteTopology⟩) A U).trans
    (Quotient.congrRight fun g g' =>
      Iff.of_eq (congrArg (fun l : Filter I => l.productSetoid A g g') U.comap_pure_nhds))

/-- The inverse of `ultrafilterProductPresheafStalkEquiv` sends the class of a family to the germ of
the corresponding global section. -/
@[simp]
theorem ultrafilterProductPresheafStalkEquiv_symm_coe (U : Ultrafilter I) (g : ∀ i, A i) :
    (ultrafilterProductPresheafStalkEquiv A U).symm (g : (U : Filter I).Product A) =
      Presheaf.germ (ultrafilterProductPresheaf A) ⊤ U True.intro (fun i => g i.val) :=
  -- `Quotient.congrRight` keeps representatives, so this is the lemma for the pushforward.
  have : ∀ x : TopCat.discrete.obj I, Nonempty (A x) := ‹∀ i, Nonempty (A i)›
  pushforwardToTypesStalkEquivProduct_symm_coe (X := TopCat.discrete.obj I)
    (Y := TopCat.of (Ultrafilter I))
    (ofHom (X := TopCat.discrete.obj I) (Y := Ultrafilter I)
      ⟨pure, continuous_of_discreteTopology⟩) A U g

/-- `ultrafilterProductPresheafStalkEquiv` sends the germ of a section to the class of any family
that extends it. -/
theorem ultrafilterProductPresheafStalkEquiv_germ (U : Ultrafilter I)
    {V : Opens (TopCat.of (Ultrafilter I))} (hV : U ∈ V)
    (s : (ultrafilterProductPresheaf A).obj (.op V)) (g : ∀ i, A i)
    (hg : ∀ (i) (hi : (pure i : Ultrafilter I) ∈ V), s ⟨i, hi⟩ = g i) :
    ultrafilterProductPresheafStalkEquiv A U
        (Presheaf.germ (ultrafilterProductPresheaf A) V U hV s) =
      (g : (U : Filter I).Product A) := by
  -- the instance on the factors, for the points of the discrete space
  have : ∀ x : TopCat.discrete.obj I, Nonempty (A x) := ‹∀ i, Nonempty (A i)›
  -- transport the lemma for the pushforward through `Quotient.congrRight`, which keeps
  -- representatives
  exact congrArg (Quotient.congrRight fun g g' =>
      Iff.of_eq (congrArg (fun l : Filter I => l.productSetoid A g g') U.comap_pure_nhds))
    (pushforwardToTypesStalkEquivProduct_germ (X := TopCat.discrete.obj I)
      (Y := TopCat.of (Ultrafilter I))
      (ofHom (X := TopCat.discrete.obj I) (Y := Ultrafilter I)
        ⟨pure, continuous_of_discreteTopology⟩) A U hV s g hg)

/-- `ultrafilterProductPresheafStalkEquiv` sends the germ of a global section to its class. -/
@[simp]
theorem ultrafilterProductPresheafStalkEquiv_germ_top (U : Ultrafilter I) (g : ∀ i, A i) :
    ultrafilterProductPresheafStalkEquiv A U
        (Presheaf.germ (ultrafilterProductPresheaf A) ⊤ U True.intro
          (fun i : (Opens.map (ofHom (X := TopCat.discrete.obj I) (Y := Ultrafilter I)
            ⟨pure, continuous_of_discreteTopology⟩)).obj ⊤ => g i.val)) =
      (g : (U : Filter I).Product A) :=
  ultrafilterProductPresheafStalkEquiv_germ A U _ _ g fun _ _ => rfl

end TopCat
