/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Stalks of a product family on the space of ultrafilters

Let `I` be a discrete space and `A i` a family of types. Pushing the sheaf of dependent functions
forward along `pure : I → Ultrafilter I` gives a presheaf on `Ultrafilter I` whose sections over an
open set `V` are the families `s i : A i` indexed by the `i` with `pure i ∈ V`. This file computes
its stalks: two germs at an ultrafilter `U` agree exactly when the families agree on a set of `U`,
and if every `A i` is inhabited then the stalk is the ultraproduct `Filter.Product`.

## Main declarations

* `TopCat.germ_pushforward_pure_eq_germ_iff`: equality of germs at `U`.
* `TopCat.stalkPushforwardPureEquivProduct`: the stalk at `U` is `(U : Filter I).Product A`.
* `TopCat.stalkPushforwardPureEquivProduct_symm_coe` and
  `TopCat.stalkPushforwardPureEquivProduct_germ`: its values.

## References

* B. Bhatt, A. Mathew, *The arc-topology*, Construction 3.13.
-/

public section

open CategoryTheory TopologicalSpace Filter

universe u v

namespace TopCat

variable {I : Type (max u v)} [TopologicalSpace I] [DiscreteTopology I] (A : I → Type v)

/-- Two sections of the pushforward along `pure` of the dependent functions on `I` have the same
germ at the ultrafilter `U` if and only if they agree on a set belonging to `U`. -/
theorem germ_pushforward_pure_eq_germ_iff (U : Ultrafilter I)
    {V W : Opens (TopCat.of (Ultrafilter I))} (hV : U ∈ V) (hW : U ∈ W)
    (s : ((Presheaf.pushforward (Type max u v)
      (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
        (presheafToTypes (TopCat.of I) A)).obj (.op V))
    (t : ((Presheaf.pushforward (Type max u v)
      (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
        (presheafToTypes (TopCat.of I) A)).obj (.op W)) :
    Presheaf.germ ((Presheaf.pushforward (Type max u v)
      (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
        (presheafToTypes (TopCat.of I) A)) V U hV s =
      Presheaf.germ ((Presheaf.pushforward (Type max u v)
      (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
        (presheafToTypes (TopCat.of I) A)) W U hW t ↔
      ∀ᶠ i in (U : Filter I), ∀ (hiV : (pure i : Ultrafilter I) ∈ V)
        (hiW : (pure i : Ultrafilter I) ∈ W), s ⟨i, hiV⟩ = t ⟨i, hiW⟩ := by
  constructor
  · intro h
    obtain ⟨O, hO, iV, iW, hres⟩ := Presheaf.germ_eq ((Presheaf.pushforward (Type max u v)
      (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
        (presheafToTypes (TopCat.of I) A)) U hV hW s t h
    filter_upwards [U.tendsto_pure_self (O.isOpen.mem_nhds hO)] with i hi _ _
    exact congr_fun hres ⟨i, hi⟩
  · intro h
    obtain ⟨J, hJ⟩ : ∃ J : Set I, J = {i | ∀ (hiV : (pure i : Ultrafilter I) ∈ V)
        (hiW : (pure i : Ultrafilter I) ∈ W), s ⟨i, hiV⟩ = t ⟨i, hiW⟩} := ⟨_, rfl⟩
    have hJU : J ∈ U := by
      rw [hJ]
      exact h
    let O : Opens (TopCat.of (Ultrafilter I)) :=
      ⟨{u | J ∈ u}, ultrafilter_isOpen_basic J⟩ ⊓ V ⊓ W
    refine Presheaf.germ_ext _ O (⟨⟨hJU, hV⟩, hW⟩ : U ∈ O)
      (homOfLE (inf_le_left.trans inf_le_right)) (homOfLE inf_le_right) ?_
    funext ⟨i, hi⟩
    have hiJ : i ∈ J := Ultrafilter.mem_pure.1 hi.1.1
    rw [hJ] at hiJ
    exact hiJ hi.1.2 hi.2

variable [∀ i, Nonempty (A i)]

/-- For inhabited factors, the stalk at the ultrafilter `U` of the pushforward along `pure` of the
dependent functions on `I` is the ultraproduct of the factors along `U`. -/
noncomputable def stalkPushforwardPureEquivProduct (U : Ultrafilter I) :
    Presheaf.stalk ((Presheaf.pushforward (Type max u v)
      (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
        (presheafToTypes (TopCat.of I) A)) U ≃
      (U : Filter I).Product A :=
  (Equiv.ofBijective
    (Quotient.lift (s := (U : Filter I).productSetoid A)
      (fun f => Presheaf.germ ((Presheaf.pushforward (Type max u v)
      (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
        (presheafToTypes (TopCat.of I) A))
      ⊤ U True.intro (fun i => f i.val))
      fun f g hfg => (germ_pushforward_pure_eq_germ_iff A U _ _ _ _).2 <| by
        filter_upwards [show ∀ᶠ i in (U : Filter I), f i = g i from hfg] with i hi _ _ using hi)
    ⟨by
      rintro ⟨f⟩ ⟨g⟩ h
      refine Quotient.sound (s := (U : Filter I).productSetoid A) ?_
      -- `change`: unfold the relation of the ultraproduct, which has no membership lemma.
      change ∀ᶠ i in (U : Filter I), f i = g i
      filter_upwards [(germ_pushforward_pure_eq_germ_iff A U _ _ _ _).1 h] with i hi
        using hi True.intro True.intro, fun x => by
      classical
      obtain ⟨V, hV, s, rfl⟩ := Presheaf.exists_germ_eq ((Presheaf.pushforward (Type max u v)
        (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
          (presheafToTypes (TopCat.of I) A)) (x := U) x
      let f : ∀ i, A i := fun i =>
        if hi : (pure i : Ultrafilter I) ∈ V then s ⟨i, hi⟩ else Classical.arbitrary (A i)
      refine ⟨(f : (U : Filter I).Product A),
        (germ_pushforward_pure_eq_germ_iff A U _ _ _ _).2 ?_⟩
      filter_upwards [U.tendsto_pure_self (V.isOpen.mem_nhds hV)] with i hi _ _
      exact dite_eq_left hi⟩).symm

/-- The inverse of `stalkPushforwardPureEquivProduct` sends the class of a family to the germ of
the corresponding global section. -/
@[simp]
theorem stalkPushforwardPureEquivProduct_symm_coe (U : Ultrafilter I) (f : ∀ i, A i) :
    (stalkPushforwardPureEquivProduct A U).symm (f : (U : Filter I).Product A) =
      Presheaf.germ ((Presheaf.pushforward (Type max u v)
      (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
        (presheafToTypes (TopCat.of I) A))
        ⊤ U True.intro (fun i => f i.val) :=
  (rfl)

/-- `stalkPushforwardPureEquivProduct` sends the germ of a section to the class of any family that
extends it. -/
theorem stalkPushforwardPureEquivProduct_germ (U : Ultrafilter I)
    {V : Opens (TopCat.of (Ultrafilter I))} (hV : U ∈ V)
    (s : ((Presheaf.pushforward (Type max u v)
      (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
        (presheafToTypes (TopCat.of I) A)).obj (.op V))
    (f : ∀ i, A i) (hf : ∀ (i) (hi : (pure i : Ultrafilter I) ∈ V), s ⟨i, hi⟩ = f i) :
    stalkPushforwardPureEquivProduct A U (Presheaf.germ ((Presheaf.pushforward (Type max u v)
      (ofHom (X := I) (Y := Ultrafilter I) ⟨pure, continuous_of_discreteTopology⟩)).obj
        (presheafToTypes (TopCat.of I) A)) V U hV s) =
      (f : (U : Filter I).Product A) := by
  refine (Equiv.eq_symm_apply _).1 ?_
  rw [stalkPushforwardPureEquivProduct_symm_coe]
  exact (germ_pushforward_pure_eq_germ_iff A U hV _ s _).2
    (Eventually.of_forall fun i hi _ => hf i hi)

end TopCat
