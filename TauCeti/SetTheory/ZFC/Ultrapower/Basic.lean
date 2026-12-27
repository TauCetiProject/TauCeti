/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.CountableInter
public import TauCeti.ModelTheory.SetTheory.ZFSet
public import TauCeti.ModelTheory.Ultrapower
import Mathlib.SetTheory.ZFC.Ordinal
import TauCeti.Data.Set.Lattice
import TauCeti.Order.Filter.CountableInter
import TauCeti.Order.Filter.Germ
import TauCeti.Order.Filter.Ultrafilter

/-!
# The ultrapower of the universe of sets

Let `U` be an ultrafilter on a type `I`. The ultrapower of the universe of sets by `U` is Mathlib's
ultraproduct `(U : Filter I).Product fun _ ↦ ZFSet`, with its structure for the language of set
theory. Its membership relation is `Ultrafilter.ultrapowerMem`: by Łoś's theorem for atomic
formulas, the class of `f : I → ZFSet` is a member of the class of `g` exactly when `f i ∈ g i` for
`U`-almost every `i`.

This file proves the properties of membership in the ultrapower that the transitive collapse
`WellFounded.collapse` needs, so that the ultrapower can be collapsed onto a transitive class:

* the diagonal embedding of the universe into the ultrapower is elementary, so the ultrapower is a
  model of ZFC, and in particular membership in it is extensional;
* when `I` is `u`-small, membership in the ultrapower is set-like: the members of the class of `g`
  are classes of functions `f` with `f i ∈ insert ∅ (g i)` for every `i`, and these form a
  `u`-small type;
* membership in the ultrapower is well-founded exactly when `U` is countably complete.

For the last point, a descending sequence `[f (n + 1)] ∈ [f n]` along a countably complete
ultrafilter has a common index `i` at which `f n i` descends in the universe
(`WellFounded.eventually`). Conversely, if `U` is not countably complete, it contains a decreasing
sequence of sets `J n` with empty intersection, and some `N : I → ℕ` exceeds `n` on `J n` for every
`n` (`TauCeti.exists_forall_of_antitone`); the functions `i ↦ N i - k`, read as von Neumann
naturals, descend in the ultrapower.

## Main declarations

* `Ultrafilter.ultrapowerMem`: membership in the ultrapower of the universe.
* `Ultrafilter.ultrapowerMem_coe`: Łoś's theorem for membership.
* `Ultrafilter.relMap_mem_iff_ultrapowerMem`: the membership symbol is interpreted by
  `Ultrafilter.ultrapowerMem`.
* `Ultrafilter.model_zfc_ultrapower`: the ultrapower of the universe is a model of ZFC.
* `Ultrafilter.eq_of_forall_ultrapowerMem_iff`: membership in the ultrapower is extensional.
* `Ultrafilter.exists_eq_coe_of_ultrapowerMem`, `Ultrafilter.small_ultrapowerMem`: membership in
  the ultrapower is set-like.
* `Ultrafilter.wellFounded_eventually_mem_iff`, `Ultrafilter.wellFounded_ultrapowerMem_iff`:
  membership in the ultrapower is well-founded exactly when the ultrafilter is countably complete.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12
  (ultraproducts) and Chapter 17 (the ultrapower of the universe).
* Akihiro Kanamori and Menachem Magidor, *The evolution of large cardinal axioms in set theory*,
  in Higher Set Theory, Lecture Notes in Mathematics 669, Springer (1978), §2.
-/

public section

open Filter FirstOrder FirstOrder.Language Structure

universe u v

namespace Ultrafilter

variable {I : Type v} (U : Ultrafilter I)

/-- Membership in the ultrapower of the universe of sets by `U`: the class of `f` is a member of
the class of `g` when `f i ∈ g i` for `U`-almost every `i`. It is membership lifted to germs along
`U` by `Filter.Germ.LiftRel`. -/
def ultrapowerMem : (U : Filter I).Product (fun _ ↦ ZFSet.{u}) →
    (U : Filter I).Product (fun _ ↦ ZFSet.{u}) → Prop :=
  -- For a constant family, `Filter.Product l (fun _ ↦ β)` is definitionally `Filter.Germ l β`:
  -- both are quotients of `I → β`, by `Filter.productSetoid` and `Filter.germSetoid`, whose
  -- relations both unfold to `∀ᶠ i in l, f i = g i` (`Filter.EventuallyEq`). The coercions of a
  -- function `f : I → β` into the two quotients are both `Quotient.mk'` of `f`, so they agree too.
  -- This identification lets the lift of membership to germs serve as membership in the product.
  Germ.LiftRel (l := (U : Filter I)) fun x y : ZFSet.{u} ↦ x ∈ y

/-- The ultrapower of the universe of sets is a model of ZFC: the diagonal embedding of the
universe into it is elementary. -/
instance model_zfc_ultrapower : ((U : Filter I).Product fun _ ↦ ZFSet.{u}) ⊨ Theory.zfc :=
  ((Ultraproduct.diagonal Language.set U ZFSet.{u}).theory_model_iff _).1 inferInstance

variable {U}

/-- **Łoś's theorem for membership**: the class of `f` is a member of the class of `g` in the
ultrapower exactly when `f i ∈ g i` for `U`-almost every `i`. -/
@[simp]
theorem ultrapowerMem_coe (f g : I → ZFSet.{u}) :
    U.ultrapowerMem (f : (U : Filter I).Product fun _ ↦ ZFSet.{u}) g ↔ ∀ᶠ i in U, f i ∈ g i :=
  -- The coercion into the product is the coercion into germs, as explained at `ultrapowerMem`.
  Germ.liftRel_coe

/-- The membership symbol of the language of set theory is interpreted in the ultrapower of the
universe by `Ultrafilter.ultrapowerMem`. -/
@[simp]
theorem relMap_mem_iff_ultrapowerMem (v : Fin 2 → (U : Filter I).Product fun _ ↦ ZFSet.{u}) :
    RelMap Language.mem v ↔ U.ultrapowerMem (v 0) (v 1) := by
  induction v using Quotient.induction_on_pi with
  | _ x =>
    -- The structure on the ultraproduct is the quotient of the structure on the families, whose
    -- membership holds when it holds at almost every index.
    exact (relMap_quotient_mk' (s := (U : Filter I).productSetoid _) Language.mem x).trans
      (ultrapowerMem_coe (x 0) (x 1)).symm

/-- Membership in the ultrapower of the universe is extensional: two elements with the same
members are equal. This is the Axiom of Extensionality in the ultrapower. -/
theorem eq_of_forall_ultrapowerMem_iff {x y : (U : Filter I).Product fun _ ↦ ZFSet.{u}}
    (h : ∀ z, U.ultrapowerMem z x ↔ U.ultrapowerMem z y) : x = y :=
  set.realize_extensionality.1 (Theory.zf_model_iff.1 inferInstance).1 x y fun z ↦ by
    simpa only [relMap_mem_iff_ultrapowerMem, Matrix.cons_val_zero, Matrix.cons_val_one] using h z

/-- Every member of the class of `g` in the ultrapower of the universe is the class of a function
`f` with `f i ∈ insert ∅ (g i)` for every `i`. -/
theorem exists_eq_coe_of_ultrapowerMem {y : (U : Filter I).Product fun _ ↦ ZFSet.{u}}
    {g : I → ZFSet.{u}} (h : U.ultrapowerMem y g) :
    ∃ f : I → ZFSet.{u}, (∀ i, f i ∈ insert ∅ (g i)) ∧ y = f := by
  classical
  induction y using Quotient.inductionOn with
  | _ f =>
    refine ⟨fun i ↦ if f i ∈ g i then f i else ∅, fun i ↦ ?_, ?_⟩
    · by_cases hi : f i ∈ g i <;> simp [hi]
    · exact Product.coe_eq_coe.2 (((ultrapowerMem_coe f g).1 h).mono fun i hi ↦ by simp [hi])

/-- Membership in the ultrapower of the universe by an ultrafilter on a `u`-small type is
set-like: the members of an element form a `u`-small type. -/
instance small_ultrapowerMem [Small.{u} I] (x : (U : Filter I).Product fun _ ↦ ZFSet.{u}) :
    Small.{u} {y // U.ultrapowerMem y x} := by
  induction x using Quotient.inductionOn with
  | _ g =>
    let φ : (∀ i, (insert ∅ (g i) : ZFSet.{u})) → (U : Filter I).Product fun _ ↦ ZFSet.{u} :=
      fun f ↦ ((fun i ↦ (f i : ZFSet.{u})) : (U : Filter I).Product fun _ ↦ ZFSet.{u})
    refine small_subset (s := Set.range φ) (t := {y | U.ultrapowerMem y g}) fun y hy ↦ ?_
    obtain ⟨f, hf, rfl⟩ := exists_eq_coe_of_ultrapowerMem hy
    exact ⟨fun i ↦ ⟨f i, hf i⟩, rfl⟩

variable (U)

/-- Membership in the ultrapower of the universe, read on representatives, is well-founded
exactly when the ultrafilter is countably complete. -/
theorem wellFounded_eventually_mem_iff :
    WellFounded (fun f g : I → ZFSet.{u} ↦ ∀ᶠ i in U, f i ∈ g i) ↔
      CountableInterFilter (U : Filter I) := by
  classical
  refine ⟨fun h ↦ ?_, fun _ ↦ ZFSet.mem_wf.eventually _⟩
  rw [wellFounded_iff_isEmpty_descending_chain, isEmpty_subtype] at h
  by_contra hU
  obtain ⟨J, hJa, hJU, hJe⟩ := U.exists_antitone_iInter_eq_empty hU
  -- Some `N : I → ℕ` exceeds `k` on `J k` for every `k`, so the functions `i ↦ N i - k` descend:
  -- at an index of `J k`, `N i - (k + 1)` is below `N i - k`.
  obtain ⟨N, hN⟩ := TauCeti.exists_forall_of_antitone hJa hJe (Y := fun _ ↦ ℕ)
    fun k _ n ↦ k < n
  refine h (fun k i ↦ ((N i - k : ℕ) : Ordinal.{u}).toZFSet) fun k ↦ ?_
  refine Filter.mem_of_superset (hJU k) fun i hi ↦ ?_
  have hk : k < N i := hN k i hi ⟨k + 1, fun j hj ↦ Nat.lt_succ_of_le hj⟩
  exact Ordinal.toZFSet_mem_toZFSet_iff.2 (Nat.cast_lt.2 (by omega))

/-- **Well-foundedness of the ultrapower of the universe**: membership in the ultrapower is
well-founded exactly when the ultrafilter is countably complete. -/
theorem wellFounded_ultrapowerMem_iff :
    WellFounded (U.ultrapowerMem : (U : Filter I).Product (fun _ ↦ ZFSet.{u}) → _ → Prop) ↔
      CountableInterFilter (U : Filter I) :=
  ((Quotient.mk_surjective (s := (U : Filter I).productSetoid _)).wellFounded_iff
    (r := fun f g : I → ZFSet.{u} ↦ ∀ᶠ i in U, f i ∈ g i) (ultrapowerMem_coe _ _).symm).symm.trans
    U.wellFounded_eventually_mem_iff

/-- Membership in the ultrapower of the universe by a countably complete ultrafilter is
well-founded. -/
instance wellFounded_ultrapowerMem [CountableInterFilter (U : Filter I)] :
    WellFounded (U.ultrapowerMem : (U : Filter I).Product (fun _ ↦ ZFSet.{u}) → _ → Prop) :=
  (U.wellFounded_ultrapowerMem_iff).2 ‹_›

end Ultrafilter
