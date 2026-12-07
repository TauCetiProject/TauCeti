/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Ordinal
public import TauCeti.SetTheory.Forcing.BName.Check
public import TauCeti.SetTheory.Forcing.BName.Mixing
public import TauCeti.SetTheory.Forcing.Distributive

/-!
# Distributive laws decide ground-valued names

A name `x` with `b ≤ ⟦x ∈ y.toBName⟧` is forced by `b` to be one of the members of the ground set
`y`, but it need not be any particular member: `⟦x ∈ y.toBName⟧` is the join of the values
`⟦x = (y.Func a).toBName⟧`, and no single one of them need lie above `b`. A family of such names
is a name for a sequence of ground objects. The distributive laws of a complete Boolean algebra `B`
are exactly what is needed to decide such families all at once: under the `<κ`-distributive law,
for fewer than `κ` names `x i`, each forced into a ground set `y i`,

`⨅ i, ⟦x i ∈ (y i).toBName⟧ = ⨆ f, ⨅ i, ⟦x i = ((y i).Func (f i)).toBName⟧`,

the join ranging over the ground sequences `f`. This is the Boolean-valued form of the statement
that a `<κ`-distributive forcing adds no new sequences of length less than `κ` of ground objects.
Conversely, if every such family is decided, `B` satisfies the `<κ`-distributive law; so the law is
equivalent to the absence of new short ground sequences. For subsets the corresponding statement
is that under the `<κ`-distributive law every name forced to be a subset of a ground set with fewer
than `κ` members is a join of canonical names of ground subsets; with countable distributivity and
the ground set `ω` this says that no new reals are added.

Through a completion map `e : P → B` these become statements about forcing with an arbitrary
preorder `P`: a `<κ`-distributive `P`, separative or not, gives the distributive law of `B`
(`TauCeti.Forcing.CompletionMap.isLtDistributiveLaw`), and below every condition forcing the names
into ground sets, densely many conditions decide all of them at once. For a separative `P` the
distributive law of `B` is in turn equivalent to the distributivity of `P`
(`TauCeti.Forcing.CompletionMap.isLtDistributiveLaw_iff_isLtDistributive`).

## Main declarations

* `TauCeti.Forcing.IsLtDistributiveLaw.iInf_memVal_toBName_eq_iSup`: under the `<κ`-distributive
  law, fewer than `κ` names forced into ground sets are decided simultaneously.
* `TauCeti.Forcing.isLtDistributiveLaw_iff_iInf_memVal_toBName_le`: conversely, if all such
  families are decided, the `<κ`-distributive law holds.
* `TauCeti.Forcing.BName.iSup_inf_eqVal_mix_toBName`: the name mixing pairwise inequivalent
  canonical names along a pairwise disjoint family takes the value of each canonical name exactly
  on its coefficient.
* `TauCeti.Forcing.IsLtDistributiveLaw.iInf_himp_memVal_toBName_le_iSup_eqVal` and its countable
  case `TauCeti.Forcing.IsLtDistributiveLaw.iInf_himp_memVal_toBName_le_iSup_eqVal_of_countable`:
  no new subsets of small ground sets.
* `TauCeti.Forcing.CompletionMap.exists_le_forall_le_eqVal_toBName`: for a `<κ`-distributive
  preorder, conditions deciding fewer than `κ` ground-valued names are dense.

## References

* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14 (the
  Boolean-valued model `V^B` and canonical names) and Chapter 15 (distributivity: a
  `κ`-distributive forcing adds no new functions from smaller ordinals into the ground model, and
  conversely; the distributive laws of complete Boolean algebras).
-/

public section

open Cardinal Function

universe u v w u'

namespace TauCeti.Forcing

variable {B : Type v}

open BName

/-! ### Simultaneous decision of ground-valued names -/

namespace IsLtDistributiveLaw

/-- **Fewer than `κ` ground-valued names are decided simultaneously.** Under the
`<κ`-distributive law, the value of the statement that each of fewer than `κ` names `x i` is a
member of the ground set `y i` is the join, over the ground sequences `f`, of the values of
`x i = (y i).Func (f i)` for all `i` at once. -/
theorem iInf_memVal_toBName_eq_iSup [Order.Frame B] {κ : Cardinal.{u}}
    (h : IsLtDistributiveLaw κ B) {ι : Type u} (hι : #ι < κ) (x : ι → BName.{v, w} B)
    (y : ι → PSet.{w}) :
    ⨅ i, memVal (x i) (y i).toBName =
      ⨆ f : ∀ i, (y i).Type, ⨅ i, eqVal (x i) ((y i).Func (f i)).toBName := by
  simp only [memVal_toBName_eq_iSup]
  exact h.iInf_iSup_eq hι _

end IsLtDistributiveLaw

namespace BName

/-- The name mixing pairwise inequivalent canonical names `(c a).toBName` along a pairwise disjoint
family `b` is, within `⨆ a, b a`, equal to `(c a).toBName` exactly to the extent `b a`. -/
theorem iSup_inf_eqVal_mix_toBName [Order.Frame B] {α : Type w} {b : α → B}
    (hb : Pairwise (Disjoint on b)) {c : α → PSet.{w}}
    (hc : Pairwise fun a a' ↦ ¬(c a).Equiv (c a')) (a : α) :
    (⨆ a', b a') ⊓ eqVal (mix b fun a ↦ (c a).toBName) (c a).toBName = b a := by
  refine le_antisymm ?_ (le_inf (le_iSup b a) (le_eqVal_mix_of_pairwise_disjoint hb a))
  rw [iSup_inf_eq]
  refine iSup_le fun a' ↦ ?_
  rcases eq_or_ne a' a with rfl | ha
  · exact inf_le_left
  -- On `b a'` the mixture is `(c a').toBName`, which is Boolean-unequal to `(c a).toBName`.
  calc b a' ⊓ eqVal (mix b fun a ↦ (c a).toBName) (c a).toBName
      _ ≤ eqVal ((c a').toBName : BName.{v, w} B) (mix b fun a ↦ (c a).toBName) ⊓
          eqVal (mix b fun a ↦ (c a).toBName) (c a).toBName :=
        inf_le_inf_right _ ((le_eqVal_mix_of_pairwise_disjoint (x := fun a ↦ (c a).toBName) hb
          a').trans_eq (eqVal_comm _ _))
      _ ≤ eqVal ((c a').toBName : BName.{v, w} B) (c a).toBName := eqVal_trans _ _ _
      _ = ⊥ := eqVal_toBName_of_not_equiv (hc ha)
      _ ≤ b a := bot_le

end BName

/-- **The distributive law is the absence of new short ground sequences.** A complete Boolean
algebra `B`, no larger than the child-index universe, satisfies the `<κ`-distributive law exactly
when, for fewer than `κ` names `x i` forced into ground sets `y i`, the value of the statement
that each `x i` is a member of `y i` lies below the join, over the ground sequences `f`, of the
values of `x i = (y i).Func (f i)` for all `i` at once. -/
theorem isLtDistributiveLaw_iff_iInf_memVal_toBName_le [CompleteBooleanAlgebra B] [Small.{w} B]
    {κ : Cardinal.{u}} :
    IsLtDistributiveLaw κ B ↔ ∀ (ι : Type u), #ι < κ →
      ∀ (x : ι → BName.{v, w} B) (y : ι → PSet.{w}),
        ⨅ i, memVal (x i) (y i).toBName ≤
          ⨆ f : ∀ i, (y i).Type, ⨅ i, eqVal (x i) ((y i).Func (f i)).toBName := by
  refine ⟨fun h ι hι x y ↦ (h.iInf_memVal_toBName_eq_iSup hι x y).le, fun h ↦
    isLtDistributiveLaw_iff.2 fun ι hι S ↦ le_antisymm ?_
      (iSup_le fun f ↦ le_iInf fun i ↦ (iInf_le _ i).trans (le_sSup (f i).property))⟩
  -- Refine each `S i` to a pairwise disjoint family `t i` with the same supremum, and index it by
  -- the child-index universe.
  choose t htd hts htsup using fun i ↦ exists_pairwiseDisjoint_isCofinalFor_sSup_eq (S i)
  let e (i : ι) := (equivShrink.{w} (t i)).symm
  have hb (i : ι) : Pairwise (Disjoint on fun a ↦ (e i a : B)) := fun a a' ha ↦
    htd i (e i a).property (e i a').property fun h ↦ ha ((e i).injective (Subtype.ext h))
  have hsup (i : ι) : ⨆ a, (e i a : B) = sSup (S i) := by
    rw [← htsup i, sSup_eq_iSup', (e i).iSup_comp (g := fun a : t i ↦ (a : B))]
  -- Code the indices by pairwise inequivalent pre-sets, the von Neumann ordinals of a well-order.
  let c (i : ι) (a : Shrink.{w} (t i)) : PSet.{w} := (Ordinal.typein WellOrderingRel a).toPSet
  have hc (i : ι) : Pairwise fun a a' ↦ ¬(c i a).Equiv (c i a') := fun a a' ha h ↦
    ha (Ordinal.typein_injective _ (Ordinal.toZFSet_injective (ZFSet.sound h)))
  -- The name `x i` takes the value coded by `a` on the coefficient `e i a`.
  let x (i : ι) : BName.{v, w} B := mix (fun a ↦ (e i a : B)) fun a ↦ (c i a).toBName
  let y (i : ι) : PSet.{w} := ⟨Shrink.{w} (t i), c i⟩
  have hmem : ⨅ i, sSup (S i) ≤ ⨅ i, memVal (x i) (y i).toBName := iInf_mono fun i ↦ by
    rw [← hsup, memVal_toBName_eq_iSup]
    exact iSup_mono (le_eqVal_mix_of_pairwise_disjoint (hb i))
  refine (le_inf le_rfl (hmem.trans (h ι hι x y))).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun f ↦ ?_
  -- A ground sequence `f` picks the member `e i (f i)` of each `t i`, below a member of `S i`.
  choose s hs hle using fun i ↦ hts i (e i (f i)).property
  refine le_iSup_of_le (fun i ↦ ⟨s i, hs i⟩) (le_iInf fun i ↦ ?_)
  calc (⨅ i, sSup (S i)) ⊓ ⨅ i, eqVal (x i) ((y i).Func (f i)).toBName
      _ ≤ (⨆ a, (e i a : B)) ⊓ eqVal (x i) (c i (f i)).toBName :=
        inf_le_inf ((iInf_le _ i).trans (hsup i).ge) (iInf_le _ i)
      _ = e i (f i) := BName.iSup_inf_eqVal_mix_toBName (hb i) (hc i) (f i)
      _ ≤ s i := hle i

/-! ### No new subsets of small ground sets -/

namespace IsLtDistributiveLaw

variable [CompleteBooleanAlgebra B]

/-- **No new subsets of small ground sets.** Under the `<κ`-distributive law, a name `x` forced to
be a subset of a ground set `a` with fewer than `κ` members is a join of canonical names of ground
subsets of `a`: the value `⨅ j, x.weight j ⇨ ⟦x.child j ∈ a.toBName⟧` of `x ⊆ a.toBName` lies
below `⨆ z ⊆ a, ⟦x = z.toBName⟧`. -/
theorem iInf_himp_memVal_toBName_le_iSup_eqVal {κ : Cardinal.{w}} (h : IsLtDistributiveLaw κ B)
    {a : PSet.{w}} (ha : #a.Type < κ) (x : BName.{v, w} B) :
    ⨅ j, x.weight j ⇨ memVal (x.child j) a.toBName ≤
      ⨆ (z : PSet.{w}) (_ : z ⊆ a), eqVal x z.toBName := by
  -- Decide, simultaneously for all members of `a`, whether they belong to `x`.
  let m (i : a.Type) : B := memVal (a.Func i).toBName x
  have htop : ⨆ f : a.Type → Bool, ⨅ i, cond (f i) (m i) (m i)ᶜ = ⊤ := by
    rw [← h.iInf_iSup_eq ha fun i t ↦ cond t (m i) (m i)ᶜ]
    simp [iSup_bool_eq]
  rw [← inf_top_eq (⨅ j, _), ← htop, inf_iSup_eq]
  refine iSup_le fun f ↦ ?_
  -- The decision `f` selects the subset `z` of the members `a.Func i` with `f i = true`.
  let z : PSet.{w} := ⟨{i // f i = true}, fun i ↦ a.Func i⟩
  refine le_iSup₂_of_le z (fun i ↦ ⟨i.val, .refl _⟩) (le_eqVal_iff.2 ⟨fun j ↦ ?_, ?_⟩)
  · -- A child of `x` lies in `a`, so it equals some `a.Func i`. If `f i = false`, then `f` decides
    -- `a.Func i ∉ x`, which is incompatible with `a.Func i` being equal to a child of `x`.
    calc (⨅ j, x.weight j ⇨ memVal (x.child j) a.toBName) ⊓ (⨅ i, cond (f i) (m i) (m i)ᶜ) ⊓
          x.weight j
        _ ≤ (⨅ i, cond (f i) (m i) (m i)ᶜ) ⊓ (x.weight j ⊓ memVal (x.child j) a.toBName) :=
          le_inf (inf_le_left.trans inf_le_right) (le_inf inf_le_right
            ((inf_le_inf_right _ (inf_le_left.trans (iInf_le _ j))).trans himp_inf_le))
        _ = ⨆ i, (⨅ i, cond (f i) (m i) (m i)ᶜ) ⊓
            (x.weight j ⊓ eqVal (x.child j) (a.Func i).toBName) := by
          rw [memVal_toBName_eq_iSup, inf_iSup_eq, inf_iSup_eq]
        _ ≤ ⨆ i : {i // f i = true}, eqVal (x.child j) (a.Func i).toBName := iSup_le fun i ↦ ?_
        _ = memVal (x.child j) z.toBName := (memVal_toBName_eq_iSup _ z).symm
    cases hfi : f i
    · have hm : x.weight j ⊓ eqVal (x.child j) (a.Func i).toBName ≤ m i :=
        (inf_comm _ _).trans_le ((inf_le_inf_left _ (weight_le_memVal_child x j)).trans
          (memVal_congr_left _ _ _))
      have hc : ⨅ i, cond (f i) (m i) (m i)ᶜ ≤ (m i)ᶜ :=
        (iInf_le _ i).trans_eq (by rw [hfi, Bool.cond_false])
      exact (inf_le_inf hc hm).trans ((compl_inf_self _).le.trans bot_le)
    · exact inf_le_right.trans (inf_le_right.trans (le_iSup_of_le ⟨i, hfi⟩ le_rfl))
  · -- Each member `a.Func i` of `z` has `f i = true`, so `f` decides `a.Func i ∈ x`.
    rw [z.toBName_def]
    refine fun (i : {i // f i = true}) ↦ (inf_le_left.trans (inf_le_right.trans
      (iInf_le _ i.val))).trans_eq ?_
    simp only [child_mk, i.property, Bool.cond_true, m, z]

/-- **No new subsets of countable ground sets**, the countable case of
`TauCeti.Forcing.IsLtDistributiveLaw.iInf_himp_memVal_toBName_le_iSup_eqVal`. Under the countable
distributive law, a name forced to be a subset of a countable ground set is a join of canonical
names of ground subsets; for the ground set `ω` this says that no new reals are added. -/
theorem iInf_himp_memVal_toBName_le_iSup_eqVal_of_countable
    (h : IsLtDistributiveLaw (ℵ₁ : Cardinal.{w}) B) {a : PSet.{w}} [Countable a.Type]
    (x : BName.{v, w} B) :
    ⨅ j, x.weight j ⇨ memVal (x.child j) a.toBName ≤
      ⨆ (z : PSet.{w}) (_ : z ⊆ a), eqVal x z.toBName :=
  h.iInf_himp_memVal_toBName_le_iSup_eqVal
    ((mk_le_aleph0_iff.2 ‹_›).trans_lt aleph0_lt_aleph_one) x

end IsLtDistributiveLaw

/-! ### Distributive preorders of conditions -/

namespace CompletionMap

variable [CompleteBooleanAlgebra B] {P : Type u'} [Preorder P]

/-- **A distributive forcing decides short ground sequences densely.** Let `e` be a completion
map of a `<κ`-distributive preorder `P`, which need not be separative. If a condition `p` forces
each of fewer than `κ` names `x i` into the ground set `y i`, then every strengthening `r` of `p`
has a further strengthening `s` deciding all of them: for some ground sequence `f`, `s` forces
`x i = (y i).Func (f i)` for every `i`. -/
theorem exists_le_forall_le_eqVal_toBName (e : CompletionMap P B) {κ : Cardinal.{u}}
    (hP : IsLtDistributive κ P) {ι : Type u} (hι : #ι < κ) (x : ι → BName.{v, w} B)
    (y : ι → PSet.{w}) {p r : P} (hp : ∀ i, e p ≤ memVal (x i) (y i).toBName) (hr : r ≤ p) :
    ∃ s ≤ r, ∃ f : ∀ i, (y i).Type, ∀ i, e s ≤ eqVal (x i) ((y i).Func (f i)).toBName := by
  have hle : e r ≤ ⨆ f : ∀ i, (y i).Type, ⨅ i, eqVal (x i) ((y i).Func (f i)).toBName :=
    (OrderHomClass.mono e hr).trans
      ((le_iInf hp).trans ((e.isLtDistributiveLaw hP).iInf_memVal_toBName_eq_iSup hι x y).le)
  -- Some ground sequence `f` has a value meeting `e r`, and below that meet lies a condition.
  obtain ⟨f, hf⟩ : ∃ f : ∀ i, (y i).Type,
      e r ⊓ ⨅ i, eqVal (x i) ((y i).Func (f i)).toBName ≠ ⊥ := by
    by_contra! hf
    exact e.ne_bot r (by rw [← inf_eq_left.2 hle, inf_iSup_eq]; exact iSup_eq_bot.2 hf)
  obtain ⟨s, hsr, hs⟩ := e.exists_le_apply_le_of_inf_ne_bot hf
  exact ⟨s, hsr, f, fun i ↦ hs.trans (iInf_le _ i)⟩

end CompletionMap

end TauCeti.Forcing
