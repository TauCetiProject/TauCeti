/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.FinitePartialFunction

/-!
# Restricting finite partial functions to a set of coordinates

The **restriction** `p.restrict s` of a finite partial function `p` to a set `s` of coordinates
keeps the values of `p` at the coordinates in `s` and forgets the others. It is the coordinate
projection of forcing with finite partial functions `Fn(I, J)`: it sends a condition to one
supported in `s`.

In the forcing order, where smaller conditions are stronger, a condition strengthens each of its
restrictions, and `p.restrict s` is the strongest condition supported in `s` that `p` strengthens
(`restrict_le_iff`). Restriction is monotone, and every condition is the union of its restrictions
to a set and to its complement (`union_restrict_compl`). Accordingly the forcing order splits into
the orders of these two restrictions (`le_iff_restrict_le_and_restrict_compl_le`), which is the
order part of the decomposition of `Fn(I, J)` as a product along a splitting of `I`. Two
conditions agree, hence are compatible, exactly when their restrictions to the common domain
coincide (`agree_iff_restrict_eq`).

Restriction to `s` maps the conditions below `p` onto the conditions supported in `s` below
`p.restrict s` (`exists_le_restrict_eq_iff`): a strengthening of the restriction lifts to a
strengthening of `p`, its union with `p`. This is the lifting property of a projection of forcing
notions.

## Main definitions

* `TauCeti.Forcing.FinitePartialFunction.restrict`: the restriction of a condition to a set of
  coordinates.

## Main results

* `TauCeti.Forcing.FinitePartialFunction.lookup_restrict` and `keys_restrict`: the values and the
  domain of a restriction.
* `TauCeti.Forcing.FinitePartialFunction.le_restrict` and `restrict_le_iff`: a condition
  strengthens its restriction to `s`, which is the strongest condition supported in `s` that it
  strengthens.
* `TauCeti.Forcing.FinitePartialFunction.union_restrict_compl` and
  `le_iff_restrict_le_and_restrict_compl_le`: a condition is the union of its restrictions to a
  set and to its complement, and the forcing order is the product of the orders on these.
* `TauCeti.Forcing.FinitePartialFunction.agree_iff_restrict_eq`: agreement is equality of the
  restrictions to the common domain.
* `TauCeti.Forcing.FinitePartialFunction.exists_le_restrict_eq_iff`: the restrictions of the
  strengthenings of `p` are exactly the conditions supported in `s` that strengthen
  `p.restrict s`.
* `TauCeti.Forcing.FinitePartialFunction.restrict_map`, `restrict_congrRight` and
  `restrict_congrLeft`: restriction commutes with transport along coordinates and values, the
  coordinate set being pulled back along the map of coordinates.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics 102, North-Holland (1980), Chapter VII, for the forcing posets
  `Fn(I, J)` of finite partial functions.
-/

public section

universe u v

namespace TauCeti.Forcing.FinitePartialFunction

variable {ι : Type u} {β : ι → Type v} [DecidableEq ι]
variable {p q x : FinitePartialFunction β} {s t : Set ι} [DecidablePred (· ∈ s)]
  [DecidablePred (· ∈ t)] {i : ι} {b : β i}

/-- The **restriction** of a condition to a set `s` of coordinates: it keeps the values of `p` at
the coordinates in `s` and forgets the others. -/
def restrict (s : Set ι) [DecidablePred (· ∈ s)] (p : FinitePartialFunction β) :
    FinitePartialFunction β :=
  ⟨Finmap.keysLookupEquiv.symm
    ⟨({i ∈ p.keys | i ∈ s}, fun i => if i ∈ s then p.lookup i else none), fun i => by
      by_cases h : i ∈ s <;> simp [h, mem_keys]⟩⟩

/-- The restriction to `s` takes the values of `p` at the coordinates in `s`, and leaves the other
coordinates undecided. -/
@[grind =]
theorem lookup_restrict : (p.restrict s).lookup i = if i ∈ s then p.lookup i else none := by
  rw [restrict, lookup_mk, Finmap.keysLookupEquiv_symm_apply_lookup]

/-- At a coordinate in `s`, the restriction to `s` takes the value of `p`. -/
@[simp]
theorem lookup_restrict_of_mem (h : i ∈ s) : (p.restrict s).lookup i = p.lookup i := by
  simp [lookup_restrict, h]

/-- The restriction to `s` leaves the coordinates outside `s` undecided. -/
@[simp]
theorem lookup_restrict_of_notMem (h : i ∉ s) : (p.restrict s).lookup i = none := by
  simp [lookup_restrict, h]

/-- The restriction to `s` decides the coordinates in `s` that `p` decides. -/
@[simp, grind =]
theorem keys_restrict : (p.restrict s).keys = {i ∈ p.keys | i ∈ s} := by
  rw [restrict, keys_mk, Finmap.keysLookupEquiv_symm_apply_keys]

/-- A restriction to `s` is supported in `s`. -/
theorem coe_keys_restrict_subset (p : FinitePartialFunction β) (s : Set ι)
    [DecidablePred (· ∈ s)] : ↑(p.restrict s).keys ⊆ s := fun i hi => by
  rw [Finset.mem_coe, keys_restrict, Finset.mem_filter] at hi
  exact hi.2

/-! ### Restriction and the forcing order -/

/-- A condition strengthens each of its restrictions. -/
theorem le_restrict (p : FinitePartialFunction β) (s : Set ι) [DecidablePred (· ∈ s)] :
    p ≤ p.restrict s :=
  le_def.2 fun i b hb => by
    rw [lookup_restrict] at hb
    split_ifs at hb
    exact hb

/-- **Universal property of the restriction.** For a condition `q` supported in `s`, the
restriction of `p` to `s` strengthens `q` exactly when `p` does: `p.restrict s` is the strongest
condition supported in `s` that `p` strengthens. -/
theorem restrict_le_iff (hq : ↑q.keys ⊆ s) : p.restrict s ≤ q ↔ p ≤ q := by
  refine ⟨(le_restrict p s).trans, fun h => le_def.2 fun i b hb => ?_⟩
  rw [lookup_restrict_of_mem (hq (Finset.mem_coe.2 (mem_keys_iff_exists.2 ⟨_, hb⟩)))]
  exact le_def.1 h hb

/-- Restriction to `s` is monotone. -/
theorem restrict_mono : Monotone (restrict (β := β) s) := fun _ p h =>
  (restrict_le_iff (coe_keys_restrict_subset p s)).2 (h.trans (le_restrict p s))

/-- Restricting to a larger set of coordinates gives a stronger condition. -/
theorem restrict_le_restrict_of_subset (h : s ⊆ t) (p : FinitePartialFunction β) :
    p.restrict t ≤ p.restrict s :=
  (restrict_le_iff ((coe_keys_restrict_subset p s).trans h)).2 (le_restrict p s)

/-! ### Computing restrictions -/

/-- Restricting to `s` leaves `p` unchanged exactly when `p` is supported in `s`. -/
theorem restrict_eq_self_iff : p.restrict s = p ↔ ↑p.keys ⊆ s := by
  refine ⟨fun h => h ▸ coe_keys_restrict_subset p s, fun h => ext fun i => ?_⟩
  by_cases hi : i ∈ s
  · rw [lookup_restrict_of_mem hi]
  · rw [lookup_restrict_of_notMem hi, eq_comm, lookup_eq_none_iff]
    exact fun hp => hi (h (Finset.mem_coe.2 hp))

/-- Restricting a condition to its own domain leaves it unchanged. -/
@[simp]
theorem restrict_keys (p : FinitePartialFunction β) : p.restrict ↑p.keys = p :=
  restrict_eq_self_iff.2 subset_rfl

/-- Restricting to all coordinates leaves a condition unchanged. -/
@[simp]
theorem restrict_univ (p : FinitePartialFunction β) : p.restrict Set.univ = p :=
  restrict_eq_self_iff.2 (Set.subset_univ _)

/-- Restricting to no coordinates gives the weakest condition. -/
@[simp]
theorem restrict_empty (p : FinitePartialFunction β) : p.restrict ∅ = ⊤ :=
  ext fun i => by rw [lookup_restrict_of_notMem (Set.notMem_empty i), lookup_top]

/-- The weakest condition restricts to itself. -/
@[simp]
theorem restrict_top : (⊤ : FinitePartialFunction β).restrict s = ⊤ :=
  restrict_eq_self_iff.2 (by simp)

/-- Restricting twice is restricting to the intersection. -/
@[simp]
theorem restrict_restrict : (p.restrict s).restrict t = p.restrict (s ∩ t) :=
  ext fun _ => by grind

/-- Inserting at a coordinate in `s` commutes with restriction to `s`. -/
@[simp]
theorem restrict_insert_of_mem (h : i ∈ s) :
    (p.insert i b).restrict s = (p.restrict s).insert i b :=
  ext fun j => by rcases eq_or_ne j i with rfl | hj <;> grind

/-- Inserting at a coordinate outside `s` does not change the restriction to `s`. -/
@[simp]
theorem restrict_insert_of_notMem (h : i ∉ s) : (p.insert i b).restrict s = p.restrict s :=
  ext fun _ => by grind

/-- Restriction distributes over the union of conditions. -/
theorem restrict_union : (p.union q).restrict s = (p.restrict s).union (q.restrict s) :=
  ext fun _ => by grind

/-- **Decomposition.** A condition is the union of its restrictions to a set of coordinates and to
its complement. -/
theorem union_restrict_compl (p : FinitePartialFunction β) (s : Set ι) [DecidablePred (· ∈ s)] :
    (p.restrict s).union (p.restrict sᶜ) = p :=
  ext fun i => by by_cases hs : i ∈ s <;> grind

/-- **The forcing order splits along a set of coordinates.** A condition strengthens another exactly
when it does so on a set of coordinates and on its complement. -/
theorem le_iff_restrict_le_and_restrict_compl_le (s : Set ι) [DecidablePred (· ∈ s)] :
    q ≤ p ↔ q.restrict s ≤ p.restrict s ∧ q.restrict sᶜ ≤ p.restrict sᶜ := by
  refine ⟨fun h => ⟨restrict_mono h, restrict_mono h⟩, fun ⟨hs, hsc⟩ => ?_⟩
  rw [← union_restrict_compl p s]
  exact le_union ((le_restrict q s).trans hs) ((le_restrict q sᶜ).trans hsc)

/-! ### Agreement and lifting -/

/-- **Agreement is equality on the common domain.** Two conditions agree, hence are compatible
(`exists_le_le_iff_agree`), exactly when the restriction of each to the domain of the other is the
same condition. -/
theorem agree_iff_restrict_eq : p.Agree q ↔ p.restrict ↑q.keys = q.restrict ↑p.keys := by
  rw [agree_iff]
  refine ⟨fun h => ext fun i => ?_, fun h i b b' hb hb' => ?_⟩
  · cases hp : p.lookup i <;> cases hq : q.lookup i <;> grind
  · have := congrArg (lookup · i) h
    grind

/-- **Lifting along a restriction.** The restrictions to `s` of the conditions strengthening `p`
are exactly the conditions supported in `s` that strengthen `p.restrict s`. A condition `x` of
this kind is the restriction of the union of `x` and `p`. -/
theorem exists_le_restrict_eq_iff :
    (∃ q ≤ p, q.restrict s = x) ↔ ↑x.keys ⊆ s ∧ x ≤ p.restrict s := by
  refine ⟨?_, fun ⟨hx, h⟩ => ⟨x.union p, union_le_right_of_agree ?_, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨coe_keys_restrict_subset q s, restrict_mono hq⟩
  · refine agree_iff.2 fun i b b' hb hb' => Option.some.inj (hb.symm.trans (le_def.1 h ?_))
    rwa [lookup_restrict_of_mem (hx (Finset.mem_coe.2 (mem_keys_iff_exists.2 ⟨_, hb⟩)))]
  · rw [restrict_union, restrict_eq_self_iff.2 hx, union_eq_left_of_le h]

/-! ### Restriction and transport -/

section Map

variable {ι' : Type*} {β' : ι' → Type*} {γ : ι → Type*} [DecidableEq ι']

/-- Restricting a transported condition to `t` is transporting its restriction to the preimage of
`t`. -/
@[simp]
theorem restrict_map (f : ι ↪ ι') (g : ∀ i, β i → β' (f i)) (t : Set ι')
    [DecidablePred (· ∈ t)] (p : FinitePartialFunction β) :
    haveI : DecidablePred (· ∈ f ⁻¹' t) := fun i => decidable_of_iff' _ Set.mem_preimage
    (p.map f g).restrict t = (p.restrict (f ⁻¹' t)).map f g := by
  refine ext fun j => ?_
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    by_cases hi : f i ∈ t <;> simp [hi]
  · have hk (q : FinitePartialFunction β) : (q.map f g).lookup j = none := by
      rw [lookup_eq_none_iff, keys_map, Finset.mem_map]
      exact fun ⟨i, _, hi⟩ => hj ⟨i, hi⟩
    rw [hk, lookup_restrict, hk, ite_self]

/-- The action on values commutes with restriction. -/
@[simp]
theorem restrict_congrRight (σ : ∀ i, β i ≃ γ i) (p : FinitePartialFunction β) :
    (congrRight σ p).restrict s = congrRight σ (p.restrict s) :=
  ext fun i => by by_cases hi : i ∈ s <;> simp [hi]

/-- Restricting a reindexed condition to `t` is reindexing its restriction to the preimage of
`t`. -/
@[simp]
theorem restrict_congrLeft {α : Type*} (e : ι ≃ ι') (t : Set ι') [DecidablePred (· ∈ t)]
    (p : FinitePartialFunction fun _ : ι => α) :
    haveI : DecidablePred (· ∈ e ⁻¹' t) := fun i => decidable_of_iff' _ Set.mem_preimage
    (congrLeft e p).restrict t = congrLeft e (p.restrict (e ⁻¹' t)) :=
  ext fun j => by by_cases hj : j ∈ t <;> simp [hj]

end Map

end TauCeti.Forcing.FinitePartialFunction
