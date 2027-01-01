/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finite and extended cardinalities

Mathlib's `Nat.card_pi` computes the cardinality of a product `∀ i, X i` over a finite index type.
This file allows an arbitrary index type, provided that all factors outside a finite set `s` have
exactly one element: the product then has the cardinality of its factors over `s`. Such products
arise as restricted-product-like objects, for instance a cohomology group of a product of modules
in which only finitely many factors contribute.

The file also compares the ranges of two maps `f` and `f'` with `e' ∘ f = f' ∘ e`, where `e` is
surjective and `e'` is injective on the range of `f`: `e'` maps the range of `f` bijectively onto
the range of `f'`.
For instance, two linear maps intertwined by linear equivalences on the source and on the target
have ranges of the same cardinality; this is a counting step of exact-sequence arguments.

For countable types, equality of extended natural cardinalities also gives an equivalence,
including when both types are infinite. A finite nonempty power `κ → ι` of an infinite type `ι`
has the cardinality of `ι`, so it is equivalent to `ι`; for instance, for a cover indexed by an
infinite type, the index tuples of a Čech term are in bijection with the indices.

Finally, the cardinality `Nat.card` of an infinite type is `0`, and `0` is coprime only to `1`, so a
type whose cardinality is coprime to that of an infinite type has `Nat.card` equal to `1`, and in
particular is a subsingleton. For the same reason a type whose `Nat.card` is a power `q ^ k` of a
nonzero `q` is finite, with no finiteness assumed; this is how a field given by `Nat.card K = q ^ 2`
is shown finite.

Mathlib's `Cardinal.sum` is the cardinal sum over an arbitrary index type; over a finite index
type it agrees with the `Finset` sum, as needed to read `rank_directSum` as a finite sum of ranks.

Mathlib counts the strictly increasing pairs of a finite linear order with
`Fintype.card_product_filter_lt`; `Fintype.natCard_subtype_lt` records the same count as a
`Nat.card`, as needed to count by `Nat.card` the entries above the diagonal of a matrix over a
ring.

## Main results

* `Function.Embedding.nonempty_of_enatCard_le`: an extended cardinality bound gives an
  embedding when the target is finite.
* `ENat.card_bool`: the extended cardinality of `Bool` is two.
* `ENat.card_subtype_natCast_lt`: the naturals strictly below `k : ℕ∞` have extended
  cardinality `k`.
* `ENat.natCast_le_card_iff`: a lower bound on the extended cardinality of a `Fintype` is one on
  its `Fintype.card`.
* `ENat.subsingleton_subtype_of_card_le_two`: excluding one of at most two elements leaves
  at most one element.
* `ENat.three_le_card_of_ne`: a type with three distinct elements has extended cardinality at
  least three.
* `Finite.eq_or_eq_of_card_le_two`: two distinct elements exhaust a finite type of
  cardinality at most two.
* `Fintype.sum_eq_add_of_natCard_le_two`: so a sum over such a type is the sum of the values at
  the two elements.

* `TauCeti.natCard_fun_le`: `Nat.card (α → β) ≤ Nat.card β ^ Nat.card α` for arbitrary types,
  extending Mathlib's `Nat.card_fun` beyond a finite domain.
* `TauCeti.natCard_eq_two_iff_forall_eq_or_eq`: a type with two distinct elements `a ≠ b` has
  cardinality two if and only if every element is `a` or `b`.
* `TauCeti.natCard_apply_eq`: for a finite type `ι` and `i : ι`, the functions `w : ι → k` with a
  prescribed value `w i = x` number `Nat.card k ^ (Fintype.card ι - 1)`, for arbitrary `k`.
* `TauCeti.sum_natCard_and_of_existsUnique`: if only finitely many `a` satisfy `P a`, sorting them
  by the unique index `i` with `Q a i`, for `i` in a finite type, the counts of the classes add up
  to the count of `{a // P a}`.
* `Nat.card_pi_eq_prod_of_card_eq_one`: `Nat.card (∀ i, X i) = ∏ i ∈ s, Nat.card (X i)` when every
  factor outside `s` has cardinality one.
* `Nat.card_sigma_eq_finsum`: `Nat.card (Σ i, β i) = ∑ᶠ i, Nat.card (β i)` for finite fibres, where
  both sides are `0` if infinitely many fibres are nonempty.
* `Nat.cast_card_sigma_eq_finsum`: the same formula in an additive monoid with one, for a finite
  sigma type.
* `Nat.card_sigma_of_forall_card_eq`: `Nat.card (Sigma β) = d * Nat.card α` when every fibre has
  `Nat.card` equal to `d`, for arbitrary (possibly infinite) types, where `Nat.card` of an infinite
  type is `0`.
* `Nat.card_subtype_of_forall_eq`: on a type with a single member `a`, a subtype `{b // P b}` has
  cardinality `1` or `0` according as `P a` holds.
* `Nat.card_subtype_val_eq`: the elements of a subtype `{x // r x}` with value `a` number `1` or `0`
  according as `r a` holds.
* `Nat.card_range_eq_card_range_of_comp_eq`: `Nat.card (Set.range f) = Nat.card (Set.range f')`
  when `e' ∘ f = f' ∘ e` with `e` surjective and `e'` injective on the range of `f`.
* `TauCeti.nonempty_pi_equiv_of_infinite`: for infinite `ι` and finite nonempty `κ`, the type
  `κ → ι` is equivalent to `ι`.
* `TauCeti.finite_iff_of_natCard_eq`: nonempty types with equal `Nat.card` are either both finite or
  both infinite.
* `TauCeti.finite_of_natCast_card_ne_zero`: a type whose cardinality has a nonzero cast in an
  additive monoid with one is finite, since `Nat.card` vanishes on infinite types.
* `TauCeti.isUnit_natCard_pi_iff`: the cardinality of a product `∀ i, X i` over a finite index
  type is a unit of a commutative semiring exactly when the cardinality of every factor is.
* `TauCeti.isUnit_one_sub_inv_natCard_pow`: `1 - (Nat.card α)⁻¹ ^ d` is a unit of a division ring
  of characteristic zero, for a nontrivial type `α` and `d ≠ 0`.
* `TauCeti.finite_of_natCard_eq_pow` and `TauCeti.one_lt_of_natCard_eq_pow`: a type `α` with
  `Nat.card α = q ^ k` for some `q ≠ 0` is finite, and if it is nontrivial then `1 < q`. Neither
  assumes `[Finite α]`.
* `TauCeti.ne_zero_of_natCard_eq_pow`: a nontrivial type `α` with `Nat.card α = q ^ k` has `k ≠ 0`.
* `Nat.card_lt_card_of_injective_of_notMem`: an injective map into a finite type that misses a
  point has a domain of smaller cardinality.
* `Nat.card_div_card_le_one_of_injective`: for an injection `α → β` between arbitrary types,
  `Nat.card α / Nat.card β ≤ 1` in a linearly ordered division semiring.
* `Nat.Coprime.subsingleton_of_infinite`: if `Nat.card α` and `Nat.card β` are coprime and `α` is
  infinite, then `β` is a subsingleton.
* `Fintype.natCard_subtype_lt`: the strictly increasing pairs of a finite linear order `α` are
  `(Fintype.card α).choose 2` many, as a `Nat.card`.
* `Cardinal.sum_eq_finsetSum`: `Cardinal.sum f = ∑ i, f i` over a finite index type.
* `Cardinal.toNat_le_toNat_add`: `a ≤ b + m` passes to `Cardinal.toNat`, also for infinite `a` and
  `b`, if in addition `b ≤ a + n` for some natural number `n`.
-/

public section

theorem ENat.card_bool : ENat.card Bool = 2 := by
  simp [ENat.card_eq_coe_fintype_card]

/-- A natural number is at most the extended cardinality of a `Fintype` exactly when it is at most
its `Fintype.card`. -/
theorem ENat.natCast_le_card_iff {α : Type*} [Fintype α] {n : ℕ} :
    (n : ℕ∞) ≤ ENat.card α ↔ n ≤ Fintype.card α := by
  rw [ENat.card_eq_coe_fintype_card, ENat.natCast_le_natCast]

/-- A bound on extended cardinalities gives an embedding into a finite type. -/
theorem Function.Embedding.nonempty_of_enatCard_le {α β : Type*} [Finite β]
    (h : ENat.card α ≤ ENat.card β) : Nonempty (α ↪ β) := by
  have : Finite α := ENat.card_lt_top.mp (h.trans_lt ENat.card_lt_top_of_finite)
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  apply Function.Embedding.nonempty_of_card_le
  rwa [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card,
    ENat.natCast_le_natCast] at h

namespace Nat

/-- The cardinality of a product over an arbitrary index type is the product of the
cardinalities of the factors over a finite set `s`, when every factor outside `s` has exactly one
element. -/
theorem card_pi_eq_prod_of_card_eq_one {ι : Type*} {X : ι → Type*} (s : Finset ι)
    (hX : ∀ i ∉ s, Nat.card (X i) = 1) :
    Nat.card (∀ i, X i) = ∏ i ∈ s, Nat.card (X i) := by
  classical
  have h (i : {i // i ∉ s}) := Nat.card_eq_one_iff_unique.mp (hX i.val i.property)
  have (i : {i // i ∉ s}) : Subsingleton (X i) := (h i).1
  have (i : {i // i ∉ s}) : Nonempty (X i) := (h i).2
  rw [Nat.card_congr (Equiv.piEquivPiSubtypeProd (· ∈ s) X), Nat.card_prod,
    Nat.card_unique (α := ∀ i : {i // i ∉ s}, X i), mul_one, Nat.card_pi]
  exact Finset.prod_coe_sort s fun i ↦ Nat.card (X i)

/-- The cardinality of a sigma type of finite fibres is the finite sum of the fibre cardinalities:
if infinitely many fibres are nonempty, both sides are `0`. -/
theorem card_sigma_eq_finsum {ι : Type*} (β : ι → Type*) [∀ i, Finite (β i)] :
    Nat.card (Σ i, β i) = ∑ᶠ i, Nat.card (β i) := by
  set s := Function.support fun i ↦ Nat.card (β i)
  have e : (Σ i : s, β i) ≃ Σ i, β i := Equiv.sigmaSubtypeEquivOfSubset β (· ∈ s)
    fun i x ↦ have : Nonempty (β i) := ⟨x⟩; Nat.card_pos.ne'
  rw [← Nat.card_congr e]
  by_cases hs : s.Finite
  · have := hs.fintype
    rw [Nat.card_sigma, ← finsum_mem_support, ← finsum_set_coe_eq_finsum_mem,
      finsum_eq_sum_of_fintype]
  · have : Infinite s := Set.infinite_coe_iff.mpr hs
    have (i : s) : Nonempty (β i) := (Nat.card_ne_zero.mp i.property).1
    rw [Nat.card_eq_zero_of_infinite, finsum_of_infinite_support hs]

/-- In an additive monoid with one, the cardinality of a finite sigma type is the finite sum of the
fibre cardinalities. -/
theorem cast_card_sigma_eq_finsum {ι : Type*} (β : ι → Type*) (R : Type*) [AddCommMonoidWithOne R]
    [Finite (Σ i, β i)] : (Nat.card (Σ i, β i) : R) = ∑ᶠ i, (Nat.card (β i) : R) := by
  have (i : ι) : Finite (β i) := .of_injective (Sigma.mk i) sigma_mk_injective
  rw [card_sigma_eq_finsum]
  exact (castAddMonoidHom R).map_finsum <|
    (Set.finite_range (Sigma.fst : (Σ i, β i) → ι)).subset fun i hi ↦
      have ⟨x⟩ := (Nat.card_ne_zero.1 hi).1
      ⟨⟨i, x⟩, rfl⟩

/-- **A sigma type with constant fibre cardinality.** If every fibre `β a` has `Nat.card` equal to
`d`, then `Nat.card (Sigma β) = d * Nat.card α`. This holds for arbitrary types, with `Nat.card` of
an infinite type equal to `0`: an infinite fibre forces `d = 0`, and with `d = 0` the fibres are
empty or infinite, while with `d > 0` an infinite base makes the sigma type infinite. -/
theorem card_sigma_of_forall_card_eq {α : Type*} {β : α → Type*} {d : ℕ}
    (h : ∀ a, Nat.card (β a) = d) : Nat.card (Sigma β) = d * Nat.card α := by
  by_cases hfib : ∀ a, Finite (β a)
  · by_cases hα : Finite α
    · have := Fintype.ofFinite α
      rw [Nat.card_sigma]
      simp [h, mul_comm]
    · have := not_finite_iff_infinite.1 hα
      rw [Nat.card_eq_zero_of_infinite (α := α), mul_zero]
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · have hempty (a : α) : IsEmpty (β a) :=
          (Nat.card_eq_zero.1 (h a)).resolve_right (not_infinite_iff_finite.2 (hfib a))
        have : IsEmpty (Sigma β) := ⟨fun c ↦ (hempty c.1).false c.2⟩
        exact Nat.card_of_isEmpty
      · have hne (a : α) : Nonempty (β a) := (Nat.card_pos_iff.1 (h a ▸ hpos)).1
        have : Infinite (Sigma β) :=
          Infinite.of_surjective Sigma.fst fun a ↦ ⟨⟨a, (hne a).some⟩, rfl⟩
        exact Nat.card_eq_zero_of_infinite
  · obtain ⟨a, ha⟩ := not_forall.1 hfib
    have := not_finite_iff_infinite.1 ha
    have hd0 : d = 0 := (h a).symm.trans Nat.card_eq_zero_of_infinite
    have : Infinite (Sigma β) := Infinite.of_injective (Sigma.mk a) sigma_mk_injective
    rw [hd0, zero_mul]
    exact Nat.card_eq_zero_of_infinite

/-- Two maps `f` and `f'` with `e' ∘ f = f' ∘ e`, where `e` is surjective and `e'` is injective
on the range of `f`, have ranges of the same cardinality. -/
theorem card_range_eq_card_range_of_comp_eq {α β γ δ : Type*} {f : α → β} {f' : γ → δ}
    {e : α → γ} {e' : β → δ} (he : Function.Surjective e) (he' : Set.InjOn e' (Set.range f))
    (h : e' ∘ f = f' ∘ e) :
    Nat.card (Set.range f) = Nat.card (Set.range f') := by
  rw [← he.range_comp f', ← h, Set.range_comp, Nat.card_image_of_injOn he']

/-- An injective map from `α` to a finite type `β` that misses a point of `β` shows that `α` has
fewer elements than `β`. This is the `Nat.card` form of `Fintype.card_lt_of_injective_of_notMem`.
For instance, injective nonzero points in a finite field with `q` elements exist for at most
`q - 1` indices. -/
theorem card_lt_card_of_injective_of_notMem {α β : Type*} [Finite β] (f : α → β)
    (hf : Function.Injective f) {b : β} (hb : b ∉ Set.range f) : Nat.card α < Nat.card β := by
  have : Finite α := .of_injective f hf
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simpa only [Fintype.card_eq_nat_card] using Fintype.card_lt_of_injective_of_notMem f hf hb

/-- If `α` injects into `β`, then `Nat.card α / Nat.card β ≤ 1` in a linearly ordered division
semiring. No finiteness is assumed: for infinite `β` the quotient is zero. -/
theorem card_div_card_le_one_of_injective {K α β : Type*} [DivisionSemiring K] [LinearOrder K]
    [IsStrictOrderedRing K] (f : α → β) (hf : Function.Injective f) :
    (Nat.card α : K) / Nat.card β ≤ 1 := by
  rcases finite_or_infinite β with h | h
  · exact div_le_one_of_le₀ (mod_cast Nat.card_le_card_of_injective f hf) (Nat.cast_nonneg _)
  · simp [Nat.card_eq_zero_of_infinite]

/-- If the cardinalities of `α` and `β` are coprime and `α` is infinite, then `β` is a
subsingleton. -/
theorem Coprime.subsingleton_of_infinite {α β : Type*} [Infinite α]
    (h : (Nat.card α).Coprime (Nat.card β)) : Subsingleton β := by
  rw [Nat.card_eq_zero_of_infinite, Nat.coprime_zero_left] at h
  exact (Nat.card_eq_one_iff_unique.mp h).1

/-- If every member of `α` equals `a`, the members satisfying `P` are counted by whether `a`
does. -/
theorem card_subtype_of_forall_eq {α : Type*} {a : α} (ha : ∀ b, b = a) (P : α → Prop)
    [Decidable (P a)] : Nat.card {b // P b} = if P a then 1 else 0 := by
  split_ifs with h
  · exact Nat.card_eq_one_iff_exists.mpr ⟨⟨a, h⟩, fun b ↦ Subtype.ext (ha b)⟩
  · have : IsEmpty {b // P b} := ⟨fun b ↦ h (ha b.val ▸ b.property)⟩
    exact Nat.card_of_isEmpty

/-- The elements of a subtype whose value is a fixed `a` are counted by whether `a` lies in the
subtype. -/
theorem card_subtype_val_eq {α : Type*} {r : α → Prop} (a : α) [Decidable (r a)] :
    Nat.card {x : {x // r x} // x.val = a} = if r a then 1 else 0 := by
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter r (· = a))]
  split_ifs with h
  · exact Nat.card_eq_one_iff_exists.2 ⟨⟨a, h, rfl⟩, fun ⟨_, _, hx⟩ ↦ Subtype.ext hx⟩
  · have : IsEmpty {x // r x ∧ x = a} := ⟨fun ⟨_, hx, hxa⟩ ↦ h (hxa ▸ hx)⟩
    exact Nat.card_of_isEmpty

end Nat

namespace TauCeti

/-- The function-space cardinality is bounded by the codomain cardinality raised to the
cardinality of the domain, even when the domain is infinite. In that case the exponent is zero
and the function space is either subsingleton or infinite. -/
theorem natCard_fun_le {α β : Type*} : Nat.card (α → β) ≤ Nat.card β ^ Nat.card α := by
  rcases finite_or_infinite α with hα | hα
  · rw [Nat.card_fun]
  · rw [Nat.card_eq_zero_of_infinite (α := α), pow_zero]
    rcases subsingleton_or_nontrivial β with hβ | hβ
    · exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    · rw [Nat.card_eq_zero_of_infinite]
      exact Nat.zero_le _

/-- **The affine slice `w i = x`** of `ι → k` has `|k|^{|ι| - 1}` elements: a vector in it is
determined by its coordinates off `i`. As an identity of `Nat.card`s it holds for every `k`. -/
theorem natCard_apply_eq {ι k : Type*} [Fintype ι] (i : ι) (x : k) :
    Nat.card {w : ι → k // w i = x} = Nat.card k ^ (Fintype.card ι - 1) := by
  classical
  rw [Nat.card_congr ((Equiv.funSplitAt i k).subtypeEquiv (p := fun w ↦ w i = x)
      (q := fun p ↦ p.fst = x) fun _ ↦ Iff.rfl),
    Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun y : k ↦ y = x)),
    Nat.card_prod, Nat.card_unique, one_mul, Nat.card_fun,
    Nat.card_eq_fintype_card (α := {j // j ≠ i}), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

/-- **Sorting by a unique index.** If only finitely many `a` satisfy `P a`, and each of them
satisfies `Q a i` for exactly one index `i` of a finite type, then the numbers of elements with `P a
∧ Q a i` add up to the number of elements with `P a`. -/
theorem sum_natCard_and_of_existsUnique {α ι : Type*} [Fintype ι] (P : α → Prop)
    (Q : α → ι → Prop) [Finite {a // P a}] (h : ∀ a, P a → ∃! i, Q a i) :
    ∑ i, Nat.card {a // P a ∧ Q a i} = Nat.card {a // P a} := by
  let c : {a // P a} → ι := fun a ↦ (h a.val a.property).exists.choose
  have hc (a : {a // P a}) (i : ι) : c a = i ↔ Q a.val i :=
    ⟨fun hi ↦ hi ▸ (h a.val a.property).exists.choose_spec,
      fun hi ↦ ((h a.val a.property).unique (h a.val a.property).exists.choose_spec hi)⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv c), Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.card_congr <|
    ((Equiv.subtypeEquivRight fun a ↦ hc a i).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter P (Q · i))).symm

/-- The extended cardinality of the natural numbers strictly below `k` is `k`. -/
theorem _root_.ENat.card_subtype_natCast_lt (k : ℕ∞) :
    ENat.card {n : ℕ // (n : ℕ∞) < k} = k := by
  induction k using ENat.recTopCoe with
  | top =>
    rw [ENat.card_congr (Equiv.subtypeUnivEquiv ENat.natCast_lt_top),
      ENat.card_eq_top_of_infinite]
  | coe k =>
    let e : {n : ℕ // (n : ℕ∞) < (k : ℕ∞)} ≃ Fin k :=
      (Equiv.subtypeEquivRight fun _ ↦ ENat.natCast_lt_natCast).trans Fin.equivSubtype.symm
    rw [ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- Countable types with equal extended natural cardinalities admit an equivalence. -/
theorem nonempty_equiv_of_enatCard_eq {α β : Type*} [Countable α] [Countable β]
    (h : ENat.card α = ENat.card β) : Nonempty (α ≃ β) := by
  classical
  cases finite_or_infinite α with
  | inl hfin =>
    have := hfin
    have : Finite β := ENat.card_lt_top.1 (by rw [← h]; exact ENat.card_lt_top.2 hfin)
    let := Fintype.ofFinite α
    let := Fintype.ofFinite β
    exact Fintype.card_eq.1 (by simpa [ENat.card_eq_coe_fintype_card] using h)
  | inr hinf =>
    have := hinf
    have : Infinite β := ENat.card_eq_top.1 (by rw [← h]; simp)
    exact nonempty_equiv_of_countable

/-- A finite nonempty power of an infinite type is equivalent to the type. -/
theorem nonempty_pi_equiv_of_infinite (ι κ : Type*) [Infinite ι] [Finite κ] [Nonempty κ] :
    Nonempty ((κ → ι) ≃ ι) := by
  have := Fintype.ofFinite κ
  have hcard : Cardinal.mk (κ → ι) = Cardinal.lift (Cardinal.mk ι) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_fintype κ, Cardinal.lift_natCast]
    exact Cardinal.power_nat_eq (Cardinal.aleph0_le_lift.mpr (Cardinal.aleph0_le_mk ι))
      Fintype.card_pos
  exact Cardinal.lift_mk_eq'.mp (by rw [hcard, Cardinal.lift_lift])

/-- Nonempty types with equal `Nat.card` are either both finite or both infinite. -/
theorem finite_iff_of_natCard_eq {α β : Type*} [Nonempty α] [Nonempty β]
    (h : Nat.card α = Nat.card β) : Finite α ↔ Finite β :=
  ⟨fun _ ↦ Nat.finite_of_card_ne_zero (h ▸ Nat.card_pos.ne'),
    fun _ ↦ Nat.finite_of_card_ne_zero (h.symm ▸ Nat.card_pos.ne')⟩

/-- A type is finite if its cardinality has a nonzero cast. -/
theorem finite_of_natCast_card_ne_zero {α R : Type*} [AddMonoidWithOne R]
    (h : (Nat.card α : R) ≠ 0) : Finite α :=
  Nat.finite_of_card_ne_zero fun hcard ↦ h (by simp [hcard])

/-- A type `α` with `Nat.card α = q ^ k` for some `q ≠ 0` is finite, since `Nat.card` of an
infinite type is `0`. No `[Finite α]` is assumed: the `Nat.card` equation and `q ≠ 0` together
give it. -/
theorem finite_of_natCard_eq_pow {α : Type*} {q k : ℕ} (hq : q ≠ 0) (h : Nat.card α = q ^ k) :
    Finite α :=
  Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero k hq)

/-- A nontrivial type `α` with `Nat.card α = q ^ k` for some `q ≠ 0` has `1 < q`. No `[Finite α]`
is assumed: `finite_of_natCard_eq_pow` gives it, and then `1 < Nat.card α = q ^ k`. -/
theorem one_lt_of_natCard_eq_pow {α : Type*} [Nontrivial α] {q k : ℕ} (hq : q ≠ 0)
    (h : Nat.card α = q ^ k) : 1 < q := by
  have := finite_of_natCard_eq_pow hq h
  exact lt_of_pow_lt_pow_left₀ k q.zero_le (by rw [one_pow, ← h]; exact Finite.one_lt_card)

/-- A nontrivial type `α` with `Nat.card α = q ^ k` has `k ≠ 0`, since `Nat.card α = 1` only for a
type with exactly one element. Here `q = 0` is allowed, and `[Finite α]` is not assumed. -/
theorem ne_zero_of_natCard_eq_pow {α : Type*} [Nontrivial α] {q k : ℕ}
    (h : Nat.card α = q ^ k) : k ≠ 0 := by
  rintro rfl
  exact not_subsingleton α (Nat.card_eq_one_iff_unique.1 (h.trans (pow_zero q))).1

/-- **The order of a finite product is a unit exactly when the orders of its factors are**: the
cardinality of `∀ i, X i` over a finite index type is the product of the cardinalities of the
factors (`Nat.card_pi`), and a finite product in a commutative semiring is a unit exactly when
every factor is. -/
theorem isUnit_natCard_pi_iff {ι : Type*} [Finite ι] {X : ι → Type*} {R : Type*}
    [CommSemiring R] : IsUnit (Nat.card (∀ i, X i) : R) ↔ ∀ i, IsUnit (Nat.card (X i) : R) := by
  let := Fintype.ofFinite ι
  rw [Nat.card_pi, Nat.cast_prod, IsUnit.prod_univ_iff]

/-- In a division ring of characteristic zero, `1 - q⁻¹ ^ d` is a unit for `q = Nat.card α` the
cardinality of a nontrivial type and `d ≠ 0`. If `α` is infinite, then `q⁻¹ = 0`. -/
theorem isUnit_one_sub_inv_natCard_pow (α : Type*) [Nontrivial α] {K : Type*} [DivisionRing K]
    [CharZero K] {d : ℕ} (hd : d ≠ 0) : IsUnit (1 - (Nat.card α : K)⁻¹ ^ d) := by
  have hα : Nat.card α ≠ 1 := fun h ↦ not_subsingleton α (Nat.card_eq_one_iff_unique.1 h).1
  have hpow : Nat.card α ^ d ≠ 1 := by simp [hd, hα]
  refine (sub_ne_zero.mpr ?_).isUnit
  rw [inv_pow, ne_comm, inv_ne_one]
  exact_mod_cast hpow

end TauCeti

namespace ENat

/-- Excluding one element from a type of cardinality at most two leaves at most one choice. -/
theorem subsingleton_subtype_of_card_le_two {α : Type*} {P : α → Prop}
    (h : card α ≤ 2) (a : α) (ha : ¬ P a) : Subsingleton {b // P b} := by
  have : Finite α := card_lt_top.mp (h.trans_lt (natCast_lt_top 2))
  rw [card_eq_coe_natCard] at h
  have hcard : Nat.card α ≤ 2 := natCast_le_natCast.mp h
  exact Finite.card_le_one_iff_subsingleton.mp (Nat.le_of_lt_succ
    ((Finite.card_subtype_lt ha).trans_le hcard))

/-- A type with three distinct elements has extended cardinality at least three. This is a converse
of `ENat.exists_ne_ne_of_three_le`. -/
theorem three_le_card_of_ne {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ ENat.card α := by
  classical
  have h : ({a, b, c} : Finset α).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  exact_mod_cast h ▸ Finset.card_le_enatCard ({a, b, c} : Finset α)

end ENat

namespace Finite

/-- Two distinct elements exhaust a finite type with at most two elements. -/
theorem eq_or_eq_of_card_le_two {K : Type*} [Finite K] (hK : Nat.card K ≤ 2)
    {i j : K} (hij : i ≠ j) (k : K) : k = i ∨ k = j := by
  classical
  let := Fintype.ofFinite K
  by_contra hk
  push Not at hk
  have hlt := Fintype.two_lt_card_iff.mpr ⟨k, i, j, hk.1, hk.2, hij⟩
  rw [← Nat.card_eq_fintype_card] at hlt
  omega

end Finite

namespace TauCeti

/-- A type with two distinct elements `a ≠ b` has cardinality two if and only if every element is
`a` or `b`. -/
theorem natCard_eq_two_iff_forall_eq_or_eq {α : Type*} {a b : α} (hab : a ≠ b) :
    Nat.card α = 2 ↔ ∀ d : α, d = a ∨ d = b := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (Nat.card_eq_two_iff' a).2 ⟨b, hab.symm, fun y hy ↦ (h y).resolve_left hy⟩⟩
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  exact Finite.eq_or_eq_of_card_le_two h.le hab

end TauCeti

namespace Fintype

/-- Over a finite type of cardinality at most two, a product is the product of the values at any
two distinct elements `i` and `j`. -/
@[to_additive /-- Over a finite type of cardinality at most two, a sum is the sum of the values at
any two distinct elements `i` and `j`. -/]
theorem prod_eq_mul_of_natCard_le_two {K M : Type*} [Fintype K] [CommMonoid M]
    (hK : Nat.card K ≤ 2) {i j : K} (hij : i ≠ j) (f : K → M) :
    ∏ k, f k = f i * f j :=
  prod_eq_mul i j hij fun k hk ↦
    ((Finite.eq_or_eq_of_card_le_two hK hij k).elim hk.1 hk.2).elim

/-- The number of strictly increasing pairs of a finite linear order `α` is
`(Fintype.card α).choose 2`, as a `Nat.card`; this is `Fintype.card_product_filter_lt` read off
the subtype. -/
theorem natCard_subtype_lt {α : Type*} [Fintype α] [LinearOrder α] :
    Nat.card {p : α × α // p.1 < p.2} = (Fintype.card α).choose 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_product_filter_lt]

end Fintype

namespace Cardinal

universe u v

/-- Over a finite index type, the cardinal sum `Cardinal.sum f` is the `Finset` sum `∑ i, f i`. -/
theorem sum_eq_finsetSum {ι : Type u} [Fintype ι] (f : ι → Cardinal.{max u v}) :
    sum f = ∑ i, f i := by
  classical
  -- Induct on the finite index type: it is empty, an `Option`, or equivalent to one of these.
  refine Fintype.induction_empty_option
    (P := fun ι _ ↦ ∀ f : ι → Cardinal.{max u v}, sum f = ∑ i, f i) ?_ ?_ ?_ ι f
  · intro α β _ e ih f
    let := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, ← ih, sum, sum]
    exact mk_congr (Equiv.sigmaCongrLeft e).symm
  · intro f
    simp [sum]
  · -- `Σ o : Option α, (f o).out` splits as `(f none).out ⊕ Σ a : α, (f (some a)).out`.
    intro α _ ih f
    rw [Fintype.sum_option, ← ih, ← mk_out (f none), sum, sum, add_def]
    exact mk_congr ((Equiv.sigmaCongrLeft (Equiv.optionEquivSumPUnit.{0} α).symm).symm.trans
      ((Equiv.sumSigmaDistrib _).trans ((Equiv.sumCongr (Equiv.refl _)
        (Equiv.uniqueSigma _)).trans (Equiv.sumComm _ _))))

/-- **An inequality of cardinals up to a finite error passes to natural numbers**, also for infinite
cardinals, if the two cardinals differ by at most a natural number in both directions. -/
theorem toNat_le_toNat_add {a b : Cardinal.{u}} {m n : ℕ} (hab : a ≤ b + m) (hba : b ≤ a + n) :
    a.toNat ≤ b.toNat + m := by
  by_cases hb : b < ℵ₀
  · have h := toNat_le_toNat hab (add_lt_aleph0 hb natCast_lt_aleph0)
    rwa [toNat_add hb natCast_lt_aleph0, toNat_natCast] at h
  · -- Both cardinals are infinite, so they represent the natural number `0`.
    have ha : ℵ₀ ≤ a := by
      by_contra! ha
      exact hb (hba.trans_lt (add_lt_aleph0 ha natCast_lt_aleph0))
    simp [toNat_apply_of_aleph0_le ha]

end Cardinal
