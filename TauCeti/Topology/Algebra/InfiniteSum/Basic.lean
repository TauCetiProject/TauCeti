/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.Basic

/-!
# Products and sums over subtypes, cosets and disjoint indicators

Mathlib's `tprod_subtype` rewrites a product over a subtype `{b // p b}` as a product over the
whole type of the multiplicative indicator. Two products over different subtypes therefore agree
as soon as the two indicators agree pointwise, which reduces such comparisons to a case split on
the defining predicates.

## Main results

* `tprod_subtype_eq_of_mulIndicator_eq`, `tsum_subtype_eq_of_indicator_eq`: products (sums)
  over two subtypes agree when the factors (summands), extended by one (zero), agree.
* `tprod_const_of_finite`, `tsum_const_of_finite`: over a finite type `ι`, the product (sum) of
  copies of `p` is `p ^ Nat.card ι` (`Nat.card ι • p`).
* `hasProd_map_ite_mem`, `hasSum_map_ite_mem`: a family supported in a finite set `s` and given
  there by a homomorphism `φ` applied to `f m` has product (sum) `φ (∏ m ∈ s, f m)`
  (`φ (∑ m ∈ s, f m)`).
* `tprod_subtype_ite`, `tsum_subtype_ite`: restricting a product (sum) over a set `A` by
  `if p x.val then g x.val else 1` (`0`).
* `Pairwise.hasProd_mulIndicator_apply_of_mem`, `Pairwise.tprod_mulIndicator_apply_of_mem`
  (additive: `Pairwise.hasSum_indicator_apply_of_mem`, `Pairwise.tsum_indicator_apply_of_mem`):
  over a pairwise disjoint family of sets, at a point of the `i`-th set, the product of the
  multiplicative indicators (the sum of the indicators) reduces to the `i`-th factor (summand).
  This evaluates countably-valued functions written as `∑ₙ 𝟙_{Aₙ} cₙ` with disjoint `Aₙ`.
* `Pairwise.hasProd_mulIndicator_apply`, `Pairwise.tprod_mulIndicator_apply_mem`
  (additive: `Pairwise.hasSum_indicator_apply`, `Pairwise.tsum_indicator_apply_mem`): at any
  point, such a product (sum) converges unconditionally, and its value is one (zero) or one of
  the factors (summands).
* `tprod_subtype_int_le`, `tsum_subtype_int_le`: a product (sum) over the integers up to `n` is
  the product (sum) over `ℕ` of the factors (summands) at `n - i`.
* `hasProd_ite_dvd_iff`, `hasSum_ite_dvd_iff`: a product (sum) reindexed by left multiplication
  by a nonzero divisor agrees with the product (sum) extended by one (zero) away from its multiples.
* `tprod_ite_and_eq`, `tsum_ite_and_eq`: a product (sum) of the terms selected by `p ∧ b = x`
  is the term at `x` if `p` holds, and one (zero) otherwise.
* `tprod_not_disjoint_singleton_and_mem`, `tsum_not_disjoint_singleton_and_mem`: the finite sets
  meeting `{i}` and containing `j` are the finite sets containing both `i` and `j`.
* `hasProd_union_leftCoset`, `hasSum_union_leftAddCoset`: a product (sum) over the union of a
  subgroup `s` and a left coset `g • s` (`g +ᵥ s`) with `g ∉ s`, computed coset by coset.
* `hasProd_quotient_of_le`, `hasSum_quotient_of_le`: regroup a product (sum) over a subgroup
  `K` by the left cosets of a subgroup `H ≤ K`, using the chosen quotient representatives.
* `Finset.tprod_preimage_fiberwise`, `Finset.tsum_preimage_fiberwise`: decomposition of an
  infinite product (sum) over `χ ⁻¹' F` for `F : Finset α` into the finite product (sum) over
  fibers `a ∈ F`.
* `Inseparable.hasProd_iff`, `Inseparable.hasSum_iff`: inseparable points are equivalent as limits
  of an infinite product (sum).
* `Multipliable.tprod_Ici_eq_mul`, `Summable.tsum_Ici_eq_add`: split off the least element
  of a closed upper interval in a partial order.
* `Multipliable.tprod_Ioi_eq_mul`, `Summable.tsum_Ioi_eq_add`: if `n` is not maximal in a
  `SuccAddOrder`, split off the first factor (term) `f (n + 1)` of the tail over `Set.Ioi n`.
  This includes every finite cut in `ℕ∞`.
* `Filter.Tendsto.prod_Ioc_prod_atBot_atTop`, `Filter.Tendsto.sum_Ioc_prod_atBot_atTop`: in any
  locally finite linear order, if the partial products (sums) over `Ioc a c` and `Ioc c b`
  converge, then so do the two-sided partial products (sums) over `Ioc a b` as `a → -∞` and
  `b → ∞`, to the product (sum) of the two limits.
* `HasProd.tendsto_finprod_mem`, `HasSum.tendsto_finsum_mem`: the finite products (sums) over a
  monotone family of sets exhausting the support, each meeting it in a finite set, tend to the
  infinite product (sum).
-/

public section

open Function

/-- Weighting a family by coefficients extended by zero along an injection gives the
same sum as restricting the family to the original indices. -/
theorem Function.Injective.tsum_extend_zero_smul {α β R M : Type*} [Zero R] [AddCommMonoid M]
    [SMulWithZero R M] [TopologicalSpace M] {f : α → β} (hf : Injective f) (v : α → R)
    (g : β → M) : ∑' b, extend f v 0 b • g b = ∑' a, v a • g (f a) := by
  rw [← hf.tsum_eq]
  · simp [hf.extend_apply]
  · intro b hb
    by_contra h
    exact hb (by simp [extend_apply' (f := f) v 0 b h])

namespace TauCeti

/-- Two products over subtypes agree when their factors, extended by one, agree. -/
@[to_additive /-- Two sums over subtypes agree when their summands, extended by zero, agree. -/]
theorem tprod_subtype_eq_of_mulIndicator_eq {α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {p q : β → Prop} {g g' : β → α}
    (h : ∀ b, {b | p b}.mulIndicator g b = {b | q b}.mulIndicator g' b) :
    ∏' b : {b // p b}, g b = ∏' b : {b // q b}, g' b :=
  (tprod_subtype {b | p b} g).trans <| (tprod_congr h).trans (tprod_subtype {b | q b} g').symm

/-- Over a finite type `ι`, the product of copies of `p` is `p ^ Nat.card ι`. In a Hausdorff
topological group, `tprod_const` gives this over every type. -/
@[to_additive /-- Over a finite type `ι`, the sum of copies of `p` is `Nat.card ι • p`. In a
Hausdorff topological additive group, `tsum_const` gives this over every type. -/]
theorem tprod_const_of_finite {ι M : Type*} [CommMonoid M] [TopologicalSpace M] [Finite ι]
    (p : M) : ∏' _ : ι, p = p ^ Nat.card ι := by
  have := Fintype.ofFinite ι
  rw [tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]

/-- A family supported in a finite set `s` and given there by `φ (f m)` has product
`φ (∏ m ∈ s, f m)` for any monoid homomorphism `φ`. -/
@[to_additive /-- A family supported in a finite set `s` and given there by `φ (f m)` sums to
`φ (∑ m ∈ s, f m)` for any additive monoid homomorphism `φ`. -/]
theorem hasProd_map_ite_mem {ι α β F : Type*} [CommMonoid α] [CommMonoid β]
    [TopologicalSpace β] [FunLike F α β] [MonoidHomClass F α β] [DecidableEq ι]
    (φ : F) (s : Finset ι) (f : ι → α)
    (L : SummationFilter ι := SummationFilter.unconditional ι) [L.LeAtTop] :
    HasProd (fun m ↦ φ (if m ∈ s then f m else 1)) (φ (∏ m ∈ s, f m)) L := by
  have h : HasProd (fun m ↦ φ (if m ∈ s then f m else 1))
      (∏ m ∈ s, φ (if m ∈ s then f m else 1)) L :=
    hasProd_prod_of_ne_finset_one fun m hm ↦ by simp [hm]
  rwa [← map_prod, Finset.prod_ite_mem, Finset.inter_self] at h

/-- Restricting a product over a set `A` by `if p x.val then g x.val else 1` equals the product
over `{x ∈ A | p x}`. -/
@[to_additive /-- Restricting a sum over a set `A` by `if p x.val then g x.val else 0` equals the
sum over `{x ∈ A | p x}`. -/]
theorem tprod_subtype_ite {α β : Type*} [CommMonoid β] [TopologicalSpace β]
    (A : Set α) (p : α → Prop) [DecidablePred p] (g : α → β) :
    (∏' x : A, if p x.val then g x.val else 1) = ∏' x : {x ∈ A | p x}, g x.val := by
  refine Eq.trans ?_ ((_root_.tprod_subtype {x : A | p x.val} (fun x : A ↦ g x.val)).symm.trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ A) p).tprod_eq fun x ↦ g x.val))
  refine tprod_congr fun x ↦ ?_
  by_cases h : p x.val <;> simp [Set.mulIndicator, h]

/-- A product over the multiples of a nonzero divisor, indexed by left multiplication,
agrees with the product of the same factors extended by one outside those multiples. -/
@[to_additive (dont_translate := ι) /-- A sum over the multiples of a nonzero divisor,
indexed by left multiplication, agrees with the sum of the same terms extended by zero
outside those multiples. -/]
theorem hasProd_ite_dvd_iff {ι A : Type*} [Semigroup ι] [Zero ι]
    [IsLeftCancelMulZero ι] [CommMonoid A] [TopologicalSpace A]
    {d : ι} [DecidablePred (d ∣ ·)] (hd : d ≠ 0) (F : ι → A) (s : A) :
    HasProd (fun j ↦ F (d * j)) s ↔ HasProd (fun m ↦ if d ∣ m then F m else 1) s := by
  have houtside : ∀ x ∉ Set.range (fun j : ι ↦ d * j),
      (if d ∣ x then F x else 1) = 1 := by
    intro x hx
    exact ite_eq_right fun ⟨j, hj⟩ ↦ hx ⟨j, hj.symm⟩
  rw [← (mul_right_injective₀ hd).hasProd_iff houtside]
  simp only [Function.comp_def, dvd_mul_right, ite_true]

/-- A product of the factors selected by `p ∧ b = x` is the factor at `x` if `p` holds, and `1`
otherwise. -/
@[to_additive /-- A sum of the summands selected by `p ∧ b = x` is the summand at `x` if `p`
holds, and `0` otherwise. -/]
theorem tprod_ite_and_eq {α β : Type*} [CommMonoid α] [TopologicalSpace α] {p : Prop}
    [Decidable p] {x : β} [∀ b, Decidable (p ∧ b = x)] (f : β → α) :
    (∏' b, if p ∧ b = x then f b else 1) = if p then f x else 1 := by
  by_cases hp : p
  · rw [tprod_eq_mulSingle x fun b hb ↦ by simp [hb]]
    simp [hp]
  · simp [hp]

open scoped Pointwise in
/-- A product over the union of a subgroup `s` and its left coset `g • s`, for `g ∉ s`, is the
product over `s` times the product over the coset, the latter indexed by `s` through `x ↦ g * x`. -/
@[to_additive hasSum_union_leftAddCoset /-- A sum over the union of an additive subgroup `s` and
its left coset `g +ᵥ s`, for `g ∉ s`, is the sum over `s` plus the sum over the coset, the latter
indexed by `s` through `x ↦ g + x`. -/]
theorem hasProd_union_leftCoset {α G : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] [Group G] {s : Subgroup G} {g : G} (hg : g ∉ s) {f : G → α} {a b : α}
    (ha : HasProd (fun x : s ↦ f x) a) (hb : HasProd (fun x : s ↦ f (g * x)) b) :
    HasProd (fun x : ↥((s : Set G) ∪ g • (s : Set G)) ↦ f x) (a * b) := by
  have hdisj : Disjoint (s : Set G) (g • (s : Set G)) :=
    Set.disjoint_left.mpr fun x hx hgx ↦
      hg (by simpa using s.mul_mem hx (s.inv_mem ((mem_leftCoset_iff g).mp hgx)))
  -- the inverse of `Subgroup.leftCosetEquivSubgroup g` is by definition `x ↦ g * x`
  exact ha.mul_disjoint hdisj ((Subgroup.leftCosetEquivSubgroup g).symm.hasProd_iff.mp hb)

/-- Regroup a product over a subgroup `K` by the left cosets of `H ≤ K`, with the product
on each coset indexed by `H` using its chosen representative in `K ⧸ H.subgroupOf K`. -/
@[to_additive /-- Regroup a sum over an additive subgroup `K` by the cosets of `H ≤ K`, with
the sum on each coset indexed by `H` using its chosen representative in
`K ⧸ H.addSubgroupOf K`. -/]
theorem hasProd_quotient_of_le {G α : Type*} [Group G] [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] [RegularSpace α] {H K : Subgroup G} (h : H ≤ K) {f : G → α} {a : α}
    {g : K ⧸ H.subgroupOf K → α} (hf : HasProd (fun k : K ↦ f k) a)
    (hg : ∀ q, HasProd (fun l : H ↦ f ((q.out : K) * l)) (g q)) : HasProd g a := by
  let e := Subgroup.groupEquivQuotientProdSubgroup (s := H.subgroupOf K)
  have hs := e.symm.hasProd_iff.mpr hf
  refine hs.prod_fiberwise fun q ↦ ?_
  have ht := (Subgroup.subgroupOfEquivOfLe h).toEquiv.hasProd_iff
    (f := fun l : H ↦ f ((q.out : K) * l)) |>.mpr (hg q)
  convert ht using 1
  ext l
  have hl : (((Subgroup.subgroupOfEquivOfLe h).toEquiv l : H) : G) = l :=
    Subgroup.subgroupOfEquivOfLe_apply_coe h l
  simp only [e, Function.comp_apply, Subgroup.groupEquivQuotientProdSubgroup_symm_apply,
    Subgroup.coe_mul, hl]

/-- A product over the integers up to `n` is the product over `ℕ` of the factors counted
backwards from `n`. -/
@[to_additive /-- A sum over the integers up to `n` is the sum over `ℕ` of the summands counted
backwards from `n`. -/]
theorem tprod_subtype_int_le {α : Type*} [CommMonoid α] [TopologicalSpace α] (f : ℤ → α)
    (n : ℤ) : ∏' j : {k : ℤ // k ≤ n}, f j = ∏' i : ℕ, f (n - i) :=
  -- `i ↦ n - i` identifies `ℕ` with the integers up to `n`.
  (Equiv.tprod_eq (α := α)
    ({ toFun i := ⟨n - i, by omega⟩
       invFun j := (n - j).toNat
       left_inv i := by simp
       right_inv j := Subtype.ext (by have := j.property; simp; omega) } :
      ℕ ≃ {k : ℤ // k ≤ n})
    fun j ↦ f j).symm

/-- The product over the sets meeting `{i}` and containing `j` is the product over the sets
containing both `i` and `j`. -/
@[to_additive /-- The sum over the sets meeting `{i}` and containing `j` is the sum over the sets
containing both `i` and `j`. -/]
theorem tprod_not_disjoint_singleton_and_mem {I α : Type*} [CommMonoid α] [TopologicalSpace α]
    (f : Finset I → α) (i j : I) :
    ∏' B : {B : Finset I // ¬Disjoint B {i} ∧ j ∈ B}, f B =
      ∏' B : {B : Finset I // i ∈ B ∧ j ∈ B}, f B :=
  (Equiv.subtypeEquivRight fun B ↦ by simp [Finset.disjoint_singleton_right]).tprod_eq
    fun B : {B : Finset I // i ∈ B ∧ j ∈ B} ↦ f B

end TauCeti

namespace Finset

/-- For a finite subset `F : Finset α`, when each fiber `i : χ ⁻¹' {a} ↦ f i` is multipliable for
`a ∈ F`, the infinite product over `χ ⁻¹' F` decomposes as the finite product over `a ∈ F` of the
fiber products. -/
@[to_additive /-- For a finite subset `F : Finset α`, when each fiber `i : χ ⁻¹' {a} ↦ f i` is
summable for `a ∈ F`, the infinite sum over `χ ⁻¹' F` decomposes as the finite sum over `a ∈ F` of
the fiber sums. -/]
theorem tprod_preimage_fiberwise {ι α E : Type*} [CommMonoid E] [TopologicalSpace E]
    [ContinuousMul E] [T2Space E] {χ : ι → α} {f : ι → E} (F : Finset α)
    (hm : ∀ a ∈ F, Multipliable fun i : χ ⁻¹' {a} ↦ f i) :
    ∏' i : χ ⁻¹' (F : Set α), f i = ∏ a ∈ F, ∏' i : χ ⁻¹' {a}, f i := by
  rw [← Finset.set_biUnion_preimage_singleton χ F]
  exact Multipliable.tprod_finset_bUnion_disjoint
    (fun _ _ _ _ h ↦ Disjoint.preimage χ (Set.disjoint_singleton.mpr h)) hm

end Finset

namespace Pairwise

/-- At a point of the `i`-th set of a pairwise disjoint family, the product of the multiplicative
indicators has the `i`-th factor as its value. -/
@[to_additive /-- At a point of the `i`-th set of a pairwise disjoint family, the sum of the
indicators has the `i`-th summand as its value. -/]
theorem hasProd_mulIndicator_apply_of_mem {ι α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {s : ι → Set β} (hs : Pairwise (Disjoint on s)) (f : ι → β → α) {i : ι} {x : β}
    (hx : x ∈ s i) : HasProd (fun j ↦ (s j).mulIndicator (f j) x) (f i x) := by
  convert hasProd_single i fun j hj ↦
    Set.mulIndicator_of_notMem (fun hxj ↦ Set.disjoint_left.1 (hs hj) hxj hx) (f j)
  exact (Set.mulIndicator_of_mem hx (f i)).symm

/-- At a point of the `i`-th set of a pairwise disjoint family, the product of the multiplicative
indicators is the `i`-th factor. -/
@[to_additive /-- At a point of the `i`-th set of a pairwise disjoint family, the sum of the
indicators is the `i`-th summand. -/]
theorem tprod_mulIndicator_apply_of_mem {ι α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {s : ι → Set β} (hs : Pairwise (Disjoint on s)) (f : ι → β → α) {i : ι} {x : β}
    (hx : x ∈ s i) : ∏' j, (s j).mulIndicator (f j) x = f i x := by
  rw [tprod_eq_mulSingle i fun j hj ↦
    Set.mulIndicator_of_notMem (fun hxj ↦ Set.disjoint_left.1 (hs hj) hxj hx) (f j)]
  exact Set.mulIndicator_of_mem hx (f i)

/-- Over a pairwise disjoint family of sets, the multiplicative indicators at any point are
unconditionally multipliable: the product is the factor of the set containing the point, or one
if there is none. -/
@[to_additive /-- Over a pairwise disjoint family of sets, the indicators at any point are
unconditionally summable: the sum is the summand of the set containing the point, or zero if
there is none. -/]
theorem hasProd_mulIndicator_apply {ι α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {s : ι → Set β} (hs : Pairwise (Disjoint on s)) (f : ι → β → α) (x : β) :
    HasProd (fun j ↦ (s j).mulIndicator (f j) x) (∏' j, (s j).mulIndicator (f j) x) := by
  by_cases hx : ∃ i, x ∈ s i
  · obtain ⟨i, hi⟩ := hx
    rw [hs.tprod_mulIndicator_apply_of_mem f hi]
    exact hs.hasProd_mulIndicator_apply_of_mem f hi
  · have h1 (j : ι) : (s j).mulIndicator (f j) x = 1 :=
      Set.mulIndicator_of_notMem (fun hj ↦ hx ⟨j, hj⟩) (f j)
    simpa only [h1, tprod_one] using hasProd_one

/-- Over a pairwise disjoint family of sets, the product of the multiplicative indicators at a
point is one or one of the factors at that point. -/
@[to_additive /-- Over a pairwise disjoint family of sets, the sum of the indicators at a point
is zero or one of the summands at that point. -/]
theorem tprod_mulIndicator_apply_mem {ι α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {s : ι → Set β} (hs : Pairwise (Disjoint on s)) (f : ι → β → α) (x : β) :
    ∏' j, (s j).mulIndicator (f j) x ∈ insert 1 (Set.range fun j ↦ f j x) := by
  by_cases hx : ∃ i, x ∈ s i
  · obtain ⟨i, hi⟩ := hx
    exact Or.inr ⟨i, (hs.tprod_mulIndicator_apply_of_mem f hi).symm⟩
  · have h1 (j : ι) : (s j).mulIndicator (f j) x = 1 :=
      Set.mulIndicator_of_notMem (fun hj ↦ hx ⟨j, hj⟩) (f j)
    exact Or.inl (by simp only [h1, tprod_one])

end Pairwise

/-- Inseparable points have the same neighbourhoods, so a family has `L`-product `a` if and only if
it has `L`-product `b` whenever `a` and `b` are inseparable. -/
@[to_additive /-- Inseparable points have the same neighbourhoods, so a family has `L`-sum `a` if
and only if it has `L`-sum `b` whenever `a` and `b` are inseparable. -/]
theorem Inseparable.hasProd_iff {α β : Type*} [CommMonoid α] [TopologicalSpace α]
    {f : β → α} {a b : α} {L : SummationFilter β} (h : Inseparable a b) :
    HasProd f a L ↔ HasProd f b L := by
  simp only [HasProd, h.nhds_eq]

/-- Split the factor at `n` off a product over the closed upper interval `Set.Ici n`. -/
@[to_additive /-- Split the term at `n` off a sum over the closed upper interval `Set.Ici n`. -/]
theorem Multipliable.tprod_Ici_eq_mul {ι α : Type*} [PartialOrder ι] [CommMonoid α]
    [TopologicalSpace α] [ContinuousMul α] [T2Space α] {f : ι → α} {n : ι}
    (hf : Multipliable fun m : Set.Ioi n ↦ f m) :
    ∏' m : Set.Ici n, f m = f n * ∏' m : Set.Ioi n, f m := by
  rw [← Set.insert_Ioi, ← Set.singleton_union, Multipliable.tprod_union_of_disjoint
    (Set.disjoint_singleton_left.2 (lt_irrefl _)) .of_finite hf, tprod_singleton]

/-- If `n` is not maximal, split off the first factor `f (n + 1)` of the product over
`Set.Ioi n` whenever the remaining tail is multipliable. -/
@[to_additive (dont_translate := ι) /-- If `n` is not maximal, split off the first term `f (n + 1)`
of the sum over `Set.Ioi n` whenever the remaining tail is summable. -/]
theorem Multipliable.tprod_Ioi_eq_mul {ι α : Type*} [PartialOrder ι] [Add ι] [One ι]
    [SuccAddOrder ι] [CommMonoid α] [TopologicalSpace α] [ContinuousMul α] [T2Space α]
    {f : ι → α} {n : ι} (hf : Multipliable fun m : Set.Ioi (n + 1) ↦ f m) (hn : ¬ IsMax n) :
    ∏' m : Set.Ioi n, f m = f (n + 1) * ∏' m : Set.Ioi (n + 1), f m := by
  rw [← Order.Ici_succ_of_not_isMax hn, Order.succ_eq_add_one, hf.tprod_Ici_eq_mul]

open Filter Topology in
/-- **Two-sided partial products over a locally finite linear order.** If the partial products
`∏_{a < j ≤ c} f j` converge to `v` as `a → -∞` and the partial products `∏_{c < j ≤ b} f j`
converge to `w` as `b → ∞`, then the partial products `∏_{a < j ≤ b} f j` converge to `v * w` as
`a → -∞` and `b → ∞`. -/
@[to_additive sum_Ioc_prod_atBot_atTop /-- **Two-sided partial sums over a locally finite linear
order.** If the partial sums `∑_{a < j ≤ c} f j` converge to `v` as `a → -∞` and the partial sums
`∑_{c < j ≤ b} f j` converge to `w` as `b → ∞`, then the partial sums `∑_{a < j ≤ b} f j` converge
to `v + w` as `a → -∞` and `b → ∞`. -/]
theorem Filter.Tendsto.prod_Ioc_prod_atBot_atTop {ι M : Type*} [LinearOrder ι]
    [LocallyFiniteOrder ι] [CommMonoid M] [TopologicalSpace M] [ContinuousMul M] {f : ι → M}
    {c : ι} {v w : M}
    (hlow : Tendsto (fun a : ι ↦ ∏ j ∈ Finset.Ioc a c, f j) atBot (𝓝 v))
    (hhigh : Tendsto (fun b : ι ↦ ∏ j ∈ Finset.Ioc c b, f j) atTop (𝓝 w)) :
    Tendsto (fun ab : ι × ι ↦ ∏ j ∈ Finset.Ioc ab.1 ab.2, f j) (atBot ×ˢ atTop) (𝓝 (v * w)) := by
  refine ((hlow.comp tendsto_fst).mul (hhigh.comp tendsto_snd)).congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_le_atBot c),
    tendsto_snd.eventually (eventually_ge_atTop c)] with ab ha hb
  rw [Function.comp_apply, Function.comp_apply, ← Finset.prod_union
    (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.Ioc_union_Ioc_eq_Ioc ha hb]

open Filter Set Topology in
/-- Let `s` be a monotone family of sets, each meeting the multiplicative support of `f` in a
finite set, which together cover that support. If `f` has product `a`, then the finite products
`∏ᶠ x ∈ s i, f x` tend to `a`. -/
@[to_additive /-- Let `s` be a monotone family of sets, each meeting the support of `f` in a finite
set, which together cover that support. If `f` has sum `a`, then the finite sums
`∑ᶠ x ∈ s i, f x` tend to `a`. -/]
theorem HasProd.tendsto_finprod_mem {ι α M : Type*} [Preorder ι] [CommMonoid M]
    [TopologicalSpace M] {f : α → M} {a : M} (hf : HasProd f a) {s : ι → Set α}
    (hs : Monotone s) (hfin : ∀ i, (s i ∩ mulSupport f).Finite)
    (hcover : mulSupport f ⊆ ⋃ i, s i) :
    Tendsto (fun i ↦ ∏ᶠ x ∈ s i, f x) atTop (𝓝 a) := by
  classical
  -- Pass to the subtype `mulSupport f`, on which the truncations `s i` become finsets
  -- exhausting the index type.
  let t (i : ι) : Finset (mulSupport f) := (hfin i).toFinset.subtype (· ∈ mulSupport f)
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun i j hij x hx ↦ ?_) fun x ↦ ?_
    · simp only [t, Finset.mem_subtype, Finite.mem_toFinset] at hx ⊢
      exact ⟨hs hij hx.1, hx.2⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover x.property)
      exact ⟨i, by simp [t, hi, x.property]⟩
  refine ((hasProd_subtype_mulSupport.2 hf).comp ht).congr fun i ↦ ?_
  rw [finprod_mem_eq_prod_of_inter_mulSupport_eq _ (t := (hfin i).toFinset)
    (by rw [Finite.coe_toFinset, inter_assoc, inter_self])]
  exact Finset.prod_subtype_of_mem f fun x hx ↦ ((Finite.mem_toFinset _).1 hx).2
