/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Elements of ZFC sets

Membership facts about ZFC sets that complement Mathlib's `ZFSet.coe_pair`,
`ZFSet.IsTransitive.mem_trans` and `PSet.func_mem`.

## Main declarations

* `ZFSet.singleton_mem_pair`, `ZFSet.pair_mem_pair`: the singleton `{x}` and the unordered pair
  `{x, y}` are elements of the Kuratowski pair `ZFSet.pair x y`.
* `ZFSet.mem_sUnion_sUnion_of_pair_mem_left`, `ZFSet.mem_sUnion_sUnion_of_pair_mem_right`: the
  entries of an ordered pair belonging to a set `r` belong to `⋃₀ ⋃₀ r`.
* `ZFSet.IsTransitive.mem_of_pair_mem_left`, `ZFSet.IsTransitive.mem_of_pair_mem_right`: the
  entries of an ordered pair belonging to a transitive set belong to it.
* `ZFSet.forall_pair_mem_iff`: bounded universal quantification over Kuratowski ordered pairs in a
  set.
* `ZFSet.mk_func_out_mem`: each child of the chosen representative `x.out` of a ZFC set `x`
  represents an element of `x`.
* `ZFSet.prod_eq_range_pair`: the Cartesian product `prod x y` as the range of the ordered-pair map.
* `ZFSet.finite_coe_prod`: the set of ordered pairs of elements of two finite sets is finite.
* `ZFSet.finite_coe_iff_card_lt_aleph0`: a set is finite exactly when its cardinality is less
  than `ℵ₀`.
* `ZFSet.countable_coe_iff_card_le_aleph0`: a set is countable exactly when its cardinality is at
  most `ℵ₀`.
* `ZFSet.insert_self_injective`: the successor operation `x ↦ insert x x` is injective.
* `ZFSet.IsFunc.eq_of_pair_mem`: a function relates each element of its domain to at most one
  value.
* `ZFSet.IsFunction`: predicate for function graphs without fixed domain and codomain, with
  `ZFSet.isFunction_iff`, `ZFSet.IsFunction.exists_pair_eq`, `ZFSet.IsFunction.eq_of_pair_mem`,
  `ZFSet.IsFunc.isFunction`, `ZFSet.isFunction_iff_exists_isFunc`, and
  `ZFSet.IsFunction.restrictGraph`.
* `ZFSet.restrictGraph`, `ZFSet.restrictGraph_def`, `ZFSet.mem_restrictGraph`,
  `ZFSet.pair_mem_restrictGraph`, `ZFSet.restrictGraph_eq_range`,
  `ZFSet.restrictGraph_insert_pair_of_notMem`, `ZFSet.restrictGraph_restrictGraph_of_subset`,
  `ZFSet.restrictGraph_eq_of_agree`: restriction of a graph of ordered pairs to a domain set.
* `ZFSet.pair_mem_range_pair`, `ZFSet.exists_mem_pair_mem_range_pair_iff`: membership and
  existential projection for graphs built with `ZFSet.range` and `ZFSet.pair`.
* `ZFSet.relDom`, `ZFSet.relDom_def`, `ZFSet.mem_relDom`, `ZFSet.relDom_restrictGraph`,
  `ZFSet.isFunction_and_relDom_eq_iff`,
  `ZFSet.relField`, `ZFSet.relField_def`, `ZFSet.mem_relField`: the domain and field of a set of
  ordered pairs.
* `ZFSet.induction_on_finite`: induction on finite sets.
* `ZFSet.mem_of_subset_of_finite`: a set containing `∅` and closed under `insert` contains all
  its finite subsets.
-/

public section

universe u

namespace ZFSet

/-- The singleton of the first entry of an ordered pair is an element of the pair. -/
theorem singleton_mem_pair (x y : ZFSet.{u}) : ({x} : ZFSet.{u}) ∈ pair x y := by
  rw [← SetLike.mem_coe, coe_pair]
  exact Or.inl rfl

@[simp]
theorem pair_ne_empty (x y : ZFSet.{u}) : pair x y ≠ ∅ :=
  fun h ↦ notMem_empty _ (h ▸ singleton_mem_pair x y)

@[simp]
theorem singleton_ne_empty (x : ZFSet.{u}) : ({x} : ZFSet.{u}) ≠ ∅ :=
  fun h ↦ notMem_empty _ (h ▸ mem_singleton.2 rfl)

theorem ne_singleton_self (x : ZFSet.{u}) : x ≠ {x} :=
  fun h ↦ mem_irrefl _ (h.symm ▸ mem_singleton.2 rfl)

/-- The unordered pair of the two entries of an ordered pair is an element of the pair. -/
theorem pair_mem_pair (x y : ZFSet.{u}) : ({x, y} : ZFSet.{u}) ∈ pair x y := by
  rw [← SetLike.mem_coe, coe_pair]
  exact Or.inr rfl

/-- The first entry of an ordered pair belonging to a set `r` belongs to `⋃₀ ⋃₀ r`. -/
theorem mem_sUnion_sUnion_of_pair_mem_left {x y r : ZFSet.{u}} (h : pair x y ∈ r) :
    x ∈ ⋃₀ ⋃₀ r :=
  mem_sUnion_of_mem (mem_singleton.2 rfl) (mem_sUnion_of_mem (singleton_mem_pair x y) h)

/-- The second entry of an ordered pair belonging to a set `r` belongs to `⋃₀ ⋃₀ r`. -/
theorem mem_sUnion_sUnion_of_pair_mem_right {x y r : ZFSet.{u}} (h : pair x y ∈ r) :
    y ∈ ⋃₀ ⋃₀ r :=
  mem_sUnion_of_mem (mem_pair.2 (.inr rfl)) (mem_sUnion_of_mem (pair_mem_pair x y) h)

/-- The first entry of an ordered pair belonging to a transitive set belongs to it. -/
theorem IsTransitive.mem_of_pair_mem_left {M : ZFSet.{u}} (hM : M.IsTransitive)
    {x y : ZFSet.{u}} (h : pair x y ∈ M) : x ∈ M :=
  hM.mem_trans (mem_singleton.2 rfl) (hM.mem_trans (singleton_mem_pair x y) h)

/-- The second entry of an ordered pair belonging to a transitive set belongs to it. -/
theorem IsTransitive.mem_of_pair_mem_right {M : ZFSet.{u}} (hM : M.IsTransitive)
    {x y : ZFSet.{u}} (h : pair x y ∈ M) : y ∈ M :=
  hM.mem_trans (mem_pair.2 (.inr rfl)) (hM.mem_trans (pair_mem_pair x y) h)

/-- Bounded universal quantification over Kuratowski ordered pairs in a set `f` is equivalent
to unbounded quantification over all ordered pairs belonging to `f`. -/
theorem forall_pair_mem_iff {f : ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop} :
    (∀ p ∈ f, ∀ s ∈ p, ∀ a ∈ s, ∀ t ∈ p, ∀ b ∈ t, p = pair a b → P a b) ↔
      ∀ a b, pair a b ∈ f → P a b :=
  ⟨fun h a b hab ↦ h _ hab _ (singleton_mem_pair a b) a (mem_singleton.2 rfl)
      _ (pair_mem_pair a b) b (mem_pair.2 (.inr rfl)) rfl,
    fun h _ hp _ _ a _ _ _ b _ heq ↦ h a b (heq ▸ hp)⟩

/-- The set represented by a child of the pre-set `x.out` is an element of `x`. -/
theorem mk_func_out_mem (x : ZFSet.{u}) (i : x.out.Type) : ZFSet.mk (x.out.Func i) ∈ x := by
  have h := mk_mem_iff.2 (PSet.func_mem x.out i)
  rwa [mk_out] at h

/-- The Cartesian product `prod x y` is the range of the ordered-pair map on `x × y`. -/
theorem prod_eq_range_pair (x y : ZFSet.{u}) :
    prod x y = range fun p : x × y ↦ pair p.1.val p.2.val := by
  ext z
  simp only [mem_prod, mem_range, Prod.exists, Subtype.exists, exists_prop, eq_comm]

/-- The set of ordered pairs of elements of two finite sets is finite. -/
theorem finite_coe_prod {x y : ZFSet.{u}} (hx : (x : Set ZFSet.{u}).Finite)
    (hy : (y : Set ZFSet.{u}).Finite) :
    (prod x y : Set ZFSet.{u}).Finite :=
  ((hx.prod hy).image fun p ↦ pair p.1 p.2).subset fun z hz ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 hz
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

/-- A set is finite exactly when its cardinality is less than `ℵ₀`. -/
theorem finite_coe_iff_card_lt_aleph0 {x : ZFSet.{u}} :
    (x : Set ZFSet.{u}).Finite ↔ card x < Cardinal.aleph0 := by
  rw [← Set.finite_coe_iff, ← Cardinal.mk_lt_aleph0_iff, SetLike.coe_sort_coe,
    cardinalMk_coe_sort, Cardinal.lift_lt_aleph0]

/-- A set is countable exactly when its cardinality is at most `ℵ₀`. -/
theorem countable_coe_iff_card_le_aleph0 {x : ZFSet.{u}} :
    (x : Set ZFSet.{u}).Countable ↔ card x ≤ Cardinal.aleph0 := by
  rw [← Cardinal.le_aleph0_iff_set_countable, SetLike.coe_sort_coe,
    cardinalMk_coe_sort, Cardinal.lift_le_aleph0]

/-- The graph of a function relates each element of its domain to at most one element. -/
theorem IsFunc.eq_of_pair_mem {x y f : ZFSet.{u}} (hf : IsFunc x y f) {a b b' : ZFSet.{u}}
    (hb : pair a b ∈ f) (hb' : pair a b' ∈ f) : b = b' :=
  (hf.2 a (pair_mem_prod.1 (hf.1 hb)).1).unique hb hb'

/-- `IsFunction f` is the assertion that `f` is the graph of a function: every element of `f` is a
Kuratowski ordered pair, and no two pairs in `f` share the same first entry with distinct second
entries. -/
def IsFunction (f : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ a b, p = pair a b) ∧ ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b'

/-- A function graph, restated. -/
theorem isFunction_iff {f : ZFSet.{u}} : IsFunction f ↔
    (∀ p ∈ f, ∃ a b, p = pair a b) ∧ ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b' :=
  Iff.rfl

/-- Every element of a function graph is a Kuratowski ordered pair. -/
theorem IsFunction.exists_pair_eq {f : ZFSet.{u}} (hf : IsFunction f) {p : ZFSet.{u}}
    (hp : p ∈ f) : ∃ a b, p = pair a b :=
  hf.1 p hp

/-- A function graph relates each element to at most one value. -/
theorem IsFunction.eq_of_pair_mem {f : ZFSet.{u}} (hf : IsFunction f) {a b b' : ZFSet.{u}}
    (hb : pair a b ∈ f) (hb' : pair a b' ∈ f) : b = b' :=
  hf.2 a b b' hb hb'

/-- A function from `x` to `y` is a function graph. -/
theorem IsFunc.isFunction {x y f : ZFSet.{u}} (hf : IsFunc x y f) : IsFunction f :=
  ⟨fun _ hp ↦ let ⟨a, _, b, _, h⟩ := mem_prod.1 (hf.1 hp); ⟨a, b, h⟩,
    fun _ _ _ hb hb' ↦ hf.eq_of_pair_mem hb hb'⟩

/-- A set is a function graph exactly when it is a function from some set to some set. -/
theorem isFunction_iff_exists_isFunc {f : ZFSet.{u}} : IsFunction f ↔ ∃ x y, IsFunc x y f := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, _, h⟩ ↦ h.isFunction⟩
  refine ⟨(⋃₀ ⋃₀ f).sep fun a ↦ ∃ b, pair a b ∈ f, (⋃₀ ⋃₀ f).sep fun b ↦ ∃ a, pair a b ∈ f,
    ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩⟩
  · obtain ⟨a, b, rfl⟩ := hf.exists_pair_eq hp
    exact pair_mem_prod.2 ⟨mem_sep.2 ⟨mem_sUnion_sUnion_of_pair_mem_left hp, b, hp⟩,
      mem_sep.2 ⟨mem_sUnion_sUnion_of_pair_mem_right hp, a, hp⟩⟩
  · obtain ⟨-, b, hab⟩ := mem_sep.1 ha
    exact ⟨b, hab, fun b' hb' ↦ hf.eq_of_pair_mem hb' hab⟩

/-- The successor operation `x ↦ insert x x` on sets is injective. -/
theorem insert_self_injective : Function.Injective fun x : ZFSet.{u} ↦ insert x x := by
  intro n m (h : insert n n = insert m m)
  have hn : n ∈ insert m m := h ▸ mem_insert n n
  have hm : m ∈ insert n n := h ▸ mem_insert m m
  rcases mem_insert_iff.1 hn with hn | hn
  · exact hn
  rcases mem_insert_iff.1 hm with hm | hm
  · exact hm.symm
  exact (mem_asymm hn hm).elim

/-- **Induction on finite sets.** A property `p` holding of `∅` and preserved by inserting an
element not already present holds of every finite set. -/
@[elab_as_elim]
theorem induction_on_finite {p : ZFSet.{u} → Prop} {s : ZFSet.{u}}
    (hs : (s : Set ZFSet.{u}).Finite) (hempty : p ∅)
    (hinsert : ∀ ⦃a t : ZFSet.{u}⦄, a ∉ t → (t : Set ZFSet.{u}).Finite → p t → p (insert a t)) :
    p s := by
  suffices h : ∀ S : Set ZFSet.{u}, S.Finite → ∀ s : ZFSet.{u}, (s : Set ZFSet.{u}) = S → p s
    from h _ hs s rfl
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro s hs
    rw [← coe_empty, SetLike.coe_set_eq] at hs
    exact hs ▸ hempty
  | @insert a T ha hT ih =>
    intro s hs
    have has : a ∈ s := by simp [← SetLike.mem_coe, hs]
    have hdiff : ((s \ {a} : ZFSet.{u}) : Set ZFSet.{u}) = T := by
      rw [coe_sdiff, coe_singleton, hs, Set.insert_sdiff_self_of_notMem ha]
    have hseq : insert a (s \ {a}) = s := by
      rw [← SetLike.coe_set_eq, coe_insert, coe_sdiff, coe_singleton]
      exact Set.insert_sdiff_self_of_mem has
    exact hseq ▸ hinsert (by simp [← SetLike.mem_coe, hdiff, ha]) (hdiff ▸ hT) (ih _ hdiff)

/-- If a set `M` contains `∅` and is closed under `insert`, then every finite subset of `M`
belongs to `M`. -/
theorem mem_of_subset_of_finite {M s : ZFSet.{u}} (h0 : (∅ : ZFSet.{u}) ∈ M)
    (hins : ∀ ⦃a t : ZFSet.{u}⦄, a ∈ M → t ∈ M → insert a t ∈ M) (hsM : s ⊆ M)
    (hs : (s : Set ZFSet.{u}).Finite) : s ∈ M :=
  induction_on_finite (p := fun s ↦ s ⊆ M → s ∈ M) hs (fun _ ↦ h0)
    (fun a t _ _ ih hsub ↦
      hins (hsub (mem_insert a t)) (ih fun _ hz ↦ hsub (mem_insert_of_mem a hz))) hsM

/-- The restriction of a set of ordered pairs `g` to first entries belonging to `z`. -/
noncomputable def restrictGraph (g z : ZFSet.{u}) : ZFSet.{u} :=
  g.sep fun p ↦ ∃ a ∈ z, ∃ b, p = pair a b

/-- The defining equation of `ZFSet.restrictGraph`. -/
theorem restrictGraph_def (g z : ZFSet.{u}) :
    restrictGraph g z = g.sep fun p ↦ ∃ a ∈ z, ∃ b, p = pair a b :=
  (rfl)

/-- Membership in `ZFSet.restrictGraph`. -/
@[simp]
theorem mem_restrictGraph {g z p : ZFSet.{u}} :
    p ∈ restrictGraph g z ↔ p ∈ g ∧ ∃ a ∈ z, ∃ b, p = pair a b :=
  mem_sep

/-- An ordered pair belongs to `restrictGraph g z` exactly when it belongs to `g` and its first
entry belongs to `z`. -/
theorem pair_mem_restrictGraph {g z a b : ZFSet.{u}} :
    pair a b ∈ restrictGraph g z ↔ pair a b ∈ g ∧ a ∈ z := by
  rw [mem_restrictGraph]
  refine and_congr_right fun _ ↦ ⟨?_, fun ha ↦ ⟨a, ha, b, rfl⟩⟩
  rintro ⟨a', ha', b', he⟩
  obtain ⟨rfl, rfl⟩ := pair_inj.1 he
  exact ha'

/-- Restricting a function graph to any set yields a function graph. -/
theorem IsFunction.restrictGraph {g : ZFSet.{u}} (hg : IsFunction g) (z : ZFSet.{u}) :
    IsFunction (ZFSet.restrictGraph g z) :=
  ⟨fun _ hp ↦ let ⟨_, a, _, b, he⟩ := mem_restrictGraph.1 hp; ⟨a, b, he⟩,
    fun _ _ _ hb hb' ↦
      hg.eq_of_pair_mem (pair_mem_restrictGraph.1 hb).1 (pair_mem_restrictGraph.1 hb').1⟩

/-- If `g` has a pair for every `a ∈ z` and every pair `⟨a, b⟩ ∈ g` with `a ∈ z` satisfies
`b = F ⟨a, ha⟩`, then `restrictGraph g z` is the range of `a ↦ ⟨a, F a⟩` on `z`. -/
theorem restrictGraph_eq_range {g z : ZFSet.{u}} {F : z → ZFSet.{u}}
    (htot : ∀ a : z, ∃ b, pair a.val b ∈ g)
    (huniq : ∀ a : z, ∀ b, pair a.val b ∈ g → b = F a) :
    restrictGraph g z = range fun a : z ↦ pair a.val (F a) := by
  ext p
  rw [mem_restrictGraph, mem_range]
  constructor
  · rintro ⟨hp, a, ha, b, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [huniq ⟨a, ha⟩ b hp]⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨b, hb⟩ := htot ⟨a, ha⟩
    exact ⟨huniq ⟨a, ha⟩ b hb ▸ hb, a, ha, F ⟨a, ha⟩, rfl⟩

/-- Inserting a pair `⟨x, y⟩` whose first entry `x` lies outside `z` does not change
`restrictGraph · z`. -/
theorem restrictGraph_insert_pair_of_notMem {g z x y : ZFSet.{u}} (hx : x ∉ z) :
    restrictGraph (insert (pair x y) g) z = restrictGraph g z := by
  ext p
  rw [mem_restrictGraph, mem_restrictGraph, mem_insert_iff]
  refine ⟨?_, fun ⟨hp, h⟩ ↦ ⟨.inr hp, h⟩⟩
  rintro ⟨rfl | hp, a, ha, b, h⟩
  · obtain ⟨rfl, rfl⟩ := pair_inj.1 h
    exact (hx ha).elim
  · exact ⟨hp, a, ha, b, h⟩

/-- Restricting a graph to `d` and then to a subset `z ⊆ d` agrees with restricting directly to
`z`. -/
theorem restrictGraph_restrictGraph_of_subset {g d z : ZFSet.{u}} (hzd : z ⊆ d) :
    restrictGraph (restrictGraph g d) z = restrictGraph g z := by
  ext p
  simp only [mem_restrictGraph]
  exact ⟨fun ⟨⟨hp, _⟩, h⟩ ↦ ⟨hp, h⟩,
    fun ⟨hp, a, ha, b, he⟩ ↦ ⟨⟨hp, a, hzd ha, b, he⟩, a, ha, b, he⟩⟩

/-- Two graphs that are total on `z` and assign the same values to pairs with first entry in `z`
have the same restriction to `z`. -/
theorem restrictGraph_eq_of_agree {g₁ g₂ z : ZFSet.{u}}
    (h₁ : ∀ a ∈ z, ∃ b, pair a b ∈ g₁)
    (h₂ : ∀ a ∈ z, ∃ b, pair a b ∈ g₂)
    (hagree : ∀ a ∈ z, ∀ b₁ b₂, pair a b₁ ∈ g₁ → pair a b₂ ∈ g₂ → b₁ = b₂) :
    restrictGraph g₁ z = restrictGraph g₂ z := by
  ext p
  simp only [mem_restrictGraph]
  constructor
  · rintro ⟨hp, a, ha, b, rfl⟩
    obtain ⟨b', hb'⟩ := h₂ a ha
    exact ⟨hagree a ha b b' hp hb' ▸ hb', a, ha, b, rfl⟩
  · rintro ⟨hp, a, ha, b, rfl⟩
    obtain ⟨b', hb'⟩ := h₁ a ha
    exact ⟨hagree a ha b' b hb' hp ▸ hb', a, ha, b, rfl⟩

/-- An ordered pair belongs to the range-encoded graph of `F : x → ZFSet` exactly when its first
entry lies in `x` and its second entry is the value of `F` there. -/
theorem pair_mem_range_pair {x : ZFSet.{u}} {F : x → ZFSet.{u}} {a b : ZFSet.{u}} :
    pair a b ∈ range (fun z : x ↦ pair z.val (F z)) ↔ ∃ ha : a ∈ x, b = F ⟨a, ha⟩ := by
  rw [mem_range]
  constructor
  · rintro ⟨⟨c, hc⟩, he⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    exact ⟨hc, rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

/-- Eliminating ordered-pair witnesses from a range-encoded graph `range (fun z : x ↦ pair z (F z))`
reduces to existential quantification over `z : x`. -/
theorem exists_mem_pair_mem_range_pair_iff {x : ZFSet.{u}} {F : x → ZFSet.{u}}
    {P : ZFSet.{u} → Prop} :
    (∃ a ∈ x, ∃ b, pair a b ∈ range (fun z : x ↦ pair z.val (F z)) ∧ P b) ↔ ∃ z : x, P (F z) := by
  constructor
  · rintro ⟨a, _, b, hmem, hb⟩
    obtain ⟨ha', rfl⟩ := pair_mem_range_pair.1 hmem
    exact ⟨⟨a, ha'⟩, hb⟩
  · rintro ⟨⟨a, ha⟩, hP⟩
    exact ⟨a, ha, F ⟨a, ha⟩, pair_mem_range_pair.2 ⟨ha, rfl⟩, hP⟩

/-- The domain of a set `r` of ordered pairs: the set of all `a` such that `⟨a, b⟩ ∈ r` for some
`b`. -/
noncomputable def relDom (r : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ ⋃₀ r).sep fun a ↦ ∃ b, pair a b ∈ r

/-- The defining equation of `ZFSet.relDom`. -/
theorem relDom_def (r : ZFSet.{u}) :
    relDom r = (⋃₀ ⋃₀ r).sep fun a ↦ ∃ b, pair a b ∈ r :=
  (rfl)

/-- Membership in `ZFSet.relDom`. -/
@[simp]
theorem mem_relDom {r a : ZFSet.{u}} : a ∈ relDom r ↔ ∃ b, pair a b ∈ r :=
  ⟨fun ha ↦ (mem_sep.1 ha).2,
    fun ⟨b, hb⟩ ↦ mem_sep.2 ⟨mem_sUnion_sUnion_of_pair_mem_left hb, b, hb⟩⟩

/-- The domain of a restricted graph is the intersection of the original domain with the
restriction set. -/
@[simp]
theorem relDom_restrictGraph (g z : ZFSet.{u}) :
    relDom (restrictGraph g z) = relDom g ∩ z := by
  ext a
  simp only [mem_relDom, mem_inter, pair_mem_restrictGraph, exists_and_right]

/-- A set `g` is a function graph with domain `d` exactly when every element of `g` is an ordered
pair with first entry in `d` and each element of `d` has a unique image under `g`. -/
theorem isFunction_and_relDom_eq_iff {g d : ZFSet.{u}} :
    IsFunction g ∧ relDom g = d ↔
      (∀ p ∈ g, ∃ a ∈ d, ∃ b, p = pair a b) ∧ ∀ a ∈ d, ∃! b, pair a b ∈ g := by
  constructor
  · rintro ⟨hfun, rfl⟩
    refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨a, b, rfl⟩ := hfun.exists_pair_eq hp
      exact ⟨a, mem_relDom.2 ⟨b, hp⟩, b, rfl⟩
    · obtain ⟨b, hb⟩ := mem_relDom.1 ha
      exact ⟨b, hb, fun b' hb' ↦ hfun.eq_of_pair_mem hb' hb⟩
  · rintro ⟨hpairs, huniq⟩
    refine ⟨isFunction_iff.2
        ⟨fun p hp ↦ let ⟨a, _, b, he⟩ := hpairs p hp; ⟨a, b, he⟩, fun a b b' hb hb' ↦ ?_⟩, ?_⟩
    · obtain ⟨a', ha', _, he⟩ := hpairs _ hb
      obtain ⟨rfl, rfl⟩ := pair_inj.1 he
      exact (huniq a ha').unique hb hb'
    · ext a
      rw [mem_relDom]
      exact ⟨fun ⟨b, hb⟩ ↦ let ⟨a', ha', _, he⟩ := hpairs _ hb; (pair_inj.1 he).1 ▸ ha',
        fun ha ↦ (huniq a ha).exists⟩

/-- The field of a set `r` of ordered pairs: the set of all `t` occurring as the first or second
entry of some pair in `r`. -/
noncomputable def relField (r : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ ⋃₀ r).sep fun t ↦ ∃ u, pair t u ∈ r ∨ pair u t ∈ r

/-- The defining equation of `ZFSet.relField`. -/
theorem relField_def (r : ZFSet.{u}) :
    relField r = (⋃₀ ⋃₀ r).sep fun t ↦ ∃ u, pair t u ∈ r ∨ pair u t ∈ r :=
  (rfl)

/-- Membership in `ZFSet.relField`. -/
@[simp]
theorem mem_relField {r t : ZFSet.{u}} : t ∈ relField r ↔ ∃ u, pair t u ∈ r ∨ pair u t ∈ r :=
  ⟨fun ht ↦ (mem_sep.1 ht).2,
    fun ⟨u, hu⟩ ↦ mem_sep.2
      ⟨hu.elim mem_sUnion_sUnion_of_pair_mem_left mem_sUnion_sUnion_of_pair_mem_right, u, hu⟩⟩

end ZFSet
