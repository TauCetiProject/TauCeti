/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.WellFoundedTree

/-!
# Operations on descriptive trees

This file develops basic functorial and algebraic operations on descriptive trees
`Descriptive.tree A`:

* **Pullback along an alphabet map** (`Descriptive.Tree.comap f T`): sequences over `B` whose
  image under `f : B → A` lies in `T`. It preserves well-foundedness and does not increase
  `Descriptive.Tree.rank`.
* **Transport along an alphabet equivalence** (`Descriptive.Tree.mapEquiv e`): the order
  isomorphism `tree A ≃o tree B` induced by `e : A ≃ B`, preserving bodies, well-foundedness,
  and ranks. In particular, `mapEquiv Nat.pairEquiv` identifies trees on `ℕ × ℕ` with trees on
  `ℕ`.
* **Synchronous product** (`Descriptive.Tree.prod S T`): the tree on `A × B` whose nodes are pairs
  of equal-length nodes from `S` and `T`, zipped together. It is well-founded exactly when at
  least one factor is.
* **Sum of a family of trees** (`Descriptive.Tree.sum T`): the tree obtained by attaching each
  `T a` as the immediate subtree below the singleton `[a]`, together with the root `[]`. It is
  well-founded exactly when every `T a` is, and its rank is the successor of the supremum of the
  factor ranks.

We also record the basic lemmas for the full tree `⊤` (companion to those for `⊥` in
`TauCeti.SetTheory.Descriptive.Tree` and `TauCeti.SetTheory.Descriptive.WellFoundedTree`) and two
helper lemmas for `Descriptive.Tree.initialSegment` under composition and shifting.
-/

public section

universe u v w

open Function Set

namespace Descriptive.Tree

/-! ### Initial segments and the full tree -/

section Top

variable {A : Type u} {B : Type v}

/-- Applying a map to a sequence maps its initial segments pointwise. -/
@[simp]
theorem initialSegment_comp (f : B → A) (x : ℕ → B) (n : ℕ) :
    initialSegment (f ∘ x) n = (initialSegment x n).map f := by
  simp [initialSegment_def, List.map_ofFn, Function.comp_def]

/-- A nonempty initial segment splits into its first entry and the initial segment of the tail. -/
theorem initialSegment_shift (x : ℕ → A) (n : ℕ) :
    initialSegment x (n + 1) = x 0 :: initialSegment (fun k => x (k + 1)) n := by
  simp [initialSegment_def, List.ofFn_succ]

/-- Every infinite sequence is a branch of the full tree. -/
@[simp]
theorem body_top : body (⊤ : tree A) = Set.univ := by
  ext x
  simp

/-- The full tree on `A` is well-founded if and only if `A` is empty. -/
theorem isWellFounded_top_iff : IsWellFounded (⊤ : tree A) ↔ IsEmpty A := by
  rw [isWellFounded_iff_body_eq_empty, body_top, Set.univ_eq_empty_iff]
  exact ⟨fun h => ⟨fun a => h.false (fun _ => a)⟩, fun h => ⟨fun x => h.false (x 0)⟩⟩

/-- Over a nonempty alphabet, the full tree is not well-founded. -/
theorem not_isWellFounded_top [Nonempty A] : ¬ IsWellFounded (⊤ : tree A) := by
  rw [isWellFounded_top_iff]
  exact not_isEmpty_of_nonempty A

end Top

/-! ### Pullback along an alphabet map -/

section Comap

variable {A : Type u} {B : Type v} {C : Type w}

/-- The pullback of a descriptive tree `T` along an alphabet map `f : B → A`: the sequences whose
pointwise image under `f` lies in `T`. -/
def comap (f : B → A) (T : tree A) : tree B :=
  ⟨{l | l.map f ∈ T}, fun _ _ h => T.prop (by simpa [List.map_append] using h)⟩

/-- Membership in `comap f T`. -/
@[simp]
theorem mem_comap {f : B → A} {T : tree A} {l : List B} : l ∈ comap f T ↔ l.map f ∈ T :=
  Iff.rfl

/-- Pulling back along the identity leaves a tree unchanged. -/
@[simp]
theorem comap_id (T : tree A) : comap id T = T := by
  ext l
  simp

/-- Pullback of descriptive trees is contravariantly functorial. -/
theorem comap_comp (g : C → B) (f : B → A) (T : tree A) :
    comap (f ∘ g) T = comap g (comap f T) := by
  ext l
  simp [List.map_map]

/-- The pullback of the empty tree is empty. -/
@[simp]
theorem comap_bot (f : B → A) : comap f ⊥ = ⊥ := by
  ext l
  simp

/-- The pullback of the full tree is full. -/
@[simp]
theorem comap_top (f : B → A) : comap f ⊤ = ⊤ := by
  ext l
  simp

/-- Pullback is monotone in the tree. -/
@[gcongr]
theorem comap_mono {f : B → A} {S T : tree A} (h : S ≤ T) : comap f S ≤ comap f T :=
  fun _ hl => h hl

/-- Taking a residual subtree commutes with pullback. -/
@[simp]
theorem subAt_comap (f : B → A) (T : tree A) (x : List B) :
    subAt (comap f T) x = comap f (subAt T (x.map f)) := by
  ext y
  simp [List.map_append]

/-- The branches of `comap f T` are the sequences whose composition with `f` is a branch of `T`. -/
theorem mem_body_comap {f : B → A} {T : tree A} {x : ℕ → B} :
    x ∈ body (comap f T) ↔ f ∘ x ∈ body T := by
  simp [mem_body]

/-- Pulling back a well-founded tree along any alphabet map yields a well-founded tree. -/
theorem IsWellFounded.comap {T : tree A} (hT : IsWellFounded T) (f : B → A) :
    IsWellFounded (comap f T) := by
  rw [isWellFounded_iff_body_eq_empty] at hT ⊢
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hx' : f ∘ x ∈ body T := mem_body_comap.1 hx
  rw [hT] at hx'
  exact hx'

/-- Along a surjective alphabet map, `comap f T` is well-founded iff `T` is. -/
theorem isWellFounded_comap_iff {f : B → A} (hf : Surjective f) {T : tree A} :
    IsWellFounded (comap f T) ↔ IsWellFounded T := by
  refine ⟨fun h => ?_, fun h => h.comap f⟩
  rw [isWellFounded_iff_body_eq_empty] at h ⊢
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have hfg : f ∘ g = id := funext hg
  have hx : g ∘ y ∈ body (comap f T) := mem_body_comap.2 (by
    simpa [Function.comp_assoc, hfg] using hy)
  rw [h] at hx
  exact hx

/-- Pulling back a well-founded tree does not increase its rank. -/
theorem IsWellFounded.rank_comap_le {A B : Type u} {T : tree A} (hT : IsWellFounded T) (f : B → A) :
    rank (Tree.comap f T) ≤ rank T := by
  let φ : StrictExt (Tree.comap f T) →r StrictExt T :=
    { toFun := fun u => ⟨u.val.map f, u.property⟩
      map_rel' := by
        intro v u h
        obtain ⟨hpref, hne⟩ := strictExt_iff.1 h
        refine strictExt_iff.2 ⟨hpref.map f, fun heq => hne ?_⟩
        exact hpref.eq_of_length (by simpa using congrArg List.length heq) }
  exact hT.rank_le_of_relHom φ

end Comap

/-! ### Transport along an alphabet equivalence -/

section MapEquiv

variable {A : Type u} {B : Type v} {C : Type w}

/-- The order isomorphism between trees on `A` and trees on `B` induced by an equivalence
`e : A ≃ B`. -/
def mapEquiv (e : A ≃ B) : tree A ≃o tree B where
  toFun := comap e.symm
  invFun := comap e
  left_inv T := by ext l; simp [List.map_map]
  right_inv T := by ext l; simp [List.map_map]
  map_rel_iff' := by
    intro S T
    refine ⟨fun h l hl => ?_, fun h => comap_mono h⟩
    have hmem : l.map e ∈ comap e.symm S := by
      simpa [mem_comap, List.map_map] using hl
    have hmem' : l.map e ∈ comap e.symm T := h hmem
    simpa [mem_comap, List.map_map] using hmem'

/-- Membership in `mapEquiv e T`. -/
@[simp]
theorem mem_mapEquiv (e : A ≃ B) (T : tree A) (l : List B) :
    l ∈ mapEquiv e T ↔ l.map e.symm ∈ T :=
  Iff.rfl

/-- A mapped list belongs to `mapEquiv e T` iff the original list belongs to `T`. -/
theorem map_mem_mapEquiv (e : A ≃ B) (T : tree A) (l : List A) :
    l.map e ∈ mapEquiv e T ↔ l ∈ T := by
  simp [List.map_map]

/-- The inverse of `mapEquiv e` is `mapEquiv e.symm`. -/
@[simp]
theorem mapEquiv_symm (e : A ≃ B) : (mapEquiv e).symm = mapEquiv e.symm :=
  (rfl)

/-- Transporting along the identity equivalence is the identity order isomorphism. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (Equiv.refl A) = OrderIso.refl (tree A) := by
  ext T l
  simp

/-- Transporting along a composite equivalence is the composite of the transports. -/
theorem mapEquiv_trans (e₁ : A ≃ B) (e₂ : B ≃ C) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext T l
  simp [List.map_map]

/-- Taking a residual subtree commutes with `mapEquiv`. -/
@[simp]
theorem subAt_mapEquiv (e : A ≃ B) (T : tree A) (x : List B) :
    subAt (mapEquiv e T) x = mapEquiv e (subAt T (x.map e.symm)) :=
  subAt_comap e.symm T x

/-- Membership in the body of `mapEquiv e T`. -/
theorem mem_body_mapEquiv (e : A ≃ B) (T : tree A) (y : ℕ → B) :
    y ∈ body (mapEquiv e T) ↔ e.symm ∘ y ∈ body T :=
  mem_body_comap

/-- Transport along an alphabet equivalence preserves well-foundedness. -/
@[simp]
theorem isWellFounded_mapEquiv_iff (e : A ≃ B) (T : tree A) :
    IsWellFounded (mapEquiv e T) ↔ IsWellFounded T :=
  isWellFounded_comap_iff e.symm.surjective

/-- Transport along an alphabet equivalence preserves tree rank. -/
@[simp]
theorem rank_mapEquiv {A B : Type u} (e : A ≃ B) (T : tree A) :
    rank (mapEquiv e T) = rank T := by
  by_cases hT : IsWellFounded T
  · refine le_antisymm (hT.rank_comap_le e.symm) ?_
    have hT' : IsWellFounded (mapEquiv e T) := (isWellFounded_mapEquiv_iff e T).2 hT
    have hback := hT'.rank_comap_le e
    have hinv : comap e (mapEquiv e T) = T := (mapEquiv e).symm_apply_apply T
    rwa [hinv] at hback
  · have hT' : ¬ IsWellFounded (mapEquiv e T) := mt (isWellFounded_mapEquiv_iff e T).1 hT
    rw [rank_of_not_isWellFounded hT', rank_of_not_isWellFounded hT]

end MapEquiv

/-! ### Synchronous product -/

section Prod

variable {A : Type u} {B : Type v}

/-- The synchronous product of two descriptive trees: pairs of equal-length nodes from `S` and `T`,
zipped into a list over `A × B`. -/
def prod (S : tree A) (T : tree B) : tree (A × B) :=
  comap Prod.fst S ⊓ comap Prod.snd T

/-- Membership in the synchronous product `prod S T`. -/
@[simp]
theorem mem_prod {S : tree A} {T : tree B} {l : List (A × B)} :
    l ∈ prod S T ↔ l.map Prod.fst ∈ S ∧ l.map Prod.snd ∈ T :=
  Iff.rfl

/-- A zipped pair of equal-length lists belongs to `prod S T` iff each list belongs to its
factor. -/
theorem zip_mem_prod {S : tree A} {T : tree B} {u : List A} {v : List B}
    (hlen : u.length = v.length) :
    u.zip v ∈ prod S T ↔ u ∈ S ∧ v ∈ T := by
  simp [List.map_fst_zip (le_of_eq hlen), List.map_snd_zip (le_of_eq hlen.symm)]

/-- Nodes of `prod S T` are precisely the zips of equal-length nodes of `S` and `T`. -/
theorem mem_prod_iff_exists_zip {S : tree A} {T : tree B} {l : List (A × B)} :
    l ∈ prod S T ↔ ∃ u ∈ S, ∃ v ∈ T, u.length = v.length ∧ u.zip v = l := by
  constructor
  · intro hl
    refine ⟨l.map Prod.fst, hl.1, l.map Prod.snd, hl.2, by simp, ?_⟩
    simpa [List.unzip_eq_map] using List.zip_unzip l
  · rintro ⟨u, hu, v, hv, hlen, rfl⟩
    exact (zip_mem_prod hlen).2 ⟨hu, hv⟩

/-- The synchronous product with the empty tree on the left is empty. -/
@[simp]
theorem prod_bot_left (T : tree B) : prod (⊥ : tree A) T = ⊥ := by
  ext l
  simp

/-- The synchronous product with the empty tree on the right is empty. -/
@[simp]
theorem prod_bot_right (S : tree A) : prod S (⊥ : tree B) = ⊥ := by
  ext l
  simp

/-- The synchronous product of two full trees is the full tree on the product alphabet. -/
@[simp]
theorem prod_top : prod (⊤ : tree A) (⊤ : tree B) = ⊤ := by
  ext l
  simp

/-- The synchronous product is monotone in both factors. -/
@[gcongr]
theorem prod_mono {S₁ S₂ : tree A} {T₁ T₂ : tree B} (hS : S₁ ≤ S₂) (hT : T₁ ≤ T₂) :
    prod S₁ T₁ ≤ prod S₂ T₂ :=
  inf_le_inf (comap_mono hS) (comap_mono hT)

/-- Taking a residual subtree distributes over the synchronous product. -/
@[simp]
theorem subAt_prod (S : tree A) (T : tree B) (x : List (A × B)) :
    subAt (prod S T) x = prod (subAt S (x.map Prod.fst)) (subAt T (x.map Prod.snd)) := by
  ext y
  simp [List.map_append]

/-- A sequence of pairs is a branch of `prod S T` iff its two projections are branches of `S` and
`T`. -/
theorem mem_body_prod {S : tree A} {T : tree B} {z : ℕ → A × B} :
    z ∈ body (prod S T) ↔ Prod.fst ∘ z ∈ body S ∧ Prod.snd ∘ z ∈ body T := by
  simp [mem_body, forall_and]

/-- The synchronous product of two trees is well-founded iff at least one factor is. -/
@[simp]
theorem isWellFounded_prod_iff {S : tree A} {T : tree B} :
    IsWellFounded (prod S T) ↔ IsWellFounded S ∨ IsWellFounded T := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    simp only [isWellFounded_iff_body_eq_empty] at h hnot
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.1 hnot.1
    obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.1 hnot.2
    have hxy : (fun n => (x n, y n)) ∈ body (prod S T) := mem_body_prod.2 ⟨hx, hy⟩
    rw [h] at hxy
    exact hxy
  · rintro (hS | hT)
    · exact (hS.comap Prod.fst).mono inf_le_left
    · exact (hT.comap Prod.snd).mono inf_le_right

end Prod

/-! ### Sum of a family of trees -/

section Sum

variable {A : Type u}

/-- The sum of a family `T : A → tree A` of descriptive trees: the tree containing the root `[]`
and, below each one-element sequence `[a]`, a copy of `T a`. -/
def sum (T : A → tree A) : tree A where
  val := {l | match l with
    | [] => True
    | a :: s => s ∈ T a}
  property := by
    intro x b h
    cases x with
    | nil => trivial
    | cons a s => exact (T a).prop h

/-- The root `[]` belongs to every sum tree. -/
@[simp]
theorem nil_mem_sum (T : A → tree A) : [] ∈ sum T :=
  trivial

/-- A nonempty sequence `a :: s` belongs to `sum T` iff `s ∈ T a`. -/
@[simp]
theorem cons_mem_sum (T : A → tree A) (a : A) (s : List A) : a :: s ∈ sum T ↔ s ∈ T a :=
  Iff.rfl

/-- Characterization of membership in `sum T`. -/
theorem mem_sum_iff {T : A → tree A} {l : List A} :
    l ∈ sum T ↔ l = [] ∨ ∃ a s, l = a :: s ∧ s ∈ T a := by
  cases l with
  | nil => simp
  | cons a s => simp

/-- The residual subtree of `sum T` at `[a]` is `T a`. -/
theorem subAt_sum_singleton (T : A → tree A) (a : A) : subAt (sum T) [a] = T a := by
  ext s
  simp

/-- The residual subtree of `sum T` at `a :: s` is `subAt (T a) s`. -/
@[simp]
theorem subAt_sum_cons (T : A → tree A) (a : A) (s : List A) :
    subAt (sum T) (a :: s) = subAt (T a) s := by
  ext t
  simp

/-- The sum operation is pointwise monotone. -/
@[gcongr]
theorem sum_mono {S T : A → tree A} (h : ∀ a, S a ≤ T a) : sum S ≤ sum T := by
  intro l hl
  cases l with
  | nil => trivial
  | cons a s => exact h a hl

/-- A sequence `x` is a branch of `sum T` iff its tail is a branch of `T (x 0)`. -/
theorem mem_body_sum {T : A → tree A} {x : ℕ → A} :
    x ∈ body (sum T) ↔ (fun n => x (n + 1)) ∈ body (T (x 0)) := by
  simp only [mem_body]
  constructor
  · intro hx n
    have := hx (n + 1)
    rwa [initialSegment_shift, cons_mem_sum] at this
  · intro hx n
    cases n with
    | zero => simp
    | succ n =>
      rw [initialSegment_shift, cons_mem_sum]
      exact hx n

/-- A sum of trees is well-founded if and only if every summand is well-founded. -/
@[simp]
theorem isWellFounded_sum_iff {T : A → tree A} :
    IsWellFounded (sum T) ↔ ∀ a, IsWellFounded (T a) := by
  rw [isWellFounded_iff_forall_isWellFounded_subAt]
  simp only [subAt_sum_singleton]
  refine ⟨fun h a => ?_, fun h a _ => h a⟩
  by_cases ha : [] ∈ T a
  · exact h a ha
  · rw [tree_eq_bot.mpr ha]
    exact isWellFounded_bot

/-- When every summand is well-founded, the rank of `sum T` is the successor of the supremum of
the ranks of the summands. -/
theorem rank_sum {T : A → tree A} (hT : ∀ a, IsWellFounded (T a)) :
    rank (sum T) = Order.succ (⨆ a, rank (T a)) := by
  have hsum : IsWellFounded (sum T) := isWellFounded_sum_iff.2 hT
  rw [hsum.rank_eq_succ_iSup (nil_mem_sum T)]
  simp only [subAt_sum_singleton]

end Sum

end Descriptive.Tree
