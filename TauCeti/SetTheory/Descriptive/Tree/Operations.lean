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
  image under `f : B → A` lies in `T`. It preserves well-foundedness, does not increase
  `Descriptive.Tree.rank` on well-founded trees, and preserves rank along surjective alphabet maps.
* **Section along a sequence** (`Descriptive.Tree.sectionAlong T x`): for a tree `T` on `A × B`
  and `x : ℕ → A`, the sequences over `B` which, paired letter by letter with `x`, lie in `T`.
  Its branches are the `y` for which `(x, y)` is a branch of `T`.
* **Transport along an alphabet equivalence** (`Equiv.toOrderIsoTree e`): the order
  isomorphism `tree A ≃o tree B` induced by `e : A ≃ B`, preserving well-foundedness and ranks. In
  particular, `Nat.pairEquiv.toOrderIsoTree` identifies trees on `ℕ × ℕ` with trees on `ℕ`.
* **Synchronous product** (`Descriptive.Tree.prod S T`): the tree on `A × B` whose nodes are pairs
  of equal-length nodes from `S` and `T`, zipped together. It is well-founded exactly when at
  least one factor is.
* **Sum of a family of trees** (`Descriptive.Tree.sum T`): the tree obtained by attaching each
  `T a` as the immediate subtree below the singleton `[a]`, together with the root `[]`. It is
  well-founded exactly when every `T a` is, and when every `T a` is well-founded its rank is the
  successor of the supremum of the factor ranks.
-/

public section

universe u v w

open Function Set

namespace Descriptive.Tree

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

/-- Mapping nodes pointwise by `f` defines a strict-extension homomorphism from `comap f T` to
`T`. -/
private def comapStrictExtHom (f : B → A) (T : tree A) :
    StrictExt (comap f T) →r StrictExt T where
  toFun u := ⟨u.val.map f, mem_comap.1 u.property⟩
  map_rel' := by
    intro v u h
    obtain ⟨hpref, hne⟩ := strictExt_iff.1 h
    refine strictExt_iff.2 ⟨hpref.map f, fun heq => hne ?_⟩
    exact hpref.eq_of_length (by simpa using congrArg List.length heq)

/-- Pulling back a well-founded tree along any alphabet map yields a well-founded tree. -/
theorem IsWellFounded.comap {T : tree A} (hT : IsWellFounded T) (f : B → A) :
    IsWellFounded (comap f T) :=
  hT.of_relHom (comapStrictExtHom f T)

/-- Along a surjective alphabet map, `comap f T` is well-founded iff `T` is. -/
theorem isWellFounded_comap_iff {f : B → A} (hf : Surjective f) {T : tree A} :
    IsWellFounded (comap f T) ↔ IsWellFounded T := by
  simp only [isWellFounded_iff_body_eq_empty, Set.eq_empty_iff_forall_notMem, mem_body_comap]
  exact (hf.comp_left.forall (p := (· ∉ body T))).symm

/-- Pulling back a well-founded tree does not increase its rank. -/
theorem IsWellFounded.rank_comap_le {A B : Type u} {T : tree A} (hT : IsWellFounded T) (f : B → A) :
    rank (Tree.comap f T) ≤ rank T :=
  hT.rank_le_of_relHom (comapStrictExtHom f T)

/-- Along a surjective alphabet map, pulling back preserves tree rank. -/
theorem rank_comap_of_surjective {A B : Type u} {f : B → A} (hf : Surjective f) (T : tree A) :
    rank (comap f T) = rank T := by
  by_cases hT : IsWellFounded T
  · refine le_antisymm (hT.rank_comap_le f) ?_
    obtain ⟨g, hg⟩ := hf.hasRightInverse
    have hback := (hT.comap f).rank_comap_le g
    rwa [← comap_comp, hg.comp_eq_id, comap_id] at hback
  · have hT' : ¬ IsWellFounded (comap f T) := mt (isWellFounded_comap_iff hf).1 hT
    rw [rank_of_not_isWellFounded hT', rank_of_not_isWellFounded hT]

end Comap

/-! ### Section along a sequence -/

section SectionAlong

variable {A : Type u} {B : Type v} {S T : tree (A × B)} {x : ℕ → A}

/-- The section of a tree on pairs along a sequence `x : ℕ → A`: the sequences over `B` whose
letters, paired in order with the values of `x`, form a node of `T`. -/
def sectionAlong (T : tree (A × B)) (x : ℕ → A) : tree B :=
  ⟨{l | l.mapIdx (fun i b => (x i, b)) ∈ T}, fun l b h => by
    rw [Set.mem_ofPred_eq, List.mapIdx_concat] at h
    exact T.property h⟩

/-- Membership in `sectionAlong T x`. -/
@[simp]
theorem mem_sectionAlong {l : List B} :
    l ∈ sectionAlong T x ↔ l.mapIdx (fun i b => (x i, b)) ∈ T :=
  Iff.rfl

/-- The branches of `sectionAlong T x` are the `y` for which `(x, y)` is a branch of `T`. -/
theorem mem_body_sectionAlong {y : ℕ → B} :
    y ∈ body (sectionAlong T x) ↔ (fun i => (x i, y i)) ∈ body T := by
  have h : ∀ k, (initialSegment y k).mapIdx (fun i b => (x i, b)) =
      initialSegment (fun i => (x i, y i)) k := fun k =>
    List.ext_getElem (by simp) fun i _ _ => by simp
  simp only [mem_body, mem_sectionAlong, h]

/-- Every section of the empty tree is empty. -/
@[simp]
theorem sectionAlong_bot : sectionAlong (⊥ : tree (A × B)) x = ⊥ := by
  ext l
  simp

/-- Every section of the full tree is full. -/
@[simp]
theorem sectionAlong_top : sectionAlong (⊤ : tree (A × B)) x = ⊤ := by
  ext l
  simp

/-- Taking a section is monotone in the tree. -/
@[gcongr]
theorem sectionAlong_mono (h : S ≤ T) : sectionAlong S x ≤ sectionAlong T x :=
  fun _ hl => h hl

end SectionAlong

/-! ### Transport along an alphabet equivalence -/

section MapEquiv

variable {A : Type u} {B : Type v} {C : Type w}

/-- The order isomorphism between trees on `A` and trees on `B` induced by an equivalence
`e : A ≃ B`. -/
def _root_.Equiv.toOrderIsoTree (e : A ≃ B) : tree A ≃o tree B :=
  Equiv.toOrderIso
    { toFun := comap e.symm
      invFun := comap e
      left_inv := fun T => by rw [← comap_comp, e.symm_comp_self, comap_id]
      right_inv := fun T => by rw [← comap_comp, e.self_comp_symm, comap_id] }
    (fun _ _ h => comap_mono h)
    (fun _ _ h => comap_mono h)

/-- `e.toOrderIsoTree` acts on trees as pullback along `e.symm`. -/
theorem _root_.Equiv.toOrderIsoTree_apply (e : A ≃ B) (T : tree A) :
    e.toOrderIsoTree T = comap e.symm T :=
  (rfl)

/-- Membership in `e.toOrderIsoTree T`. -/
@[simp]
theorem _root_.Equiv.mem_toOrderIsoTree (e : A ≃ B) (T : tree A) (l : List B) :
    l ∈ e.toOrderIsoTree T ↔ l.map e.symm ∈ T :=
  Iff.rfl

/-- A mapped list belongs to `e.toOrderIsoTree T` iff the original list belongs to `T`. -/
theorem _root_.Equiv.map_mem_toOrderIsoTree (e : A ≃ B) (T : tree A) (l : List A) :
    l.map e ∈ e.toOrderIsoTree T ↔ l ∈ T := by
  simp [List.map_map]

/-- The inverse of `e.toOrderIsoTree` is `e.symm.toOrderIsoTree`. -/
@[simp]
theorem _root_.Equiv.toOrderIsoTree_symm (e : A ≃ B) :
    e.toOrderIsoTree.symm = e.symm.toOrderIsoTree :=
  (rfl)

/-- Transporting along the identity equivalence is the identity order isomorphism. -/
@[simp]
theorem _root_.Equiv.toOrderIsoTree_refl :
    (Equiv.refl A).toOrderIsoTree = OrderIso.refl (tree A) := by
  ext T l
  simp

/-- Transporting along a composite equivalence is the composite of the transports. -/
theorem _root_.Equiv.toOrderIsoTree_trans (e₁ : A ≃ B) (e₂ : B ≃ C) :
    (e₁.trans e₂).toOrderIsoTree = e₁.toOrderIsoTree.trans e₂.toOrderIsoTree := by
  ext T l
  simp [List.map_map]

/-- Taking a residual subtree commutes with `Equiv.toOrderIsoTree`. -/
@[simp]
theorem _root_.Equiv.subAt_toOrderIsoTree (e : A ≃ B) (T : tree A) (x : List B) :
    subAt (e.toOrderIsoTree T) x = e.toOrderIsoTree (subAt T (x.map e.symm)) :=
  subAt_comap e.symm T x

/-- Transport along an alphabet equivalence preserves well-foundedness. -/
@[simp]
theorem _root_.Equiv.isWellFounded_toOrderIsoTree_iff (e : A ≃ B) (T : tree A) :
    IsWellFounded (e.toOrderIsoTree T) ↔ IsWellFounded T :=
  isWellFounded_comap_iff e.symm.surjective

/-- Transport along an alphabet equivalence preserves tree rank. -/
@[simp]
theorem _root_.Equiv.rank_toOrderIsoTree {A B : Type u} (e : A ≃ B) (T : tree A) :
    rank (e.toOrderIsoTree T) = rank T :=
  rank_comap_of_surjective e.symm.surjective T

end MapEquiv

/-! ### Synchronous product -/

section Prod

variable {A : Type u} {B : Type v}

/-- The synchronous product of two descriptive trees: pairs of equal-length nodes from `S` and `T`,
zipped into a list over `A × B`. -/
def prod (S : tree A) (T : tree B) : tree (A × B) :=
  comap Prod.fst S ⊓ comap Prod.snd T

/-- The synchronous product is the infimum of the two coordinate pullbacks. -/
theorem prod_eq_inf (S : tree A) (T : tree B) :
    prod S T = comap Prod.fst S ⊓ comap Prod.snd T :=
  (rfl)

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
  let e := Equiv.arrowProdEquivProdArrow ℕ (fun _ => A) (fun _ => B)
  have hbody : body (prod S T) = e ⁻¹' (body S ×ˢ body T) := Set.ext fun _ => mem_body_prod
  rw [isWellFounded_iff_body_eq_empty, isWellFounded_iff_body_eq_empty,
    isWellFounded_iff_body_eq_empty, hbody, ← Set.preimage_empty (f := e),
    Set.preimage_eq_preimage e.surjective, Set.prod_eq_empty_iff]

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
    rwa [initialSegment_succ', cons_mem_sum] at this
  · intro hx n
    cases n with
    | zero => simp
    | succ n =>
      rw [initialSegment_succ', cons_mem_sum]
      exact hx n

/-- A sum of trees is well-founded if and only if every summand is well-founded. -/
@[simp]
theorem isWellFounded_sum_iff {T : A → tree A} :
    IsWellFounded (sum T) ↔ ∀ a, IsWellFounded (T a) :=
  ⟨fun h a => by simpa only [subAt_sum_cons, subAt_nil] using h.subAt [a],
    fun h => isWellFounded_iff_forall_isWellFounded_subAt.2 fun a _ => by
      simpa only [subAt_sum_cons, subAt_nil] using h a⟩

/-- When every summand is well-founded, the rank of `sum T` is the successor of the supremum of
the ranks of the summands. -/
theorem rank_sum {T : A → tree A} (hT : ∀ a, IsWellFounded (T a)) :
    rank (sum T) = Order.succ (⨆ a, rank (T a)) := by
  have hsum : IsWellFounded (sum T) := isWellFounded_sum_iff.2 hT
  rw [hsum.rank_eq_succ_iSup (nil_mem_sum T)]
  simp only [subAt_sum_cons, subAt_nil]

end Sum

end Descriptive.Tree
