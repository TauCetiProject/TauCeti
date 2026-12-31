/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.AtTopBot.Finset

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Data.Finset.Pi
public import TauCeti.Data.Finset.Update
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import TauCeti.Logic.Function.Extend

/-!
# Shrinking open sets into dense open sets of finite products

The open unit cube in a finite product of copies of `ℝ` is open.

Given nonempty open sets `V i` in a topological space `X` and a dense open set `U ⊆ κ → X` for a
finite type `κ`, the sets `V i` can be shrunk to nonempty open subsets so that the box
`∏ j, W (t j)` along one given injective tuple `t : κ → I` lies in `U`. When the index type `I`
is also finite, iterating this shrinks the `V i` so that, for finitely many dense open sets
`U c ⊆ κ c → X` with each `κ c` finite, every box along every injective tuple `t : κ c → I` lies
in `U c`. Such shrinking steps are the
basic move in Baire category constructions of perfect sets of independent points, such as the
proof of Mycielski's theorem.

In a Hausdorff space the injective tuples indexed by a finite type form an open subset of the
product, such as the ordered triples of distinct points of the Riemann sphere. The tuples
`(z₁, …, zₙ)` of pairwise distinct points form the open set `TauCeti.injectiveTupleOpens X n`.

Repeating the first entry of a finite tuple, `(q₀, …, qₙ) ↦ (q₀, q₀, q₁, …, qₙ)`, is an embedding,
and contracting two adjacent entries of a tuple by a jointly continuous binary operation
(`Fin.contractNth`) is continuous. At the last position, which has no successor, `Fin.contractNth`
drops the last entry instead.

Density in a product only has to be checked on finitely many coordinates at a time, which is how
approximation theorems at finitely many places give density in a product of completions. The
finitely supported functions are dense in `ι → M`, whatever the index type `ι`.
In an infinite product of noncompact spaces, such as Baire space `ℕ → ℕ`, compact sets have empty
interior; more precisely, in a product of spaces this happens exactly when it happens in
some factor or infinitely many factors are noncompact.

In a product of discrete spaces, prescribing the coordinates on a finite block of indices defines an
open set. Given infinitely many pairwise disjoint finite blocks, each enumerated without
repetition, with prescribed coordinates on each, the points that agree with the prescription on some
block form a dense open set. This is the topological counterpart of the second Borel–Cantelli lemma,
as used for generic extension properties.

## Main results

* `TauCeti.isOpen_setOf_forall_abs_lt_one`: the finite-dimensional open unit cube is open.
* `TauCeti.exists_univ_pi_subset`: shrinking along one injective tuple.
* `TauCeti.exists_forall_univ_pi_subset`: when the index type is finite, shrinking along all
  injective tuples for finitely many dense open sets at once.
* `TauCeti.isOpen_setOf_injective`: in a Hausdorff space, the injective finite tuples form an open
  set.
* `TauCeti.injectiveTupleOpens`, `TauCeti.mem_injectiveTupleOpens`,
  `TauCeti.coe_injectiveTupleOpens`: the open set of tuples of pairwise distinct points.
* `TauCeti.continuous_extend_subtypeVal`: extending functions on a subset along `Subtype.val`,
  with a fixed fallback, is continuous.
* `TauCeti.continuous_updateFinset_left`: overwriting a function on a finite set by fixed values
  (`Function.updateFinset`) is continuous.
* `TauCeti.isEmbedding_cons_apply_zero`: repeating the first entry of a tuple is an embedding.
* `Continuous.finContractNth`: contracting two adjacent entries of a continuous tuple-valued
  function by a jointly continuous binary operation, or dropping its last entry
  (`Fin.contractNth`), gives a continuous function.
* `TauCeti.denseRange_pi_subtype_of_forall_finset`: a map into a product over a set `T` has dense
  range if it hits finitely many nonempty open sets at finitely many coordinates in `T`.
* `IsOpen.exists_isOpen_fin_preimage_subset`: an open set of sequences contains, around each of
  its points, an open cylinder over a finite prefix.
* `TauCeti.exists_finset_forall_mem_of_mem_nhds`: for a neighbourhood of a point of a product,
  there is a finite set of indices such that the neighbourhood contains every point agreeing with
  the given one there.
* `TauCeti.forall_isCompact_interior_eq_empty_pi_iff`: in a product of spaces, every compact
  set has empty interior if and only if this holds in some factor or infinitely many
  factors are noncompact.
* `IsCompact.interior_eq_empty_pi`: in an infinite product of noncompact spaces, every compact
  set has empty interior.
* `TauCeti.exists_finset_forall_exists_mem_set_pi`: finitely many basic open cylinders, each
  around its own point, cover a compact product.
* `TauCeti.isOpen_setOf_exists_forall_eq`: agreeing with a prescription on one of a family of finite
  blocks of coordinates is an open condition, for discrete factors in the blocks.
* `TauCeti.dense_setOf_exists_forall_eq`: agreeing with a prescription on one of infinitely many
  pairwise disjoint blocks of coordinates, each enumerated injectively, is a dense condition.
* `TauCeti.dense_setOf_support_finite`: the finitely supported functions are dense in a product.
* `Finset.continuous_extendByZero₂`: extension by zero of dependent functions on a finite set
  `s` to a finite set `t` is continuous.
-/

public section

open Set Function Topology

namespace TauCeti

/-- The open unit cube in a finite product of copies of `ℝ` is open. -/
theorem isOpen_setOf_forall_abs_lt_one {ι : Type*} [Finite ι] :
    IsOpen {z : ι → ℝ | ∀ i, |z i| < 1} := by
  -- Express the coordinatewise bound as a finite product of open intervals.
  rw [show {z : ι → ℝ | ∀ i, |z i| < 1} =
      Set.univ.pi fun _ ↦ Set.Ioo (-1) 1 by ext z; simp [abs_lt]]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

variable {X : Type*} [TopologicalSpace X]

/-- Extending functions on a subset `s` along `Subtype.val`, with a fixed fallback `e` outside `s`,
is continuous for the product topologies. -/
theorem continuous_extend_subtypeVal {ι : Type*} {s : Set ι} (e : ι → X) :
    Continuous fun g : s → X ↦ extend Subtype.val g e := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j ∈ s
  · exact (continuous_apply _).congr fun g ↦ (extend_val_apply (g := g) (j := e) hj).symm
  · exact continuous_const.congr fun g ↦ (extend_val_apply' (g := g) (j := e) hj).symm

/-- Overwriting a function on a finite set `s` by fixed values `y` is continuous for the product
topology: each coordinate of `Function.updateFinset x s y` is either constant or a coordinate of
`x`. -/
theorem continuous_updateFinset_left {ι : Type*} {π : ι → Type*} [∀ i, TopologicalSpace (π i)]
    [DecidableEq ι] {s : Finset ι} {y : ∀ i : s, π i} : Continuous (updateFinset · s y) :=
  continuous_pi fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [updateFinset_apply_of_mem hi]
      exact continuous_const
    · simp only [updateFinset_apply_of_notMem hi]
      exact continuous_apply i

/-- In a Hausdorff space, the injective tuples indexed by a finite type form an open subset of the
product: injectivity asks finitely many pairs of coordinates to differ. -/
theorem isOpen_setOf_injective [T2Space X] {κ : Type*} [Finite κ] :
    IsOpen {t : κ → X | Injective t} := by
  have : {t : κ → X | Injective t} = ⋂ (i : κ) (j : κ) (_ : i ≠ j), {t | t i ≠ t j} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun ht i j hij hji ↦ hij (ht hji), fun ht i j hij ↦ by_contra fun h ↦ ht i j h hij⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- The open set of tuples `(z₁, …, zₙ)` of pairwise distinct points of a Hausdorff space `X`. -/
def injectiveTupleOpens (X : Type*) [TopologicalSpace X] [T2Space X] (n : ℕ) :
    TopologicalSpace.Opens (Fin n → X) :=
  ⟨{p | Injective p}, isOpen_setOf_injective⟩

/-- A tuple lies in `injectiveTupleOpens X n` exactly when its points are pairwise distinct. -/
@[simp]
theorem mem_injectiveTupleOpens [T2Space X] {n : ℕ} {p : Fin n → X} :
    p ∈ injectiveTupleOpens X n ↔ Injective p :=
  Iff.rfl

/-- The underlying set of `injectiveTupleOpens X n` is the set of injective tuples. -/
@[simp]
theorem coe_injectiveTupleOpens [T2Space X] (n : ℕ) :
    (injectiveTupleOpens X n : Set (Fin n → X)) = {p | Injective p} :=
  (rfl)

/-- Repeating the first entry, `(q₀, …, qₙ) ↦ (q₀, q₀, q₁, …, qₙ)`, is an embedding of tuples:
forgetting the first entry is a continuous left inverse. -/
theorem isEmbedding_cons_apply_zero {n : ℕ} :
    IsEmbedding fun q : Fin (n + 1) → X ↦ (Fin.cons (q 0) q : Fin (n + 2) → X) :=
  IsEmbedding.of_comp ((continuous_apply 0).finCons (A := fun _ ↦ X) continuous_id)
    continuous_id.finTail <| by
      -- forgetting the repeated first entry gives back the tuple
      simp only [Function.comp_def, id_eq, Fin.tail_cons]
      exact IsEmbedding.id

/-- Shrinking along one injective tuple: nonempty open sets `V i` can be shrunk to nonempty open
sets `W i ⊆ V i` so that the box `∏ j, W (t j)` along an injective finite tuple `t` of indices
lies in a given dense open set. This is the inductive step of `exists_forall_univ_pi_subset`. -/
theorem exists_univ_pi_subset {I κ : Type*} [Finite κ] {V : I → Set X}
    (hVo : ∀ i, IsOpen (V i)) (hVne : ∀ i, (V i).Nonempty) {t : κ → I} (ht : Injective t)
    {U : Set (κ → X)} (hUo : IsOpen U) (hUd : Dense U) :
    ∃ W : I → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, (W i).Nonempty) ∧ (∀ i, W i ⊆ V i) ∧
      univ.pi (fun j => W (t j)) ⊆ U := by
  classical
  -- a point of `U` in the box `∏ j, V (t j)`, and an open box around it inside `U`
  obtain ⟨y, hyV, hyU⟩ := hUd.inter_open_nonempty (univ.pi fun j => V (t j))
    (isOpen_set_pi finite_univ fun j _ => hVo (t j)) (univ_pi_nonempty_iff.2 fun j => hVne (t j))
  obtain ⟨u, hu, huU⟩ := isOpen_pi_iff'.1 hUo y hyU
  -- cut `V (t j)` down by `u j`, leaving the other sets alone
  let u' : I → Set X := extend t u fun _ => univ
  have hu'o (i : I) : IsOpen (u' i) := by
    by_cases hi : ∃ j, t j = i
    · obtain ⟨j, rfl⟩ := hi
      simpa [u', ht.extend_apply] using (hu j).1
    · simp [u', extend_apply' _ _ _ hi]
  refine ⟨fun i => V i ∩ u' i, fun i => (hVo i).inter (hu'o i), fun i => ?_,
    fun i => inter_subset_left, fun x hx => huU fun j _ => ?_⟩
  · by_cases hi : ∃ j, t j = i
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨y j, hyV j (mem_univ j), by simpa [u', ht.extend_apply] using (hu j).2⟩
    · simpa [u', extend_apply' _ _ _ hi] using hVne i
  · simpa [u', ht.extend_apply] using (hx j (mem_univ j)).2

/-- **Shrinking along all injective tuples.** Nonempty open sets `V i`, indexed by a finite type,
can be shrunk to nonempty open sets `W i ⊆ V i` so that for each of finitely many dense open sets
`U c ⊆ κ c → X`, every box `∏ j, W (t j)` along an injective tuple `t : κ c → I` lies in `U c`. -/
theorem exists_forall_univ_pi_subset {I C : Type*} [Finite I] [Finite C] {κ : C → Type*}
    {V : I → Set X} (hVo : ∀ i, IsOpen (V i)) (hVne : ∀ i, (V i).Nonempty)
    {U : ∀ c, Set (κ c → X)} (hUo : ∀ c, IsOpen (U c)) (hUd : ∀ c, Dense (U c)) :
    ∃ W : I → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, (W i).Nonempty) ∧ (∀ i, W i ⊆ V i) ∧
      ∀ c (t : κ c → I), Injective t → univ.pi (fun j => W (t j)) ⊆ U c := by
  classical
  -- treat the finitely many pairs of a set `U c` and an injective tuple one at a time
  let Q := Σ c, {t : κ c → I // Injective t}
  have : ∀ c, Finite {t : κ c → I // Injective t} := fun c ↦
    Finite.of_equiv (κ c ↪ I) (Equiv.subtypeInjectiveEquivEmbedding (κ c) I).symm
  have : Fintype Q := Fintype.ofFinite Q
  suffices h : ∀ s : Finset Q, ∃ W : I → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, (W i).Nonempty) ∧
      (∀ i, W i ⊆ V i) ∧ ∀ q ∈ s, univ.pi (fun j => W (q.2.val j)) ⊆ U q.1 by
    obtain ⟨W, hWo, hWne, hWV, hW⟩ := h Finset.univ
    exact ⟨W, hWo, hWne, hWV, fun c t ht => hW ⟨c, t, ht⟩ (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨V, hVo, hVne, fun _ => subset_rfl, by simp⟩
  | insert q s _ ih =>
    obtain ⟨W, hWo, hWne, hWV, hW⟩ := ih
    have := Finite.of_injective q.2.val q.2.property
    obtain ⟨W', hW'o, hW'ne, hW'W, hW'⟩ :=
      exists_univ_pi_subset hWo hWne q.2.property (hUo q.1) (hUd q.1)
    refine ⟨W', hW'o, hW'ne, fun i => (hW'W i).trans (hWV i), fun q' hq' => ?_⟩
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · exact hW'
    · exact (pi_mono fun j _ => hW'W _).trans (hW q' hq')

/-- An infinite product of nontrivial spaces is not discrete: every basic open set constrains only
finitely many coordinates, so it contains a point differing from any given one in a free
coordinate. -/
theorem not_discreteTopology_pi {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    [Infinite ι] [∀ i, Nontrivial (Y i)] : ¬DiscreteTopology (∀ i, Y i) := fun _ ↦ by
  classical
  choose x y hxy using fun i ↦ exists_pair_ne (Y i)
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 (isOpen_discrete ({x} : Set (∀ i, Y i))) x rfl
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset I
  have hmem : Function.update x j (y j) ∈ (I : Set ι).pi u := fun i hi ↦ by
    rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    exact (hu i hi).2
  have := congrFun (hsub hmem) j
  simp only [Function.update_self] at this
  exact hxy j this.symm

/-- A map into the product of spaces `Y i` over the points of a set `T` has dense range if, for
every finite subset `J` of `T` and all nonempty open sets `u i ⊆ Y i` for `i ∈ J`, some value of
the map lies in `u i` at every coordinate `i ∈ J`. The sets `u i` for `i ∉ J` are unconstrained. -/
theorem denseRange_pi_subtype_of_forall_finset {ι α : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] {T : Set ι} {f : α → ∀ i : T, Y i}
    (h : ∀ (J : Finset ι), (J : Set ι) ⊆ T → ∀ u : ∀ i, Set (Y i),
      (∀ i ∈ J, IsOpen (u i) ∧ (u i).Nonempty) → ∃ x, ∀ i : T, i.val ∈ J → f x i ∈ u i) :
    DenseRange f := by
  classical
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨g, hg⟩
  -- `U` contains a basic open set, a product of opens `u i` over a finite set `I ⊆ T`.
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.1 hU g hg
  have hI (i : ι) : i ∈ I.map (Embedding.subtype (· ∈ T)) ↔ ∃ h : i ∈ T, ⟨i, h⟩ ∈ I := by simp
  obtain ⟨x, hx⟩ := h (I.map (Embedding.subtype (· ∈ T))) (fun i hi ↦ ((hI i).1 hi).1)
    (fun i ↦ if h : i ∈ T then u ⟨i, h⟩ else univ) fun i hi ↦ by
      obtain ⟨hiT, hiI⟩ := (hI i).1 hi
      simp only [hiT, ↓reduceDIte]
      exact ⟨(hu _ hiI).1, _, (hu _ hiI).2⟩
  refine ⟨f x, hIU fun i hi ↦ ?_, x, rfl⟩
  simpa only [i.property, ↓reduceDIte] using hx i ((hI i).2 ⟨i.property, hi⟩)

/-- For a neighbourhood `U` of a point `x` of an indexed product, there is a finite set `s` of
indices such that `U` contains every point agreeing with `x` on `s`. Unlike
`exists_finset_piecewise_mem_of_mem_nhds`, the finite set does not depend on the point. -/
theorem exists_finset_forall_mem_of_mem_nhds {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] {x : ∀ i, Y i} {U : Set (∀ i, Y i)} (hU : U ∈ 𝓝 x) :
    ∃ s : Finset ι, ∀ y : ∀ i, Y i, (∀ i ∈ s, y i = x i) → y ∈ U := by
  rw [nhds_pi] at hU
  obtain ⟨s, V, hV, hs⟩ := Filter.mem_pi'.1 hU
  exact ⟨s, fun y hy ↦ hs fun i hi ↦ (hy i hi).symm ▸ mem_of_mem_nhds (hV i)⟩

/-- In a product of spaces, every compact set has empty interior if and only if this holds in some
factor or infinitely many factors are noncompact. No nonemptiness hypothesis is needed: an empty
factor makes both sides true. -/
theorem forall_isCompact_interior_eq_empty_pi_iff {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] :
    (∀ K : Set (∀ i, Y i), IsCompact K → interior K = ∅) ↔
      (∃ i, ∀ K : Set (Y i), IsCompact K → interior K = ∅) ∨
        {i | NoncompactSpace (Y i)}.Infinite := by
  classical
  refine ⟨fun h ↦ ?_, fun h K hK ↦ eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_⟩
  · -- Otherwise, the product of compact sets with nonempty interior over the finitely many
    -- noncompact factors is a compact set with nonempty interior.
    by_contra! hne
    obtain ⟨hK, hfin⟩ := hne
    choose L hL hLi using hK
    have hc : IsCompact ({i | NoncompactSpace (Y i)}.pi L) := by
      rw [← univ_pi_ite]
      refine isCompact_univ_pi fun i ↦ ?_
      split_ifs with hi
      · exact hL i
      · have : CompactSpace (Y i) := by_contra fun h ↦ hi (not_compactSpace_iff.1 h)
        exact isCompact_univ
    have := h _ hc
    rw [interior_pi_set hfin, pi_eq_empty_iff] at this
    obtain ⟨i, hi | ⟨-, hi⟩⟩ := this
    · exact (hLi i).ne_empty (interior (L i)).eq_empty_of_isEmpty
    · exact (hLi i).ne_empty hi
  rcases h with ⟨i, hi⟩ | hinf
  · -- The projection of `K` to the factor `i` is compact and contains the projection of the
    -- interior of `K`, which is open.
    have := (isOpenMap_eval i).image_interior_subset K (mem_image_of_mem _ hx)
    rwa [hi _ (hK.image (continuous_apply i))] at this
  · -- A neighbourhood of `x` in `K` leaves free all but finitely many coordinates, so `K` projects
    -- onto some noncompact factor.
    obtain ⟨s, hs⟩ := exists_finset_forall_mem_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)
    obtain ⟨j, hj, hjs⟩ := (hinf.sdiff s.finite_toSet).nonempty
    have : NoncompactSpace (Y j) := hj
    have himage : Function.eval j '' K = univ := eq_univ_of_forall fun y ↦ by
      refine ⟨Function.update x j y, hs _ fun i hi ↦ ?_, Function.update_self ..⟩
      exact Function.update_of_ne (by rintro rfl; exact hjs hi) _ _
    exact noncompact_univ (Y j) (himage ▸ hK.image (continuous_apply j))

/-- In an infinite product of noncompact spaces, such as Baire space `ℕ → ℕ`, every compact set
has empty interior. -/
theorem _root_.IsCompact.interior_eq_empty_pi {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [Infinite ι] [∀ i, NoncompactSpace (Y i)]
    {K : Set (∀ i, Y i)} (hK : IsCompact K) : interior K = ∅ :=
  forall_isCompact_interior_eq_empty_pi_iff.2
    (Or.inr (by simpa only [‹∀ i, NoncompactSpace (Y i)›, ofPred_true] using infinite_univ)) K hK

/-- On a compact product, finitely many basic open cylinders `(Δ x).pi (u x)`, each around its
own point `x`, cover the product. -/
theorem exists_finset_forall_exists_mem_set_pi {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [CompactSpace (∀ i, Y i)] (Δ : (∀ i, Y i) → Finset ι)
    (u : (∀ i, Y i) → ∀ i, Set (Y i)) (hu : ∀ x, ∀ i ∈ Δ x, IsOpen (u x i) ∧ x i ∈ u x i) :
    ∃ F : Finset (∀ i, Y i), ∀ y, ∃ x ∈ F, y ∈ (Δ x : Set ι).pi (u x) := by
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (Δ x : Set ι).pi (u x))
    (fun x ↦ isOpen_set_pi (Δ x).finite_toSet fun i hi ↦ (hu x i hi).1)
    fun x _ ↦ mem_iUnion.2 ⟨x, fun i hi ↦ (hu x i hi).2⟩
  refine ⟨F, fun y ↦ ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hF (mem_univ y))
  exact ⟨x, hx, hy⟩

section Blocks

variable {ι τ : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
  {κ : τ → Type*} {e : ∀ j, κ j → ι}

/-- In a product of spaces, the points that agree with a prescribed family `y j` on at least one of
the finite blocks `Set.range (e j)` form an open set, if the factors in the blocks are discrete. -/
theorem isOpen_setOf_exists_forall_eq [∀ j, Finite (κ j)] [∀ j a, DiscreteTopology (Y (e j a))]
    (y : ∀ j a, Y (e j a)) : IsOpen {x : ∀ i, Y i | ∃ j, ∀ a, x (e j a) = y j a} := by
  simp only [ofPred_exists, ofPred_forall]
  exact isOpen_iUnion fun j ↦ isOpen_iInter_of_finite fun a ↦
    (isOpen_discrete {y j a}).preimage (continuous_apply (e j a))

/-- In a product of spaces, the points that agree with a prescribed family `y j` on at least one of
infinitely many pairwise disjoint blocks `Set.range (e j)` form a dense set, if every enumeration
`e j` is injective: a finite set of indices misses some block. Without injectivity `y j` could
prescribe two values for one coordinate. -/
theorem dense_setOf_exists_forall_eq [Infinite τ] (hinj : ∀ j, Injective (e j))
    (he : Pairwise (Function.onFun Disjoint fun j ↦ range (e j))) (y : ∀ j a, Y (e j a)) :
    Dense {x : ∀ i, Y i | ∃ j, ∀ a, x (e j a) = y j a} := by
  refine fun x ↦ mem_closure_iff_nhds.2 fun U hU ↦ ?_
  obtain ⟨s, hs⟩ := exists_finset_forall_mem_of_mem_nhds hU
  -- Only finitely many of the disjoint blocks meet the finite set `s`.
  obtain ⟨j, hj⟩ : ∃ j, Disjoint (range (e j)) s := by
    by_contra! h
    choose f hf using fun j ↦ not_disjoint_iff.1 (h j)
    have hfi : Injective fun j ↦ (⟨f j, (hf j).2⟩ : s) := fun j k hjk ↦ by
      by_contra hne
      have hfjk : f j = f k := congrArg Subtype.val hjk
      exact disjoint_left.1 (he hne) (hf j).1 (hfjk ▸ (hf k).1 : f j ∈ range (e k))
    exact not_injective_infinite_finite _ hfi
  exact ⟨(hinj j).piExtend (y j) x,
    hs _ fun i hi ↦ (hinj j).piExtend_apply_of_notMem _ _ fun hij ↦ disjoint_left.1 hj hij hi,
    j, (hinj j).piExtend_apply _ _⟩

end Blocks

/-- The finitely supported functions are dense in `ι → M` with the product topology. -/
theorem dense_setOf_support_finite {ι M : Type*} [Zero M] [TopologicalSpace M] :
    Dense {x : ι → M | x.support.Finite} := by
  classical
  intro x
  -- `x` is the limit of its truncations to the finite sets `s`, along `Filter.atTop`.
  refine mem_closure_of_tendsto (f := fun (s : Finset ι) i ↦ if i ∈ s then x i else 0)
    (b := Filter.atTop) (tendsto_pi_nhds.2 fun i ↦ tendsto_nhds_of_eventually_eq ?_)
    (Filter.Eventually.of_forall fun s ↦ s.finite_toSet.subset fun i hi ↦ ?_)
  · filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
    simp [Finset.singleton_subset_iff.1 hs]
  · by_contra h
    simp_all

end TauCeti

/-- An open set of sequences contains, around each of its points, the cylinder over an open set
of the first `k` coordinates for some `k`. -/
theorem IsOpen.exists_isOpen_fin_preimage_subset {S : ℕ → Type*}
    [∀ i, TopologicalSpace (S i)] {G : Set (∀ i, S i)} (hG : IsOpen G)
    {x : ∀ i, S i} (hx : x ∈ G) :
    ∃ k, ∃ V : Set (∀ i : Fin k, S i), IsOpen V ∧ (fun i : Fin k ↦ x i) ∈ V ∧
      (fun y : ∀ i, S i ↦ fun i : Fin k ↦ y i) ⁻¹' V ⊆ G := by
  obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.1 hG x hx
  refine ⟨s.sup id + 1, (({i | (i : ℕ) ∈ s} : Set (Fin (s.sup id + 1))).pi fun i ↦ u i),
    isOpen_set_pi (Set.toFinite _) fun i hi ↦ (hu _ hi).1, fun i hi ↦ (hu _ hi).2,
    fun y hy ↦ hsub fun i hi ↦ ?_⟩
  exact hy ⟨i, Nat.lt_succ_of_le (s.le_sup (f := id) hi)⟩ hi

/-- **Contracting adjacent entries of a continuous tuple is continuous.** For a jointly continuous
binary operation `op`, applying `Fin.contractNth j op` to a continuous tuple-valued function gives a
continuous function. For `j < n` this combines the entries `j` and `j + 1` by `op`, and for `j = n`
it drops the last entry. -/
theorem Continuous.finContractNth {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M] {n : ℕ}
    {f : Y → Fin (n + 1) → M} (hf : Continuous f) {op : M → M → M}
    (hop : Continuous fun p : M × M ↦ op p.1 p.2) (j : Fin (n + 1)) :
    Continuous fun y ↦ Fin.contractNth j op (f y) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Fin.contractNth]
  split_ifs
  · fun_prop
  · exact hop.comp (((continuous_apply _).comp hf).prodMk ((continuous_apply _).comp hf))
  · fun_prop

/-- Extension by zero of dependent functions on a finite set `s` to a finite set `t` is continuous
for the product topologies. -/
@[continuity, fun_prop]
theorem Finset.continuous_extendByZero₂ {ι : Type*} [DecidableEq ι] {π : ι → Type*}
    [∀ i, Zero (π i)] [∀ i, TopologicalSpace (π i)] {s : Finset ι} (t : Finset ι) :
    Continuous (Finset.extendByZero₂ (π := π) (s := s) t) :=
  continuous_pi fun i ↦ by
    by_cases h : i.val ∈ s
    · simpa only [Finset.extendByZero₂_of_mem _ _ h] using continuous_apply (⟨i, h⟩ : s)
    · simpa only [Finset.extendByZero₂_of_notMem _ _ h] using continuous_const
