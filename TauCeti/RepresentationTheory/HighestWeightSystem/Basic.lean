/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.Module.GradedModule.Prod
import TauCeti.Algebra.Module.GradedModule.Quotient

/-!
# Uniqueness of simple highest-weight modules with given commutation relations

Let `M` be a vector space over a division ring, graded by an abelian group `Q`, with operators
`Eᵢ^(n)` and `Fᵢ^(n)`, where `Fᵢ^(n)` has degree `-n αᵢ` and `Eᵢ^(0) = Fᵢ^(0) = 1`. Suppose that
`Eᵢ^(a)` commutes with `Fⱼ^(b)` for `i ≠ j`, that `Eᵢ^(a) Fᵢ^(b)` is a combination of the
`Fᵢ^(b-t) Eᵢ^(a-t)` with prescribed coefficients on each graded piece, that `M` has no proper
nonzero graded subspace stable under the operators, and that a nonzero vector of degree `λ` is
killed by the `Eᵢ^(n)`, `n ≥ 1`. Then `Eᵢ^(n)` has degree `n αᵢ`. If no nontrivial combination of
the `αᵢ` with coefficients in `ℕ` is zero, for instance if the `αᵢ` are linearly independent, then
`M` with its operators is determined up to isomorphism by `λ` and the coefficients.

No relation among the `Fᵢ^(n)`, or among the `Eᵢ^(n)`, is needed. The graph of the isomorphism is
the subspace of `M × M'` spanned by the pairs of vectors obtained from the two highest-weight
vectors by the same word in the `Fᵢ^(n)`.

## Main definitions

* `TauCeti.IsHighestWeightSystem`: the hypotheses above.

## Main results

* `TauCeti.IsHighestWeightSystem.isHomogeneous_e`: `Eᵢ^(n)` has degree `n αᵢ`.
* `TauCeti.IsHighestWeightSystem.existsUnique_linearEquiv`: the uniqueness theorem, when no
  nontrivial combination of the `αᵢ` with coefficients in `ℕ` is zero.
* `TauCeti.IsHighestWeightSystem.existsUnique_linearEquiv_of_linearIndependent`: the case of
  linearly independent `αᵢ`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §20.3. This file
  has the argument for operators; `TauCeti.lieModuleEquivOfIsHighestWeightVector` is the version for
  representations of a Lie algebra.
-/

public section

open Finset DirectSum

namespace TauCeti

variable {ι Q k M M' : Type*} [AddCommGroup Q] [DecidableEq Q] [DivisionRing k] [AddCommGroup M]
  [Module k M] [AddCommGroup M'] [Module k M']

/-- Operators `Eᵢ^(n)` and `Fᵢ^(n)` on a graded vector space `M`, with `Fᵢ^(n)` of degree `-n αᵢ`,
`Eᵢ^(0) = Fᵢ^(0) = 1` and the commutation coefficients `c`, making `M` graded-simple with
highest-weight vector `m` of degree `λ`. It follows that `Eᵢ^(n)` has degree `n αᵢ`
(`IsHighestWeightSystem.isHomogeneous_e`). -/
structure IsHighestWeightSystem (α : ι → Q) (c : ι → Q → ℕ → ℕ → ℕ → k)
    (G : InternalGrading k M Q) (E F : ι → ℕ → M →ₗ[k] M) (lam : Q) (m : M) : Prop where
  /-- `Fᵢ^(0) = 1`. -/
  f_zero (i : ι) (x : M) : F i 0 x = x
  /-- `Eᵢ^(0) = 1`. -/
  e_zero (i : ι) (x : M) : E i 0 x = x
  /-- `Fᵢ^(n)` has degree `-n αᵢ`. -/
  isHomogeneous_f (i : ι) (n : ℕ) : LinearMap.IsHomogeneous (F i n) G.piece G.piece (-(n • α i))
  /-- `Eᵢ^(a)` and `Fⱼ^(b)` commute for `i ≠ j`. -/
  e_f_of_ne {μ : Q} {x : M} (hx : x ∈ G.piece μ) {i j : ι} (hij : i ≠ j) (a b : ℕ) :
    E i a (F j b x) = F j b (E i a x)
  /-- The commutation relation of `Eᵢ^(a)` and `Fᵢ^(b)`. -/
  e_f_self {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i : ι) (a b : ℕ) :
    E i a (F i b x) = ∑ t ∈ range (min a b + 1), c i μ a b t • F i (b - t) (E i (a - t) x)
  /-- `m` has degree `λ`. -/
  mem : m ∈ G.piece lam
  /-- `m` is nonzero. -/
  ne_zero : m ≠ 0
  /-- `m` is killed by the `Eᵢ^(n)`, `n ≥ 1`. -/
  e_add_one_apply_eq_zero (i : ι) (n : ℕ) : E i (n + 1) m = 0
  /-- `M` is graded-simple. -/
  eq_bot_or_eq_top (N : Submodule k M) (hE : ∀ i n, ∀ x ∈ N, E i n x ∈ N)
    (hF : ∀ i n, ∀ x ∈ N, F i n x ∈ N) (hN : SetLike.IsHomogeneous G.piece N) :
    N = ⊥ ∨ N = ⊤

namespace IsHighestWeightSystem

/-- The vector obtained from `m` by a word in the operators `Fᵢ^(n)`, `n ≥ 1`. -/
private def word (F : ι → ℕ → M →ₗ[k] M) (m : M) (a : List (ι × ℕ+)) : M :=
  a.foldr (fun p x => F p.1 p.2 x) m

private theorem word_nil (F : ι → ℕ → M →ₗ[k] M) (m : M) : word F m [] = m := rfl

private theorem word_cons (F : ι → ℕ → M →ₗ[k] M) (m : M) (p : ι × ℕ+) (a : List (ι × ℕ+)) :
    word F m (p :: a) = F p.1 p.2 (word F m a) := rfl

private def wordWeight (α : ι → Q) (a : List (ι × ℕ+)) : Q := (a.map fun p => (p.2 : ℕ) • α p.1).sum

omit [DecidableEq Q] in
private theorem wordWeight_cons (α : ι → Q) (p : ι × ℕ+) (a : List (ι × ℕ+)) :
    wordWeight α (p :: a) = (p.2 : ℕ) • α p.1 + wordWeight α a := by simp [wordWeight]

omit [DecidableEq Q] in
private theorem wordWeight_cons_ne_zero {α : ι → Q}
    (hα : ∀ d : ι →₀ ℕ, Finsupp.linearCombination ℕ α d = 0 → d = 0) (p : ι × ℕ+)
    (a : List (ι × ℕ+)) : wordWeight α (p :: a) ≠ 0 := by
  intro h
  have h1 := hα ((p :: a).map fun p => Finsupp.single p.1 (p.2 : ℕ)).sum (by
    rw [← h, wordWeight, map_list_sum, List.map_map]
    simp [Function.comp_def])
  have h2 := DFunLike.congr_fun h1 p.1
  have h3 := p.2.pos
  simp only [List.map_cons, List.sum_cons, _root_.add_apply, Finsupp.single_eq_same,
    FunLike.coe_zero, Pi.zero_apply] at h2
  omega

variable {α : ι → Q} {c : ι → Q → ℕ → ℕ → ℕ → k} {G : InternalGrading k M Q}
  {G' : InternalGrading k M' Q} {E F : ι → ℕ → M →ₗ[k] M} {E' F' : ι → ℕ → M' →ₗ[k] M'} {lam : Q}
  {m : M} {m' : M'}

private theorem word_mem (h : IsHighestWeightSystem α c G E F lam m) (a : List (ι × ℕ+)) :
    word F m a ∈ G.piece (lam - wordWeight α a) := by
  induction a with
  | nil => simpa [word_nil, wordWeight] using h.mem
  | cons p a ih =>
    rw [word_cons, wordWeight_cons, add_comm, ← sub_sub, sub_eq_add_neg _ (_ • _)]
    exact (h.isHomogeneous_f _ _).map_mem ih

/-- The span of the pairs of vectors given by the same word. -/
private def pairSpan (F : ι → ℕ → M →ₗ[k] M) (F' : ι → ℕ → M' →ₗ[k] M') (m : M) (m' : M') :
    Submodule k (M × M') :=
  Submodule.span k (Set.range fun a => (word F m a, word F' m' a))

omit [AddCommGroup Q] [DecidableEq Q] in
private theorem word_mem_pairSpan (a : List (ι × ℕ+)) :
    (word F m a, word F' m' a) ∈ pairSpan F F' m m' := Submodule.subset_span ⟨a, rfl⟩

omit [AddCommGroup Q] [DecidableEq Q] in
/-- A linear map sends the span of pairs into a subspace if it does so for the pairs. -/
private theorem map_mem_of_mem_pairSpan {P : Type*} [AddCommGroup P] [Module k P]
    (g : M × M' →ₗ[k] P) {S : Submodule k P} (hg : ∀ a, g (word F m a, word F' m' a) ∈ S)
    {z : M × M'} (hz : z ∈ pairSpan F F' m m') : g z ∈ S :=
  (Submodule.span_le (p := S.comap g)).2 (Set.range_subset_iff.2 hg) hz

private theorem pairSpan_f (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') (i : ι) (n : ℕ) {z : M × M'}
    (hz : z ∈ pairSpan F F' m m') : (F i n z.1, F' i n z.2) ∈ pairSpan F F' m m' := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · rwa [h.f_zero, h'.f_zero]
  rw [← LinearMap.prodMap_apply]
  refine map_mem_of_mem_pairSpan _ (fun a => ?_) hz
  simpa [word_cons] using word_mem_pairSpan (F := F) (F' := F') (m := m) (m' := m')
    ((i, ⟨n, hn⟩) :: a)

private theorem pairSpan_e (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') (i : ι) (n : ℕ) {z : M × M'}
    (hz : z ∈ pairSpan F F' m m') : (E i n z.1, E' i n z.2) ∈ pairSpan F F' m m' := by
  rw [← LinearMap.prodMap_apply]
  refine map_mem_of_mem_pairSpan _ (fun a => ?_) hz
  rw [LinearMap.prodMap_apply]
  induction a generalizing n with
  | nil =>
    rw [word_nil, word_nil]
    obtain _ | n := n
    · rw [h.e_zero, h'.e_zero]
      exact word_mem_pairSpan []
    · rw [h.e_add_one_apply_eq_zero, h'.e_add_one_apply_eq_zero]
      exact zero_mem _
  | cons p a ih =>
    obtain ⟨j, b⟩ := p
    rw [word_cons, word_cons]
    obtain rfl | hij := eq_or_ne i j
    · rw [h.e_f_self (h.word_mem a), h'.e_f_self (h'.word_mem a)]
      rw [prod_mk_sum]
      exact sum_mem fun t _ => Submodule.smul_mem _ _ (pairSpan_f h h' i (b - t) (ih (n - t)))
    · rw [h.e_f_of_ne (h.word_mem a) hij, h'.e_f_of_ne (h'.word_mem a) hij]
      exact pairSpan_f h h' j _ (ih n)

/-- The span of pairs is graded. -/
private theorem pairSpan_decompose (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') (μ : Q) {z : M × M'}
    (hz : z ∈ pairSpan F F' m m') :
    ((decompose G.piece z.1 μ : M), (decompose G'.piece z.2 μ : M')) ∈ pairSpan F F' m m' := by
  have hN := (InternalGrading.isHomogeneous_ofDecomposition_piece_iff _ _).1
    (InternalGrading.isHomogeneous_span
      (.ofDecomposition fun μ => (G.piece μ).prod (G'.piece μ))
      (Set.range fun a => (word F m a, word F' m' a)) (by
        rintro _ ⟨a, rfl⟩
        refine ⟨lam - wordWeight α a, ?_⟩
        rw [InternalGrading.ofDecomposition_piece]
        exact ⟨h.word_mem a, h'.word_mem a⟩))
  rw [← coe_decompose_prod G.piece G'.piece z μ]
  exact hN μ hz

/-- In degree `λ` the span of pairs is the line of `(m, m')`. -/
private theorem pairSpan_top (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m')
    (hα : ∀ d : ι →₀ ℕ, Finsupp.linearCombination ℕ α d = 0 → d = 0) {z : M × M'}
    (hz : z ∈ pairSpan F F' m m') :
    ((decompose G.piece z.1 lam : M), (decompose G'.piece z.2 lam : M')) ∈
      Submodule.span k {(m, m')} := by
  rw [← homogeneousComponent_apply, ← homogeneousComponent_apply, ← LinearMap.prodMap_apply]
  refine map_mem_of_mem_pairSpan _ (fun a => ?_) hz
  rw [LinearMap.prodMap_apply, homogeneousComponent_apply, homogeneousComponent_apply]
  obtain _ | ⟨p, a⟩ := a
  · rw [word_nil, word_nil, decompose_of_mem_same _ h.mem, decompose_of_mem_same _ h'.mem]
    exact Submodule.mem_span_singleton_self _
  · have hne : lam - wordWeight α (p :: a) ≠ lam := fun h0 =>
      wordWeight_cons_ne_zero hα p a (sub_eq_self.1 h0)
    rw [decompose_of_mem_ne _ (h.word_mem _) hne, decompose_of_mem_ne _ (h'.word_mem _) hne]
    exact zero_mem _

/-- The span of pairs is the graph of a function: `(0, y)` lies in it only for `y = 0`. -/
private theorem eq_zero_of_mk_zero_mem_pairSpan (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m')
    (hα : ∀ d : ι →₀ ℕ, Finsupp.linearCombination ℕ α d = 0 → d = 0)
    {y : M'} (hy : (0, y) ∈ pairSpan F F' m m') : y = 0 := by
  suffices h0 : (pairSpan F F' m m').comap (LinearMap.inr k M M') = ⊥ from
    (Submodule.mem_bot k).1 (h0 ▸ hy)
  refine (h'.eq_bot_or_eq_top _ (fun i n y hy => ?_) (fun i n y hy => ?_)
    (fun μ y hy => ?_)).resolve_right fun h0 => ?_
  · simpa using pairSpan_e h h' i n hy
  · simpa using pairSpan_f h h' i n hy
  · simpa using pairSpan_decompose h h' μ hy
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (pairSpan_top h h' hα
      (h0 ▸ Submodule.mem_top : m' ∈ (pairSpan F F' m m').comap (LinearMap.inr k M M')))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hr
    have hr : r = 0 := by simpa [h.ne_zero] using h1
    rw [LinearMap.inr_apply, decompose_of_mem_same _ h'.mem, hr, zero_smul] at h2
    exact h'.ne_zero h2.symm

/-- Every vector of `M` is the first component of an element of the span of pairs. -/
private theorem exists_mk_mem_pairSpan (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') (x : M) :
    ∃ y, (x, y) ∈ pairSpan F F' m m' := by
  suffices h0 : (pairSpan F F' m m').map (LinearMap.fst k M M') = ⊤ by
    obtain ⟨⟨_, y⟩, hz, rfl⟩ := h0 ▸ Submodule.mem_top (x := x)
    exact ⟨y, hz⟩
  have hm : (m, m') ∈ pairSpan F F' m m' := word_mem_pairSpan []
  refine (h.eq_bot_or_eq_top _ ?_ ?_ ?_).resolve_left fun h0 => h.ne_zero ?_
  · rintro i n _ ⟨z, hz, rfl⟩
    exact ⟨_, pairSpan_e h h' i n hz, rfl⟩
  · rintro i n _ ⟨z, hz, rfl⟩
    exact ⟨_, pairSpan_f h h' i n hz, rfl⟩
  · rintro μ _ ⟨z, hz, rfl⟩
    exact ⟨_, pairSpan_decompose h h' μ hz, rfl⟩
  · exact (Submodule.mem_bot k).1 (h0 ▸ ⟨_, hm, rfl⟩)

private theorem e_word_mem (h : IsHighestWeightSystem α c G E F lam m) (i : ι)
    (a : List (ι × ℕ+)) (n : ℕ) :
    E i n (word F m a) ∈ G.piece (lam - wordWeight α a + n • α i) := by
  induction a generalizing n with
  | nil =>
    obtain _ | n := n
    · simpa [word_nil, wordWeight, h.e_zero] using h.mem
    · rw [word_nil, h.e_add_one_apply_eq_zero]
      exact zero_mem _
  | cons p a ih =>
    obtain ⟨j, b⟩ := p
    rw [word_cons, wordWeight_cons]
    dsimp only
    generalize (b : ℕ) = b
    obtain rfl | hij := eq_or_ne i j
    · rw [h.e_f_self (h.word_mem a)]
      refine sum_mem fun t ht => Submodule.smul_mem _ _ ?_
      rw [mem_range, Nat.lt_succ_iff, le_min_iff] at ht
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht.1
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ht.2
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
      convert (h.isHomogeneous_f i b).map_mem (ih n) using 2
      rw [add_smul, add_smul]
      abel
    · rw [h.e_f_of_ne (h.word_mem a) hij]
      convert (h.isHomogeneous_f j b).map_mem (ih n) using 2
      abel

/-- In a highest-weight system `Eᵢ^(n)` has degree `n αᵢ`. This needs no assumption on the `αᵢ`:
the vectors obtained from `m` by words in the `Fᵢ^(n)` span `M`, and on them the degree is given by
the commutation relations. -/
theorem isHomogeneous_e (h : IsHighestWeightSystem α c G E F lam m) (i : ι) (n : ℕ) :
    LinearMap.IsHomogeneous (E i n) G.piece G.piece (n • α i) :=
  LinearMap.isHomogeneous_def.2 fun μ x hx => by
    obtain ⟨y, hy⟩ := exists_mk_mem_pairSpan h h x
    rw [← homogeneousComponent_apply_of_mem _ hx]
    refine map_mem_of_mem_pairSpan (E i n ∘ₗ homogeneousComponent G.piece μ ∘ₗ LinearMap.fst k M M)
      (fun a => ?_) hy
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      homogeneousComponent_apply]
    obtain rfl | hμ := eq_or_ne (lam - wordWeight α a) μ
    · rw [decompose_of_mem_same _ (h.word_mem a)]
      exact h.e_word_mem i a n
    · rw [decompose_of_mem_ne _ (h.word_mem a) hμ, map_zero]
      exact zero_mem _

omit [AddCommGroup Q] [DecidableEq Q] in
private theorem swap_mem_pairSpan {z : M × M'} (hz : z ∈ pairSpan F F' m m') :
    z.swap ∈ pairSpan F' F m' m := by
  rw [← LinearEquiv.prodComm_apply k, ← LinearEquiv.coe_toLinearMap]
  exact map_mem_of_mem_pairSpan _ (fun a => word_mem_pairSpan a) hz

/-- The span of pairs lies in the graph of every linear map that sends `m` to `m'` and commutes with
the `Fᵢ^(n)`. -/
private theorem apply_fst_eq_snd {e : M →ₗ[k] M'} (he : e m = m')
    (heF : ∀ i n x, e (F i n x) = F' i n (e x)) {z : M × M'} (hz : z ∈ pairSpan F F' m m') :
    e z.1 = z.2 := by
  refine LinearMap.eqOn_span (f := e ∘ₗ LinearMap.fst k M M') (g := LinearMap.snd k M M') ?_ hz
  rintro _ ⟨a, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, word, ← he]
  exact (List.foldr_hom e fun p x => (heF p.1 p.2 x).symm).symm

/-- **Uniqueness of simple highest-weight modules.** Two graded vector spaces with operators
`Eᵢ^(n)`, `Fᵢ^(n)` that satisfy `IsHighestWeightSystem` for the same degrees `αᵢ`, the same
commutation coefficients and the same highest weight are isomorphic, if no nontrivial combination of
the `αᵢ` with coefficients in `ℕ` is zero. There is exactly one isomorphism compatible with the
operators, the gradings and the highest-weight vectors. -/
theorem existsUnique_linearEquiv (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m')
    (hα : ∀ d : ι →₀ ℕ, Finsupp.linearCombination ℕ α d = 0 → d = 0) :
    ∃! e : M ≃ₗ[k] M', e m = m' ∧ (∀ i n x, e (E i n x) = E' i n (e x)) ∧
      (∀ i n x, e (F i n x) = F' i n (e x)) ∧ ∀ μ x, x ∈ G.piece μ ↔ e x ∈ G'.piece μ := by
  let P := pairSpan F F' m m'
  have h1 : Function.Bijective (Prod.fst ∘ P.subtype) := by
    refine ⟨(injective_iff_map_eq_zero (LinearMap.fst k M M' ∘ₗ P.subtype)).2 ?_, fun x => ?_⟩
    · rintro ⟨⟨x, y⟩, hz⟩ hx
      obtain rfl : x = 0 := by simpa using hx
      exact Subtype.ext (Prod.ext rfl (eq_zero_of_mk_zero_mem_pairSpan h h' hα hz))
    · obtain ⟨y, hy⟩ := exists_mk_mem_pairSpan h h' x
      exact ⟨⟨_, hy⟩, rfl⟩
  have h2 : Function.Bijective (Prod.snd ∘ P.subtype) := by
    refine ⟨(injective_iff_map_eq_zero (LinearMap.snd k M M' ∘ₗ P.subtype)).2 ?_, fun y => ?_⟩
    · rintro ⟨⟨x, y⟩, hz⟩ hy
      obtain rfl : y = 0 := by simpa using hy
      exact Subtype.ext
        (Prod.ext (eq_zero_of_mk_zero_mem_pairSpan h' h hα (swap_mem_pairSpan hz)) rfl)
    · obtain ⟨x, hx⟩ := exists_mk_mem_pairSpan h' h y
      exact ⟨⟨_, swap_mem_pairSpan hx⟩, rfl⟩
  obtain ⟨e, he⟩ := Submodule.exists_equiv_eq_graph h1 h2
  have heP (x : M) : (x, e x) ∈ P := by
    rw [he]
    exact (LinearMap.mem_graph_iff _ _).2 rfl
  have heq {x : M} {y : M'} (hz : (x, y) ∈ P) : e x = y := by
    rw [he] at hz
    exact ((LinearMap.mem_graph_iff _ _).1 hz).symm
  have hdec (μ : Q) (x : M) : e (decompose G.piece x μ) = decompose G'.piece (e x) μ :=
    heq (pairSpan_decompose h h' μ (heP x))
  have hhom : LinearMap.IsHomogeneous e.toLinearMap G.piece G'.piece 0 :=
    LinearMap.isHomogeneous_def.2 fun μ x hx => by
      rw [add_zero, LinearEquiv.coe_toLinearMap, ← decompose_of_mem_same _ hx, hdec]
      exact (decompose G'.piece (e x) μ).property
  exact ⟨e, ⟨heq (word_mem_pairSpan []), fun i n x => heq (pairSpan_e h h' i n (heP x)),
    fun i n x => heq (pairSpan_f h h' i n (heP x)),
    fun μ x => (hhom.linearEquiv_mem_piece_iff μ x).symm⟩,
    fun e' he' => LinearEquiv.ext fun x =>
      apply_fst_eq_snd (e := e'.toLinearMap) he'.1 he'.2.2.1 (heP x)⟩

/-- Uniqueness of simple highest-weight modules for linearly independent `αᵢ`, for instance simple
roots. -/
theorem existsUnique_linearEquiv_of_linearIndependent (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') (hα : LinearIndependent ℤ α) :
    ∃! e : M ≃ₗ[k] M', e m = m' ∧ (∀ i n x, e (E i n x) = E' i n (e x)) ∧
      (∀ i n x, e (F i n x) = F' i n (e x)) ∧ ∀ μ x, x ∈ G.piece μ ↔ e x ∈ G'.piece μ :=
  h.existsUnique_linearEquiv h' fun _ hd =>
    hα.restrict_scalars' ℕ (hd.trans (map_zero (Finsupp.linearCombination ℕ α)).symm)

end IsHighestWeightSystem

end TauCeti
