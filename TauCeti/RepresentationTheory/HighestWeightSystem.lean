/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Algebra.Module.GradedModule.Internal

import Mathlib.LinearAlgebra.Prod

/-!
# Uniqueness of simple highest-weight modules with given commutation relations

Let `M` be a vector space over a division ring, graded by an abelian group `Q`, with operators
`Eᵢ^(n)` and `Fᵢ^(n)` of degrees `n αᵢ` and `-n αᵢ`, where `Eᵢ^(0) = Fᵢ^(0) = 1`. Suppose that
`Eᵢ^(a)` commutes with `Fⱼ^(b)` for `i ≠ j`, that `Eᵢ^(a) Fᵢ^(b)` is a combination of the
`Fᵢ^(b-t) Eᵢ^(a-t)` with prescribed coefficients on each graded piece, that `M` has no proper
nonzero graded subspace stable under the operators, and that a nonzero vector of degree `λ` is
killed by the `Eᵢ^(n)`, `n ≥ 1`. If the `αᵢ` are linearly independent, then `M` with its operators
is determined up to isomorphism by `λ` and the coefficients.

No relation among the `Fᵢ^(n)`, or among the `Eᵢ^(n)`, is needed. The graph of the isomorphism is
the subspace of `M × M'` spanned by the pairs of vectors obtained from the two highest-weight
vectors by the same word in the `Fᵢ^(n)`.

## Main definitions

* `TauCeti.IsHighestWeightSystem`: the hypotheses above.

## Main results

* `TauCeti.IsHighestWeightSystem.existsUnique_linearEquiv`: the uniqueness theorem.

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

/-- Operators `Eᵢ^(n)` and `Fᵢ^(n)` on a graded vector space `M` of degrees `n αᵢ` and `-n αᵢ`, with
`Eᵢ^(0) = Fᵢ^(0) = 1` and the commutation coefficients `c`, making `M` graded-simple with
highest-weight vector `m` of degree `λ`. -/
structure IsHighestWeightSystem (α : ι → Q) (c : ι → Q → ℕ → ℕ → ℕ → k)
    (G : InternalGrading k M Q) (E F : ι → ℕ → M →ₗ[k] M) (lam : Q) (m : M) : Prop where
  /-- `Fᵢ^(0) = 1`. -/
  f_zero (i : ι) (x : M) : F i 0 x = x
  /-- `Eᵢ^(0) = 1`. -/
  e_zero (i : ι) (x : M) : E i 0 x = x
  /-- `Eᵢ^(n)` has degree `n αᵢ`. -/
  isHomogeneous_e (i : ι) (n : ℕ) : LinearMap.IsHomogeneous (E i n) G.piece G.piece (n • α i)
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
private theorem wordWeight_cons_ne_zero {α : ι → Q} (hα : LinearIndependent ℤ α) (p : ι × ℕ+)
    (a : List (ι × ℕ+)) : wordWeight α (p :: a) ≠ 0 := by
  classical
  let deg (a : List (ι × ℕ+)) : ι →₀ ℕ := (a.map fun p => Finsupp.single p.1 (p.2 : ℕ)).sum
  have hcons (p a) : deg (p :: a) = Finsupp.single p.1 (p.2 : ℕ) + deg a := by simp [deg]
  have hdeg (a) : Finsupp.linearCombination ℤ α ((deg a).mapRange (Nat.cast) (by simp)) =
      wordWeight α a := by
    induction a with
    | nil => simp [deg, wordWeight]
    | cons p a ih =>
      rw [hcons, Finsupp.mapRange_add (by simp), map_add, ih, wordWeight_cons]
      simp
  intro h
  rw [← hdeg, ← map_zero (Finsupp.linearCombination ℤ α)] at h
  have h1 := DFunLike.congr_fun (hα h) p.1
  have h2 := p.2.pos
  simp only [Finsupp.mapRange_apply, FunLike.coe_zero, Pi.zero_apply, hcons,
    _root_.add_apply, Finsupp.single_eq_same, Nat.cast_eq_zero] at h1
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
      have h2 := sum_mem (t := range (min n b + 1)) fun t _ => Submodule.smul_mem _
        (c i (lam - wordWeight α a) n b t) (pairSpan_f h h' i (b - t) (ih (n - t)))
      convert h2 using 1
      exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    · rw [h.e_f_of_ne (h.word_mem a) hij, h'.e_f_of_ne (h'.word_mem a) hij]
      exact pairSpan_f h h' j _ (ih n)

/-- The span of pairs is graded. -/
private theorem pairSpan_decompose (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') (μ : Q) {z : M × M'}
    (hz : z ∈ pairSpan F F' m m') :
    ((decompose G.piece z.1 μ : M), (decompose G'.piece z.2 μ : M')) ∈ pairSpan F F' m m' := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, rfl⟩ := hz
    obtain rfl | hμ := eq_or_ne (lam - wordWeight α a) μ
    · rw [decompose_of_mem_same _ (h.word_mem a), decompose_of_mem_same _ (h'.word_mem a)]
      exact word_mem_pairSpan a
    · rw [decompose_of_mem_ne _ (h.word_mem a) hμ, decompose_of_mem_ne _ (h'.word_mem a) hμ]
      exact zero_mem _
  | zero => simp [Prod.mk_zero_zero]
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul r x _ hx => simpa [DirectSum.smul_apply] using Submodule.smul_mem _ r hx

/-- In degree `λ` the span of pairs is the line of `(m, m')`. -/
private theorem pairSpan_top (hα : LinearIndependent ℤ α)
    (h : IsHighestWeightSystem α c G E F lam m) (h' : IsHighestWeightSystem α c G' E' F' lam m')
    {z : M × M'} (hz : z ∈ pairSpan F F' m m') :
    ∃ r : k, (decompose G.piece z.1 lam : M) = r • m ∧
      (decompose G'.piece z.2 lam : M') = r • m' := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, rfl⟩ := hz
    dsimp only
    obtain _ | ⟨p, a⟩ := a
    · refine ⟨1, ?_, ?_⟩
      · rw [one_smul]; exact decompose_of_mem_same G.piece h.mem
      · rw [one_smul]; exact decompose_of_mem_same G'.piece h'.mem
    · have hne : lam - wordWeight α (p :: a) ≠ lam := fun h0 =>
        wordWeight_cons_ne_zero hα p a (sub_eq_self.1 h0)
      exact ⟨0, by rw [zero_smul, decompose_of_mem_ne _ (h.word_mem _) hne],
        by rw [zero_smul, decompose_of_mem_ne _ (h'.word_mem _) hne]⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, h1, h2⟩ := hx
    obtain ⟨r', h1', h2'⟩ := hy
    exact ⟨r + r', by simp [add_smul, h1, h1'], by simp [add_smul, h2, h2']⟩
  | smul s x _ hx =>
    obtain ⟨r, h1, h2⟩ := hx
    exact ⟨s * r, by simp [DirectSum.smul_apply, h1, mul_smul],
      by simp [DirectSum.smul_apply, h2, mul_smul]⟩

/-- The span of pairs is the graph of a function: `(0, y)` lies in it only for `y = 0`. -/
private theorem eq_zero_of_mk_zero_mem_pairSpan (hα : LinearIndependent ℤ α)
    (h : IsHighestWeightSystem α c G E F lam m) (h' : IsHighestWeightSystem α c G' E' F' lam m')
    {y : M'} (hy : (0, y) ∈ pairSpan F F' m m') : y = 0 := by
  suffices h0 : (pairSpan F F' m m').comap (LinearMap.inr k M M') = ⊥ from
    (Submodule.mem_bot k).1 (h0 ▸ hy)
  refine (h'.eq_bot_or_eq_top _ (fun i n y hy => ?_) (fun i n y hy => ?_)
    (fun μ y hy => ?_)).resolve_right fun h0 => ?_
  · simpa using pairSpan_e h h' i n hy
  · simpa using pairSpan_f h h' i n hy
  · simpa using pairSpan_decompose h h' μ hy
  · obtain ⟨r, h1, h2⟩ := pairSpan_top hα h h'
      (h0 ▸ Submodule.mem_top : m' ∈ (pairSpan F F' m m').comap (LinearMap.inr k M M'))
    have hr : r = 0 := by simpa [h.ne_zero] using h1.symm
    rw [hr, zero_smul, LinearMap.inr_apply, decompose_of_mem_same _ h'.mem] at h2
    exact h'.ne_zero h2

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

omit [AddCommGroup Q] [DecidableEq Q] in
private theorem swap_mem_pairSpan {z : M × M'} (hz : z ∈ pairSpan F F' m m') :
    z.swap ∈ pairSpan F' F m' m := by
  rw [← LinearEquiv.prodComm_apply k, ← LinearEquiv.coe_toLinearMap]
  exact map_mem_of_mem_pairSpan _ (fun a => word_mem_pairSpan a) hz

/-- The span of pairs lies in the graph of every map that sends `m` to `m'` and commutes with the
`Fᵢ^(n)`. -/
private theorem apply_fst_eq_snd {e : M →ₗ[k] M'} (he : e m = m')
    (heF : ∀ i n x, e (F i n x) = F' i n (e x)) {z : M × M'} (hz : z ∈ pairSpan F F' m m') :
    e z.1 = z.2 := by
  have h := map_mem_of_mem_pairSpan (S := ⊥)
    (e ∘ₗ LinearMap.fst k M M' - LinearMap.snd k M M') (fun a => ?_) hz
  · simpa [sub_eq_zero] using h
  · suffices h : e (word F m a) = word F' m' a by simp [h]
    induction a with
    | nil => rwa [word_nil, word_nil]
    | cons p a ih => rw [word_cons, word_cons, heF, ih]

/-- **Uniqueness of simple highest-weight modules.** Two graded vector spaces with operators
`Eᵢ^(n)`, `Fᵢ^(n)` that satisfy `IsHighestWeightSystem` for the same degrees `αᵢ`, the same
commutation coefficients and the same highest weight are isomorphic, if the `αᵢ` are linearly
independent. There is exactly one isomorphism compatible with the operators, the gradings and the
highest-weight vectors. -/
theorem existsUnique_linearEquiv (hα : LinearIndependent ℤ α)
    (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') :
    ∃! e : M ≃ₗ[k] M', e m = m' ∧ (∀ i n x, e (E i n x) = E' i n (e x)) ∧
      (∀ i n x, e (F i n x) = F' i n (e x)) ∧ ∀ μ x, x ∈ G.piece μ ↔ e x ∈ G'.piece μ := by
  let P := pairSpan F F' m m'
  have h1 : Function.Bijective (Prod.fst ∘ P.subtype) := by
    refine ⟨(injective_iff_map_eq_zero (LinearMap.fst k M M' ∘ₗ P.subtype)).2 ?_, fun x => ?_⟩
    · rintro ⟨⟨x, y⟩, hz⟩ hx
      obtain rfl : x = 0 := by simpa using hx
      exact Subtype.ext (Prod.ext rfl (eq_zero_of_mk_zero_mem_pairSpan hα h h' hz))
    · obtain ⟨y, hy⟩ := exists_mk_mem_pairSpan h h' x
      exact ⟨⟨_, hy⟩, rfl⟩
  have h2 : Function.Bijective (Prod.snd ∘ P.subtype) := by
    refine ⟨(injective_iff_map_eq_zero (LinearMap.snd k M M' ∘ₗ P.subtype)).2 ?_, fun y => ?_⟩
    · rintro ⟨⟨x, y⟩, hz⟩ hy
      obtain rfl : y = 0 := by simpa using hy
      exact Subtype.ext
        (Prod.ext (eq_zero_of_mk_zero_mem_pairSpan hα h' h (swap_mem_pairSpan hz)) rfl)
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

end IsHighestWeightSystem

end TauCeti
