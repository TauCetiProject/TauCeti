/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Metrizable.Basic
public import TauCeti.GroupTheory.FreeGroup.InfiniteReducedWord
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# The topology on infinite reduced words

The infinite reduced words in the generators of a free group carry the topology of pointwise
convergence of letters. This space is metrizable, and it is compact for finitely many generators.
The free group acts on it by homeomorphisms.

The set `α` of generators does not come with a topology. The embedding into the space of sequences
of letters is stated for the discrete topology on `α`.

## Main declarations

* `TauCeti.FreeGroup.InfiniteReducedWord.isEmbedding_coe`: the topology is induced by the product
  topology on sequences of letters. The image is closed
  (`TauCeti.FreeGroup.InfiniteReducedWord.isClosedEmbedding_coe`).
* `TauCeti.FreeGroup.InfiniteReducedWord.continuous_apply`: each letter depends continuously on the
  word.
* `TauCeti.FreeGroup.InfiniteReducedWord.tendsto_nhds_iff`: a family of words converges exactly when
  each letter is eventually constant, with the value given by the limit.
* `TauCeti.FreeGroup.InfiniteReducedWord.exists_forall_eventually_getElem?_toWord_eq`: a family of
  elements of the free group whose reduced words eventually have, for each `k`, a `k`-th letter that
  does not change defines an infinite reduced word.
* `TauCeti.FreeGroup.InfiniteReducedWord.isClopen_setOf_apply_eq`,
  `TauCeti.FreeGroup.InfiniteReducedWord.finite_image_apply_of_isCompact`: the words with a given
  `n`-th letter form an open and closed set, and only finitely many letters occur in the `n`-th
  place in a compact set.
-/

public section

open Filter FreeGroup Function Set TopologicalSpace Topology

namespace TauCeti.FreeGroup.InfiniteReducedWord

variable {α : Type*}

/-- The topology of pointwise convergence on infinite reduced words: the topology induced by the
product topology on sequences of letters, where the set of letters is discrete. -/
instance : TopologicalSpace (InfiniteReducedWord α) :=
  .induced (⇑) (@Pi.topologicalSpace ℕ (fun _ ↦ α × Bool) fun _ ↦ ⊥)

section Discrete

variable [TopologicalSpace α] [DiscreteTopology α]

/-- Infinite reduced words form a subspace of the space of sequences of letters. -/
theorem isEmbedding_coe : IsEmbedding ((⇑) : InfiniteReducedWord α → ℕ → α × Bool) := by
  refine ⟨⟨?_⟩, DFunLike.coe_injective⟩
  -- The topology is defined as the one induced from the discrete topology on the set of letters.
  rw [DiscreteTopology.eq_bot (X := α × Bool)]
  rfl

/-- Infinite reduced words form a closed subspace of the space of sequences of letters. -/
theorem isClosedEmbedding_coe : IsClosedEmbedding ((⇑) : InfiniteReducedWord α → ℕ → α × Bool) := by
  refine ⟨isEmbedding_coe, ?_⟩
  have : range ((⇑) : InfiniteReducedWord α → ℕ → α × Bool) =
      ⋂ n, {f | (f n).1 = (f (n + 1)).1 → (f n).2 = (f (n + 1)).2} := by
    ext f
    exact ⟨by rintro ⟨ξ, rfl⟩; exact mem_iInter.2 ξ.snd_eq_of_fst_eq,
      fun hf ↦ ⟨ofSeq f (mem_iInter.1 hf), coe_ofSeq f _⟩⟩
  rw [this]
  refine isClosed_iInter fun n ↦ ?_
  exact (isClosed_discrete {x : (α × Bool) × (α × Bool) | x.1.1 = x.2.1 → x.1.2 = x.2.2}).preimage
    (f := fun f : ℕ → α × Bool ↦ (f n, f (n + 1))) (by fun_prop)

end Discrete

/-- A family of infinite reduced words converges exactly when each letter is eventually constant,
with the value given by the limit. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → InfiniteReducedWord α}
    {ξ : InfiniteReducedWord α} : Tendsto f l (𝓝 ξ) ↔ ∀ n, ∀ᶠ i in l, f i n = ξ n := by
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  simp only [isEmbedding_coe.tendsto_nhds_iff, tendsto_pi_nhds, nhds_discrete, tendsto_pure,
    comp_apply]

/-- If, for each `k`, the reduced words of a family of elements of the free group eventually have a
`k`-th letter that does not change, these letters form an infinite reduced word. -/
theorem exists_forall_eventually_getElem?_toWord_eq [DecidableEq α] {ι : Type*} {l : Filter ι}
    {w : ι → FreeGroup α} (h : ∀ k : ℕ, ∃ x, ∀ᶠ i in l, (w i).toWord[k]? = some x) :
    ∃ ξ : InfiniteReducedWord α, ∀ k : ℕ, ∀ᶠ i in l, (w i).toWord[k]? = some (ξ k) := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨const (h 0).choose, by simp⟩
  choose f hf using h
  refine ⟨ofSeq f fun n ↦ ?_, by simpa using hf⟩
  obtain ⟨i, h₀, h₁⟩ := ((hf n).and (hf (n + 1))).exists
  obtain ⟨_, h₀⟩ := List.getElem?_eq_some_iff.1 h₀
  obtain ⟨hn, h₁⟩ := List.getElem?_eq_some_iff.1 h₁
  simpa only [h₀, h₁] using List.isChain_iff_getElem.1 (isReduced_toWord (x := w i)) n hn

/-- For each `n`, points close to `ξ` have the same `n`-th letter as `ξ`. -/
theorem eventually_apply_eq (ξ : InfiniteReducedWord α) (n : ℕ) : ∀ᶠ η in 𝓝 ξ, η n = ξ n :=
  tendsto_nhds_iff.1 tendsto_id n

/-- The `n`-th letter of an infinite reduced word depends continuously on the word, for every
topology on the set of generators. -/
protected theorem continuous_apply [TopologicalSpace α] (n : ℕ) :
    Continuous fun ξ : InfiniteReducedWord α ↦ ξ n :=
  continuous_iff_continuousAt.2 fun ξ ↦
    tendsto_const_nhds.congr' ((ξ.eventually_apply_eq n).mono fun _ h ↦ h.symm)

/-- The infinite reduced words with a given `n`-th letter form an open and closed set. -/
theorem isClopen_setOf_apply_eq (n : ℕ) (x : α × Bool) :
    IsClopen {ξ : InfiniteReducedWord α | ξ n = x} :=
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  (isClopen_discrete {x}).preimage (InfiniteReducedWord.continuous_apply n)

/-- Only finitely many letters occur in the `n`-th place in a compact set of infinite reduced
words. -/
theorem finite_image_apply_of_isCompact {K : Set (InfiniteReducedWord α)} (hK : IsCompact K)
    (n : ℕ) : ((fun ξ : InfiniteReducedWord α ↦ ξ n) '' K).Finite :=
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  (hK.image (InfiniteReducedWord.continuous_apply n)).finite_of_discrete

instance : MetrizableSpace (InfiniteReducedWord α) :=
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  -- Mathlib has metrizability of countable products only through complete metrizability.
  isEmbedding_coe.metrizableSpace

instance [Finite α] : CompactSpace (InfiniteReducedWord α) :=
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  isClosedEmbedding_coe.compactSpace

/-- The free group acts on infinite reduced words by homeomorphisms. -/
instance : ContinuousConstSMul (FreeGroup α) (InfiniteReducedWord α) := by
  have key (x : α × Bool) : Continuous fun ξ : InfiniteReducedWord α ↦ mk [x] • ξ := by
    refine continuous_iff_continuousAt.2 fun ξ ↦ tendsto_nhds_iff.2 fun n ↦ ?_
    by_cases h : ξ 0 = (x.1, !x.2)
    · filter_upwards [ξ.eventually_apply_eq 0, ξ.eventually_apply_eq (n + 1)] with η h0 hn
      rw [mk_singleton_smul_eq_drop h, mk_singleton_smul_eq_drop (h0.trans h), drop_apply,
        drop_apply, hn]
    · cases n with
      | zero =>
        filter_upwards [ξ.eventually_apply_eq 0] with η h0
        rw [mk_singleton_smul_apply_zero h, mk_singleton_smul_apply_zero (h0 ▸ h)]
      | succ n =>
        filter_upwards [ξ.eventually_apply_eq 0, ξ.eventually_apply_eq n] with η h0 hn
        rw [mk_singleton_smul_apply_succ h, mk_singleton_smul_apply_succ (h0 ▸ h), hn]
  refine ⟨fun g ↦ ?_⟩
  induction g using FreeGroup.induction_on with
  | one => simpa using continuous_id'
  | of a => simpa only [mk_eq_of] using key (a, true)
  | inv_of a _ => simpa only [mk_eq_inv_of] using key (a, false)
  | mul g h hg hh => simpa [mul_smul, comp_def] using hg.comp hh

end TauCeti.FreeGroup.InfiniteReducedWord
