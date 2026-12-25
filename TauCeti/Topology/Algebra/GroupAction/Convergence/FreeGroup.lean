/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.InfiniteReducedWord
public import TauCeti.Topology.Algebra.GroupAction.Convergence.GeometricallyFinite
import Mathlib.Data.Set.Finite.List
import TauCeti.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sequences

/-!
# The free group acting on its boundary

The boundary of a free group is the space of infinite reduced words, with the topology of pointwise
convergence of letters. For finitely many generators it is compact and metrizable. This file shows
that a free group with finitely many, but at least two, generators acts on it by a geometrically
finite convergence action, all of whose points are conical.

If an infinite reduced word starts with the letters `x₀, x₁, …`, then multiplication by the inverse
of `x₀ ⋯ xₙ₋₁` deletes the first `n` letters, and turns every other infinite reduced word into one
that starts with `xₙ₋₁⁻¹, xₙ₋₂⁻¹, …`, up to a bounded number of letters. The two words then have
different first letters, because `xₙ` is not the inverse of `xₙ₋₁`.

## Main declarations

* `FreeGroup.InfiniteReducedWord.tendsto_nhds_iff`: the topology on infinite reduced words.
* `FreeGroup.InfiniteReducedWord.isConvergenceAction`: the action is a convergence action.
* `FreeGroup.InfiniteReducedWord.isConicalPoint`: every infinite reduced word is a conical point.
* `FreeGroup.InfiniteReducedWord.isGeometricallyFiniteAction`: the action is geometrically finite.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory* (2018), §11.15.
* P.-L. Blayac and G. Viaggi, *Divisible convex sets with properly embedded cones*,
  Publ. Math. IHÉS 141 (2025), Remark 6.8.
-/

public section

open Filter Function Set TauCeti TopologicalSpace Topology

namespace FreeGroup.InfiniteReducedWord

variable {α : Type*}

/-- The topology of pointwise convergence on infinite reduced words: the topology induced by the
product topology on sequences of letters, where the set of letters is discrete. -/
instance : TopologicalSpace (InfiniteReducedWord α) :=
  .induced (⇑) (@Pi.topologicalSpace ℕ (fun _ ↦ α × Bool) fun _ ↦ ⊥)

/-- A family of infinite reduced words converges exactly when each letter is eventually constant,
with the value given by the limit. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → InfiniteReducedWord α}
    {ξ : InfiniteReducedWord α} : Tendsto f l (𝓝 ξ) ↔ ∀ n, ∀ᶠ i in l, f i n = ξ n := by
  let : TopologicalSpace (α × Bool) := ⊥
  have : DiscreteTopology (α × Bool) := ⟨rfl⟩
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  simp only [nhds_discrete, tendsto_pure, comp_apply]

/-- For each `n`, points close to `ξ` have the same `n`-th letter as `ξ`. -/
theorem eventually_apply_eq (ξ : InfiniteReducedWord α) (n : ℕ) : ∀ᶠ η in 𝓝 ξ, η n = ξ n :=
  tendsto_nhds_iff.1 tendsto_id n

instance : MetrizableSpace (InfiniteReducedWord α) := by
  -- Countable products of countably generated uniformities are countably generated.
  let : UniformSpace (α × Bool) := ⊥
  have : DiscreteTopology (α × Bool) := ⟨rfl⟩
  have : (uniformity (α × Bool)).IsCountablyGenerated := isCountablyGenerated_principal _
  have : MetrizableSpace (ℕ → α × Bool) := UniformSpace.metrizableSpace
  have h : IsEmbedding ((⇑) : InfiniteReducedWord α → ℕ → α × Bool) :=
    ⟨⟨rfl⟩, DFunLike.coe_injective⟩
  exact h.metrizableSpace

instance [Finite α] : CompactSpace (InfiniteReducedWord α) := by
  let : TopologicalSpace (α × Bool) := ⊥
  have : DiscreteTopology (α × Bool) := ⟨rfl⟩
  have h : IsClosedEmbedding ((⇑) : InfiniteReducedWord α → ℕ → α × Bool) := by
    refine ⟨⟨⟨rfl⟩, DFunLike.coe_injective⟩, ?_⟩
    have : range ((⇑) : InfiniteReducedWord α → ℕ → α × Bool) =
        ⋂ n, {f | (f n).1 = (f (n + 1)).1 → (f n).2 = (f (n + 1)).2} := by
      ext f
      exact ⟨by rintro ⟨ξ, rfl⟩; exact mem_iInter.2 ξ.snd_eq_of_fst_eq,
        fun hf ↦ ⟨ofSeq f (mem_iInter.1 hf), coe_ofSeq f _⟩⟩
    rw [this]
    refine isClosed_iInter fun n ↦ ?_
    exact (isClosed_discrete {x : (α × Bool) × (α × Bool) | x.1.1 = x.2.1 → x.1.2 = x.2.2}).preimage
      (f := fun f : ℕ → α × Bool ↦ (f n, f (n + 1))) (by fun_prop)
  exact h.compactSpace

/-- The free group acts on infinite reduced words by homeomorphisms. -/
instance : ContinuousConstSMul (FreeGroup α) (InfiniteReducedWord α) := by
  have key (x : α × Bool) : Continuous fun ξ : InfiniteReducedWord α ↦ mk [x] • ξ := by
    refine continuous_iff_continuousAt.2 fun ξ ↦ tendsto_nhds_iff.2 fun n ↦ ?_
    by_cases h : ξ 0 = (x.1, !x.2)
    · filter_upwards [ξ.eventually_apply_eq 0, ξ.eventually_apply_eq (n + 1)] with η h0 hn
      rw [mk_singleton_smul_of_eq h, mk_singleton_smul_of_eq (h0.trans h), drop_apply, drop_apply,
        hn]
    · cases n with
      | zero =>
        filter_upwards [ξ.eventually_apply_eq 0] with η h0
        rw [mk_singleton_smul_apply_zero h, mk_singleton_smul_apply_zero (h0 ▸ h)]
      | succ n =>
        filter_upwards [ξ.eventually_apply_eq 0, ξ.eventually_apply_eq n] with η h0 hn
        rw [mk_singleton_smul_apply_succ h, mk_singleton_smul_apply_succ (h0 ▸ h), hn]
  refine ⟨fun g ↦ ?_⟩
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  induction w with
  | nil => simpa [← one_eq_mk] using continuous_id'
  | cons x w ih =>
    refine ((key x).comp ih).congr fun ξ ↦ ?_
    simp [← mul_smul]

/-- The members of the triples in a compact set of distinct triples are told apart by a bounded
number of letters. -/
private theorem exists_forall_exists_apply_ne {K : Set (Fin 3 → InfiniteReducedWord α)}
    (hK : IsCompact K) (hKi : ∀ t ∈ K, Injective t) :
    ∃ m, ∀ t ∈ K, ∀ i j, i ≠ j → ∃ n < m, t i n ≠ t j n := by
  let U (m : ℕ) : Set (Fin 3 → InfiniteReducedWord α) :=
    {t | ∀ i j, i ≠ j → ∃ n < m, t i n ≠ t j n}
  have hU : Monotone U := fun m m' hm t ht i j hij ↦
    (ht i j hij).imp fun n hn ↦ ⟨hn.1.trans_le hm, hn.2⟩
  have hUo (m : ℕ) : IsOpen (U m) := by
    refine isOpen_iff_mem_nhds.2 fun t ht ↦ ?_
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ eventually_imp_distrib_left.2
      fun hij ↦ ?_
    obtain ⟨n, hn, hne⟩ := ht i j hij
    filter_upwards [((continuous_apply i).tendsto t).eventually ((t i).eventually_apply_eq n),
      ((continuous_apply j).tendsto t).eventually ((t j).eventually_apply_eq n)] with s hi hj
    exact ⟨n, hn, by rwa [hi, hj]⟩
  refine hK.elim_directed_cover U hUo (fun t ht ↦ mem_iUnion.2 ?_) hU.directed_le
  have hex (i j : Fin 3) : ∃ m, i ≠ j → t i m ≠ t j m := by
    by_cases hij : i = j
    · exact ⟨0, fun h ↦ absurd hij h⟩
    · exact (DFunLike.ne_iff.1 ((hKi t ht).ne hij)).imp fun _ h _ ↦ h
  choose m hm using hex
  refine ⟨Finset.univ.sup (fun p : Fin 3 × Fin 3 ↦ m p.1 p.2) + 1, fun i j hij ↦
    ⟨m i j, Nat.lt_succ_of_le ?_, hm i j hij⟩⟩
  exact Finset.le_sup (f := fun p : Fin 3 × Fin 3 ↦ m p.1 p.2) (Finset.mem_univ (i, j))

/-- Only finitely many letters occur in the first `m` places of the members of the triples in a
compact set. -/
private theorem finite_setOf_exists_apply_eq {K : Set (Fin 3 → InfiniteReducedWord α)}
    (hK : IsCompact K) (m : ℕ) : {x | ∃ t ∈ K, ∃ i, ∃ n < m, t i n = x}.Finite := by
  let : TopologicalSpace (α × Bool) := ⊥
  have : DiscreteTopology (α × Bool) := ⟨rfl⟩
  have hc (i : Fin 3) (n : ℕ) : Continuous fun t : Fin 3 → InfiniteReducedWord α ↦ t i n :=
    continuous_iff_continuousAt.2 fun t ↦ by
      rw [ContinuousAt, nhds_discrete (α × Bool), tendsto_pure]
      exact ((continuous_apply i).tendsto t).eventually ((t i).eventually_apply_eq n)
  refine (finite_iUnion fun i : Fin 3 ↦ (finite_Iio m).biUnion fun n _ ↦
    (hK.image (hc i n)).finite_of_discrete).subset ?_
  rintro _ ⟨t, ht, i, n, hn, rfl⟩
  exact mem_iUnion.2 ⟨i, mem_biUnion (mem_Iio.2 hn) ⟨t, ht, rfl⟩⟩

/-- Let `t` be a triple whose members are told apart by their first `m₁` letters and `s` one whose
members are told apart by their first `m₂` letters. If `s` arises from `t` by multiplication by a
reduced word `w`, then `w` has fewer than `m₁ + m₂` letters. The hypothesis `key` says which letters
of `w` survive in the products with the members of `t`. -/
private theorem length_lt_of_forall_apply_eq {t s : Fin 3 → InfiniteReducedWord α} {m₁ m₂ : ℕ}
    (ht : ∀ i j, i ≠ j → ∃ n < m₁, t i n ≠ t j n) (hs : ∀ i j, i ≠ j → ∃ n < m₂, s i n ≠ s j n)
    {w : List (α × Bool)} (key : ∀ i {j n : ℕ} (hj : j < w.length),
      t i (w.length - 1 - j) ≠ (w[j].1, !w[j].2) → ∀ hn : n ≤ j, s i n = w[n]) :
    w.length < m₁ + m₂ := by
  by_contra! hw
  -- At least two members of `t` cancel fewer than `m₁` letters of `w`.
  let good (i : Fin 3) : Prop := ∃ j, ∃ hj : j < w.length, m₂ ≤ j ∧
    t i (w.length - 1 - j) ≠ (w[j].1, !w[j].2)
  have hgood {i j : Fin 3} (hij : i ≠ j) : good i ∨ good j := by
    obtain ⟨n, hn, hne⟩ := ht i j hij
    by_contra! h
    simp only [good, not_exists, not_and, not_not] at h
    have hlt : w.length - 1 - n < w.length := by lia
    have hn' : w.length - 1 - (w.length - 1 - n) = n := by lia
    have hi := h.1 _ hlt (by lia)
    have hj := h.2 _ hlt (by lia)
    rw [hn'] at hi hj
    exact hne (hi.trans hj.symm)
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i ≠ j ∧ good i ∧ good j := by
    by_cases h0 : good 0
    · rcases hgood (i := 1) (j := 2) (by decide) with h | h
      exacts [⟨0, 1, by decide, h0, h⟩, ⟨0, 2, by decide, h0, h⟩]
    · exact ⟨1, 2, by decide, (hgood (i := 0) (by decide)).resolve_left h0,
        (hgood (i := 0) (by decide)).resolve_left h0⟩
  -- Their images start with the same `m₂` letters, those of `w`.
  obtain ⟨n, hn, hne⟩ := hs i j hij
  obtain ⟨k, hk, hmk, hki⟩ := hi
  obtain ⟨l, hl, hml, hlj⟩ := hj
  exact hne ((key i hk hki (by lia)).trans (key j hl hlj (by lia)).symm)

/-- The action of a free group on infinite reduced words is a convergence action, for finitely or
infinitely many generators. -/
theorem isConvergenceAction :
    IsConvergenceAction (FreeGroup α) (InfiniteReducedWord α) := by
  classical
  refine isConvergenceAction_iff.2 fun K L hK hL hKi hLi ↦ ?_
  obtain ⟨m₁, h₁⟩ := exists_forall_exists_apply_ne hK hKi
  obtain ⟨m₂, h₂⟩ := exists_forall_exists_apply_ne hL hLi
  -- It suffices to bound the length of the elements `g` moving `K` to meet `L`, and to find all
  -- their letters in a finite set: the letters in the first places in `K`, inverted, and in `L`.
  set F := (fun x : α × Bool ↦ (x.1, !x.2)) '' {x | ∃ t ∈ K, ∃ i, ∃ n < m₁ + m₂, t i n = x} ∪
    {x | ∃ t ∈ L, ∃ i, ∃ n < m₁ + m₂, t i n = x}
  have : Finite F := (((finite_setOf_exists_apply_eq hK _).image _).union
    (finite_setOf_exists_apply_eq hL _)).to_subtype
  refine (((List.finite_length_lt F (m₁ + m₂)).image (List.map Subtype.val)).preimage
    toWord_injective.injOn).subset ?_
  rintro g ⟨_, ⟨t, ht, rfl⟩, hgt⟩
  have key (i : Fin 3) {j n : ℕ} (hj : j < g.toWord.length) (hne : t i (g.toWord.length - 1 - j) ≠
      (g.toWord[j].1, !g.toWord[j].2)) (hn : n ≤ j) : (g • t) i n = g.toWord[n] := by
    have := mk_smul_apply_of_ne isReduced_toWord hj hne hn
    rwa [mk_toWord] at this
  have hlen := length_lt_of_forall_apply_eq (h₁ t ht) (h₂ _ hgt) key
  have hmem (x) (hx : x ∈ g.toWord) : x ∈ F := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    by_cases hne : t 0 (g.toWord.length - 1 - j) = (g.toWord[j].1, !g.toWord[j].2)
    · exact .inl ⟨_, ⟨t, ht, 0, _, by lia, hne⟩, by simp⟩
    · exact .inr ⟨_, hgt, 0, j, by lia, key 0 hj hne le_rfl⟩
  exact ⟨g.toWord.attachWith (· ∈ F) hmem, by simpa using hlen, List.attachWith_map_subtype_val _⟩

/-- Every infinite reduced word is a conical point for the action of a free group with finitely many
generators. -/
theorem isConicalPoint [Finite α] (ξ : InfiniteReducedWord α) :
    IsConicalPoint (FreeGroup α) ξ := by
  -- A second infinite reduced word `η`, which starts with the inverse of the first letter of `ξ`.
  let η : InfiniteReducedWord α := const ((ξ 0).1, !(ξ 0).2)
  have hη : η 0 ≠ ξ 0 := fun h ↦ by simpa [η] using congrArg Prod.snd h
  -- Along a subsequence, the images of `ξ` and `η` converge.
  obtain ⟨⟨a, b⟩, φ, hφ, hab⟩ := CompactSpace.tendsto_subseq
    fun n ↦ ((ξ.initial n)⁻¹ • ξ, (ξ.initial n)⁻¹ • η)
  obtain ⟨ha, hb⟩ := Prod.tendsto_iff _ _ |>.1 hab
  refine isConicalPoint_def.2
    ⟨fun n ↦ (ξ.initial (φ n))⁻¹, a, b, fun h ↦ ?_, ha, fun ζ hζ ↦ ?_⟩
  · -- The limits have different first letters.
    obtain ⟨n, hna, hnb, hn⟩ := ((tendsto_nhds_iff.1 ha 0).and
      ((tendsto_nhds_iff.1 hb 0).and (hφ.tendsto_atTop.eventually_ge_atTop 1))).exists
    simp only [comp_apply, initial_inv_smul, drop_apply, zero_add] at hna
    simp only [comp_apply] at hnb
    rw [initial_inv_smul_apply_of_ne hη (by lia)] at hnb
    refine ξ.apply_succ_ne (φ n - 1) ?_
    rw [Nat.sub_add_cancel hn, hna, h, ← hnb, Nat.sub_zero]
  · -- The images of every other word start like those of `η`.
    obtain ⟨k, hk⟩ := DFunLike.ne_iff.1 hζ
    refine tendsto_nhds_iff.2 fun i ↦ ?_
    filter_upwards [tendsto_nhds_iff.1 hb i, hφ.tendsto_atTop.eventually_gt_atTop (i + k)]
      with n hn hik
    simp only [comp_apply] at hn
    rw [← hn, initial_inv_smul_apply_of_ne hk hik, initial_inv_smul_apply_of_ne hη (by lia)]

/-- There are at least three infinite reduced words in at least two generators. -/
theorem three_le_card [Nontrivial α] : 3 ≤ ENat.card (InfiniteReducedWord α) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine (nonempty_distinctTriples_iff (G := FreeGroup α)).1
    ⟨const ∘ ![(a, true), (a, false), (b, true)], mem_distinctTriples_iff.2 ?_⟩
  refine const_injective.comp fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab]

/-- The action of a free group with finitely many, but at least two, generators on infinite reduced
words is geometrically finite. All points are conical. -/
theorem isGeometricallyFiniteAction [Finite α] [Nontrivial α] :
    IsGeometricallyFiniteAction (FreeGroup α) (InfiniteReducedWord α) :=
  .of_forall_isConicalPoint three_le_card isConvergenceAction isConicalPoint

end FreeGroup.InfiniteReducedWord
