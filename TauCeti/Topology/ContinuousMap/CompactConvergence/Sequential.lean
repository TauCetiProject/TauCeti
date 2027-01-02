/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Sequences
import TauCeti.Topology.CompactOpen
import TauCeti.Topology.ContinuousOn.JointLimit

/-!
# Compact sets of continuous maps from subsequences

Let `S` be an open subset of a locally compact second-countable space `X`, and `P` a property of
maps `X → Y` into a pseudometrizable space, such as solving a partial differential equation on `S`.
If every sequence of maps with the property `P` has a subsequence which converges locally uniformly
on `S` to a map with the property `P`, then the restrictions to `S` of these maps, as far as they
are continuous, form a compact subset of `C(S, Y)` for the compact-open topology
(`IsOpen.isCompact_setOf_exists_forall_apply_eq`). If `P` depends on a parameter, the pairs of a
parameter and such a map form a compact set under the corresponding condition
(`IsOpen.isCompact_setOf_prod_exists_forall_apply_eq`). This is how compactness theorems for
sequences of solutions give compact moduli spaces.

In the same way, a condition on maps `X → Y` with the property `P` holds near a map `u` in
`C(S, Y)` if it holds eventually along every sequence of maps with `P` which converges to `u`
locally uniformly on `S` (`IsOpen.eventually_nhds_of_forall_seq`).
-/

public section

open Filter Topology TopologicalSpace

/-- **Compactness in `Λ × C(S, Y)` from convergent subsequences.** Let `S` be open in a locally
compact second-countable space `X`, let `Λ` be a pseudometrizable space of parameters, and let `P l`
be a property of maps `X → Y` into a pseudometrizable space, depending on `l : Λ`. If for every
sequence of pairs `(l k, u k)` with `P (l k) (u k)` there is a subsequence along which `l k`
converges to some `l₀` and `u k` converges, locally uniformly on `S`, to a map with `P l₀`, then the
pairs of a parameter `l` and a continuous map on `S` that extends to a map with `P l` form a compact
set. Locally uniform convergence is stated as convergence at `z` along `atTop ×ˢ 𝓝 z`. -/
theorem IsOpen.isCompact_setOf_prod_exists_forall_apply_eq {X Y Λ : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] [TopologicalSpace Λ] [PseudoMetrizableSpace Λ] {S : Set X}
    (hS : IsOpen S) {P : Λ → (X → Y) → Prop}
    (hP : ∀ (l : ℕ → Λ) (u : ℕ → X → Y), (∀ k, P (l k) (u k)) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ l₀, Tendsto (l ∘ φ) atTop (𝓝 l₀) ∧ ∃ v, P l₀ v ∧
        ∀ z ∈ S, Tendsto (fun p : ℕ × X ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) :
    IsCompact {r : Λ × C(S, Y) | ∃ u, P r.1 u ∧ ∀ z, r.2 z = u z} := by
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  refine isCompact_iff_isSeqCompact.2 fun f hf ↦ ?_
  choose u hu hfu using hf
  obtain ⟨φ, hφ, l₀, hl, v, hv, hconv⟩ := hP (fun k ↦ (f k).1) u hu
  have hvc : ContinuousOn v S := TauCeti.continuousOn_of_tendsto_prod (G := u ∘ φ) fun z hz ↦
    (hconv z hz).mono_left (prod_mono_right _ nhdsWithin_le_nhds)
  refine ⟨(l₀, ⟨S.domRestrict v, hvc.domRestrict⟩), ⟨v, hv, fun _ ↦ rfl⟩, φ, hφ,
    hl.prodMk_nhds (ContinuousMap.tendsto_nhds_of_forall_tendsto_prod fun z ↦ ?_)⟩
  exact ((hconv z z.property).comp (tendsto_id.prodMap continuous_subtypeVal.continuousAt)).congr
    fun p ↦ (hfu (φ p.1) p.2).symm

/-- **Compactness in `C(S, Y)` from convergent subsequences.** Let `S` be open in a locally compact
second-countable space `X`, and `P` a property of maps `X → Y` into a pseudometrizable space. If
every sequence `u k` of maps with `P` has a subsequence that converges, locally uniformly on `S`, to
a map with `P`, then the continuous maps on `S` that extend to a map with `P` form a compact set.
Locally uniform convergence is stated as convergence at `z` along `atTop ×ˢ 𝓝 z`. -/
theorem IsOpen.isCompact_setOf_exists_forall_apply_eq {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] {S : Set X} (hS : IsOpen S) {P : (X → Y) → Prop}
    (hP : ∀ u : ℕ → X → Y, (∀ k, P (u k)) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, P v ∧
      ∀ z ∈ S, Tendsto (fun p : ℕ × X ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) :
    IsCompact {f : C(S, Y) | ∃ u, P u ∧ ∀ z, f z = u z} := by
  -- This is the case of one parameter.
  have h := hS.isCompact_setOf_prod_exists_forall_apply_eq (Λ := Unit) (P := fun _ ↦ P)
    fun _ u hu ↦ (hP u hu).imp fun _ ⟨hφ, h⟩ ↦ ⟨hφ, (), tendsto_const_nhds, h⟩
  convert h.image continuous_snd using 1
  ext f
  simp only [Subtype.forall, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_eq_right,
    exists_const]

/-- **Properties near a point of `C(S, Y)` from sequences.** Let `S` be open in a locally compact
second-countable space `X`, let `P` and `Q` be properties of maps `X → Y` into a pseudometrizable
space, and let `f` be the restriction of `u` to `S`. If for every sequence of maps with `P` which
converges to `u` locally uniformly on `S` almost all members have `Q`, then all maps with `P` whose
restriction to `S` is near `f` in `C(S, Y)` have `Q`. Locally uniform convergence is stated as
convergence at `z` along `atTop ×ˢ 𝓝 z`. -/
theorem IsOpen.eventually_nhds_of_forall_seq {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] {S : Set X} (hS : IsOpen S) {P Q : (X → Y) → Prop} {u : X → Y}
    (h : ∀ v : ℕ → X → Y, (∀ k, P (v k)) →
      (∀ z ∈ S, Tendsto (fun p : ℕ × X ↦ v p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (u z))) →
        ∀ᶠ k in atTop, Q (v k)) {f : C(S, Y)} (hf : ∀ z, f z = u z) :
    ∀ᶠ g in 𝓝 f, ∀ v, P v → (∀ z : S, g z = v z) → Q v := by
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  -- Otherwise there is a sequence of maps without `Q` converging to `u` locally uniformly on `S`.
  by_contra hcon
  obtain ⟨g, hg, hgv⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at hgv
  choose v hv hgv hQ using hgv
  refine (h v hv fun z hz ↦ ?_).exists.elim hQ
  have h : Tendsto (fun p : ℕ × S ↦ g p.1 p.2) (atTop ×ˢ 𝓝 ⟨z, hz⟩) (𝓝 (f ⟨z, hz⟩)) :=
    (ContinuousEval.continuous_eval.tendsto (f, (⟨z, hz⟩ : S))).comp
      ((hg.comp tendsto_fst).prodMk_nhds tendsto_snd)
  rw [← hS.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨z, hz⟩, ← map_id (f := atTop),
    prod_map_map_eq, tendsto_map'_iff, ← hf ⟨z, hz⟩]
  exact h.congr fun p ↦ hgv p.1 p.2
