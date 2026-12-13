/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import TauCeti.RingTheory.WittVector.Ideal.Basic

import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Continuity of Witt-vector actions modulo `W(𝔪) + p^m W(K)`

For a monoid `G` with a topology acting on a perfect topological ring `K` of characteristic `p` by
ring endomorphisms with continuous orbit maps `g ↦ g • x`, and an ideal `𝔪` of a subring `O ⊆ K`
whose image is a neighbourhood of `0` in `K`, the induced action on Witt vectors satisfies
`(W(g)(a) - a) * d ∈ W(𝔪) + p^m W(K)` for all `g` near `1`.

## Main results

* `TauCeti.WittVector.eventually_map_sub_mul_mem_idealModPow`: `(W(g)(a) - a) * d ∈ W(𝔪) + p^m W(K)`
  eventually as `g → 1`.

## References

* L. Herr, *Sur la cohomologie galoisienne des corps p-adiques*, Bull. Soc. Math. France **126**
  (1998), 563–600.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/ArtinSchreierSequence.lean` (`New.Lift.WittCFlat.eventually_smul_sub_mem`).
-/

public section

noncomputable section

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] {O : Subring K} {𝔪 : Ideal O}

local notation "𝕎" => _root_.WittVector p

/-- For a monoid `G` with a topology acting on a perfect topological ring `K` of characteristic `p`
by ring endomorphisms with continuous orbit maps `g ↦ g • x`, if the image of `𝔪` is a
neighbourhood of `0` in `K`, then `(W(g)(a) - a) * d ∈ W(𝔪) + p^m W(K)` for all `g` near `1`. -/
theorem eventually_map_sub_mul_mem_idealModPow [CharP K p] [PerfectRing K p]
    [TopologicalSpace K] [IsTopologicalRing K] {G : Type*} [Monoid G] [TopologicalSpace G]
    [MulSemiringAction G K] (hcont : ∀ x : K, Continuous fun g : G ↦ g • x)
    (h𝔪 : {x : K | ∃ c ∈ 𝔪, (c : K) = x} ∈ nhds (0 : K)) (a d : 𝕎 K) (m : ℕ) :
    ∀ᶠ g : G in nhds (1 : G),
      (_root_.WittVector.map (MulSemiringAction.toRingHom G K g) a - a) * d ∈
        idealModPow p 𝔪 m := by
  let Z : 𝕎 C(G, K) :=
    (_root_.WittVector.mk p (fun i ↦ ⟨fun g ↦ g • a.coeff i, hcont (a.coeff i)⟩) -
      _root_.WittVector.map (algebraMap K C(G, K)) a) *
      _root_.WittVector.map (algebraMap K C(G, K)) d
  have heval (g : G) : _root_.WittVector.map (ContinuousMap.evalAlgHom ℤ K g).toRingHom Z =
      (_root_.WittVector.map (MulSemiringAction.toRingHom G K g) a - a) * d := by
    simp only [Z, map_mul, map_sub]
    refine congrArg₂ (· * ·) (congrArg₂ (· - ·) ?_ ?_) ?_ <;> (ext i; simp)
  have hcoeff (g : G) (i : ℕ) :
      ((_root_.WittVector.map (MulSemiringAction.toRingHom G K g) a - a) * d).coeff i =
        Z.coeff i g := congrArg (fun w ↦ w.coeff i) (heval g).symm
  have hnear (i : ℕ) : ∀ᶠ g : G in nhds (1 : G), ∃ c ∈ 𝔪, (c : K) = Z.coeff i g := by
    have h1 : Z.coeff i 1 = 0 := by
      have hid : MulSemiringAction.toRingHom G K 1 = RingHom.id K := by
        ext x; simp [MulSemiringAction.toRingHom_apply]
      rw [← hcoeff 1 i, hid]; simp
    exact ((Z.coeff i).continuous.tendsto 1).eventually (by rwa [h1])
  filter_upwards [(Finset.range m).eventually_all.mpr fun i _ ↦ hnear i] with g hg
  exact mem_idealModPow_iff.mpr fun i hi ↦ hcoeff g i ▸ hg i (Finset.mem_range.mpr hi)

end TauCeti.WittVector
