/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Fixed points from approximate fixed points

Let `G` act by continuous maps on a compact Hausdorff space `X`. A common fixed point of all of `G`
exists as soon as every finite part of `G` has points that are almost fixed, as measured by
finitely many continuous real functions. No topology on `G`, and no algebraic law of the action, is
involved.

## Main results

* `TauCeti.exists_forall_smul_eq_iff_forall_exists_norm_sub_le`: `G` has a fixed point in `X` if and
  only if, for all finite `S ⊆ G`, continuous `φ : X → ℝⁿ` and `ε > 0`, some `x` satisfies
  `‖φ (g • x) - φ x‖ ≤ ε` for every `g ∈ S`.

## References

* A. S. Kechris, V. G. Pestov, S. Todorcevic, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), 106–189, Lemma 4.1.
-/

public section

namespace TauCeti

/-- **Approximate fixed points.** For `G` acting by continuous maps on a compact Hausdorff space
`X`, there is a point of `X` fixed by all of `G` if and only if, for every finite `S ⊆ G`, every
continuous `φ : X → ℝⁿ` and every `ε > 0`, there is a point `x` with `‖φ (g • x) - φ x‖ ≤ ε` for all
`g ∈ S`. The norm on `ℝⁿ` is the supremum norm. -/
theorem exists_forall_smul_eq_iff_forall_exists_norm_sub_le {G X : Type*} [SMul G X]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [ContinuousConstSMul G X] :
    (∃ x : X, ∀ g : G, g • x = x) ↔
      ∀ (S : Finset G) (n : ℕ) (φ : C(X, Fin n → ℝ)) (ε : ℝ), 0 < ε →
        ∃ x : X, ∀ g ∈ S, ‖φ (g • x) - φ x‖ ≤ ε := by
  classical
  refine ⟨fun ⟨x, hx⟩ S n φ ε hε => ⟨x, fun g _ => by simp [hx g, hε.le]⟩, fun h => ?_⟩
  -- the points moved by at most `1 / (m + 1)` by the elements of `S`, as seen by the functions
  -- in `T`
  let t : Finset G × Finset C(X, ℝ) × ℕ → Set X := fun i =>
    {x | ∀ g ∈ i.1, ∀ f ∈ i.2.1, |f (g • x) - f x| ≤ 1 / ((i.2.2 : ℝ) + 1)}
  have htcl : ∀ i, IsClosed (t i) := fun i => by
    simp only [t, Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun f =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have htn : ∀ i, (t i).Nonempty := fun ⟨S, T, m⟩ => by
    obtain ⟨x, hx⟩ := h S T.card ⟨fun x j => (T.equivFin.symm j : C(X, ℝ)) x, by fun_prop⟩
      (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
    refine ⟨x, fun g hg f hf => ?_⟩
    simpa using (norm_le_pi_norm _ (T.equivFin ⟨f, hf⟩)).trans (hx g hg)
  have hta : Antitone t := fun i j hij x hx g hg f hf =>
    (hx g (hij.1 hg) f (hij.2.1 hf)).trans (Nat.one_div_le_one_div hij.2.2)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    hta.directed_ge htn (fun i => (htcl i).isCompact) htcl
  rw [Set.mem_iInter] at hx
  refine ⟨x, fun g => by_contra fun hne => ?_⟩
  obtain ⟨f, hf, hfne⟩ := separatesPoints_continuous_of_t35Space hne
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hfne))
  exact hm.not_ge (hx ({g}, {⟨f, hf⟩}, m) g (by simp) ⟨f, hf⟩ (by simp))

end TauCeti
