/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.Topology.Sheaves.KSheaf
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.CategoryTheory.Sites.IsSheafFor
import TauCeti.Topology.Sheaves.KSheaf.Basic

/-!
# Finite gluing for K-presheaves

The first two K-sheaf axioms, that `F(∅)` is terminal and that `F` takes the square of
`K₁ ∩ K₂ ⊆ K₁, K₂ ⊆ K₁ ∪ K₂` to a pullback square, already imply the sheaf condition for every
finite family of compact sets covering a compact set, by induction on the number of members. No
local compactness and no third K-sheaf axiom is used.

## Main results

* `TopCat.KPresheaf.eq_of_forall_map_eq_of_finset` and
  `TopCat.KPresheaf.exists_forall_map_eq_of_finset`: uniqueness and existence of gluing on a
  compact set covered by finitely many members `K i`, `i ∈ s`, of a family of compact sets.
* `TopCat.KPresheaf.isSheafFor_ofArrows`: a K-presheaf of types on a Hausdorff space satisfying the
  first two K-sheaf axioms is a sheaf for every finite family of compact sets covering a compact
  set.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A,
  Definition A.1.4 and Lemma A.4.15.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe v u

namespace TopCat.KPresheaf

variable {X : TopCat.{u}} [T2Space X] {G : KPresheaf (Type v) X}
  (hG₀ : Nonempty (IsTerminal (G.obj (op ⊥))))
  (hG : ∀ {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
    IsPullback (G.map (opHomOfLE h.le₂₄)) (G.map (opHomOfLE h.le₃₄)) (G.map (opHomOfLE h.le₁₂))
      (G.map (opHomOfLE h.le₁₃)))
  {ι : Type*} (K : ι → Compacts X)

include hG₀ hG

/-- Uniqueness of gluing: two elements of `G(L)`, for `L` covered by the members `K i`, `i ∈ s`,
agree if they agree on every compact subset of `L` lying in a single member. -/
theorem eq_of_forall_map_eq_of_finset (s : Finset ι) {L : Compacts X} (hL : L ≤ s.sup K)
    {x y : G.obj (op L)}
    (h : ∀ i ∈ s, ∀ (M : Compacts X) (hM : M ≤ L), M ≤ K i →
      G.map (opHomOfLE hM) x = G.map (opHomOfLE hM) y) : x = y := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty =>
    obtain rfl : L = ⊥ := le_bot_iff.1 hL
    have := Types.isTerminalEquivUnique _ hG₀.some
    exact Subsingleton.elim x y
  | insert a s _ ih =>
    rw [Finset.sup_insert] at hL
    have hL' : L ⊓ K a ⊔ L ⊓ s.sup K = L := by rw [← inf_sup_left, inf_eq_left.2 hL]
    refine Types.ext_of_isPullback (hG ⟨hL', rfl⟩)
      (h a (Finset.mem_insert_self a s) _ inf_le_left inf_le_right) ?_
    refine ih inf_le_right fun i hi M hM hMi ↦ ?_
    rw [map_opHomOfLE_comp_map_opHomOfLE_apply, map_opHomOfLE_comp_map_opHomOfLE_apply]
    exact h i (Finset.mem_insert_of_mem hi) _ _ hMi

/-- Existence of gluing: a family of elements of `G(K i)` agreeing on every compact set lying in two
members glues to an element of `G(L)`, for `L` covered by the members `K i`, `i ∈ s`. -/
theorem exists_forall_map_eq_of_finset (x : ∀ i, G.obj (op (K i)))
    (hx : ∀ i j (M : Compacts X) (hi : M ≤ K i) (hj : M ≤ K j),
      G.map (opHomOfLE hi) (x i) = G.map (opHomOfLE hj) (x j)) (s : Finset ι) {L : Compacts X}
    (hL : L ≤ s.sup K) : ∃ y : G.obj (op L),
      ∀ i ∈ s, ∀ (M : Compacts X) (hM : M ≤ L) (hMi : M ≤ K i),
        G.map (opHomOfLE hM) y = G.map (opHomOfLE hMi) (x i) := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty =>
    obtain rfl : L = ⊥ := le_bot_iff.1 hL
    exact ⟨(Types.isTerminalEquivUnique _ hG₀.some).default,
      fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | insert a s _ ih =>
    rw [Finset.sup_insert] at hL
    have hL' : L ⊓ K a ⊔ L ⊓ s.sup K = L := by rw [← inf_sup_left, inf_eq_left.2 hL]
    obtain ⟨y₂, hy₂⟩ := ih (L := L ⊓ s.sup K) inf_le_right
    obtain ⟨y, hy₁, hy₂'⟩ := Types.exists_of_isPullback
      (hG (K₁ := L ⊓ K a ⊓ (L ⊓ s.sup K)) ⟨hL', rfl⟩)
      (G.map (opHomOfLE (inf_le_right : L ⊓ K a ≤ K a)) (x a)) y₂ <| by
        -- both sides agree on every compact set in a member `K i` with `i ∈ s`
        refine eq_of_forall_map_eq_of_finset hG₀ hG K s (inf_le_right.trans inf_le_right)
          fun i hi M hM hMi ↦ ?_
        rw [map_opHomOfLE_comp_map_opHomOfLE_apply, map_opHomOfLE_comp_map_opHomOfLE_apply,
          map_opHomOfLE_comp_map_opHomOfLE_apply, hy₂ i hi _ _ hMi]
        exact hx a i M _ hMi
    refine ⟨y, fun i hi M hM hMi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hM' : M ≤ L ⊓ K i := le_inf hM hMi
      rw [← map_opHomOfLE_comp_map_opHomOfLE_apply G inf_le_left hM', hy₁,
        map_opHomOfLE_comp_map_opHomOfLE_apply]
    · have hM' : M ≤ L ⊓ s.sup K := le_inf hM (hMi.trans (Finset.le_sup hi))
      rw [← map_opHomOfLE_comp_map_opHomOfLE_apply G inf_le_left hM', hy₂', hy₂ i hi]

/-- **Finite gluing.** A K-presheaf of types on a Hausdorff space satisfying the first two K-sheaf
axioms (`G(∅)` is terminal, and `G` takes the square of `K₁ ∩ K₂ ⊆ K₁, K₂ ⊆ K₁ ∪ K₂` to a pullback)
is a sheaf for every finite family of compact sets `K i ⊆ L` covering the compact set `L`. -/
theorem isSheafFor_ofArrows [Finite ι] {L : Compacts X} (π : ∀ i, K i ⟶ L)
    (hL : (L : Set X) ⊆ ⋃ i, (K i : Set X)) : (Presieve.ofArrows K π).IsSheafFor G := by
  classical
  let := Fintype.ofFinite ι
  have hL' : L ≤ Finset.univ.sup K := fun p hp ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hL hp)
    exact Finset.le_sup (f := K) (Finset.mem_univ i) hi
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  -- compatibility is agreement on pairwise intersections, hence on every compact set in two members
  rw [show π = fun i ↦ homOfLE (leOfHom (π i)) from funext fun _ ↦ Subsingleton.elim _ _,
    Presieve.Arrows.compatible_homOfLE_iff] at hx
  have hx' (i j : ι) (M : Compacts X) (hi : M ≤ K i) (hj : M ≤ K j) :
      G.map (opHomOfLE hi) (x i) = G.map (opHomOfLE hj) (x j) := by
    rw [← map_opHomOfLE_comp_map_opHomOfLE_apply G inf_le_left (le_inf hi hj),
      ← map_opHomOfLE_comp_map_opHomOfLE_apply G inf_le_right (le_inf hi hj)]
    exact congrArg _ (hx i j)
  obtain ⟨y, hy⟩ := exists_forall_map_eq_of_finset hG₀ hG K x hx' Finset.univ hL'
  refine ⟨y, fun i ↦ ?_, fun y' hy' ↦ ?_⟩
  · have h := hy i (Finset.mem_univ i) (K i) (leOfHom (π i)) le_rfl
    rw [(Subsingleton.elim _ _ : (π i).op = opHomOfLE (leOfHom (π i))), h,
      map_opHomOfLE_refl_apply]
  · refine eq_of_forall_map_eq_of_finset hG₀ hG K Finset.univ hL' fun i _ M hM hMi ↦ ?_
    rw [hy i (Finset.mem_univ i) M hM hMi,
      ← map_opHomOfLE_comp_map_opHomOfLE_apply G (leOfHom (π i)) hMi]
    exact congrArg _ (hy' i)

end TopCat.KPresheaf
