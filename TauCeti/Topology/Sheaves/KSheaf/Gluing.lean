/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.Topology.Sheaves.KSheaf
import TauCeti.CategoryTheory.Sites.FiniteGluing

/-!
# Finite gluing for K-presheaves

The first two K-sheaf axioms, that `F(∅)` is terminal and that `F` takes the square of
`K₁ ∩ K₂ ⊆ K₁, K₂ ⊆ K₁ ∪ K₂` to a pullback square, already imply the sheaf condition for every
finite family of compact sets covering a compact set. The induction on the number of members is
done for distributive lattices in `TauCeti.CategoryTheory.Sites.FiniteGluing`. No
local compactness and no third K-sheaf axiom is used.

## Main results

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

/-- **Finite gluing.** A K-presheaf of types on a Hausdorff space satisfying the first two K-sheaf
axioms (`G(∅)` is terminal, and `G` takes the square of `K₁ ∩ K₂ ⊆ K₁, K₂ ⊆ K₁ ∪ K₂` to a pullback)
is a sheaf for every finite family of compact sets `K i ⊆ L` covering the compact set `L`. -/
theorem isSheafFor_ofArrows [Finite ι] {L : Compacts X} (π : ∀ i, K i ⟶ L)
    (hL : (L : Set X) ⊆ ⋃ i, (K i : Set X)) : (Presieve.ofArrows K π).IsSheafFor G := by
  classical
  let := Fintype.ofFinite ι
  have hL' : L ≤ Finset.univ.sup K := by
    rw [← SetLike.coe_subset_coe, Compacts.coe_finset_sup, Finset.sup_set_eq_biUnion]
    simpa using hL
  exact Functor.isSheafFor_ofArrows G hG₀ hG K π hL'

end TopCat.KPresheaf
