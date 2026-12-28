/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.Topology.Sheaves.KSheaf
import TauCeti.CategoryTheory.Sites.FiniteGluing
import TauCeti.Topology.Sets.Compacts

/-!
# Finite and local gluing for K-presheaves

The first two K-sheaf axioms, that `F(∅)` is terminal and that `F` takes the square of
`K₁ ∩ K₂ ⊆ K₁, K₂ ⊆ K₁ ∪ K₂` to a pullback square, already imply the sheaf condition for every
finite family of compact sets covering a compact set. The induction on the number of members is
done for distributive lattices in `TauCeti.CategoryTheory.Sites.FiniteGluing`. No
local compactness and no third K-sheaf axiom is used.

They also imply locality and gluing along infinite families of compact sets. Let `P` be a property
of compact sets which holds for every compact set inside some neighbourhood of each point of a
compact set `K`, for instance lying in a member of an open cover of `K`. Then `K` lies under a
finite union of compact subsets of `K` all of whose compact subsets have property `P`
(`TopologicalSpace.Compacts.exists_finset_le_sup_of_forall_mem_nhds`), so finite gluing applies.

## Main results

* `TopCat.KPresheaf.isSheafFor_ofArrows`: a K-presheaf of types on a Hausdorff space satisfying the
  first two K-sheaf axioms is a sheaf for every finite family of compact sets covering a compact
  set.
* `TopCat.KPresheaf.eq_of_forall_map_eq_of_forall_mem_nhds`: an element of the value of such a
  K-presheaf on `K` is determined by its restrictions to the compact subsets of `K` with property
  `P`.
* `TopCat.KPresheaf.existsUnique_forall_map_eq_of_forall_mem_nhds`: if `P` passes to smaller
  compact sets, a family of elements on the compact subsets of `K` with property `P`, compatible
  under restriction, is the family of restrictions of a unique element. For the compact sets inside
  a member of an open cover of `K` these are
  `TopCat.KPresheaf.IsKSheaf.eq_of_forall_map_eq_types` and
  `TopCat.KPresheaf.IsKSheaf.existsUnique_forall_map_eq_types`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A,
  Definition A.1.4 and Lemma A.4.15.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology

universe v u

namespace TopCat.KPresheaf

section Finite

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

end Finite

section Local

variable {X : TopCat.{u}} [T2Space X] {P : Compacts X → Prop} {F : KPresheaf (Type v) X}
  (hF₀ : Nonempty (IsTerminal (F.obj (op ⊥))))
  (hF : ∀ {a b c d : Compacts X} (h : Lattice.BicartSq a b c d),
    IsPullback (F.map (homOfLE h.le₂₄).op) (F.map (homOfLE h.le₃₄).op)
      (F.map (homOfLE h.le₁₂).op) (F.map (homOfLE h.le₁₃).op))
  {K : Compacts X} (hP : ∀ x ∈ K, ∃ N ∈ 𝓝 x, ∀ L : Compacts X, (L : Set X) ⊆ N → P L)

include hF₀ hF hP

/-- **Locality on compact sets.** Let `F` be a K-presheaf of types on a Hausdorff space satisfying
the first two K-sheaf axioms, and let `P` be a property of compact sets which holds for every
compact set inside some neighbourhood of each point of a compact set `K`. Two elements of `F(K)`
are equal if their restrictions to every compact subset of `K` with property `P` are. -/
theorem eq_of_forall_map_eq_of_forall_mem_nhds {y y' : F.obj (op K)}
    (h : ∀ L (hL : L ≤ K), P L → F.map (opHomOfLE hL) y = F.map (opHomOfLE hL) y') : y = y' := by
  obtain ⟨t, L, hL, hKL⟩ := Compacts.exists_finset_le_sup_of_forall_mem_nhds hP
  exact Functor.eq_of_forall_map_eq_of_finset F hF₀ hF L t hKL
    fun x _ M hM hMx ↦ h M hM ((hL x).2 M hMx)

/-- **Gluing on compact sets.** Let `F` be a K-presheaf of types on a Hausdorff space satisfying
the first two K-sheaf axioms, and let `P` be a property of compact sets which passes to smaller
compact sets and holds for every compact set inside some neighbourhood of each point of a compact
set `K`. A family of elements of the values of `F` on the compact subsets of `K` with property `P`,
compatible under restriction, is the family of restrictions of a unique element of `F(K)`. -/
theorem existsUnique_forall_map_eq_of_forall_mem_nhds
    (hPle : ∀ ⦃L M : Compacts X⦄, M ≤ L → P L → P M) (y : ∀ L, L ≤ K → P L → F.obj (op L))
    (hy : ∀ ⦃L M : Compacts X⦄ (hL : L ≤ K) (hPL : P L) (h : M ≤ L),
      F.map (opHomOfLE h) (y L hL hPL) = y M (h.trans hL) (hPle h hPL)) :
    ∃! z : F.obj (op K), ∀ L (h : L ≤ K) (hL : P L), F.map (opHomOfLE h) z = y L h hL := by
  obtain ⟨t, L, hL, hKL⟩ := Compacts.exists_finset_le_sup_of_forall_mem_nhds hP
  obtain ⟨z, hz, hzu⟩ := Functor.existsUnique_forall_map_eq_of_finset F hF₀ hF L
    (fun M ↦ M ≤ K ∧ P M) (fun M hM ↦ y M hM.1 hM.2) (fun _ _ hM _ h ↦ hy hM.1 hM.2 h)
    (fun _ _ hNM hM ↦ ⟨hNM.trans hM.1, hPle hNM hM.2⟩) (fun x ↦ ⟨(hL x).1, (hL x).2 _ le_rfl⟩)
    t hKL
  exact ⟨z, fun M hM hPM ↦ hz M hM ⟨hM, hPM⟩, fun z' hz' ↦ hzu z' fun M hM hPM ↦ hz' M hM hPM.2⟩

end Local

end TopCat.KPresheaf
