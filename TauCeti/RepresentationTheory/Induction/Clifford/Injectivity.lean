/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Clifford.Correspondence

/-!
# Injectivity in the Clifford correspondence

Let `N` be a normal subgroup of a group `G` and `V` an irreducible representation of `N` over
any field. Suppose `T = inertia V` has finite index in `G`. Two irreducible finite-dimensional
representations `A` and `B` of `T` lying over `V` are isomorphic whenever their inductions to `G`
are isomorphic. We assume neither that `|G|` is invertible nor that the inductions are simple.

In `FDRep.finrank_hom_indFDRep_mackey_erase` every term outside the identity double coset
vanishes, since conjugation by `s ∉ T` moves `V` out of its isomorphism class. Thus if `A` and
`B` were nonisomorphic, Schur's lemma would give `dim Hom_G(Ind A, Ind B) = 0`. An isomorphism
`Ind A ≅ Ind B` would then identify the inductions of the identity and zero maps of `A`,
contradicting faithfulness (`TauCeti.indFDRepMap_injective`).

## Main statements

* `FDRep.subsingleton_hom_res_mackeyToH_of_not_mem_inertia`: the off-inertia Mackey
  intertwining space between two irreducibles lying over `V` is trivial.
* `FDRep.nonempty_iso_of_liesOver_inertia_of_nonempty_iso_indFDRep`: induction from the inertia
  group is injective on the relevant irreducible isomorphism classes.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Theorem 6.11.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory, Vol. I*, §11.
-/

public section

open CategoryTheory

universe u

namespace FDRep

open TauCeti

variable {k G : Type u} [Field k] [Group G] {N : Subgroup G} [N.Normal]

/-- **Injectivity in the Clifford correspondence.** Over any field, if `inertia V` has finite
index in `G`, two irreducible representations of `inertia V` lying over the irreducible `V`
are isomorphic if their inductions to `G` are isomorphic. -/
theorem nonempty_iso_of_liesOver_inertia_of_nonempty_iso_indFDRep
    (V : FDRep k N) [Simple V] [(inertia V).FiniteIndex]
    (A B : FDRep k (inertia V)) [Simple A] [Simple B]
    (hA : A.LiesOver (Subgroup.inclusion (le_inertia V)) V)
    (hB : B.LiesOver (Subgroup.inclusion (le_inertia V)) V)
    (hInd : Nonempty (indFDRep A ≅ indFDRep B)) : Nonempty (A ≅ B) := by
  classical
  by_contra hAB
  have hzero : Module.finrank k (indFDRep A ⟶ indFDRep B) = 0 := by
    rw [A.finrank_hom_indFDRep_mackey_erase B,
      finrank_hom_simple_simple_eq_zero_of_not_iso k (fun e ↦ hAB ⟨e⟩), zero_add]
    refine Finset.sum_eq_zero fun D hD ↦ ?_
    have hs : D.out ∉ inertia V := fun h ↦ (Finset.mem_erase.mp hD).1
      ((DoubleCoset.out_eq' D).symm.trans ((doubleCosetMk_eq_mk_one_iff_mem _ _).mpr h))
    have := V.subsingleton_hom_res_mackeyToH_of_not_mem_inertia A B hA hB hs
    exact Module.finrank_zero_of_subsingleton
  obtain ⟨e⟩ := hInd
  apply id_ne_zero A
  apply indFDRepMap_injective
  exact (cancel_mono e.hom).mp ((Module.finrank_zero_iff.mp hzero).elim _ _)

end FDRep
