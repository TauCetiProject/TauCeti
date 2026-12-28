/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RingTheory.Semisimple.RegularIsotypicComponent
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.RingTheory.SimpleModule.Isotypic

/-!
# The center bounds the number of simple modules of a semisimple algebra

A semisimple ring `R` has finitely many isomorphism classes of simple modules, indexed by the
isotypic components of the regular module (`TauCeti.simpleSubmoduleClassesEquiv`). When `R` is an
algebra over a field `k` with finite-dimensional center, this file bounds that number by the
dimension of the center:

`Nat.card (isotypicComponents R R) ≤ Module.finrank k (Subalgebra.center k R)`.

The bound is the counting half of Artin-Wedderburn, obtained without choosing a presentation
`R ≃+* ∏ᵢ Matₙᵢ(Dᵢ)`: for such a product the center is `∏ᵢ Z(Dᵢ)`, of dimension at least the number
of blocks, and the argument here says exactly that intrinsically. Where
`RingEquiv.card_blocks_eq` compares two presentations, this bound mentions none.

The mechanism is that each isotypic component of the regular module contains a nonzero *central*
element (`TauCeti.exists_ne_zero_mem_center_of_mem_isotypicComponents`). Writing `1 = ∑_c e_c` along
the decomposition of `R` into its isotypic components, the summand `e_c` is central because for
`z : R` the two decompositions `z = ∑_c z * e_c` and `z = ∑_c e_c * z` have their `c`-th terms in
the same summand: the first because `c` is a left ideal, the second because an isotypic component of
the regular module is *two-sided* (`TauCeti.isTwoSided_of_mem_isotypicComponents`, Mathlib's
`isFullyInvariant_iff_isTwoSided` read on `isotypicComponents R R`). It is nonzero because the same
uniqueness gives `x * e_c = x` for `x ∈ c`. Elements chosen one from each summand of an independent
family are linearly independent, so the components are at most as many as the dimension of the
center.

Nothing here needs `R` itself to be finite-dimensional: only the center is assumed finite as a
`k`-module, which is what a group algebra supplies through its class-sum basis. The central-element
construction works over any commutative semiring of scalars.

## Main results

* `TauCeti.isTwoSided_of_mem_isotypicComponents`: an isotypic component of the regular module is a
  two-sided ideal.
* `TauCeti.asIdeal_mem_isotypicComponents_iff`: the isotypic components of the regular module of a
  semisimple ring are its minimal nonzero two-sided ideals.
* `TauCeti.mul_eq_zero_of_mem_isotypicComponents`: distinct isotypic components of the regular
  module multiply to zero.
* `TauCeti.exists_sum_eq_of_isotypicComponents`: every element is a sum of elements of the
  isotypic components of the regular module.
* `TauCeti.addMonoidHom_ext_of_isAtom`: additive maps agreeing on the minimal nonzero two-sided
  ideals of a semisimple ring are equal.
* `TauCeti.exists_ne_zero_mem_center_of_mem_isotypicComponents`: it contains a nonzero central
  element.
* `TauCeti.card_isotypicComponents_le_finrank_center`: the number of isotypic components of the
  regular module is at most the dimension of the center.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, GTM 131, §3.
* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  §25.
-/

public section

namespace TauCeti

open scoped BigOperators

variable {R : Type*} [Ring R]

/-- **An isotypic component of the regular module is a two-sided ideal.** Mathlib's
`Submodule.IsFullyInvariant.of_mem_isotypicComponents` makes it invariant under every endomorphism
of the regular module, and those endomorphisms are the right multiplications. -/
theorem isTwoSided_of_mem_isotypicComponents {c : Ideal R} (hc : c ∈ isotypicComponents R R) :
    c.IsTwoSided :=
  isFullyInvariant_iff_isTwoSided.mp (Submodule.IsFullyInvariant.of_mem_isotypicComponents hc)

/-- **The simple factors of a semisimple ring are its minimal two-sided ideals.** A two-sided ideal
of a semisimple ring is an isotypic component of the regular module exactly when it is an atom of
the lattice of two-sided ideals. -/
theorem asIdeal_mem_isotypicComponents_iff [IsSemisimpleRing R] {I : TwoSidedIdeal R} :
    I.asIdeal ∈ isotypicComponents R R ↔ IsAtom I := by
  -- A nonzero two-sided ideal contains an isotypic component.
  have key (J : TwoSidedIdeal R) (h0 : J ≠ ⊥) : ∃ c ∈ isotypicComponents R R, c ≤ J.asIdeal := by
    obtain ⟨s, hs, hJ⟩ := isFullyInvariant_iff_sSup_isotypicComponents.mp
      (isFullyInvariant_iff_isTwoSided.mpr (inferInstance : J.asIdeal.IsTwoSided))
    obtain ⟨c, hc⟩ : s.Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦ h0 <|
      TwoSidedIdeal.asIdeal_eq_bot.mp (by simp [hJ, h])
    exact ⟨c, hs hc, hJ ▸ le_sSup hc⟩
  refine ⟨fun hI ↦ isAtom_iff_le_of_ge.mpr ⟨fun h ↦ ?_, fun J hJ hle ↦ ?_⟩, fun hI ↦ ?_⟩
  · exact (bot_lt_isotypicComponents hI).ne' (TwoSidedIdeal.asIdeal_eq_bot.mpr h)
  · obtain ⟨c, hc, hcJ⟩ := key J hJ
    by_cases hne : c = I.asIdeal
    · exact TwoSidedIdeal.asIdeal_le_asIdeal.mp (hne ▸ hcJ)
    · exact absurd (((sSupIndep_isotypicComponents R R).pairwiseDisjoint hc hI hne).eq_bot_of_le
        (hcJ.trans hle)) (bot_lt_isotypicComponents hc).ne'
  · obtain ⟨c, hc, hle⟩ := key I hI.1
    have := isTwoSided_of_mem_isotypicComponents hc
    have h0 : Ideal.toTwoSided c ≠ ⊥ := fun h ↦ (bot_lt_isotypicComponents hc).ne' <| by
      simpa using congrArg TwoSidedIdeal.asIdeal h
    have h : Ideal.toTwoSided c = I := (hI.le_iff_eq h0).mp
      fun x hx ↦ TwoSidedIdeal.mem_asIdeal.mp (hle (Ideal.mem_toTwoSided.mp hx))
    simpa [← h] using hc

/-- Left multiplication by an element `b` of an isotypic component `c` of the regular module kills
every other isotypic component `c'`: `b c' ⊆ c ∩ c' = 0`, since `c` is a two-sided ideal. -/
theorem mul_eq_zero_of_mem_isotypicComponents {c c' : Ideal R}
    (hc : c ∈ isotypicComponents R R) (hc' : c' ∈ isotypicComponents R R) (hne : c' ≠ c)
    {b x : R} (hb : b ∈ c) (hx : x ∈ c') : b * x = 0 := by
  have := isTwoSided_of_mem_isotypicComponents hc
  have hdisj : Disjoint c' c :=
    (sSupIndep_isotypicComponents R R).pairwiseDisjoint hc' hc hne
  exact (Submodule.disjoint_def.mp hdisj) _ (c'.smul_mem b hx) (Ideal.mul_mem_right x c hb)

/-- **Every element of a semisimple ring is a sum over the isotypic components.** For the finite
set `s` of isotypic components of the regular module, every `x` is `∑_{c ∈ s} μ c` with
`μ c ∈ c`. -/
theorem exists_sum_eq_of_isotypicComponents [IsSemisimpleRing R] (x : R) :
    ∃ μ : Ideal R → R, (∀ c, μ c ∈ c) ∧
      ∑ c ∈ (isotypicComponents R R).toFinite.toFinset, μ c = x := by
  have hx : x ∈ ⨆ c ∈ (isotypicComponents R R).toFinite.toFinset, c := by
    simp_rw [Set.Finite.mem_toFinset, ← sSup_eq_iSup, sSup_isotypicComponents]
    exact Submodule.mem_top
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).mp hx
  exact ⟨fun c ↦ μ c, fun c ↦ (μ c).property, hμ⟩

/-- **The simple factors of a semisimple ring generate it.** Additive maps, for instance linear
maps, which agree on every minimal nonzero two-sided ideal are equal. -/
theorem addMonoidHom_ext_of_isAtom [IsSemisimpleRing R] {M G : Type*} [AddCommMonoid M]
    [FunLike G R M] [AddMonoidHomClass G R M] {f g : G}
    (h : ∀ I : TwoSidedIdeal R, IsAtom I → ∀ x ∈ I, f x = g x) : f = g := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  obtain ⟨μ, hμ, rfl⟩ := exists_sum_eq_of_isotypicComponents x
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc := (Set.Finite.mem_toFinset _).mp hc
  have := isTwoSided_of_mem_isotypicComponents hc
  exact h (Ideal.toTwoSided c) (asIdeal_mem_isotypicComponents_iff.mp (by simpa using hc)) _
    (Ideal.mem_toTwoSided.mpr (hμ c))

section CommSemiring

variable (k R : Type*) [CommSemiring k] [Ring R] [Algebra k R] [IsSemisimpleRing R]

/-- The decomposition of `1` along the isotypic components of the regular module: a family of
nonzero central elements, one in each component. The public statements below read off the parts
of this family that they need. -/
private theorem exists_center_family :
    ∃ e : isotypicComponents R R → R, (∀ c, e c ∈ c.val) ∧ (∀ c, e c ≠ 0) ∧
      ∀ c, e c ∈ Subalgebra.center k R := by
  classical
  let _ : Fintype (isotypicComponents R R) := Fintype.ofFinite _
  have hind := iSupIndep_isotypicComponents R R
  have htop : ⨆ c : isotypicComponents R R, c.val = ⊤ :=
    (sSup_eq_iSup' (isotypicComponents R R)).symm.trans (sSup_isotypicComponents R R)
  -- Any two decompositions along the components agree term by term.
  have huniq : ∀ a b : isotypicComponents R R → R, (∀ c, a c ∈ c.val) → (∀ c, b c ∈ c.val) →
      ∑ c, a c = ∑ c, b c → ∀ c, a c = b c := fun a b ha hb hab c ↦
    (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hind Finset.univ a b
      (fun i _ ↦ ⟨ha i, hb i⟩) hab c (Finset.mem_univ c)
  obtain ⟨v, hv⟩ : ∃ v : ∀ c : isotypicComponents R R, c.val, ∑ c, (v c : R) = 1 :=
    (Submodule.mem_iSup_finset_iff_exists_sum _ 1).mp (by simp [htop])
  have hleft : ∀ (x : R) (d : isotypicComponents R R), x * (v d : R) ∈ d.val := fun x d ↦ by
    simpa only [smul_eq_mul] using d.val.smul_mem x (v d).property
  refine ⟨fun c ↦ (v c : R), fun c ↦ (v c).property, fun c hc ↦ ?_, fun c ↦ ?_⟩
  · -- A vanishing summand would kill its own component.
    refine absurd ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
        (bot_lt_isotypicComponents c.property).ne'
    have hb : ∀ d : isotypicComponents R R, (if d = c then x else 0) ∈ d.val := fun d ↦ by
      split
      · next h => exact h ▸ hx
      · exact d.val.zero_mem
    have hsum : ∑ d, x * (v d : R) = ∑ d, if d = c then x else 0 := by
      rw [← Finset.mul_sum, hv, mul_one, Finset.sum_ite_eq' Finset.univ c fun _ ↦ x,
        ite_eq_left (Finset.mem_univ c)]
    simpa [hc] using (huniq _ _ (hleft x) hb hsum c).symm
  · -- Centrality: multiplying `1 = ∑ e_d` on either side decomposes the same element.
    rw [Subalgebra.mem_center_iff]
    intro z
    have hright : ∀ d : isotypicComponents R R, (v d : R) * z ∈ d.val := fun d ↦ by
      have := isTwoSided_of_mem_isotypicComponents d.property
      exact Ideal.mul_mem_right z _ (v d).property
    have hsum : ∑ d, z * (v d : R) = ∑ d, (v d : R) * z := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, hv, mul_one, one_mul]
    exact huniq _ _ (hleft z) hright hsum c

/-- **Every isotypic component of the regular module contains a nonzero central element.** It is the
corresponding summand of the decomposition of `1`; only these two properties are recorded, being all
that the dimension count below consumes. -/
theorem exists_ne_zero_mem_center_of_mem_isotypicComponents {c : Submodule R R}
    (hc : c ∈ isotypicComponents R R) :
    ∃ e : R, e ∈ c ∧ e ≠ 0 ∧ e ∈ Subalgebra.center k R := by
  obtain ⟨e, hmem, hne, hcen⟩ := exists_center_family k R
  exact ⟨e ⟨c, hc⟩, hmem ⟨c, hc⟩, hne ⟨c, hc⟩, hcen ⟨c, hc⟩⟩

end CommSemiring

section Field

variable (k R : Type*) [Field k] [Ring R] [Algebra k R] [IsSemisimpleRing R]

/-- **The center bounds the number of isomorphism classes of simple modules.** Over a semisimple
`k`-algebra whose center is finite-dimensional, the isotypic components of the regular module, which
`TauCeti.simpleSubmoduleClassesEquiv` identifies with the isomorphism classes of simple modules, are
at most as many as the dimension of the center.

For a group algebra the right-hand side is the number of conjugacy classes, by
`TauCeti.finrank_center_monoidAlgebra`. -/
theorem card_isotypicComponents_le_finrank_center [Module.Finite k (Subalgebra.center k R)] :
    Nat.card (isotypicComponents R R) ≤ Module.finrank k (Subalgebra.center k R) := by
  classical
  let _ : Fintype (isotypicComponents R R) := Fintype.ofFinite _
  obtain ⟨e, hmem, hne, hcen⟩ := exists_center_family k R
  -- The chosen elements are linearly independent over `k`, one from each independent summand.
  have hli : LinearIndependent k e :=
    ((Submodule.iSupIndep_restrictScalars_iff k).mpr
      (iSupIndep_isotypicComponents R R)).linearIndependent _ hmem hne
  -- Read the independence inside the center and count.
  have hli' : LinearIndependent k fun c ↦ (⟨e c, hcen c⟩ : Subalgebra.center k R) :=
    LinearIndependent.of_comp (Subalgebra.center k R).val.toLinearMap hli
  simpa using hli'.fintype_card_le_finrank

end Field

end TauCeti
