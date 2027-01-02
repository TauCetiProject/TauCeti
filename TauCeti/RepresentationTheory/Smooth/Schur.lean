/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.RepresentationTheory.Irreducible.PairwiseCommute
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Schur's lemma for irreducible smooth representations

Let `G` be a topological group in which every open subgroup has countable index, for instance
a σ-compact, or more generally Lindelöf, group with separately continuous multiplication
(`QuotientGroup.countable_of_isOpen_of_lindelofSpace`) or a separable one
(`QuotientGroup.countable_of_isOpen`). This covers the locally profinite groups countable at
infinity of the representation theory of `p`-adic groups, such as the rational points of a
reductive group or a Heisenberg group over a nonarchimedean local field.

An irreducible smooth representation of such a group has countable dimension: it is spanned by
the orbit of any nonzero vector, and that orbit is indexed by the cosets of the stabilizer, an
open subgroup. Over an uncountable algebraically closed field `k`, such as `ℂ`, Schur's lemma
then holds with no admissibility or finite-dimensionality hypothesis: every intertwining
endomorphism is a scalar. The algebraic input is that a division algebra of dimension less than
`#k` over `k` is `k` (`IsAlgClosed.algebraMap_bijective_of_lift_rank_lt`).

Schur's lemma in this form applies to the infinite-dimensional irreducible smooth
representations of the Heisenberg group, where it shows that the centre acts by a character. It also
shows that an irreducible smooth representation by commuting operators, in particular one of a
commutative group, is a line.

## Main results

* `Representation.IsIrreducible.rank_le_aleph0_of_isSmooth`: an irreducible smooth
  representation of a group whose open subgroups have countable index has countable dimension.
* `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth`: Schur's lemma,
  every intertwining endomorphism of such a representation over an uncountable algebraically
  closed field is a scalar.
* `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth_of_separableSpace`:
  the same for a separable group with separately continuous multiplication.
* `Representation.IsIrreducible.exists_forall_apply_eq_smul_of_isSmooth`: the same for an
  unbundled equivariant linear endomorphism.
* `Representation.IsIrreducible.finrank_eq_one_of_pairwise_commute_of_isSmooth`: an irreducible
  smooth representation by commuting operators is a line.
* `Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative_of_isSmooth`: the irreducible
  smooth representations of a commutative group are lines.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §2.6.
* J. N. Bernstein, *Representations of p-adic groups*, lecture notes by K. E. Rumelhart, Harvard
  University, 1992, Chapter I, §4.2, Schur's Lemma.
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **An irreducible smooth representation has countable dimension** when every open subgroup of
`G` has countable index. -/
theorem IsIrreducible.rank_le_aleph0_of_isSmooth [hρ : ρ.IsIrreducible] [ρ.IsSmooth]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) :
    Module.rank k V ≤ Cardinal.aleph0 := by
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  -- The orbit of `v` is indexed by the cosets of its stabilizer, an open subgroup.
  have := hG _ (IsSmooth.isOpen_stabilizer (ρ := ρ) v)
  exact IsIrreducible.rank_le_aleph0 hv (ρ.range_orbitMap v ▸ Set.countable_range _)

/-- **Schur's lemma for irreducible smooth representations.** Let `G` be a topological group
whose open subgroups all have countable index, and `k` an uncountable algebraically closed field,
such as `ℂ`. Every intertwining endomorphism of an irreducible smooth representation of `G` over
`k` is a scalar. No admissibility or finite-dimensionality is assumed. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth [IsAlgClosed k]
    [Uncountable k] [ρ.IsIrreducible] [ρ.IsSmooth]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  refine IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt ?_
  refine lt_of_le_of_lt (Cardinal.lift_le_aleph0.2 (rank_le_aleph0_of_isSmooth (ρ := ρ) hG)) ?_
  exact Cardinal.aleph0_lt_lift.2 (Cardinal.aleph0_lt_mk_iff.2 inferInstance)

/-- **Schur's lemma for irreducible smooth representations of a separable group.** Let `G` be a
separable group with separately continuous multiplication, and `k` an uncountable algebraically
closed field. Every intertwining endomorphism of an irreducible smooth representation of `G` over
`k` is a scalar. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth_of_separableSpace
    [SeparatelyContinuousMul G] [TopologicalSpace.SeparableSpace G] [IsAlgClosed k]
    [Uncountable k] [ρ.IsIrreducible] [ρ.IsSmooth] :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) :=
  algebraMap_intertwiningMap_bijective_of_isSmooth fun _ ↦ QuotientGroup.countable_of_isOpen

/-- **Schur's lemma for irreducible smooth representations, scalar form.** Under the hypotheses
of `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth`, a linear
endomorphism commuting with the action is multiplication by a scalar. -/
theorem IsIrreducible.exists_forall_apply_eq_smul_of_isSmooth [IsAlgClosed k] [Uncountable k]
    [ρ.IsIrreducible] [ρ.IsSmooth]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) (f : V →ₗ[k] V)
    (hf : ∀ g v, f (ρ g v) = ρ g (f v)) : ∃ c : k, ∀ v, f v = c • v := by
  obtain ⟨c, hc⟩ := (algebraMap_intertwiningMap_bijective_of_isSmooth hG).surjective
    (f.intertwiningMap_of_isIntertwiningMap ρ ρ hf)
  refine ⟨c, fun v ↦ ?_⟩
  simpa [IntertwiningMap.algebraMap_apply] using (DFunLike.congr_fun hc v).symm

/-- **An irreducible smooth representation by commuting operators is a line**, if every open
subgroup has countable index and the coefficients are an uncountable algebraically closed field. The
group itself need not be commutative. -/
theorem IsIrreducible.finrank_eq_one_of_pairwise_commute_of_isSmooth (ρ : Representation k G V)
    [IsAlgClosed k] [Uncountable k] [hρ : ρ.IsIrreducible] [ρ.IsSmooth]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U))
    (hc : Pairwise fun g g' : G ↦ Commute (ρ g) (ρ g')) : Module.finrank k V = 1 :=
  hρ.finrank_eq_one_of_pairwise_commute_of_algebraMap_intertwiningMap_surjective
    (algebraMap_intertwiningMap_bijective_of_isSmooth hG).surjective hc

/-- **The irreducible smooth representations of a commutative group are lines**, if every open
subgroup has countable index and the coefficients are an uncountable algebraically closed
field. -/
theorem IsIrreducible.finrank_eq_one_of_isMulCommutative_of_isSmooth (ρ : Representation k G V)
    [IsAlgClosed k] [Uncountable k] [hρ : ρ.IsIrreducible] [ρ.IsSmooth] [IsMulCommutative G]
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → Countable (G ⧸ U)) :
    Module.finrank k V = 1 :=
  hρ.finrank_eq_one_of_isMulCommutative_of_algebraMap_intertwiningMap_surjective
    (algebraMap_intertwiningMap_bijective_of_isSmooth (ρ := ρ) hG).surjective

end Representation
