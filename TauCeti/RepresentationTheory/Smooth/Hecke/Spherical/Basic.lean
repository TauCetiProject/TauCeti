/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RepresentationTheory.Smooth.Hecke.Level
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.RepresentationTheory.Smooth.Hecke.Corner
import TauCeti.RepresentationTheory.Smooth.Schur
import TauCeti.RingTheory.Semisimple.Schur

/-!
# The invariants of an irreducible representation at a level with commutative Hecke algebra

Let `G` be a topological group, `k` an algebraically closed field, and `U` a compact open subgroup
of `G` of invertible pro-order in `k` (`TauCeti.HasUnitProOrder k U`), such that the Hecke algebra
of level `U`, `H(G, U; k)` (`TauCeti.HeckeAlgebraLevel`), is commutative. The motivating case is a
hyperspecial maximal compact subgroup of a reductive group over a nonarchimedean local field, for
instance `GL_n(𝒪)` in `GL_n(F)`, treated in
`TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.GeneralLinear`, or the integral points of a
split Chevalley group, treated in
`TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.Chevalley`.

The `U`-invariants `V^U` of an irreducible smooth representation `V` of `G` over `k` are zero or a
simple module over `H(G, U; k)` (`TauCeti.HeckeAlgebraLevel.isSimpleModule_invariants`), and Schur's
lemma makes a simple module over a commutative `k`-algebra a line when its dimension is less than
the cardinality of `k`. So `V^U` has dimension at most one in each of two cases:

* `V^U` is finite-dimensional, for instance because `V` is admissible;
* `k` is uncountable and every open subgroup of `G` has countable index, with no admissibility
  hypothesis on `V`.

The bound is an inequality: a representation with no nonzero `U`-invariant vector has `V^U = 0`.
When `V^U` is nonzero it is a line, spanned by each of its nonzero vectors, and `H(G, U; k)` acts
on it through a unique character `H(G, U; k) → k`.

An irreducible representation with a nonzero vector fixed by an open subgroup is smooth, so
smoothness need not be assumed when `V^U` is nonzero.

## Main results

* `Representation.IsIrreducible.isSmooth_of_nontrivial_invariants`: an irreducible representation
  with nonzero `U`-invariants, for `U` open, is smooth.
* `TauCeti.HeckeAlgebraLevel.rank_invariants_le_one_of_lift_rank_lt`: `V^U` has dimension at most
  one if its dimension is less than the cardinality of `k`.
* `TauCeti.HeckeAlgebraLevel.finrank_invariants_le_one`: the case of finite-dimensional `V^U`.
* `TauCeti.HeckeAlgebraLevel.rank_invariants_le_one_of_uncountable`: the case of an uncountable
  field `k`.
* `TauCeti.HeckeAlgebraLevel.finrank_invariants_eq_one_iff`: a finite-dimensional `V^U` is a line
  exactly when it is nonzero.
* `TauCeti.HeckeAlgebraLevel.invariants_eq_span_singleton`: every nonzero vector of a
  finite-dimensional `V^U` spans it.
* `TauCeti.HeckeAlgebraLevel.existsUnique_algHom_smul_invariants`: `H(G, U; k)` acts on a nonzero
  finite-dimensional `V^U` through a unique character.

## References

* J. R. Getz, *An introduction to automorphic representations*, §8, Proposition 8.6.
* J. N. Bernstein, *Representations of p-adic groups*, lecture notes by K. E. Rumelhart, Harvard
  University, 1992, Chapter I, §4.2, Schur's Lemma.
-/

public section

open Representation

universe u v

/-- An irreducible representation with a nonzero vector fixed by an open subgroup is smooth: the
smooth vectors form a nonzero subrepresentation. -/
theorem Representation.IsIrreducible.isSmooth_of_nontrivial_invariants {k G V : Type*} [Field k]
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) {U : Subgroup G} (hU : IsOpen (U : Set G))
    [Nontrivial (invariants (ρ.comp U.subtype))] : IsSmooth ρ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : invariants (ρ.comp U.subtype))
  refine smoothVectors_eq_top_iff.1 <| (eq_bot_or_eq_top _).resolve_left fun h ↦ hv ?_
  have hmem : (v : V) ∈ ρ.smoothVectors :=
    mem_smoothVectors_iff.2 (Subgroup.isOpen_mono (mem_invariants_comp_subtype_iff.1 v.property) hU)
  rw [h] at hmem
  exact Subtype.ext hmem

namespace TauCeti.HeckeAlgebraLevel

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type*} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {U : Subgroup G} [FiniteStabilizerOrbits G (G ⧸ U)]
  [CompactSpace U] [IsMulCommutative (HeckeAlgebraLevel G U k)] {V : Type v}
  [AddCommGroup V] [Module k V] {ρ : Representation k G V} [IsSmooth ρ] [ρ.IsIrreducible]

/-- **Invariants at a level with commutative Hecke algebra.** Let `U` be a compact open subgroup
of invertible pro-order whose Hecke algebra over the algebraically closed field `k` is commutative.
If the `U`-invariants of an irreducible smooth representation over `k` have dimension less than the
cardinality of `k`, then they have dimension at most one. -/
theorem rank_invariants_le_one_of_lift_rank_lt (hUo : IsOpen (U : Set G))
    (hU : HasUnitProOrder k U)
    (h : Cardinal.lift.{u} (Module.rank k (invariants (ρ.comp U.subtype))) <
      Cardinal.lift.{v} (Cardinal.mk k)) :
    Module.rank k (invariants (ρ.comp U.subtype)) ≤ 1 := by
  rcases subsingleton_or_nontrivial (invariants (ρ.comp U.subtype)) with hV | hV
  · simp [rank_subsingleton']
  have := isSimpleModule_invariants hUo hU (ρ := ρ)
  exact (Module.rank_eq_one_iff_finrank_eq_one.2 <|
    IsSimpleModule.finrank_eq_one_of_isMulCommutative_of_lift_rank_lt k
      (A := (HeckeAlgebraLevel G U k)ᵐᵒᵖ) h).le

/-- **Invariants at a level with commutative Hecke algebra, finite-dimensional case.** If the
`U`-invariants of an irreducible smooth representation are finite-dimensional, for instance because
the representation is admissible, then they have dimension at most one. Finite-dimensionality is
not a hypothesis because `Module.finrank` is `0` on an infinite-dimensional space, about which the
bound says nothing. -/
theorem finrank_invariants_le_one (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder k U) :
    Module.finrank k (invariants (ρ.comp U.subtype)) ≤ 1 := by
  by_cases hfin : Module.Finite k (invariants (ρ.comp U.subtype))
  · refine Module.finrank_le_of_rank_le ?_
    rw [Nat.cast_one]
    exact rank_invariants_le_one_of_lift_rank_lt hUo hU <|
      (Cardinal.lift_lt_aleph0.2 (Module.rank_lt_aleph0 k _)).trans_le
        (Cardinal.aleph0_le_lift.2 (Cardinal.aleph0_le_mk k))
  · simp [Module.finrank_of_not_finite hfin]

/-- **Invariants at a level with commutative Hecke algebra, uncountable field.** Over an
uncountable algebraically closed field, such as `ℂ`, and for a group whose open subgroups all have
countable index, the `U`-invariants of every irreducible smooth representation have dimension at
most one. In particular they are finite-dimensional, which is not assumed. -/
theorem rank_invariants_le_one_of_uncountable [Uncountable k] (hUo : IsOpen (U : Set G))
    (hU : HasUnitProOrder k U)
    (hG : ∀ W : Subgroup G, IsOpen (W : Set G) → Countable (G ⧸ W)) :
    Module.rank k (invariants (ρ.comp U.subtype)) ≤ 1 := by
  refine rank_invariants_le_one_of_lift_rank_lt hUo hU <|
    (Cardinal.lift_le_aleph0.2 ?_).trans_lt (Cardinal.aleph0_lt_lift.2 Cardinal.aleph0_lt_mk)
  exact (Submodule.rank_le _).trans (IsIrreducible.rank_le_aleph0_of_isSmooth (ρ := ρ) hG)

/-- The finite-dimensional `U`-invariants of an irreducible smooth representation, at a level with
commutative Hecke algebra, are a line exactly when they are nonzero. -/
theorem finrank_invariants_eq_one_iff (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder k U)
    [Module.Finite k (invariants (ρ.comp U.subtype))] :
    Module.finrank k (invariants (ρ.comp U.subtype)) = 1 ↔
      Nontrivial (invariants (ρ.comp U.subtype)) := by
  rw [← Module.finrank_pos_iff (R := k)]
  have := finrank_invariants_le_one hUo hU (ρ := ρ)
  omega

/-- **The spherical line.** At a level with commutative Hecke algebra, every nonzero `U`-invariant
vector of an irreducible smooth representation with finite-dimensional `U`-invariants spans them. -/
theorem invariants_eq_span_singleton (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder k U)
    [Module.Finite k (invariants (ρ.comp U.subtype))] {v : V}
    (hv : v ∈ invariants (ρ.comp U.subtype)) (hv0 : v ≠ 0) :
    invariants (ρ.comp U.subtype) = Submodule.span k {v} :=
  have : Nontrivial (invariants (ρ.comp U.subtype)) :=
    Submodule.nontrivial_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩)
  eq_span_singleton_of_mem_of_finrank_eq_one
    ((finrank_invariants_eq_one_iff hUo hU).2 this) hv hv0

/-- **The Hecke character of the spherical line.** At a level with commutative Hecke algebra, the
right action of `H(G, U; k)` on the nonzero finite-dimensional `U`-invariants of an irreducible
smooth representation is through a unique character. -/
theorem existsUnique_algHom_smul_invariants (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder k U)
    [Module.Finite k (invariants (ρ.comp U.subtype))]
    [Nontrivial (invariants (ρ.comp U.subtype))] :
    ∃! χ : (HeckeAlgebraLevel G U k)ᵐᵒᵖ →ₐ[k] k,
      ∀ (h : (HeckeAlgebraLevel G U k)ᵐᵒᵖ) (v : invariants (ρ.comp U.subtype)), h • v = χ h • v :=
  existsUnique_algHom_smul_eq_smul_of_finrank_eq_one
    ((finrank_invariants_eq_one_iff hUo hU).2 inferInstance)

end TauCeti.HeckeAlgebraLevel
