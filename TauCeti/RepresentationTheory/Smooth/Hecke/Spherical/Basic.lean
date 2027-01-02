/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
public import TauCeti.RepresentationTheory.Smooth.Hecke.Level
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import TauCeti.RepresentationTheory.Irreducible.FiniteIndex
import TauCeti.RepresentationTheory.Smooth.Hecke.Corner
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
* `k` is uncountable and `U` has countable index in `G`, with no admissibility hypothesis on `V`.

The bound is an inequality: a representation with no nonzero `U`-invariant vector has `V^U = 0`.
When `V^U` is nonzero it is a line, spanned by each of its nonzero vectors, and `H(G, U; k)` acts
on it through a unique character `H(G, U; k) → k`.

Smoothness of `V` is not assumed: an irreducible representation with a nonzero vector fixed by an
open subgroup is smooth (`Representation.IsIrreducible.isSmooth_of_invariants_ne_bot`), and the
statements are trivial or void when `V^U = 0`.

## Main results

* `TauCeti.HeckeAlgebraLevel.rank_invariants_le_one_of_lift_rank_lt`: `V^U` has dimension at most
  one if its dimension is less than the cardinality of `k`.
* `TauCeti.HeckeAlgebraLevel.finrank_invariants_le_one`: the case of finite-dimensional `V^U`.
* `TauCeti.HeckeAlgebraLevel.rank_invariants_le_one_of_uncountable`: the case of an uncountable
  field `k`; `TauCeti.HeckeAlgebraLevel.finrank_invariants_eq_one_of_uncountable`: in this case a
  nonzero `V^U` is a line.
* `TauCeti.HeckeAlgebraLevel.finrank_invariants_eq_one_iff`: a finite-dimensional `V^U` is a line
  exactly when it is nonzero.
* `TauCeti.HeckeAlgebraLevel.invariants_eq_span_singleton`: every nonzero vector of a
  finite-dimensional `V^U` spans it.
* `TauCeti.HeckeAlgebraLevel.existsUnique_algHom_smul_invariants`: `H(G, U; k)` acts on a nonzero
  finite-dimensional `V^U` through a unique character.
* `Representation.exists_isIrreducible_hasSphericalCharacter`: over any field in which the pro-order
  of `U` is invertible, every character of the Hecke algebra at `U` occurs in this way.

## References

* J. R. Getz, *An introduction to automorphic representations*, §8, Proposition 8.6.
* J. N. Bernstein, *Representations of p-adic groups*, lecture notes by K. E. Rumelhart, Harvard
  University, 1992, Chapter I, §4.2, Schur's Lemma.
-/

public section

open Representation

universe u v

namespace TauCeti.HeckeAlgebraLevel

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type*} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {U : Subgroup G} [FiniteStabilizerOrbits G (G ⧸ U)]
  [CompactSpace U] [IsMulCommutative (HeckeAlgebraLevel G U k)] {V : Type v}
  [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.IsIrreducible]

/-- **Invariants at a level with commutative Hecke algebra.** Let `U` be a compact open subgroup
of invertible pro-order whose Hecke algebra over the algebraically closed field `k` is commutative.
If the `U`-invariants of an irreducible representation over `k` have dimension less than the
cardinality of `k`, then they have dimension at most one. -/
theorem rank_invariants_le_one_of_lift_rank_lt (hUo : IsOpen (U : Set G))
    (hU : HasUnitProOrder k U)
    (h : Cardinal.lift.{u} (Module.rank k (invariants (ρ.comp U.subtype))) <
      Cardinal.lift.{v} (Cardinal.mk k)) :
    Module.rank k (invariants (ρ.comp U.subtype)) ≤ 1 := by
  rcases subsingleton_or_nontrivial (invariants (ρ.comp U.subtype)) with hV | hV
  · simp [rank_subsingleton']
  have := IsIrreducible.isSmooth_of_invariants_ne_bot ‹_› hUo (Submodule.nontrivial_iff_ne_bot.1 hV)
  have := isSimpleModule_invariants hUo hU (ρ := ρ)
  exact (Module.rank_eq_one_iff_finrank_eq_one.2 <|
    IsSimpleModule.finrank_eq_one_of_isMulCommutative_of_lift_rank_lt k
      (A := (HeckeAlgebraLevel G U k)ᵐᵒᵖ) h).le

/-- **Invariants at a level with commutative Hecke algebra, finite-dimensional case.** If the
`U`-invariants of an irreducible representation are finite-dimensional, for instance because the
representation is admissible, then they have dimension at most one. Finite-dimensionality is not a
hypothesis because `Module.finrank` is `0` on an infinite-dimensional space, about which the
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
uncountable algebraically closed field, such as `ℂ`, and at a level `U` of countable index, the
`U`-invariants of every irreducible representation have dimension at most one. In particular they
are finite-dimensional, which is not assumed. -/
theorem rank_invariants_le_one_of_uncountable [Uncountable k] [Countable (G ⧸ U)]
    (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder k U) :
    Module.rank k (invariants (ρ.comp U.subtype)) ≤ 1 := by
  rcases subsingleton_or_nontrivial (invariants (ρ.comp U.subtype)) with hV | hV
  · simp [rank_subsingleton']
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.nontrivial_iff_ne_bot.1 hV)
  -- The translates of `v` are indexed by `G ⧸ U` and span `V`.
  have hrank := IsIrreducible.rank_le_aleph0_of_forall_apply_mem_span ‹_› U hv0
    fun g hg ↦ by
      rw [mem_stabilizer.1 (mem_invariants_comp_subtype_iff.1 hv hg)]
      exact Submodule.mem_span_singleton_self v
  refine rank_invariants_le_one_of_lift_rank_lt hUo hU <|
    (Cardinal.lift_le_aleph0.2 ((Submodule.rank_le _).trans hrank)).trans_lt
      (Cardinal.aleph0_lt_lift.2 Cardinal.aleph0_lt_mk)

/-- **The line of invariants at a level with commutative Hecke algebra, uncountable field.** Let `U`
be a compact open subgroup of invertible pro-order and of countable index whose Hecke algebra over
the uncountable algebraically closed field `k` is commutative. If the `U`-invariants of an
irreducible representation over `k` are nonzero, they are a line. -/
theorem finrank_invariants_eq_one_of_uncountable [Uncountable k] [Countable (G ⧸ U)]
    (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder k U)
    (h : invariants (ρ.comp U.subtype) ≠ ⊥) :
    Module.finrank k (invariants (ρ.comp U.subtype)) = 1 := by
  have := Submodule.nontrivial_iff_ne_bot.2 h
  exact Module.rank_eq_one_iff_finrank_eq_one.1 <|
    (rank_invariants_le_one_of_uncountable hUo hU).antisymm (Cardinal.one_le_iff_pos.2 rank_pos)

/-- The finite-dimensional `U`-invariants of an irreducible representation, at a level with
commutative Hecke algebra, are a line exactly when they are nonzero. -/
theorem finrank_invariants_eq_one_iff (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder k U)
    [Module.Finite k (invariants (ρ.comp U.subtype))] :
    Module.finrank k (invariants (ρ.comp U.subtype)) = 1 ↔
      Nontrivial (invariants (ρ.comp U.subtype)) := by
  rw [← Module.finrank_pos_iff (R := k)]
  have := finrank_invariants_le_one hUo hU (ρ := ρ)
  omega

/-- **The spherical line.** At a level with commutative Hecke algebra, every nonzero `U`-invariant
vector of an irreducible representation with finite-dimensional `U`-invariants spans them. -/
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
representation is through a unique character. -/
theorem existsUnique_algHom_smul_invariants (hUo : IsOpen (U : Set G)) (hU : HasUnitProOrder k U)
    [Module.Finite k (invariants (ρ.comp U.subtype))]
    [Nontrivial (invariants (ρ.comp U.subtype))] :
    ∃! χ : (HeckeAlgebraLevel G U k)ᵐᵒᵖ →ₐ[k] k,
      ∀ (h : (HeckeAlgebraLevel G U k)ᵐᵒᵖ) (v : invariants (ρ.comp U.subtype)), h • v = χ h • v :=
  existsUnique_algHom_smul_eq_smul_of_finrank_eq_one
    ((finrank_invariants_eq_one_iff hUo hU).2 inferInstance)

end TauCeti.HeckeAlgebraLevel

namespace Representation

open TauCeti Subgroup.HeckeFunctionAlgebra

/-- **Every character of the Hecke algebra is a spherical character.** Let `K` be a compact open
subgroup of `G` whose pro-order is invertible in the field `k`. Every character of the algebra of
Hecke functions of `(G, K)` with values in `k` is the spherical character of an irreducible smooth
representation of `G` over `k`. -/
theorem exists_isIrreducible_hasSphericalCharacter {k : Type u} [Field k] {G : Type v} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {K : Subgroup G} [CompactSpace K]
    (hKo : IsOpen (K : Set G)) (hK : HasUnitProOrder k K)
    (θ : K.HeckeFunctionAlgebra k →ₐ[k] k) :
    ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module k W) (σ : Representation k G W),
      IsSmooth σ ∧ σ.IsIrreducible ∧ HasSphericalCharacter K σ θ := by
  have := IsHeckeTriple.top_of_isCompact_of_isOpen (isCompact_iff_compactSpace.2 inferInstance) hKo
  -- `f ↦ f^ι` identifies the algebra of Hecke functions with the opposite algebra of level `K`.
  let ψ : (HeckeAlgebraLevel G K k)ᵐᵒᵖ →ₐ[k] k := θ.comp
    ((toLevelAlgEquiv K k).symm.toAlgHom.comp
      (PermutationHecke.transposeAlgEquiv G (G ⧸ K) k).symm.toAlgHom)
  have hψ (f : K.HeckeFunctionAlgebra k) :
      ψ (MulOpposite.op (toLevelAlgEquiv K k (compInv K k f))) = θ f := by
    have h : (PermutationHecke.transposeAlgEquiv G (G ⧸ K) k).symm (MulOpposite.op
        (toLevelAlgEquiv K k (compInv K k f))) = toLevelAlgEquiv K k f := by
      rw [AlgEquiv.symm_apply_eq, PermutationHecke.transposeAlgEquiv_apply, toLevelAlgEquiv_compInv]
    exact (congrArg (fun x ↦ θ ((toLevelAlgEquiv K k).symm x)) h).trans (by simp)
  let : Module (HeckeAlgebraLevel G K k)ᵐᵒᵖ k := Module.compHom k ψ.toRingHom
  have hsmul (h : (HeckeAlgebraLevel G K k)ᵐᵒᵖ) (c : k) : h • c = ψ h * c := rfl
  have : IsScalarTower k (HeckeAlgebraLevel G K k)ᵐᵒᵖ k :=
    ⟨fun a h c ↦ by rw [hsmul, hsmul, map_smul, smul_mul_assoc]⟩
  have : IsSimpleModule (HeckeAlgebraLevel G K k)ᵐᵒᵖ k := by
    let l : k →ₛₗ[ψ.toRingHom] k := { toFun := id, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    have : RingHomSurjective ψ.toRingHom :=
      ⟨fun c ↦ ⟨algebraMap k _ c, ψ.commutes c⟩⟩
    exact (LinearMap.isSimpleModule_iff_of_bijective l Function.bijective_id).2 inferInstance
  obtain ⟨W, _, _, σ, hσ, hirr, ⟨e⟩⟩ :=
    HeckeAlgebraLevel.exists_isIrreducible_invariants_equiv hKo hK k
  refine ⟨W, _, _, σ, hσ, hirr, (hasSphericalCharacter_iff_rightAction K σ θ).2
    ⟨e.toEquiv.nontrivial, fun f v ↦ ?_⟩⟩
  rw [← hψ f, ← HeckeAlgebraLevel.smul_def]
  have h : MulOpposite.op (toLevelAlgEquiv K k (compInv K k f)) • v =
      ψ (MulOpposite.op (toLevelAlgEquiv K k (compInv K k f))) • v :=
    e.injective <| by
      rw [map_smul, hsmul]
      exact ((e.restrictScalars k).map_smul _ v).symm
  exact congrArg Subtype.val h

end Representation
