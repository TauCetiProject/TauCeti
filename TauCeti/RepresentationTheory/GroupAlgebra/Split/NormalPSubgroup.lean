/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.PGroupInvariants
public import TauCeti.LinearAlgebra.Eigenspace.Split
public import TauCeti.RepresentationTheory.Irreducible.PairwiseCommute
public import TauCeti.RepresentationTheory.Simple.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.RepresentationTheory.FDRep

/-!
# Splitting fields for groups with a normal `p`-subgroup and abelian quotient

Let `k` be a field of characteristic `p` and `Q` a finite normal `p`-subgroup of `G`. Then `Q`
acts trivially on every irreducible representation of `G`
(`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`). If moreover `G / Q` is
abelian and `k` has a primitive `e`-th root of unity with `g ^ e ∈ Q` for every `g`, the operators
`ρ g` commute and are diagonalizable, so the representation is a line
(`Representation.IsIrreducible.finrank_eq_one_of_pairwise_commute`, giving
`Representation.IsIrreducible.finrank_eq_one_of_isPGroup_of_commutator_le`). In particular `k`
splits `G` in the scalar-Schur form used for blocks over a splitting field
(`TauCeti.finrank_end_eq_one_of_isPGroup_of_commutator_le`): for instance `𝔽₃` splits `S₃`, with
`Q = A₃` and `e = 2`. The statements ask only that `Q` contain the commutator subgroup, which makes
`Q` normal and `G / Q` abelian.

## Main results

* `Representation.IsIrreducible.finrank_eq_one_of_isPGroup_of_commutator_le`: if a finite
  `p`-subgroup contains the commutator subgroup and all `e`-th powers, and `k` has a primitive
  `e`-th root of unity, every finite-dimensional irreducible representation is a line.
* `TauCeti.finrank_end_eq_one_of_isPGroup_of_commutator_le`: under the same
  hypotheses `k` splits `G`.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {p : ℕ} [Fact p.Prime] [CharP k p] {ρ : Representation k G V} {Q : Subgroup G} [Finite Q]

/-- **Irreducible representations are lines when the quotient by a normal `p`-subgroup is abelian
and split.** Let `Q` be a finite `p`-subgroup of `G` containing the commutator subgroup (so `Q` is
normal) and every `e`-th power, and let `k`, of characteristic `p`, contain a primitive `e`-th root
of unity. Then every finite-dimensional irreducible representation of `G` over `k` is a line. -/
theorem IsIrreducible.finrank_eq_one_of_isPGroup_of_commutator_le (h : ρ.IsIrreducible)
    (hQ : IsPGroup p Q) (hcomm : commutator G ≤ Q) {e : ℕ} [NeZero e] {ζ : k}
    (hζ : IsPrimitiveRoot ζ e) (he : ∀ g : G, g ^ e ∈ Q) : finrank k V = 1 := by
  have := Subgroup.Normal.of_commutator_le _ hcomm
  have hQ1 {q : G} (hq : q ∈ Q) : ρ q = 1 :=
    congr($(h.comp_eq_trivial_of_isPGroup p Q hQ) ⟨q, hq⟩)
  refine h.finrank_eq_one_of_pairwise_commute (fun g g' _ ↦ ?_) fun g ↦ ?_
  · have hmem : g * g' * g⁻¹ * g'⁻¹ ∈ Q := by
      refine hcomm ?_
      rw [commutator_def, ← commutatorElement_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top g')
    have hgg' : g * g' = (g * g' * g⁻¹ * g'⁻¹) * (g' * g) := by group
    refine (commute_iff_eq _ _).2 ?_
    rw [← map_mul, ← map_mul, hgg', map_mul, hQ1 hmem, one_mul]
  · have hpow : ρ g ^ e = 1 := by rw [← map_pow, hQ1 (he g)]
    refine eq_top_iff.2 ((Module.End.iSup_eigenspace_eq_top_of_pow_eq_one hζ hpow).ge.trans ?_)
    exact iSup_mono fun _ ↦ Module.End.eigenspace_le_maxGenEigenspace

end Representation

namespace TauCeti

open CategoryTheory

variable {k G : Type*} [Field k] [Group G] {p : ℕ} [Fact p.Prime] [CharP k p] {Q : Subgroup G}
  [Finite Q]

/-- **A field splits a group whose quotient by a normal `p`-subgroup is abelian and split.**
Under the hypotheses of
`Representation.IsIrreducible.finrank_eq_one_of_isPGroup_of_commutator_le`,
every simple finite-dimensional representation of `G` over `k` has a one-dimensional endomorphism
space: it is a line. This is the scalar-Schur hypothesis of blocks over a splitting field. -/
theorem finrank_end_eq_one_of_isPGroup_of_commutator_le (hQ : IsPGroup p Q)
    (hcomm : commutator G ≤ Q) {e : ℕ} [NeZero e] {ζ : k} (hζ : IsPrimitiveRoot ζ e)
    (he : ∀ g : G, g ^ e ∈ Q) (V : FDRep k G) (hV : Simple V) :
    finrank k (V ⟶ V) = 1 :=
  V.finrank_end_eq_one_of_finrank_eq_one <| ((FDRep.simple_iff_isIrreducible V).1 hV
    |>.finrank_eq_one_of_isPGroup_of_commutator_le hQ hcomm hζ he)

end TauCeti
