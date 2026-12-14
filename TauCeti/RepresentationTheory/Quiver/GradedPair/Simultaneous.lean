/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.GenericLocus
public import TauCeti.RepresentationTheory.Quiver.GradedPair.Restriction
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Simultaneous generic restrictions on iterated images

For each power image of a graded pair, prescribe a nonempty polynomial Zariski open set
of commuting opposite operators. The ambient opposite operators satisfying every condition
by restriction form a dense open set. Surjectivity of the restriction maps ensures that each
condition is attainable, and nilpotence leaves only finitely many nontrivial conditions.

In particular, one opposite operator realizes the generic path ranks on all the power images
simultaneously. The open-set formulation allows extra open conditions on the image operators
as long as each prescribed open remains nonempty.

## References

* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.2, simultaneous
  choice preceding Proposition 3.5.
-/

public section

open Set Topology

namespace TauCeti.GradedPair

variable {S : GradedCoordSpace} {d : StepDirection} (P : GradedPair S d)

/-- Any nonempty open conditions on opposite operators, one per iterated image including
the ambient space at power zero, hold simultaneously on a dense open set of restrictions
from the ambient centralizer. All topologies here are polynomial Zariski topologies. -/
theorem isOpen_and_dense_setOf_forall_restrictCentralizerIterated_mem
    (U : ∀ k, Set (P.iteratedImage k).pair.centralizer)
    (ho : ∀ k, IsOpen[modulePolynomialTopology ℂ (P.iteratedImage k).pair.centralizer] (U k))
    (hne : ∀ k, (U k).Nonempty) :
    IsOpen[modulePolynomialTopology ℂ P.centralizer]
      {L | ∀ k, P.restrictCentralizerIterated k L ∈ U k} ∧
    @Dense P.centralizer (modulePolynomialTopology ℂ P.centralizer)
      {L | ∀ k, P.restrictCentralizerIterated k L ∈ U k} := by
  let := modulePolynomialTopology ℂ P.centralizer
  let V (k : ℕ) := P.restrictCentralizerIterated k ⁻¹' U k
  have hopen : ∀ W ∈ range V, IsOpen W := by
    refine forall_mem_range.2 fun k ↦ ?_
    let := modulePolynomialTopology ℂ (P.iteratedImage k).pair.centralizer
    exact (ho k).preimage (P.restrictCentralizerIterated k).continuous_modulePolynomialTopology
  have hdense : ∀ W ∈ range V, Dense W := by
    refine forall_mem_range.2 fun k ↦ ?_
    let := modulePolynomialTopology ℂ (P.iteratedImage k).pair.centralizer
    exact dense_preimage_modulePolynomialTopology
      (P.restrictCentralizerIterated k).continuous_modulePolynomialTopology
      (P.restrictCentralizerIterated_surjective k).denseRange (ho k) (hne k)
  have hfin : (range V).Finite := by
    obtain ⟨n, hn⟩ := P.isNilpotent
    refine (((finite_Iio n).image V).insert univ).subset ?_
    rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k n with hk | hk
    · exact Or.inr ⟨k, hk, rfl⟩
    -- A nonempty condition on the zero image imposes no restriction.
    have hz := (P.iteratedImage_n_eq_zero_iff k).2 (pow_eq_zero_of_le hk hn)
    have : Subsingleton (P.iteratedImage k).space.Carrier :=
      Module.finrank_zero_iff.mp (by simpa using hz : Module.finrank ℂ _ = 0)
    exact Or.inl (by simp [V, (hne k).eq_univ])
  have heq : {L | ∀ k, P.restrictCentralizerIterated k L ∈ U k} = ⋂₀ range V := by
    ext L
    simp [V]
  rw [heq]
  exact ⟨hfin.isOpen_sInter hopen, hfin.dense_sInter hopen hdense⟩

/-- A single commuting opposite operator has the generic path ranks after restriction to
every iterated image, including the original pair. -/
theorem exists_forall_pathRank_restrictCentralizerIterated_eq_genericPathRank :
    ∃ L : P.centralizer, ∀ k,
      ((P.iteratedImage k).pair.oppositePair (P.restrictCentralizerIterated k L)).pathRank =
        (P.iteratedImage k).pair.genericPathRank := by
  let := modulePolynomialTopology ℂ P.centralizer
  obtain ⟨L, hL⟩ := (P.isOpen_and_dense_setOf_forall_restrictCentralizerIterated_mem
    (fun k ↦ (P.iteratedImage k).pair.rankMaximalLocus)
    (fun k ↦ (P.iteratedImage k).pair.isOpen_rankMaximalLocus)
    (fun k ↦ (P.iteratedImage k).pair.rankMaximalLocus_nonempty)).2.nonempty
  exact ⟨L, fun k ↦ ((P.iteratedImage k).pair.mem_rankMaximalLocus_iff_pathRank_eq _).1 (hL k)⟩

end TauCeti.GradedPair
