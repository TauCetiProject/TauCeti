/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.FinitelyPresented
import TauCeti.RepresentationTheory.Smooth.CompactInduction.FiniteKernel
import TauCeti.RingTheory.Length

/-!
# Finite direct sums of finitely presented smooth representations

Let `G` be a topological group with a compact open subgroup and `A` a commutative ring. This file
proves that a finite direct sum of representations of `G` over `A` that are finitely presented in
the smooth sense (`Representation.IsFinitelyPresented`) is finitely presented. No Noetherian
hypothesis on `A` is needed, in contrast with the closure under arbitrary extensions
(`Representation.IsFinitelyPresented.of_exact`).

The summands are given as quotients of compact inductions `c-Ind_{U_i}^G W_i` from different
compact open subgroups. The inducing subgroup of a presentation can be shrunk
(`Representation.IsFinitelyPresented.exists_forall_le_surjective`), so all of them may be taken
equal to one `U`, and the direct sum is then a quotient of `c-Ind_U^G (⊕ W_i)`.

## Main results

* `Representation.IsFinitelyPresented.directSum`: a finite direct sum of finitely presented
  representations is finitely presented.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.2, p. 10.
* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Documenta Mathematica 25 (2020), 143–157, Definition 2.3.
-/

public section

open scoped MonoidAlgebra DirectSum

universe u v

namespace Representation

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

namespace IsFinitelyPresented

/-- A direct sum over `Fin n` of finitely presented representations is finitely presented. The
general statement `Representation.IsFinitelyPresented.directSum` follows by reindexing, which keeps
the coefficients of the presentation in the universe of `A`. -/
private theorem directSum_fin {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module A (V i)] {ρ : ∀ i, Representation A G (V i)}
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) (h : ∀ i, IsFinitelyPresented (ρ i)) :
    IsFinitelyPresented (Representation.directSum ρ) := by
  obtain ⟨U₀, hU₀⟩ := hG
  choose U _ hUp using fun i ↦ (h i).exists_forall_le_surjective
  -- One compact open subgroup `U'` inducing presentations of all summands.
  let K : OpenSubgroup G := .iInfOfFinite U
  let U' : OpenSubgroup G := U₀ ⊓ K
  have hU' : IsCompact (U' : Set G) := hU₀.inter_right K.isClosed
  choose W hW p hp hpk using fun i ↦
    hUp i U' (inf_le_right.trans (OpenSubgroup.iInfOfFinite_le U i))
  let σ : Representation A (U' : Subgroup G) (⨁ i, (W i).obj.V) :=
    Representation.directSum fun i ↦ (W i).obj.ρ
  have hσ : IsFiniteLength A (⨁ i, (W i).obj.V) :=
    (DirectSum.linearEquivFunOnFintype A (Fin n) fun i ↦ (W i).obj.V).symm.isFiniteLength
      (.pi hW)
  have hσP := isFinitelyPresented_compactInduction hU' σ hσ
  have := hσP.finite_asModule
  obtain ⟨P, hP, hPk⟩ := exists_compactInduction_directSum_surjective U'.isOpen hp hpk
  exact isFinitelyPresented_iff_exists_surjective_finite_asModule_ker.2
    ⟨U', TauCeti.SmoothRep.of σ, hU', hσ, P, hP, hPk⟩

/-- **Finite direct sums of finitely presented representations are finitely presented**, over any
commutative ring, if the group has a compact open subgroup. The last hypothesis only matters for
the empty sum: a finitely presented summand provides such a subgroup. -/
theorem directSum {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module A (V i)] {ρ : ∀ i, Representation A G (V i)}
    (hG : ∃ U : OpenSubgroup G, IsCompact (U : Set G)) (h : ∀ i, IsFinitelyPresented (ρ i)) :
    IsFinitelyPresented (Representation.directSum ρ) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact (directSum_fin hG fun j ↦ h (e.symm j)).of_equiv (directSumEquivCongrLeft ρ e).symm

end IsFinitelyPresented

end Representation
