/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
public import TauCeti.Topology.Algebra.Group.Generation.CompactSubgroups
import TauCeti.RepresentationTheory.Smooth.Induction.Admissible

/-!
# Invariants of normalized parabolic induction

Let `P` be a closed subgroup of a topological group `G` with compact quotient `G ⧸ P`, and let
`φ : P →ₜ* M` be an open continuous homomorphism. This file studies the invariants of the parabolic
induction `Ind_P^G(δ ⊗ σ)` of a smooth representation `σ` of `M` under the compact open subgroups of
`G`, over an arbitrary commutative coefficient ring, for a smooth character `δ` of `P` that is
trivial on the compact subgroups of `P`. Such a character does not change the invariants that occur.
For a square root `δ` of the modulus character, this is normalized parabolic induction `i_P^G(σ)`.

## Main results

* `TauCeti.SmoothRep.isAdmissible_twistedParabolicInd_obj`,
  `TauCeti.SmoothRep.isAdmissible_normalizedParabolicInd_obj`: twisted and normalized parabolic
  induction preserve admissibility.
* `TauCeti.SmoothRep.free_invariants_twistedParabolicInd_obj`,
  `TauCeti.SmoothRep.free_invariants_normalizedParabolicInd_obj`: if the invariants of `σ` under the
  compact open subgroups of `M` are free modules, so are those of the induced representation under
  the compact open subgroups of `G`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 2.3.
-/

public section

open Representation
open scoped NNRat

namespace TauCeti.SmoothRep

universe u v v' w

section Twisted

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {P : Subgroup G} {M : Type v'} [Group M] [TopologicalSpace M]
  (φ : P →ₜ* M) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)
  (hδ' : generatedByCompactSubgroups P ≤ δ.ker) (W : SmoothRep.{max v w} A M)

include hδ' in
/-- The representation from which `Ind_P^G(δ ⊗ W)` is induced has the same invariants under a
compact subgroup `U` of `P` as the inflation of `W`, since `δ` is trivial on `U`. They are the
invariants of `W` under `φ(U)`. -/
private theorem invariants_twist_resFunctor_obj {U : Subgroup P} (hU : IsCompact (U : Set P)) :
    invariants (((twist δ hδ).obj ((resFunctor A φ).obj W)).obj.ρ.comp U.subtype) =
      invariants (W.obj.ρ.comp (U.map (φ : P →* M)).subtype) :=
  -- On the underlying representations the two functors are, by definition, the character twist and
  -- the composition with `φ`.
  (congrArg invariants <| charTwist_comp_subtype_of_le_ker _ (W.obj.ρ.comp (φ : P →* M)) <|
    (U.le_generatedByCompactSubgroups hU).trans hδ').trans (invariants_comp_comp_subtype ..)

variable [CompactSpace (G ⧸ P)]

include hδ' in
/-- **Twisted parabolic induction preserves admissibility**, for a closed subgroup `P` with compact
quotient `G ⧸ P`, an open homomorphism `φ : P →ₜ* M` and a smooth character `δ` of `P` that is
trivial on the compact subgroups. -/
theorem isAdmissible_twistedParabolicInd_obj [IsAdmissible W.obj.ρ] (hφ : IsOpenMap φ)
    (hP : IsClosed (P : Set G)) :
    IsAdmissible ((twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W).obj.ρ := by
  let X := (twist δ hδ).obj ((resFunctor A φ).obj W)
  have : IsAdmissible X.obj.ρ :=
    { toIsSmooth := X.property
      finite_invariants U hU := by
        rw [invariants_twist_resFunctor_obj φ hδ hδ' W hU]
        exact IsAdmissible.finite_invariants (ρ := W.obj.ρ)
          ⟨(U : Subgroup P).map (φ : P →* M), hφ _ U.isOpen⟩ (hU.image φ.continuous) }
  exact isAdmissible_indFunctor_obj X hP

include hδ' in
/-- **Freeness of the invariants of a twisted parabolic induction.** Let `P` be closed with compact
quotient `G ⧸ P`, let `φ : P →ₜ* M` be open and `δ` a smooth character of `P` that is trivial on the
compact subgroups. If the invariants of `W` under every compact open subgroup of `M` are free
modules, then so are the invariants of `Ind_P^G(δ ⊗ W)` under every compact open subgroup of `G`. -/
theorem free_invariants_twistedParabolicInd_obj (hφ : IsOpenMap φ) (hP : IsClosed (P : Set G))
    (hW : ∀ U : OpenSubgroup M, IsCompact (U : Set M) →
      Module.Free A (invariants (W.obj.ρ.comp (U : Subgroup M).subtype)))
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    Module.Free A (invariants
      (((twistedParabolicInd.{u, v, v', w} A P φ hδ).obj W).obj.ρ.comp
        (K : Subgroup G).subtype)) := by
  refine free_invariants_indFunctor_obj _ hP (fun U hU ↦ ?_) K hK
  rw [invariants_twist_resFunctor_obj φ hδ hδ' W hU]
  exact hW ⟨(U : Subgroup P).map (φ : P →* M), hφ _ U.isOpen⟩ (hU.image φ.continuous)

end Twisted

section Normalized

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P : Subgroup G} [CompactSpace (G ⧸ P)] {M : Type v'} [Group M]
  [TopologicalSpace M] (φ : P →ₜ* M) {N : Subgroup G} [NonarchimedeanGroup N]
  [WeaklyLocallyCompactSpace N] (hN : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
  (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hN p) = (q : ℚ≥0) ^ k) (r : Aˣ)
  (W : SmoothRep.{max v w} A M)

/-- **Normalized parabolic induction preserves admissibility**, for a closed subgroup `P` with
compact quotient `G ⧸ P` and an open homomorphism `φ : P →ₜ* M`. -/
theorem isAdmissible_normalizedParabolicInd_obj [IsAdmissible W.obj.ρ] (hφ : IsOpenMap φ)
    (hP : IsClosed (P : Set G)) :
    IsAdmissible ((normalizedParabolicInd.{u, v, v', w} A φ hN hq h r).obj W).obj.ρ :=
  isAdmissible_twistedParabolicInd_obj φ _
    (Subgroup.generatedByCompactSubgroups_le_ker_modulusChar hN hq h r) W hφ hP

/-- **Freeness of the invariants of a normalized parabolic induction.** Let `P` be closed with
compact quotient `G ⧸ P` and `φ : P →ₜ* M` open. If the invariants of `W` under every compact open
subgroup of `M` are free modules, then so are the invariants of the normalized parabolic induction
of `W` under every compact open subgroup of `G`. -/
theorem free_invariants_normalizedParabolicInd_obj (hφ : IsOpenMap φ) (hP : IsClosed (P : Set G))
    (hW : ∀ U : OpenSubgroup M, IsCompact (U : Set M) →
      Module.Free A (invariants (W.obj.ρ.comp (U : Subgroup M).subtype)))
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    Module.Free A (invariants
      (((normalizedParabolicInd.{u, v, v', w} A φ hN hq h r).obj W).obj.ρ.comp
        (K : Subgroup G).subtype)) :=
  free_invariants_twistedParabolicInd_obj φ _
    (Subgroup.generatedByCompactSubgroups_le_ker_modulusChar hN hq h r) W hφ hP hW K hK

end Normalized

end TauCeti.SmoothRep
