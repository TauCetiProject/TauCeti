/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Biserial.ProjectiveCover
public import TauCeti.RingTheory.Biserial.Submodule
import TauCeti.RingTheory.Idempotents.Corner.Opposite

/-!
# Biseriality at a complete family of local idempotents

For a complete family of orthogonal idempotents `e i` with local corners, every simple left
module admits a projective cover by some `R eᵢ` according to
`CompleteOrthogonalIdempotents.exists_isProjectiveCover_of_isLocalRing_corner`.
Thus the labelled cover criterion applies even if the projectives repeat up to isomorphism.
Such a family exists over every semiperfect ring by
`TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner`.

Writing `J` for the Jacobson radical of `R`, one can exhibit the two branches directly as
ideals inside `J eᵢ`. The same idempotents work on the right since
`IsIdempotentElem.cornerOpAlgEquiv` identifies the corresponding corners with opposite rings.
The right branches then lie in `eᵢ J`. This lets one test biseriality using path-generated
ideals in a bound quiver algebra.
-/

public section

open TauCeti

namespace CompleteOrthogonalIdempotents

universe u

variable {R : Type u} [Ring R] {ι : Type*} [Fintype ι] {e : ι → R}

/-- A ring with a complete family of orthogonal idempotents with local corners is left
biserial if and only if each left ideal `J eᵢ` is the sum of two uniserial left ideals
whose intersection is zero or simple. -/
theorem isLeftBiserial_iff (he : CompleteOrthogonalIdempotents e)
    (hloc : ∀ i, IsLocalRing (he.idem i).Corner) :
    IsLeftBiserial R ↔ ∀ i, (Ring.jacobson R • (Ideal.span {e i} : Ideal R)).IsBiserial := by
  have := IsSemiperfectRing.of_isLocalRing_corner he hloc
  simp_rw [← Submodule.hasBiserialRadical_iff]
  constructor
  · intro h i
    have := hloc i
    have := (he.idem i).isLocalRing_end_of_isLocalRing_corner
    have := (he.idem i).projective_span_singleton
    exact h.hasBiserialRadical isIndecomposableModule_of_isLocalRing_end
  · intro h
    obtain ⟨n, ⟨D⟩⟩ := LabelledCovers.exists_fin.{u, u} R
    rw [D.isLeftBiserial_iff]
    intro j
    obtain ⟨i, f, hf⟩ := he.exists_isProjectiveCover_of_isLocalRing_corner hloc (D.L j)
    obtain ⟨a, -⟩ := (D.cover j).exists_linearEquiv hf
    exact a.hasBiserialRadical_iff.mp (h i)

/-- **Two-sided idempotent criterion for biseriality.** For the same complete family of
orthogonal idempotents with local corners on both sides, it suffices and is necessary to
check all left ideals `J eᵢ` and all right ideals `eᵢ J`. -/
theorem isBiserial_iff (he : CompleteOrthogonalIdempotents e)
    (hloc : ∀ i, IsLocalRing (he.idem i).Corner) :
    IsBiserial R ↔
      (∀ i, (Ring.jacobson R • (Ideal.span {e i} : Ideal R)).IsBiserial) ∧
      (∀ i, (Ring.jacobson Rᵐᵒᵖ •
        (Ideal.span {MulOpposite.op (e i)} : Ideal Rᵐᵒᵖ)).IsBiserial) := by
  have hop (i : ι) : IsLocalRing (he.op.idem i).Corner := by
    have := hloc i
    exact ((he.idem i).cornerOpAlgEquiv ℕ (he.op.idem i)).symm.toRingEquiv.isLocalRing
  exact (TauCeti.isBiserial_iff R).trans
    (and_congr (he.isLeftBiserial_iff hloc) (he.op.isLeftBiserial_iff hop))

end CompleteOrthogonalIdempotents
