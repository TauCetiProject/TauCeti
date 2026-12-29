/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Biserial.Submodule
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RingTheory.Idempotents.Corner.Opposite
import TauCeti.RingTheory.Idempotents.Semiperfect
import TauCeti.RingTheory.Idempotents.Simple.Basic

/-!
# Biseriality at a complete family of local idempotents

For a complete family of orthogonal idempotents `e i` with local corners, the left ideals
`R eᵢ` represent exactly the finitely generated indecomposable projectives by
`CompleteOrthogonalIdempotents.exists_nonempty_linearEquiv_span_singleton_iff`.
The criterion applies even if the projectives repeat up to isomorphism.
Such a family exists over every semiperfect ring by
`TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner`.

Writing `J` for the Jacobson radical of `R`, one can exhibit the two branches directly as
ideals inside `J eᵢ`. The same idempotents work on the right since
`IsIdempotentElem.isLocalRing_corner_op` transfers locality to the opposite corners.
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
    obtain ⟨hfin, hproj, hind⟩ := (he.exists_nonempty_linearEquiv_span_singleton_iff hloc
      (Ideal.span {e i} : Ideal R)).mp ⟨i, ⟨LinearEquiv.refl _ _⟩⟩
    exact h.hasBiserialRadical hind
  · intro h
    apply (isLeftBiserial_iff_of_small.{u, u} R).mpr
    intro P _ _ _ _ hP
    obtain ⟨i, ⟨a⟩⟩ := (he.exists_nonempty_linearEquiv_span_singleton_iff hloc P).mpr
      ⟨inferInstance, inferInstance, hP⟩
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
    exact (he.idem i).isLocalRing_corner_op
  exact (TauCeti.isBiserial_iff R).trans
    (and_congr (he.isLeftBiserial_iff hloc) (he.op.isLeftBiserial_iff hop))

end CompleteOrthogonalIdempotents
