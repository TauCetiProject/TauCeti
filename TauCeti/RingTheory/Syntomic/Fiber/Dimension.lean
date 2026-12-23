/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Syntomic.StandardSyntomic
import TauCeti.RingTheory.Flat.Fiber.Dimension
import TauCeti.RingTheory.KrullDimension.Presentation

/-!
# Standard syntomic algebras from fibre dimensions

* `Algebra.Presentation.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le`: a finite
  presentation with `n + c` generators and `c` relations, whose nontrivial fibres have dimension at
  most `n`, gives a standard syntomic algebra. Flatness is a conclusion.
-/

public section

namespace Algebra.Presentation

variable {n : ℕ} {R A ι σ : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable [Finite ι] [Finite σ]

/-- **A complete intersection with fibres of the expected dimension is syntomic.** A finite
presentation with `n + c` generators and `c` relations, all of whose nontrivial fibres have Krull
dimension at most `n`, exhibits the algebra as standard syntomic of relative dimension `n`. Flatness
is a conclusion (`Algebra.Presentation.flat_of_ringKrullDim_fiber_le`), and by Krull's height
theorem the nontrivial fibres have dimension at least `n`. -/
theorem isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le
    (P : Presentation R A ι σ)
    (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime] [Nontrivial (p.Fiber A)], ringKrullDim (p.Fiber A) ≤ n) :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R A := by
  have : Module.Flat R A := P.flat_of_ringKrullDim_fiber_le hP fun p _ ↦ by
    cases subsingleton_or_nontrivial (p.Fiber A)
    · rw [ringKrullDim_eq_bot_of_subsingleton]
      exact bot_le
    · exact hfib p
  exact P.isStandardSyntomicOfRelativeDimension hP fun p _ _ ↦
    le_antisymm (hfib p) (P.le_ringKrullDim_fiber hP p)

end Algebra.Presentation
