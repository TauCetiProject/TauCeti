/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Syntomic.StandardSyntomic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness

/-!
# Complete intersections over regular rings are syntomic

Let `R` be a regular ring, and let `A` be an `R`-algebra with a finite presentation by `n + c`
generators and `c` relations. If every fibre of `A` over `R` has dimension at most `n`, then `A` is
standard syntomic of relative dimension `n` over `R`. Thus the number of equations and an upper
bound for the dimension of the fibres are sufficient. Flatness is a conclusion
(`Algebra.Presentation.flat_of_ringKrullDim_fiber_le`).

## Main results

* `Algebra.Presentation.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le`: the
  algebra is standard syntomic.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, proof of Theorem VIII.1.3.
* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*,
  arXiv:2009.06708, proof of Theorem 4.1.
* The Stacks Project, Lemma 10.128.1 (00R4).
-/

public section

namespace Algebra.Presentation

/-- **A complete intersection with fibres of the expected dimension is syntomic.** Let `R` be a
regular ring, and let `A` be presented over `R` by `n + c` generators and `c` relations. If every
fibre of `A` over `R` has dimension at most `n`, then `A` is standard syntomic of relative
dimension `n` over `R`. -/
theorem isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le {n : ℕ} {R A ι σ : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [Finite ι] [Finite σ] (P : Presentation R A ι σ)
    [IsRegularRing R] (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber A) ≤ n) :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R A := by
  have := P.flat_of_ringKrullDim_fiber_le hP hfib
  exact P.isStandardSyntomicOfRelativeDimension_of_fiber_le hP fun p _ _ ↦ hfib p

end Algebra.Presentation
