/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Basic

/-!
# Coherence of truncated Witt vectors of a perfect ring

Let `A` be a perfect ring of characteristic `p`. Then `p` is a nonzerodivisor of `W(A)`, the
quotient `W(A) ⧸ (p)` is `A`, and the truncation identifies `W_n(A)` with `W(A) ⧸ (p ^ n)`. So
`W_n(A)` is built from `n` copies of `A` by square-zero extensions, and if `A` is a coherent ring,
then so is `W_n(A)`, for every finite length `n`.

The main example is the tilt `O_C♭` of the ring of integers of a complete nonarchimedean field `C`:
it is a perfect valuation ring, hence coherent although not noetherian, so every `W_n(O_C♭)` is
coherent. Over these rings finitely presented modules form an abelian category, which is what the
module theory of finitely presented modules over `W_n(O_C♭)` and `A_inf = W(O_C♭)` rests on. The
statement is about finite lengths only: `A_inf` itself is not coherent in general.

## Main results

* `TruncatedWittVector.isCoherentRing`: if `A` is a coherent perfect ring of characteristic `p`,
  then `W_n(A)` is a coherent ring for every `n`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), Proposition 3.24 (the case of characteristic `p`).
-/

public section

namespace TruncatedWittVector

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [CharP A p] [PerfectRing A p]

/-- **Truncated Witt vectors of a coherent perfect ring are coherent.** If `A` is a perfect ring of
characteristic `p` and a coherent ring, then `W_n(A)` is a coherent ring for every `n`
(Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*, Proposition 3.24, in characteristic
`p`). -/
instance isCoherentRing [TauCeti.IsCoherentRing A] (n : ℕ) :
    TauCeti.IsCoherentRing (TruncatedWittVector p n A) := by
  have : TauCeti.IsCoherentRing (WittVector p A ⧸ Ideal.span {(p : WittVector p A)}) :=
    (RingEquiv.isCoherentRing_iff WittVector.quotientPEquiv).mpr ‹_›
  have hp : (p : WittVector p A) ∈ nonZeroDivisors (WittVector p A) :=
    mem_nonZeroDivisors_iff_right.mpr WittVector.eq_zero_of_p_mul_eq_zero
  -- `W_n(A) ≃+* W(A) ⧸ (p ^ n)`, through the truncation map.
  exact (RingEquiv.isCoherentRing_iff ((Ideal.quotEquivOfEq (WittVector.ker_truncate n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (WittVector.truncate_surjective p n A)))).mp
    (TauCeti.IsCoherentRing.quotient_span_singleton_pow hp n)

end TruncatedWittVector
