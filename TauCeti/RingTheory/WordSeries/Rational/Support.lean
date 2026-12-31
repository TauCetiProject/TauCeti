/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Schutzenberger
import Mathlib.Computability.MyhillNerode

/-!
# Supports of rational series

A language is a *rational support* over a commutative ring `R` when it is the support of a rational
series in noncommuting letters with coefficients in `R`. Over a nontrivial ring and a finite
alphabet, every regular language is a rational support, because its characteristic series is
rational. Over a finite ring every rational support is regular, so that over a finite nontrivial
ring and a finite alphabet the two notions agree.

Over an infinite ring there can be more rational supports. The words in which two different letters
`a` and `b` occur a different number of times form a language which is not regular. Over a ring of
characteristic zero and a finite alphabet it is a rational support: the series whose coefficient at
a word is the number of its letters `a` minus the number of its letters `b` is rational.

Every rational support is an algebraic support, that is, the support of an algebraic series.

## Main definitions

* `Language.IsRationalSupport`: the supports of rational series.
* `TauCeti.unequalCounts`: the words in which two given letters occur a different number of times.

## Main results

* `Language.IsRegular.isRationalSupport`: over a nontrivial ring and a finite alphabet, regular
  languages are rational supports.
* `Language.IsRationalSupport.isAlgebraicSupport`: rational supports are algebraic supports.
* `Language.IsRationalSupport.isRegular`: over a finite ring, rational supports are regular.
* `Language.isRationalSupport_iff_isRegular`: over a finite nontrivial ring and a finite alphabet,
  the rational supports are the regular languages.
* `TauCeti.isRationalSupport_unequalCounts`: over a ring of characteristic zero and a finite
  alphabet, `TauCeti.unequalCounts a b` is a rational support.
* `TauCeti.not_isRegular_unequalCounts`: for `a ≠ b` this language is not regular.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Definition 6.6.4(b); the supports of rational series are its rational languages.
* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Cambridge
  University Press, 2011, Chapter 3.
* The definition is adapted from `IsRationalLanguage` in `EnumerativeCombinatorics/Definitions.lean`
  of the Axiom formalization of Stanley's book,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0).
-/

public section

open TauCeti TauCeti.WordSeries

variable {ι R : Type*} [CommRing R] {L : Language ι}

variable (R) in
/-- A language is a rational support over `R` when it is the support of a rational series with
coefficients in `R`. The notion depends on `R`, and is not Mathlib's `Language.IsRegular`. -/
def Language.IsRationalSupport (L : Language ι) : Prop :=
  ∃ f : WordSeries ι R, IsRational f ∧ support f = L

theorem Language.isRationalSupport_iff :
    L.IsRationalSupport R ↔ ∃ f : WordSeries ι R, IsRational f ∧ support f = L := .rfl

namespace TauCeti.WordSeries.IsRational

/-- The support of a rational series is a rational support. -/
theorem isRationalSupport_support {f : WordSeries ι R} (hf : IsRational f) :
    (support f).IsRationalSupport R := ⟨f, hf, rfl⟩

/-- If `1 ≠ 0` in `R` and the characteristic series of a language is rational over `R`, then the
language is a rational support over `R`. -/
theorem isRationalSupport_of_ofLanguage [Nontrivial R] (hL : IsRational (ofLanguage R L)) :
    L.IsRationalSupport R :=
  support_ofLanguage (R := R) L ▸ hL.isRationalSupport_support

end TauCeti.WordSeries.IsRational

namespace Language

/-- A rational support over a commutative ring is an algebraic support over it. -/
theorem IsRationalSupport.isAlgebraicSupport (hL : L.IsRationalSupport R) :
    L.IsAlgebraicSupport R := by
  obtain ⟨f, hf, rfl⟩ := hL
  exact hf.isAlgebraicSeries.isAlgebraicSupport_support

variable (R) in
/-- Over a nontrivial ring and a finite alphabet, every regular language is a rational support. -/
theorem IsRegular.isRationalSupport [Nontrivial R] [Finite ι] (hL : L.IsRegular) :
    L.IsRationalSupport R :=
  hL.isRational_ofLanguage.isRationalSupport_of_ofLanguage

/-- Over a finite ring, every rational support is a regular language. The alphabet may be
infinite. -/
theorem IsRationalSupport.isRegular [Finite R] (hL : L.IsRationalSupport R) : L.IsRegular := by
  obtain ⟨f, hf, rfl⟩ := hL
  exact hf.isRecognizable.isRegular_support

/-- Over a finite nontrivial ring and a finite alphabet, the rational supports are exactly the
regular languages. -/
theorem isRationalSupport_iff_isRegular [Finite R] [Nontrivial R] [Finite ι] :
    L.IsRationalSupport R ↔ L.IsRegular :=
  ⟨IsRationalSupport.isRegular, IsRegular.isRationalSupport R⟩

end Language

namespace TauCeti

variable [DecidableEq ι]

/-- The language of the words in which the letters `a` and `b` occur a different number of
times. -/
def unequalCounts (a b : ι) : Language ι :=
  {l : List ι | l.count a ≠ l.count b}

@[simp] theorem mem_unequalCounts {a b : ι} {l : List ι} :
    l ∈ unequalCounts a b ↔ l.count a ≠ l.count b := .rfl

variable (R) in
/-- Over a ring of characteristic zero and a finite alphabet, the words in which two letters occur a
different number of times form a rational support. -/
theorem isRationalSupport_unequalCounts [CharZero R] [Finite ι] (a b : ι) :
    (unequalCounts a b).IsRationalSupport R := by
  refine ⟨_, isRational_iff_isRecognizable.mpr
    ((isRecognizable_mk_sum_map fun i => if i = a then 1 else 0).sub
      (isRecognizable_mk_sum_map fun i => if i = b then 1 else 0)), ?_⟩
  ext l
  simp [List.sum_map_ite_eq, sub_eq_zero]

/-- The words in which two different letters occur a different number of times do not form a regular
language. With `TauCeti.isRationalSupport_unequalCounts` this shows that the finiteness of the ring
cannot be omitted from `Language.isRationalSupport_iff_isRegular`. -/
theorem not_isRegular_unequalCounts {a b : ι} (hab : a ≠ b) :
    ¬(unequalCounts a b).IsRegular := by
  intro h
  -- The left quotient by `aⁿ` contains every power of `b` except `bⁿ`.
  refine Set.infinite_of_injective_forall_mem
    (f := fun n => (unequalCounts a b).leftQuotient (.replicate n a)) (fun n m hnm => ?_)
    (fun n => Set.mem_range_self _) h.finite_range_leftQuotient
  simpa [List.count_replicate, hab, hab.symm] using Language.ext_iff.mp hnm (.replicate m b)

end TauCeti
