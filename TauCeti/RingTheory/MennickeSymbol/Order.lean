/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.RingTheory.MennickeSymbol.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# The order of a Mennicke symbol

If `bⁿ ≡ 1` modulo `a`, then `[b/a]ⁿ = 1`
(`Ideal.IsMennickeSymbol.pow_eq_one_of_dvd_snd_pow_sub_one`). The order of `[b/a]` therefore
divides the exponent of `(A ⧸ a)ˣ`.

Let `A` be a localization of a ring `R` with finite quotients, and let `a` be the image of `c ∈ R`.
Then the order of `[b/a]` also divides the exponent of `(R ⧸ c)ˣ`. For `a ≠ 0` the units of `R ⧸ c`
map onto those of `A ⧸ a`. For `a = 0` the numerator `b` is a unit, and the symbol is trivial.

## Main results

* `Ideal.IsMennickeSymbol.orderOf_dvd_exponent`: the order of `[b/a]` divides the exponent of
  `(A ⧸ a)ˣ`.
* `Ideal.IsMennickeSymbol.orderOf_dvd_exponent_of_isLocalization`: over a localization of a ring `R`
  with finite quotients, the order of `[b/c]` for `c ∈ R` divides the exponent of `(R ⧸ c)ˣ`.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §3, pp. 72–74.
-/

public section

namespace Ideal.IsMennickeSymbol

variable {A C : Type*} [CommRing A] [Group C] {I : Ideal A} {s : MennickePair I → C}

/-- The order of a symbol `[b/a]` divides the exponent of `(A ⧸ a)ˣ`. -/
theorem orderOf_dvd_exponent (hs : IsMennickeSymbol s) (p : MennickePair I) :
    orderOf (s p) ∣ Monoid.exponent (A ⧸ span {p.fst})ˣ := by
  obtain ⟨u, hu⟩ := Quotient.isUnit_mk_span_singleton_iff.mpr p.isCoprime
  refine orderOf_dvd_of_pow_eq_one (hs.pow_eq_one_of_dvd_snd_pow_sub_one ?_)
  rw [← mem_span_singleton, ← Quotient.eq]
  simpa [hu] using congrArg Units.val (Monoid.pow_exponent_eq_one u)

/-- Let `A` be a localization of a ring `R` with finite quotients. The order of a symbol `[b/c]`
over `A` with `c ∈ R` divides the exponent of `(R ⧸ c)ˣ`. -/
theorem orderOf_dvd_exponent_of_isLocalization {R : Type*} [CommRing R]
    [Ring.HasFiniteQuotients R] [Algebra R A] (M : Submonoid R) [IsLocalization M A]
    (hs : IsMennickeSymbol s) {p : MennickePair I} {c : R} (hpc : p.fst = algebraMap R A c) :
    orderOf (s p) ∣ Monoid.exponent (R ⧸ span {c})ˣ := by
  by_cases hp0 : p.fst = 0
  · -- The second entry is then a unit, and the symbol is trivial.
    have hu : IsUnit p.snd := isCoprime_zero_left.mp (hp0 ▸ p.isCoprime)
    rw [hs.map_eq_one_of_dvd_snd_sub hu (by simp), orderOf_one]
    exact one_dvd _
  have hc0 : span {c} ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]
    rintro rfl
    exact hp0 (hpc.trans (map_zero _))
  -- The units of the finite ring `R ⧸ c` map onto those of `A ⧸ c`.
  let f := quotientMap (I := span {c}) (span {p.fst}) (algebraMap R A) (by
    rw [span_singleton_le_iff_mem, mem_comap, hpc]
    exact mem_span_singleton_self _)
  have hf : Function.Surjective f := fun x ↦ by
    obtain ⟨y, rfl⟩ := Ring.HasFiniteQuotients.surjective_algebraMap_quotient_of_isLocalization
      A M (by simpa using hp0) x
    exact ⟨Quotient.mk _ y, quotientMap_mk.trans (Quotient.mk_algebraMap _ _ y)⟩
  have : Finite (R ⧸ span {c}) := Ring.HasFiniteQuotients.finiteQuotient hc0
  exact (hs.orderOf_dvd_exponent p).trans
    (MonoidHom.exponent_dvd (f.surjective_units_map_of_surjective hf))

end Ideal.IsMennickeSymbol
