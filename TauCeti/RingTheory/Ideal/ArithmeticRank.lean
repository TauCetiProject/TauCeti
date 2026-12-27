/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Data.ENat.Lattice
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Ideal.Maps

/-!
# The arithmetic rank of an ideal

The *arithmetic rank* `ara I` of an ideal `I` of a commutative semiring `R` is the least number
of elements of `R` generating an ideal with the same radical as `I`, and `⊤` when no finite family
does. It depends only on the radical of `I`, so for a ring it is an invariant of the closed subset
`V(I)` of `Spec R`: the least number of hypersurfaces cutting out `V(I)` set-theoretically.

It is at most the number of generators of `I`. In a Noetherian ring Krull's height theorem bounds
it below by the height of `I`, and in a Noetherian local ring the maximal ideal has arithmetic
rank equal to its height, the Krull dimension: a system of parameters generates an ideal with
radical `𝔪`.

The arithmetic rank bounds the cohomological dimension of `I`, since the Čech complex of `r`
elements generating `I` up to radical has length `r`. Through that bound it enters Grothendieck's
connectedness theorem, which compares the connectedness dimensions of a complete local ring `A`
and of `A ⧸ I`.

## Main definitions

* `Ideal.arithmeticRank I`: the arithmetic rank of `I`, in `ℕ∞`.

## Main results

* `Ideal.arithmeticRank_le_card`, `Ideal.arithmeticRank_le_card_of_fintype`: a finite family
  generating an ideal with radical `√I` bounds the arithmetic rank.
* `Ideal.exists_card_eq_arithmeticRank`: a finite arithmetic rank is attained.
* `Ideal.arithmeticRank_map_le`: the arithmetic rank does not increase under extension along a
  ring homomorphism.
* `Ideal.arithmeticRank_congr`: the arithmetic rank depends only on the radical.
* `Ideal.arithmeticRank_eq_zero_iff`: `ara I = 0` exactly when `I` consists of nilpotents.
* `Ideal.height_le_arithmeticRank`: in a Noetherian ring, `ht I ≤ ara I` for proper `I`.
* `IsLocalRing.maximalIdeal_arithmeticRank_eq_height`: in a Noetherian local ring, `ara 𝔪 = ht 𝔪`.

## References

* M. P. Brodmann and R. Y. Sharp, *Local cohomology*, 2nd ed., Cambridge University Press (2013),
  §3.3 (arithmetic rank and the Čech complex) and Chapter 19 (connectivity).
* [Stacks Project, Lemma 52.14.1](https://stacks.math.columbia.edu/tag/0ECR).
-/

public section

namespace Ideal

variable {R : Type*} [CommSemiring R] {I J : Ideal R}

/-- The **arithmetic rank** of an ideal `I`: the least number of elements generating an ideal
with the same radical as `I`, or `⊤` if no finite family does. -/
noncomputable def arithmeticRank (I : Ideal R) : ℕ∞ :=
  ⨅ s : {s : Finset R // (span (s : Set R)).radical = I.radical}, (s.val.card : ℕ∞)

/-- A finite set generating an ideal with the radical of `I` bounds the arithmetic rank of `I`. -/
theorem arithmeticRank_le_card {s : Finset R} (hs : (span (s : Set R)).radical = I.radical) :
    I.arithmeticRank ≤ s.card :=
  iInf_le (fun s : {s : Finset R // (span (s : Set R)).radical = I.radical} ↦ (s.val.card : ℕ∞))
    ⟨s, hs⟩

/-- A finite family generating an ideal with the radical of `I` bounds the arithmetic rank of `I`
by its length. -/
theorem arithmeticRank_le_card_of_fintype {ι : Type*} [Fintype ι] (f : ι → R)
    (hf : (span (Set.range f)).radical = I.radical) : I.arithmeticRank ≤ Fintype.card ι := by
  classical
  refine (arithmeticRank_le_card (s := Finset.univ.image f) ?_).trans ?_
  · simpa using hf
  · exact_mod_cast Finset.card_image_le

/-- The arithmetic rank is finite exactly when some finite set generates an ideal with the
radical of `I`. -/
theorem arithmeticRank_ne_top_iff :
    I.arithmeticRank ≠ ⊤ ↔ ∃ s : Finset R, (span (s : Set R)).radical = I.radical := by
  rw [arithmeticRank, ENat.iInf_natCast_ne_top, nonempty_subtype]

/-- A finite arithmetic rank is the cardinality of a set generating an ideal with the radical
of `I`. -/
theorem exists_card_eq_arithmeticRank (h : I.arithmeticRank ≠ ⊤) :
    ∃ s : Finset R, (span (s : Set R)).radical = I.radical ∧ (s.card : ℕ∞) = I.arithmeticRank := by
  have : Nonempty {s : Finset R // (span (s : Set R)).radical = I.radical} := by
    rwa [arithmeticRank, ENat.iInf_natCast_ne_top] at h
  obtain ⟨⟨s, hs⟩, h⟩ := ENat.exists_eq_iInf
    (fun s : {s : Finset R // (span (s : Set R)).radical = I.radical} ↦ (s.val.card : ℕ∞))
  exact ⟨s, hs, h⟩

/-- The arithmetic rank is at most `n` exactly when at most `n` elements generate an ideal with
the radical of `I`. -/
theorem arithmeticRank_le_iff {n : ℕ} :
    I.arithmeticRank ≤ n ↔ ∃ s : Finset R, s.card ≤ n ∧ (span (s : Set R)).radical = I.radical := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hn, hs⟩ ↦ (arithmeticRank_le_card hs).trans (by exact_mod_cast hn)⟩
  obtain ⟨s, hs, hcard⟩ := exists_card_eq_arithmeticRank (h.trans_lt (ENat.natCast_lt_top n)).ne
  exact ⟨s, by exact_mod_cast hcard.trans_le h, hs⟩

/-- The arithmetic rank depends only on the radical. -/
theorem arithmeticRank_congr (h : I.radical = J.radical) :
    I.arithmeticRank = J.arithmeticRank := by
  rw [arithmeticRank, arithmeticRank, h]

@[simp]
theorem arithmeticRank_radical : I.radical.arithmeticRank = I.arithmeticRank :=
  arithmeticRank_congr (radical_idem I)

/-- An ideal has arithmetic rank zero exactly when it consists of nilpotent elements. -/
theorem arithmeticRank_eq_zero_iff : I.arithmeticRank = 0 ↔ I ≤ nilradical R := by
  -- A set of zero elements is empty and generates `⊥`, whose radical is the nilradical.
  have hnil : (⊥ : Ideal R).radical = nilradical R := by
    ext x
    rw [mem_nilradical, mem_radical_iff, IsNilpotent]
    simp only [Submodule.mem_bot]
  have : (⊥ : Ideal R).radical = I.radical ↔ I ≤ (⊥ : Ideal R).radical :=
    ⟨fun h ↦ le_radical.trans h.ge,
      fun h ↦ le_antisymm (radical_mono bot_le) (radical_le_radical_iff.mpr h)⟩
  rw [arithmeticRank, ENat.iInf_eq_zero, ← hnil, ← this]
  simp only [Subtype.exists, Nat.cast_eq_zero, Finset.card_eq_zero, exists_prop, exists_eq_right,
    Finset.coe_empty, span_empty]

@[simp]
theorem arithmeticRank_bot : (⊥ : Ideal R).arithmeticRank = 0 :=
  arithmeticRank_eq_zero_iff.mpr bot_le

/-- The ideal generated by a finite set has arithmetic rank at most its cardinality. -/
theorem arithmeticRank_span_le (s : Finset R) : (span (s : Set R)).arithmeticRank ≤ s.card :=
  arithmeticRank_le_card rfl

/-- Extending an ideal along a ring homomorphism does not increase the arithmetic rank. -/
theorem arithmeticRank_map_le {S : Type*} [CommSemiring S] (I : Ideal R) (f : R →+* S) :
    (I.map f).arithmeticRank ≤ I.arithmeticRank := by
  classical
  by_cases h : I.arithmeticRank = ⊤
  · exact h ▸ le_top
  obtain ⟨s, hs, hcard⟩ := exists_card_eq_arithmeticRank h
  rw [← hcard]
  refine (arithmeticRank_le_card (s := s.image f) ?_).trans (by exact_mod_cast s.card_image_le)
  rw [Finset.coe_image, ← map_span, ← radical_map_radical, hs, radical_map_radical]

theorem arithmeticRank_span_singleton_le (x : R) : (span {x}).arithmeticRank ≤ 1 := by
  simpa using arithmeticRank_span_le {x}

/-- A principal ideal generated by a non-nilpotent element has arithmetic rank one. -/
theorem arithmeticRank_span_singleton {x : R} (hx : ¬IsNilpotent x) :
    (span {x}).arithmeticRank = 1 := by
  refine le_antisymm (arithmeticRank_span_singleton_le x) (Order.one_le_iff_ne_zero.mpr ?_)
  simpa [arithmeticRank_eq_zero_iff, span_le, mem_nilradical] using hx

/-- A finitely generated ideal has arithmetic rank at most its minimal number of generators. -/
theorem arithmeticRank_le_spanFinrank (hI : I.FG) : I.arithmeticRank ≤ I.spanFinrank := by
  obtain ⟨s, hcard, hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hI
  rw [← hcard]
  exact arithmeticRank_le_card (by rw [← hs])

theorem arithmeticRank_ne_top_of_fg (hI : I.FG) : I.arithmeticRank ≠ ⊤ :=
  ((arithmeticRank_le_spanFinrank hI).trans_lt (ENat.natCast_lt_top _)).ne

theorem arithmeticRank_ne_top [IsNoetherianRing R] (I : Ideal R) : I.arithmeticRank ≠ ⊤ :=
  arithmeticRank_ne_top_of_fg (IsNoetherian.noetherian I)

end Ideal

namespace Ideal

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- **Krull's height theorem** for the arithmetic rank: in a Noetherian ring a proper ideal has
height at most its arithmetic rank. -/
theorem height_le_arithmeticRank [IsNoetherianRing R] (hI : I ≠ ⊤) :
    I.height ≤ I.arithmeticRank := by
  obtain ⟨s, hs, hcard⟩ := exists_card_eq_arithmeticRank (arithmeticRank_ne_top I)
  have hne : span (s : Set R) ≠ ⊤ := by
    rwa [Ne, ← radical_eq_top, hs, radical_eq_top]
  rw [← hcard, ← height_radical, ← hs, height_radical]
  exact height_span_le_card_of_span_ne_top hne

end Ideal

namespace IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- In a Noetherian local ring the maximal ideal has arithmetic rank equal to its height: some
system of parameters generates an ideal with radical `𝔪`. -/
theorem maximalIdeal_arithmeticRank_eq_height :
    (maximalIdeal R).arithmeticRank = (maximalIdeal R).height := by
  refine le_antisymm ?_ (Ideal.height_le_arithmeticRank Ideal.IsPrime.ne_top')
  obtain ⟨s, hs, hcard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal R)
  refine hcard ▸ Ideal.arithmeticRank_le_card ?_
  rw [(maximalIdeal.isMaximal R).isPrime.radical]
  refine le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).mpr hs.1.2) ?_
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun J ⟨hsJ, hJ⟩ ↦ hs.2 ⟨hJ, hsJ⟩ (le_maximalIdeal hJ.ne_top)

/-- In a Noetherian local ring the maximal ideal has arithmetic rank equal to the Krull
dimension. -/
theorem maximalIdeal_arithmeticRank_eq_ringKrullDim :
    ((maximalIdeal R).arithmeticRank : WithBot ℕ∞) = ringKrullDim R := by
  rw [maximalIdeal_arithmeticRank_eq_height, maximalIdeal_height_eq_ringKrullDim]

end IsLocalRing
