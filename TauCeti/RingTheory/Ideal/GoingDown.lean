/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Minimal primes and heights under going down

If an `R`-algebra `S` satisfies going down, then for every ideal `I` of `R`, the contraction of a
minimal prime over `I S` is a minimal prime over `I`: a strictly smaller prime of `R` containing
`I` would lift, by going down, to a strictly smaller prime of `S` containing `I S`. Taking
`I = ⊥`, minimal primes of `S` contract to minimal primes of `R`. Flat algebras satisfy going down
(`Algebra.HasGoingDown.of_flat`), so geometrically a flat morphism of affine schemes sends generic
points of irreducible components to generic points of irreducible components.

Going down also does not lower heights: it lifts every chain of primes of `R` ending at `P ∩ R` to
a chain of the same length ending at a prime `P` of `S`, so `ht (P ∩ R) ≤ ht P`, and the same
holds for every ideal `P` by passing to its minimal primes. Unlike Mathlib's
`Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown`, this needs no Noetherian hypothesis.

A nontrivial algebra with going down over a domain has a prime over the zero ideal, so it contains
the domain. Going down over `R` also implies going down over every `R`-algebra `R'` between `R` and
`S` with `Spec R' → Spec R` injective, for instance a localization or a quotient of `R`.

## Main results

* `Algebra.HasGoingDown.tower_top_of_comap_injective`: in a tower `R → R' → S` with
  `Spec R' → Spec R` injective, going down for `S` over `R` implies going down for `S` over `R'`.
* `Algebra.HasGoingDown.injective_algebraMap`: a domain injects into every nontrivial algebra with
  going down over it.
* `Ideal.hasGoingDown_quotient`: going down survives quotienting by an ideal of the base.
* `Ideal.under_mem_minimalPrimes_of_mem_minimalPrimes_map`: under going down, minimal primes
  over `I S` contract to minimal primes over `I`.
* `Ideal.under_mem_minimalPrimes`: under going down, minimal primes contract to minimal primes.
* `Ideal.height_under_le_height_of_hasGoingDown`: under going down, `ht (P ∩ R) ≤ ht P`.
-/

public section

namespace Algebra.HasGoingDown

/-- Let `R → R' → S` be a tower such that primes of `R'` are determined by their contractions to
`R`, for instance with `R'` a localization or a quotient of `R`, or a purely inseparable field
extension. If `S` satisfies going down over `R`, then it satisfies going down over `R'`. -/
theorem tower_top_of_comap_injective {R R' S : Type*} [CommRing R] [CommRing R'] [CommRing S]
    [Algebra R R'] [Algebra R S] [Algebra R' S] [IsScalarTower R R' S] [HasGoingDown R S]
    (h : Function.Injective (PrimeSpectrum.comap (algebraMap R R'))) : HasGoingDown R' S where
  exists_ideal_le_liesOver_of_lt {p} _ Q _ hlt := by
    have hle : p.under R ≤ Q.under R := by
      rw [← Ideal.under_under (B := R') Q]
      exact Ideal.comap_mono hlt.le
    obtain ⟨P, hPQ, hP, hPp⟩ :=
      Q.exists_ideal_le_liesOver_of_le (p := p.under R) (q := Q.under R) hle
    -- `p` and `P ∩ R'` are primes of `R'` with the same contraction to `R`.
    have heq : PrimeSpectrum.comap (algebraMap R R') ⟨p, ‹_›⟩ =
        PrimeSpectrum.comap (algebraMap R R') ⟨P.under R', inferInstance⟩ := by
      rw [PrimeSpectrum.ext_iff, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal,
        ← Ideal.under_def, ← Ideal.under_def, Ideal.under_under, ← hPp.over]
    exact ⟨P, hPQ, hP, ⟨congrArg PrimeSpectrum.asIdeal (h heq)⟩⟩

/-- If a nontrivial algebra `S` over a domain `R` satisfies going down, then `R → S` is injective:
some prime of `S` lies over the zero ideal. -/
theorem injective_algebraMap (R S : Type*) [CommRing R] [IsDomain R] [CommRing S] [Nontrivial S]
    [Algebra R S] [HasGoingDown R S] : Function.Injective (algebraMap R S) := by
  obtain ⟨Q, _⟩ := Ideal.exists_maximal S
  obtain ⟨P, -, _, hP⟩ :=
    Q.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal R)) (q := Q.under R) bot_le
  rw [RingHom.injective_iff_ker_eq_bot, ← le_bot_iff]
  exact (Ideal.ker_le_comap _).trans_eq hP.over.symm

end Algebra.HasGoingDown

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.HasGoingDown R S]

/-- Going down is preserved by quotienting the base by an ideal and the algebra by its extension. -/
theorem hasGoingDown_quotient (I : Ideal R) :
    Algebra.HasGoingDown (R ⧸ I) (S ⧸ I.map (algebraMap R S)) := by
  let r := Ideal.Quotient.mk I
  let s := Ideal.Quotient.mk (I.map (algebraMap R S))
  let f := algebraMap R S
  let g := algebraMap (R ⧸ I) (S ⧸ I.map f)
  have hcomm : g.comp r = s.comp f :=
    RingHom.ext Ideal.Quotient.algebraMap_quotient_map_quotient
  constructor
  intro p hp Q hQ hpQ
  let p₀ := p.comap r
  let Q₀ := Q.comap s
  have : p₀.IsPrime := comap_isPrime _ _
  have : Q₀.IsPrime := comap_isPrime _ _
  have hle : p₀ ≤ Q₀.under R := by
    rw [under_def, comap_comap, ← hcomm, ← comap_comap]
    exact comap_mono hpQ.le
  obtain ⟨P₀, hP₀Q₀, hP₀, hP₀p₀⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (R := R) (S := S) (q := Q₀.under R) Q₀ hle
  have hI : I ≤ p₀ := mk_ker.symm.trans_le (ker_le_comap r)
  have hIS : I.map f ≤ P₀ :=
    map_le_iff_le_comap.mpr (hI.trans_eq hP₀p₀.over)
  have hlo := liesOver_map_quotientMk_map (P := P₀) hI
  rw [map_comap_of_surjective r Ideal.Quotient.mk_surjective] at hlo
  exact ⟨P₀.map s, map_le_iff_le_comap.mpr hP₀Q₀, isPrime_map_quotientMk_of_isPrime hIS, hlo⟩

/-- If `S` satisfies going down over `R`, then for an ideal `I` of `R`, the contraction of a
minimal prime over `I S` is a minimal prime over `I`. -/
theorem under_mem_minimalPrimes_of_mem_minimalPrimes_map {I : Ideal R} {Q : Ideal S}
    (hQ : Q ∈ (I.map (algebraMap R S)).minimalPrimes) : Q.under R ∈ I.minimalPrimes := by
  have : Q.IsPrime := hQ.1.1
  refine ⟨⟨comap_isPrime Q _, le_comap_of_map_le hQ.1.2⟩, fun P hP hle ↦ ?_⟩
  have : P.IsPrime := hP.1
  by_contra hne
  obtain ⟨Q', hQ'Q, hQ', hQ'P⟩ := exists_ideal_lt_liesOver_of_lt Q (hle.lt_of_not_ge hne)
  exact hQ'Q.not_ge (hQ.2 ⟨hQ', map_le_of_le_comap (hP.2.trans_eq hQ'P.over)⟩ hQ'Q.le)

/-- If `S` satisfies going down over `R`, then the contraction of a minimal prime of `S` is a
minimal prime of `R`. -/
theorem under_mem_minimalPrimes {Q : Ideal S} (hQ : Q ∈ minimalPrimes S) :
    Q.under R ∈ minimalPrimes R :=
  under_mem_minimalPrimes_of_mem_minimalPrimes_map (I := ⊥) (by rwa [map_bot])

/-- Going down does not lower heights: every ideal `P` of `S` has height at least that of
`P ∩ R`. -/
theorem height_under_le_height_of_hasGoingDown (P : Ideal S) : (P.under R).height ≤ P.height := by
  -- It suffices to treat the minimal primes `Q` of `P`, which lie over primes containing `P ∩ R`.
  rw [P.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun Q hQ ↦ ?_
  have := hQ.1.1
  have hPQ : P.under R ≤ Q.under R := by
    rw [Ideal.under_def, Ideal.under_def]
    exact Ideal.comap_mono hQ.1.2
  refine (Ideal.height_mono hPQ).trans ?_
  rw [PrimeSpectrum.height_eq_orderHeight (⟨Q.under R, inferInstance⟩ : PrimeSpectrum R),
    PrimeSpectrum.height_eq_orderHeight (⟨Q, ‹_›⟩ : PrimeSpectrum S)]
  -- Going down lifts a chain of primes ending at `Q ∩ R` to a chain of the same length ending
  -- at `Q`.
  refine Order.height_le fun l hl ↦ ?_
  have : Q.LiesOver l.last.asIdeal := ⟨by rw [hl]⟩
  obtain ⟨L, hlen, hlast, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l Q
  rw [← hlen, ← hlast]
  exact Order.length_le_height_last

end Ideal
