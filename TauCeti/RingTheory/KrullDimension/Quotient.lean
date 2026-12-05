/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.Order.KrullDimension
import TauCeti.RingTheory.Catenary
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Krull dimension and heights under quotients

For an ideal `I` of a commutative ring `R`, the quotient map `R → R ⧸ I` identifies
`Spec (R ⧸ I)` homeomorphically with the closed subset `V(I)` of `Spec R`. So the topological Krull
dimension of `V(I)` is the Krull dimension of `R ⧸ I`. Likewise, for `g ∈ R` with image `g'`, the
spectrum of `(R ⧸ I)[1/g']` embeds into `V(I) ∩ D(g)`, which bounds its Krull dimension.
Quotienting by the nilradical preserves the entire prime spectrum, hence its Krull dimension and
the height of each prime ideal. Conversely, quotients by nonzero principal ideals bound the Krull
dimension from above: the second prime of a chain contains a nonzero element, and the rest of the
chain lies over it. This is the upper-bound step of dimension counts by induction on the number of
variables.

Quotienting by an ideal `q` contained in no minimal prime lowers the height of every prime `p`
containing `q` by at least one: a chain of primes of `R ⧸ q` ending at the image of `p` pulls back
to a chain ending at `p` whose first prime contains `q`, hence is not minimal and extends by a
minimal prime below it. For `q = (r)` with `r` a non-zero-divisor, this is the height form of
Mathlib's `ringKrullDim_quotient_succ_le_of_nonZeroDivisor`, and the lower-bound step of height
counts by induction on the number of variables. In a noetherian ring Krull's principal ideal
theorem gives the reverse inequality, so the height drops by exactly one.

Quotienting by an ideal `q ≤ p` does not increase the height of the prime `p`. If `p` has finite
height, a chain of primes of length `ht p` ending at `p` starts above some minimal prime `q`, and
it lies in the interval `[q, p]` of `Spec R`, whose dimension is `ht (p ⧸ q)`; so the height of
`p` is attained on an irreducible component of `Spec R` through `p`. More generally, for ideals
`I ≤ p` the image `p / I` of `p` in `R ⧸ I` satisfies `ht I + ht (p / I) ≤ ht p`: for a prime `p`, a
chain of primes containing `I` and ending at `p` starts at a prime of height at least `ht I`.
Enlarging `I` inside `p` can only lower `ht (p / I)`.

The spectrum of a ring is pure-dimensional of dimension `d` exactly when every quotient by a
minimal prime has Krull dimension `d`: the irreducible components are the closed subsets `V(P)`
for minimal primes `P`. This gives a componentwise criterion using only quotient dimensions.

In a noetherian ring `R`, a point `p` of `Spec R` has an open neighbourhood avoiding the finitely
many irreducible components `V(q)` not through `p`. That neighbourhood is covered by the closed
sets `V(q)` with `q ≤ p`, so the local Krull dimension of `Spec R` at `p` is at most the largest
`dim (R ⧸ q)` over the minimal primes `q ≤ p`.

If `R ⧸ q` is a domain of dimension at most one, the primes containing both `q` and some `f ∉ q`
are those of the zero-dimensional noetherian ring `R ⧸ (q + (f))`, so there are only finitely
many.

## Main results

* `Ideal.topologicalKrullDim_zeroLocus`: the closed subset `V(I)` of `Spec R` has the Krull
  dimension of `R ⧸ I`.
* `Ideal.ringKrullDim_localization_away_quotient_le`: the localization `(R ⧸ I)[1/g']` has Krull
  dimension at most that of any subset of `Spec R` containing `V(I) ∩ D(g)`.
* `TauCeti.isPureDimensional_primeSpectrum_iff`: the spectrum is pure-dimensional exactly when
  every minimal-prime quotient has the prescribed dimension.
* `TauCeti.ringKrullDim_quotient_nilradical`: reduction preserves Krull dimension.
* `TauCeti.ringKrullDim_le_add_one_of_forall_ringKrullDim_quotient_le`: if every quotient by a
  nonzero principal ideal has Krull dimension at most `n`, the ring has Krull dimension at most
  `n + 1`.
* `TauCeti.ringKrullDim_quotient_add_one_le_of_lt`: for a prime `p` strictly contained in an ideal
  `q`, `ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p)`.
* `Ideal.height_map_quotientMk_nilradical`: reduction preserves the height of a prime ideal.
* `Ideal.height_map_quotientMk_add_one_le`: quotienting by an ideal contained in no minimal prime
  lowers the height of a prime containing it by at least one.
* `Ideal.height_map_quotientMk_span_singleton_add_one`: in a noetherian ring, quotienting by a
  non-zero-divisor in a prime `p` lowers the height of `p` by one.
* `Ideal.height_map_quotientMk_le`: quotienting by an ideal contained in a prime `p` does not
  increase the height of `p`.
* `Ideal.exists_mem_minimalPrimes_height_map_quotientMk_eq`: a prime `p` of finite height has the
  height of its image modulo some minimal prime `q ≤ p`.
* `Ideal.height_map_quotientMk_le_height_map_quotientMk`: for ideals `I ≤ q ≤ p`,
  `ht (p / q) ≤ ht (p / I)`.
* `Ideal.height_add_height_map_quotientMk_le`: `ht I + ht (p / I) ≤ ht p` for ideals `I ≤ p`.
* `PrimeSpectrum.coheight_eq_ringKrullDim_quotient`: the coheight of a point `p` of `Spec R` is the
  Krull dimension of `R ⧸ p`.
* `PrimeSpectrum.exists_le_and_le_ringKrullDim_quotient`: if `dim (R ⧸ I) ≥ n`, then
  `dim (R ⧸ p) ≥ n` for some prime `p ⊇ I`.
* `PrimeSpectrum.topologicalKrullDimAt_le_iSup_ringKrullDim_quotient`: in a noetherian ring, the
  local Krull dimension of `Spec R` at `p` is at most the supremum of `dim (R ⧸ q)` over the
  minimal primes `q ≤ p`.
* `Ideal.height_add_ringKrullDim_quotient_le`: `ht p + dim (R ⧸ p) ≤ dim R` for an ideal `p`.
* `Ideal.finite_setOf_le_and_mem`: in a noetherian ring, if `R ⧸ q` is a domain of
  dimension at most one, only finitely many primes contain `q` and a given `f ∉ q`.
-/

public section

namespace Ideal

open PrimeSpectrum

variable {R : Type*} [CommRing R]

/-- The closed subset `V(I)` of `Spec R` has the Krull dimension of `R ⧸ I`. -/
@[simp]
theorem topologicalKrullDim_zeroLocus (I : Ideal R) :
    topologicalKrullDim (PrimeSpectrum.zeroLocus (I : Set R)) = ringKrullDim (R ⧸ I) := by
  have hi := isClosedEmbedding_comap_of_surjective _ _ (Quotient.mk_surjective (I := I))
  have hrange :
      Set.range (PrimeSpectrum.comap (Quotient.mk I)) = PrimeSpectrum.zeroLocus (I : Set R) := by
    rw [range_comap_of_surjective _ _ Quotient.mk_surjective, mk_ker]
  rw [← topologicalKrullDim_eq_ringKrullDim]
  exact ((hi.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hrange)).symm.isHomeomorph
    |>.topologicalKrullDim_eq

/-- For an ideal `I` of `R` and `g ∈ R` with image `g'` in `R ⧸ I`, the spectrum of `(R ⧸ I)[1/g']`
embeds into `Spec R` inside `V(I) ∩ D(g)`, so its Krull dimension is at most that of any set
containing `V(I) ∩ D(g)`. -/
theorem ringKrullDim_localization_away_quotient_le (I : Ideal R) (g : R)
    {S : Set (PrimeSpectrum R)} (hS : zeroLocus (I : Set R) ∩ basicOpen g ⊆ S) :
    ringKrullDim (Localization.Away (Quotient.mk I g)) ≤ topologicalKrullDim S := by
  set g' := Quotient.mk I g
  let i := PrimeSpectrum.comap (Quotient.mk I)
  let j := PrimeSpectrum.comap (algebraMap (R ⧸ I) (Localization.Away g'))
  -- A prime of `(R ⧸ I)[1/g']` contains `I` and misses the unit `g'`.
  have hsub (y : PrimeSpectrum (Localization.Away g')) : i (j y) ∈ S :=
    hS ⟨fun a ha ↦ by simp [i, j, Quotient.eq_zero_iff_mem.mpr ha], fun h ↦
      y.isPrime.ne_top (eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit g'))⟩
  rw [← topologicalKrullDim_eq_ringKrullDim]
  exact (((isClosedEmbedding_comap_of_surjective _ _ Quotient.mk_surjective).isEmbedding.comp
    (localization_away_isOpenEmbedding _ g').isEmbedding).isInducing.codRestrict
      hsub).topologicalKrullDim_le

end Ideal

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The spectrum of a ring `R` is pure-dimensional of dimension `d` if and only if `R ⧸ P` has
Krull dimension `d` for every minimal prime `P` of `R`. -/
theorem isPureDimensional_primeSpectrum_iff {d : ℕ} :
    IsPureDimensional d (PrimeSpectrum R) ↔ ∀ P ∈ minimalPrimes R, ringKrullDim (R ⧸ P) = d := by
  simp_rw [isPureDimensional_iff, ← PrimeSpectrum.zeroLocus_minimalPrimes, Set.forall_mem_image,
    Function.comp_apply, Ideal.topologicalKrullDim_zeroLocus]

variable (R)

/-- Passing to the quotient by the nilradical preserves Krull dimension. -/
@[simp]
theorem ringKrullDim_quotient_nilradical :
    ringKrullDim (R ⧸ nilradical R) = ringKrullDim R := by
  rw [ringKrullDim_quotient, PrimeSpectrum.zeroLocus_nilradical, ringKrullDim]
  exact Order.krullDim_eq_of_orderIso OrderIso.Set.univ

variable {R}

/-- If the quotient of `R` by every nonzero principal ideal has Krull dimension at most `n`, then
`R` has Krull dimension at most `n + 1`. -/
theorem ringKrullDim_le_add_one_of_forall_ringKrullDim_quotient_le {n : ℕ∞}
    (h : ∀ f : R, f ≠ 0 → ringKrullDim (R ⧸ Ideal.span {f}) ≤ n) :
    ringKrullDim R ≤ n + 1 := by
  refine iSup_le fun l ↦ ?_
  obtain hl | hl := eq_or_ne l.length 0
  · rw [hl, Nat.cast_zero]
    exact_mod_cast (zero_le : (0 : ℕ∞) ≤ n + 1)
  -- The second prime `l 1` contains some `f ∉ l 0`; then `f ≠ 0`, and the tail of `l` is a
  -- chain in `V(f)`.
  let t : LTSeries (PrimeSpectrum R) := l.tail hl
  have h₀₁ : l.head.asIdeal < t.head.asIdeal := by
    rw [PrimeSpectrum.asIdeal_lt_asIdeal, RelSeries.head_tail, ← RelSeries.apply_zero]
    exact l.strictMono (Fin.pos_iff_ne_zero.mpr (by simpa [Fin.ext_iff] using hl))
  obtain ⟨f, hf₁, hf₀⟩ := exists_mem_notMem_of_lt h₀₁
  have hf : f ≠ 0 := by
    rintro rfl
    exact hf₀ (zero_mem _)
  let q : LTSeries (PrimeSpectrum.zeroLocus (R := R) (Ideal.span {f})) :=
    .mk t.length (fun i ↦ ⟨t i, by
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
      exact LTSeries.head_le t i hf₁⟩) fun _ _ hij ↦ Subtype.mk_lt_mk.mpr (t.strictMono hij)
  have hq : (t.length : WithBot ℕ∞) ≤ n := (Order.LTSeries.length_le_krullDim q).trans
    ((ringKrullDim_quotient _).symm.le.trans (h f hf))
  rw [show l.length = t.length + 1 by rw [RelSeries.tail_length]; omega]
  simpa using add_le_add_left hq 1

/-- If `p ⊊ q` with `p` prime, then `ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p)`. -/
theorem ringKrullDim_quotient_add_one_le_of_lt {p q : Ideal R} [p.IsPrime] (h : p < q) :
    ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p) := by
  obtain ⟨x, hxq, hxp⟩ := exists_mem_notMem_of_lt h
  refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor h.le)
    (Ideal.Quotient.factor_surjective h.le) (r := Ideal.Quotient.mk p x)
    (mem_nonZeroDivisors_of_ne_zero ?_) ?_
  · rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  · rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]

end TauCeti

namespace Ideal

variable {R : Type*} [CommRing R]

/-- The prime case of `Ideal.height_map_quotientMk_nilradical`. -/
private theorem height_map_quotientMk_nilradical_of_isPrime (p : Ideal R) [p.IsPrime] :
    (p.map (Ideal.Quotient.mk (nilradical R))).height = p.height := by
  let I : Ideal R := nilradical R
  let e : PrimeSpectrum (R ⧸ I) ≃o PrimeSpectrum R :=
    (I.primeSpectrumQuotientOrderIsoZeroLocus).trans
      ((Set.orderIsoOfEq _ _ PrimeSpectrum.zeroLocus_nilradical).trans OrderIso.Set.univ)
  have hIp : I ≤ p := nilradical_le_prime p
  let q : Ideal (R ⧸ I) := p.map (Ideal.Quotient.mk I)
  have : q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by simpa [Ideal.mk_ker] using hIp)
  have he : e ⟨q, inferInstance⟩ = (⟨p, inferInstance⟩ : PrimeSpectrum R) := by
    apply PrimeSpectrum.ext
    -- The composite `e` is definitionally contraction by `Quotient.mk I` on underlying ideals.
    -- Mathlib provides no apply lemma for this composite of the quotient-spectrum equivalence,
    -- `Set.orderIsoOfEq`, and `OrderIso.Set.univ`.
    change (p.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = p
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_of_le_left hIp
  calc
    q.height = Order.height (⟨q, inferInstance⟩ : PrimeSpectrum (R ⧸ I)) :=
      PrimeSpectrum.height_eq_orderHeight (⟨q, inferInstance⟩ : PrimeSpectrum (R ⧸ I))
    _ = Order.height (⟨p, inferInstance⟩ : PrimeSpectrum R) := by
      rw [← he, Order.height_orderIso]
    _ = p.height :=
      (PrimeSpectrum.height_eq_orderHeight (⟨p, inferInstance⟩ : PrimeSpectrum R)).symm

/-- Passing to the quotient by the nilradical preserves the height of an ideal. -/
@[simp]
theorem height_map_quotientMk_nilradical (p : Ideal R) :
    (p.map (Ideal.Quotient.mk (nilradical R))).height = p.height := by
  have hmin : (p ⊔ nilradical R).minimalPrimes = p.minimalPrimes := by
    rw [← radical_minimalPrimes (I := p ⊔ nilradical R), ← radical_minimalPrimes (I := p)]
    congr 1
    exact le_antisymm (radical_le_radical_iff.mpr (sup_le le_radical
      (radical_mono bot_le))) (radical_mono le_sup_left)
  rw [height_eq_inf_minimalPrimes (p.map _), minimalPrimes_map_of_surjective
    Quotient.mk_surjective, mk_ker, hmin, height_eq_inf_minimalPrimes p, iInf_image]
  refine iInf_congr fun P ↦ iInf_congr fun hP ↦ ?_
  have := hP.1.1
  exact height_map_quotientMk_nilradical_of_isPrime P

/-- The prime case of `Ideal.height_map_quotientMk_add_one_le`. -/
private theorem height_map_quotientMk_add_one_le_of_isPrime {p q : Ideal R} [p.IsPrime]
    (hqp : q ≤ p) (hq : ∀ m ∈ minimalPrimes R, ¬q ≤ m) :
    (p.map (Quotient.mk q)).height + 1 ≤ p.height := by
  have : (p.map (Quotient.mk q)).IsPrime := isPrime_map_quotientMk_of_isPrime hqp
  let Q : PrimeSpectrum (R ⧸ q) := ⟨_, this⟩
  let P : PrimeSpectrum R := ⟨p, ‹_›⟩
  -- A chain ending at `Q` pulls back to a chain ending at `p` whose head contains `q`; since
  -- `q` lies in no minimal prime, a minimal prime strictly below the head extends it by one.
  have key (l : LTSeries (PrimeSpectrum (R ⧸ q))) (hl : l.last = Q) :
      ∃ l' : LTSeries (PrimeSpectrum R), l'.last = P ∧ l'.length = l.length + 1 := by
    let l₁ := l.map (PrimeSpectrum.comap (Quotient.mk q))
      (RingHom.strictMono_comap_of_surjective Quotient.mk_surjective)
    obtain ⟨m, hm, hm'⟩ := exists_minimalPrimes_le (J := l₁.head.asIdeal) bot_le
    have hlt : (⟨m, hm.1.1⟩ : PrimeSpectrum R) < l₁.head := by
      refine lt_of_le_of_ne hm' fun h ↦ hq m hm ?_
      have : q ≤ l₁.head.asIdeal := by
        simpa [l₁, PrimeSpectrum.comap_asIdeal, mk_ker] using
          ker_le_comap (Quotient.mk q) (K := l.head.asIdeal)
      simpa [← h] using this
    refine ⟨l₁.cons _ hlt, ?_, by simp [l₁]⟩
    rw [RelSeries.last_cons]
    ext1
    simp [l₁, hl, Q, P, comap_map_mk hqp]
  rw [P.height_eq_orderHeight, Q.height_eq_orderHeight]
  cases h : Order.height Q using ENat.recTopCoe with
  | top =>
    rw [top_add, top_le_iff, Order.height_eq_top_iff]
    intro n
    rcases n with _ | n
    · exact ⟨RelSeries.singleton _ P, rfl, rfl⟩
    · obtain ⟨l, hl, hn⟩ := Order.height_eq_top_iff.mp h n
      obtain ⟨l', hl', hn'⟩ := key l hl
      exact ⟨l', hl', hn' ▸ hn ▸ rfl⟩
  | coe n =>
    obtain ⟨l, hl, hn⟩ := Order.exists_series_of_height_eq_coe Q h
    obtain ⟨l', hl', hn'⟩ := key l hl
    have := Order.length_le_height_last (p := l')
    rw [hl', hn', hn] at this
    exact_mod_cast this

/-- Quotienting by an ideal `q ≤ p` contained in no minimal prime of `R` lowers the height of the
ideal `p` by at least one: `ht (p ⧸ q) + 1 ≤ ht p`. -/
theorem height_map_quotientMk_add_one_le {p q : Ideal R} (hqp : q ≤ p)
    (hq : ∀ m ∈ minimalPrimes R, ¬q ≤ m) : (p.map (Quotient.mk q)).height + 1 ≤ p.height := by
  rw [height_eq_inf_minimalPrimes p]
  refine le_iInf₂ fun P hP ↦ ?_
  have := hP.1.1
  exact (add_le_add_left (height_mono (map_mono hP.1.2)) 1).trans
    (height_map_quotientMk_add_one_le_of_isPrime (hqp.trans hP.1.2) hq)

open scoped nonZeroDivisors in
/-- Quotienting by a non-zero-divisor `r` in an ideal `p` lowers the height of `p` by at least one.
The reverse inequality holds in noetherian rings, by Krull's principal ideal theorem; see
`Ideal.height_map_quotientMk_span_singleton_add_one`. -/
theorem height_map_quotientMk_span_singleton_add_one_le {r : R} (hr : r ∈ R⁰) (p : Ideal R)
    (hrp : r ∈ p) : (p.map (Quotient.mk (span {r}))).height + 1 ≤ p.height :=
  height_map_quotientMk_add_one_le ((span_singleton_le_iff_mem p).mpr hrp) fun _ hm hle ↦
    Set.disjoint_iff.mp (disjoint_nonZeroDivisors_of_mem_minimalPrimes hm)
      ⟨hle (mem_span_singleton_self r), hr⟩

open scoped nonZeroDivisors in
/-- In a noetherian ring, quotienting by a non-zero-divisor `r` in an ideal `p` lowers the height of
`p` by exactly one. -/
theorem height_map_quotientMk_span_singleton_add_one [IsNoetherianRing R] {r : R} (hr : r ∈ R⁰)
    (p : Ideal R) (hrp : r ∈ p) :
    (p.map (Quotient.mk (span {r}))).height + 1 = p.height := by
  refine (height_map_quotientMk_span_singleton_add_one_le hr p hrp).antisymm ?_
  rw [height_eq_inf_minimalPrimes (p.map _), minimalPrimes_map_of_surjective
    Quotient.mk_surjective, mk_ker, sup_eq_left.mpr ((span_singleton_le_iff_mem p).mpr hrp),
    height_eq_inf_minimalPrimes p]
  simp only [iInf_image, ENat.iInf_add]
  refine le_iInf₂ fun P hP ↦ ?_
  have := hP.1.1
  have hrP : r ∈ P := hP.1.2 hrp
  exact (iInf₂_le P hP).trans (height_le_height_add_one_of_mem hrP)

/-- The prime case of `Ideal.height_map_quotientMk_le`: a chain of primes of `R ⧸ q` ending at the
image of `p` pulls back to a chain ending at `p`. -/
private theorem height_map_quotientMk_le_of_isPrime {p q : Ideal R} [p.IsPrime] (hqp : q ≤ p) :
    (p.map (Quotient.mk q)).height ≤ p.height := by
  have : (p.map (Quotient.mk q)).IsPrime := isPrime_map_quotientMk_of_isPrime hqp
  let P : PrimeSpectrum (R ⧸ q) := ⟨_, this⟩
  have hP : PrimeSpectrum.comap (Quotient.mk q) P = (⟨p, ‹_›⟩ : PrimeSpectrum R) :=
    PrimeSpectrum.ext (comap_map_mk hqp)
  calc (p.map (Quotient.mk q)).height = Order.height P := P.height_eq_orderHeight
    _ ≤ Order.height (PrimeSpectrum.comap (Quotient.mk q) P) :=
        Order.height_le_height_apply_of_strictMono _
          (RingHom.strictMono_comap_of_surjective Quotient.mk_surjective) P
    _ = p.height := by rw [hP]; exact (PrimeSpectrum.height_eq_orderHeight _).symm

/-- Passing to the quotient by an ideal `q ≤ p` does not increase the height of the ideal `p`. -/
theorem height_map_quotientMk_le {p q : Ideal R} (hqp : q ≤ p) :
    (p.map (Quotient.mk q)).height ≤ p.height := by
  rw [height_eq_inf_minimalPrimes p]
  refine le_iInf₂ fun P hP ↦ ?_
  have := hP.1.1
  exact (height_mono (map_mono hP.1.2)).trans
    (height_map_quotientMk_le_of_isPrime (hqp.trans hP.1.2))

/-- If the prime `p` has finite height, then some minimal prime `q ≤ p` satisfies
`ht (p ⧸ q) = ht p`: the height of `p` is attained on an irreducible component of `Spec R`
through `p`. -/
theorem exists_mem_minimalPrimes_height_map_quotientMk_eq (p : Ideal R) [p.IsPrime]
    [p.FiniteHeight] :
    ∃ q ∈ minimalPrimes R, q ≤ p ∧ (p.map (Quotient.mk q)).height = p.height := by
  -- Take a chain of length `ht p` ending at `p` and a minimal prime below its first prime.
  obtain ⟨l, hl, hlen⟩ := p.exists_ltSeries_length_eq_height
  obtain ⟨q, hq, hqh⟩ := exists_minimalPrimes_le (J := l.head.asIdeal) bot_le
  let Q : PrimeSpectrum R := ⟨q, hq.1.1⟩
  have hQ : Q ≤ l.head := hqh
  have hQP : Q ≤ ⟨p, ‹_›⟩ := hl ▸ hQ.trans l.head_le_last
  refine ⟨q, hq, hQP, (height_map_quotientMk_le hQP).antisymm ?_⟩
  -- The chain `l` lies in the interval `[q, p]` of `Spec R`, whose dimension is `ht (p ⧸ q)`.
  let l' : LTSeries (Set.Icc Q ⟨p, ‹_›⟩) :=
    .mk l.length (fun i ↦ ⟨l i, hQ.trans (l.head_le i), hl ▸ l.monotone (Fin.le_last i)⟩)
      fun _ _ hij ↦ Subtype.mk_lt_mk.mpr (l.strictMono hij)
  rw [← hlen, ← WithBot.coe_le_coe, ← PrimeSpectrum.krullDim_Icc hQP]
  exact Order.LTSeries.length_le_krullDim l'

/-- The height of the image in `R ⧸ I` of a prime `p ⊇ I` is the height of `p` in the closed subset
`V(I)` of `Spec R`. -/
private theorem height_map_quotientMk_eq_height_zeroLocus {I p : Ideal R} [p.IsPrime]
    (hIp : I ≤ p) : (p.map (Quotient.mk I)).height = Order.height
      (⟨⟨p, ‹_›⟩, SetLike.coe_subset_coe.mpr hIp⟩ : PrimeSpectrum.zeroLocus (I : Set R)) := by
  -- By construction, `Spec (R ⧸ I) ≃o V(I)` sends the image of `p` to `p`.
  have h : (I.primeSpectrumQuotientOrderIsoZeroLocus.symm
      ⟨⟨p, ‹_›⟩, SetLike.coe_subset_coe.mpr hIp⟩).asIdeal = p.map (Quotient.mk I) := (rfl)
  rw [← h, PrimeSpectrum.height_eq_orderHeight, Order.height_orderIso]

/-- The prime case of `Ideal.height_map_quotientMk_le_height_map_quotientMk`: the primes
containing `q` are among those containing `I`. -/
private theorem height_map_quotientMk_le_height_map_quotientMk_of_isPrime {I q p : Ideal R}
    [p.IsPrime] (hIq : I ≤ q) (hqp : q ≤ p) :
    (p.map (Quotient.mk q)).height ≤ (p.map (Quotient.mk I)).height := by
  rw [height_map_quotientMk_eq_height_zeroLocus hqp,
    height_map_quotientMk_eq_height_zeroLocus (hIq.trans hqp)]
  exact Order.height_le_height_apply_of_strictMono
    (Set.inclusion (PrimeSpectrum.zeroLocus_anti_mono (SetLike.coe_subset_coe.mpr hIq)))
    (fun _ _ h ↦ h) _

/-- The prime case of `Ideal.height_add_height_map_quotientMk_le`: a chain of primes containing
`I` and ending at `p` starts at a prime of height at least `ht I`, and extends below by a chain of
that length. -/
private theorem height_add_height_map_quotientMk_le_of_isPrime {I p : Ideal R} [p.IsPrime]
    (hIp : I ≤ p) :
    I.height + (p.map (Quotient.mk I)).height ≤ p.height := by
  let P : PrimeSpectrum R := ⟨p, ‹_›⟩
  let x : PrimeSpectrum.zeroLocus (I : Set R) := ⟨P, SetLike.coe_subset_coe.mpr hIp⟩
  have hP : p.height = Order.height P := P.height_eq_orderHeight
  rw [height_map_quotientMk_eq_height_zeroLocus hIp, hP]
  cases h : Order.height x with
  | top =>
    -- `p` has height at least its height in `V(I)`.
    have := Order.height_le_height_apply_of_strictMono _ (Subtype.strictMono_coe _) x
    rw [h, top_le_iff] at this
    rw [add_top, top_le_iff]
    exact this
  | coe n =>
    -- A chain of length `n` in `V(I)` ending at `p` starts at a prime containing `I`.
    obtain ⟨l, hl, hlen⟩ := Order.exists_series_of_height_eq_coe x h
    let l' := l.map Subtype.val (Subtype.strictMono_coe _)
    have hI : I ≤ l'.head.asIdeal := SetLike.coe_subset_coe.mp l.head.property
    calc I.height + n ≤ Order.height l'.head + l'.length := by
          rw [← l'.head.height_eq_orderHeight]
          exact add_le_add (height_mono hI) (by simp [l', hlen])
      _ ≤ Order.height l'.last := Order.height_head_add_length_le l'
      _ = Order.height P := by simp [l', hl, x]

/-- The minimal primes of the image of an ideal `p ⊇ I` in `R ⧸ I` are the images of the minimal
primes of `p`, so `ht (p / I)` is the infimum of `ht (P / I)` over them. -/
private theorem height_map_quotientMk_eq_iInf {I p : Ideal R} (hIp : I ≤ p) :
    (p.map (Quotient.mk I)).height = ⨅ P ∈ p.minimalPrimes, (P.map (Quotient.mk I)).height := by
  rw [height_eq_inf_minimalPrimes (p.map _), minimalPrimes_map_of_surjective
    Quotient.mk_surjective, mk_ker, sup_eq_left.mpr hIp, iInf_image]

/-- For ideals `I ≤ q ≤ p`, the image of `p` in `R ⧸ q` has height at most that of its image in
`R ⧸ I`. -/
theorem height_map_quotientMk_le_height_map_quotientMk {I q p : Ideal R} (hIq : I ≤ q)
    (hqp : q ≤ p) : (p.map (Quotient.mk q)).height ≤ (p.map (Quotient.mk I)).height := by
  rw [height_map_quotientMk_eq_iInf (hIq.trans hqp)]
  refine le_iInf₂ fun P hP ↦ ?_
  have := hP.1.1
  exact (height_mono (map_mono hP.1.2)).trans
    (height_map_quotientMk_le_height_map_quotientMk_of_isPrime hIq (hqp.trans hP.1.2))

/-- For ideals `I ≤ p`, `ht I + ht (p / I) ≤ ht p`, where `p / I` is the image of `p` in `R ⧸ I`.
For a prime `p`, a chain of primes containing `I` and ending at `p` starts at a prime of height at
least `ht I`, and extends below by a chain of that length. -/
theorem height_add_height_map_quotientMk_le {I p : Ideal R} (hIp : I ≤ p) :
    I.height + (p.map (Quotient.mk I)).height ≤ p.height := by
  rw [height_eq_inf_minimalPrimes p]
  refine le_iInf₂ fun P hP ↦ ?_
  have := hP.1.1
  exact (add_le_add_right (height_mono (map_mono hP.1.2)) _).trans
    (height_add_height_map_quotientMk_le_of_isPrime (hIp.trans hP.1.2))

end Ideal

namespace PrimeSpectrum

variable {R : Type*} [CommRing R]

/-- The dimension of a prime's closure in the spectrum is the Krull dimension of its quotient. -/
theorem topologicalKrullDim_closure_singleton (p : PrimeSpectrum R) :
    topologicalKrullDim (closure ({p} : Set (PrimeSpectrum R))) = ringKrullDim (R ⧸ p.asIdeal) := by
  rw [PrimeSpectrum.closure_singleton, Ideal.topologicalKrullDim_zeroLocus]

/-- The coheight of a point `p` of `Spec R`, the supremum of the lengths of chains of primes
starting at `p`, is the Krull dimension of `R ⧸ p`. -/
theorem coheight_eq_ringKrullDim_quotient (p : PrimeSpectrum R) :
    (Order.coheight p : WithBot ℕ∞) = ringKrullDim (R ⧸ p.asIdeal) := by
  have : Set.Ici p = zeroLocus (p.asIdeal : Set R) := by
    ext x
    rw [Set.mem_Ici, mem_zeroLocus, SetLike.coe_subset_coe, asIdeal_le_asIdeal]
  rw [Order.coheight_eq_krullDim_Ici, ringKrullDim_quotient, this]

/-- If `R ⧸ I` has Krull dimension at least `n`, then so does `R ⧸ p` for some prime `p` of `R`
containing `I`. -/
theorem exists_le_and_le_ringKrullDim_quotient {I : Ideal R} {n : ℕ}
    (h : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I)) :
    ∃ p : PrimeSpectrum R, I ≤ p.asIdeal ∧ (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p.asIdeal) := by
  rw [ringKrullDim_quotient, Order.le_krullDim_iff] at h
  obtain ⟨l, rfl⟩ := h
  refine ⟨l.head.val, (mem_zeroLocus _ _).1 l.head.property, ?_⟩
  rw [← coheight_eq_ringKrullDim_quotient]
  exact WithBot.coe_le_coe.2 (Order.length_le_coheight_head.trans
    (Order.coheight_le_coheight_apply_of_strictMono _ (Subtype.strictMono_coe _) _))

open Topology TauCeti in
/-- In a noetherian ring `R`, the local Krull dimension of `Spec R` at a point `p` is at most the
largest Krull dimension `dim (R ⧸ q)` of an irreducible component `V(q)` of `Spec R` through `p`. -/
theorem topologicalKrullDimAt_le_iSup_ringKrullDim_quotient [IsNoetherianRing R]
    (p : PrimeSpectrum R) :
    topologicalKrullDimAt (PrimeSpectrum R) p ≤
      ⨆ (q : Ideal R) (_ : q ∈ minimalPrimes R) (_ : q ≤ p.asIdeal), ringKrullDim (R ⧸ q) := by
  -- The open neighbourhood `U` of `p` avoiding the finitely many components `V(q)` not through
  -- `p` is covered by the components `V(q)` through `p`.
  let S := {q ∈ minimalPrimes R | ¬q ≤ p.asIdeal}
  have hS : S.Finite := (minimalPrimes.finite_of_isNoetherianRing R).subset (Set.sep_subset _ _)
  let U : Set (PrimeSpectrum R) := (⋃ q ∈ S, zeroLocus (q : Set R))ᶜ
  have hU : IsOpen U := (hS.isClosed_biUnion fun _ _ ↦ isClosed_zeroLocus _).isOpen_compl
  have hpU : p ∈ U := by
    simp only [U, S, Set.mem_compl_iff, Set.mem_iUnion, mem_zeroLocus, SetLike.coe_subset_coe]
    exact fun ⟨_, ⟨_, h⟩, h'⟩ ↦ h h'
  let T := {q ∈ minimalPrimes R | q ≤ p.asIdeal}
  have : Finite T :=
    ((minimalPrimes.finite_of_isNoetherianRing R).subset (Set.sep_subset _ _)).to_subtype
  refine (topologicalKrullDimAt_le_of_isOpen hU hpU).trans ?_
  rw [topologicalKrullDim_eq_iSup_of_isClosed
    (fun q : T ↦ (Subtype.val ⁻¹' zeroLocus (q.val : Set R) : Set U))
    (fun q ↦ (isClosed_zeroLocus _).preimage continuous_subtypeVal) ?_]
  · refine iSup_le fun q ↦ ?_
    rw [IsEmbedding.subtypeVal.topologicalKrullDim_preimage, Subtype.range_coe]
    refine (IsEmbedding.inclusion Set.inter_subset_left).isInducing.topologicalKrullDim_le.trans
      ?_
    rw [Ideal.topologicalKrullDim_zeroLocus]
    exact le_iSup₂_of_le q.val q.property.1 (le_iSup_of_le q.property.2 le_rfl)
  · intro x
    obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ x.val.asIdeal)
    refine ⟨⟨q, hq, ?_⟩, (mem_zeroLocus _ _).2 hqx⟩
    by_contra h
    exact x.property (Set.mem_biUnion (x := q) ⟨hq, h⟩ ((mem_zeroLocus _ _).2 hqx))

end PrimeSpectrum

namespace Ideal

variable {R : Type*} [CommRing R]

/-- For an ideal `p` of a commutative ring `R`, `ht p + dim (R ⧸ p) ≤ dim R`. -/
theorem height_add_ringKrullDim_quotient_le (p : Ideal R) :
    p.height + ringKrullDim (R ⧸ p) ≤ ringKrullDim R := by
  rcases isEmpty_or_nonempty (PrimeSpectrum (R ⧸ p)) with h | h
  · rw [ringKrullDim, Order.krullDim_eq_bot]
    simp
  rw [ringKrullDim, Order.krullDim_eq_iSup_coheight, ← WithBot.coe_iSup (OrderTop.bddAbove _),
    ← WithBot.coe_add, ENat.add_iSup, WithBot.coe_iSup (OrderTop.bddAbove _)]
  refine iSup_le fun Q ↦ ?_
  let P : PrimeSpectrum R := PrimeSpectrum.comap (Ideal.Quotient.mk p) Q
  have hpP : p ≤ P.asIdeal := by
    simpa [P, PrimeSpectrum.comap_asIdeal, mk_ker] using
      ker_le_comap (Ideal.Quotient.mk p) (K := Q.asIdeal)
  have h1 : Order.coheight Q ≤ Order.coheight P :=
    Order.coheight_le_coheight_apply_of_strictMono _
      (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective) Q
  calc ((p.height + Order.coheight Q : ℕ∞) : WithBot ℕ∞)
      ≤ ((Order.height P + Order.coheight P : ℕ∞) : WithBot ℕ∞) := by
        rw [← PrimeSpectrum.height_eq_orderHeight]
        exact_mod_cast add_le_add (height_mono hpP) h1
    _ ≤ ringKrullDim R := by
        have : Nonempty (PrimeSpectrum R) := ⟨P⟩
        rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
        exact_mod_cast le_iSup (fun a : PrimeSpectrum R ↦ Order.height a + Order.coheight a) P

/-- In a noetherian ring `R`, if `R ⧸ q` is a domain of dimension at most one, only finitely many
primes contain both `q` and a given element `f ∉ q`: the quotient `R ⧸ (q + (f))` of `R ⧸ q` by a
nonzerodivisor has dimension zero, so it is artinian. -/
theorem finite_setOf_le_and_mem [IsNoetherianRing R] (q : Ideal R) [q.IsPrime]
    [Ring.KrullDimLE 1 (R ⧸ q)] {f : R} (hf : f ∉ q) :
    {p : PrimeSpectrum R | q ≤ p.asIdeal ∧ f ∈ p.asIdeal}.Finite := by
  have hf' : Quotient.mk q f ∈ nonZeroDivisors (R ⧸ q) :=
    mem_nonZeroDivisors_of_ne_zero (Quotient.eq_zero_iff_mem.not.mpr hf)
  have h := (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hf').trans
    (Ring.krullDimLE_iff.mp ‹Ring.KrullDimLE 1 (R ⧸ q)›)
  rw [← Set.image_singleton, ← map_span, ← ringKrullDim_eq_of_ringEquiv
    (DoubleQuot.quotQuotEquivQuotSup q (span {f})).symm] at h
  have : Ring.KrullDimLE 0 (R ⧸ q ⊔ span {f}) := Ring.krullDimLE_iff.mpr <|
    ENat.WithBot.add_le_add_one_right_iff.mp (by simpa using h)
  have := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero (R := R ⧸ q ⊔ span {f})
  -- The primes in question are those containing `q + (f)`, which come from `R ⧸ (q + (f))`.
  refine (Set.finite_range (PrimeSpectrum.comap (Quotient.mk (q ⊔ span {f})))).subset
    fun p hp ↦ ?_
  rw [range_comap_of_surjective _ _ Quotient.mk_surjective, mk_ker,
    PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  exact sup_le hp.1 ((span_singleton_le_iff_mem _).mpr hp.2)

end Ideal
