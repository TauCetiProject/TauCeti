/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.Catenary
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.Order.KrullDimension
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
theorem gives the reverse inequality, so the height drops by exactly one. In the same way, in a
noetherian ring, adding an element of the Jacobson radical of an ideal to it lowers the dimension of
the quotient by at most one.

In a noetherian Jacobson ring the drop characterizes such ideals: if `I` lies in a minimal prime
`q`, a maximal ideal over `q` containing no other minimal prime has the same height before and
after quotienting by `I`. So `I` lies in no minimal prime exactly when `ht (m / I) < ht m` for every
maximal ideal `m ⊇ I`, the local form of the statement that `V(I)` contains no irreducible
component of `Spec R`.

Quotienting by an ideal `q ≤ p` does not increase the height of the prime `p`. More generally, for
a prime `p` containing an ideal `I`, a chain of primes of `R ⧸ I` ending at the image of `p` pulls
back to a chain of primes containing `I` and ending at `p`, so `ht I + ht (p / I) ≤ ht p`, and
enlarging `I` does not increase the height of the image of `p`. Both extend to an arbitrary ideal
`p ⊇ I` through its minimal primes. If `p` has finite
height, a chain of primes of length `ht p` ending at `p` starts above some minimal prime `q`, and
it lies in the interval `[q, p]` of `Spec R`, whose dimension is `ht (p ⧸ q)`; so the height of
`p` is attained on an irreducible component of `Spec R` through `p`.

The spectrum of a ring is pure-dimensional of dimension `d` exactly when every quotient by a
minimal prime has Krull dimension `d`: the irreducible components are the closed subsets `V(P)`
for minimal primes `P`. This gives a componentwise criterion using only quotient dimensions. For
an irreducible spectrum, for instance that of a domain, the criterion says that the ring has
Krull dimension `d`.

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
* `Ideal.ringKrullDim_quotient_quotient_map_ker`: for a surjection `f : R → S`, the dimension of
  `R ⧸ (I + ker f)`, written as an iterated quotient, is that of `S ⧸ f(I) S`.
* `TauCeti.isPureDimensional_primeSpectrum_iff`: the spectrum is pure-dimensional exactly when
  every minimal-prime quotient has the prescribed dimension.
* `TauCeti.isPureDimensional_primeSpectrum_iff_ringKrullDim_eq`: an irreducible spectrum is pure
  of dimension `d` exactly when the ring has Krull dimension `d`.
* `TauCeti.ringKrullDim_quotient_nilradical`: reduction preserves Krull dimension.
* `TauCeti.ringKrullDim_quotient_radical`: the quotients by an ideal and by its radical have the
  same Krull dimension.
* `TauCeti.ringKrullDim_quotient_inf`: the dimension of `R ⧸ (I ⊓ J)` is the maximum of the
  dimensions of `R ⧸ I` and `R ⧸ J`.
* `TauCeti.height_map_quotientMk_maximalIdeal_eq_ringKrullDim`: for a proper ideal `J` of a local
  ring `R`, the height of the maximal ideal of `R ⧸ J` is the dimension of `R ⧸ J`.
* `TauCeti.ringKrullDim_le_add_one_of_forall_ringKrullDim_quotient_le`: if every quotient by a
  nonzero principal ideal has Krull dimension at most `n`, the ring has Krull dimension at most
  `n + 1`.
* `TauCeti.ringKrullDim_le_of_forall_ringKrullDim_quotient_le`: a common bound for the Krull
  dimensions of the quotients by the prime ideals bounds the Krull dimension of the ring.
* `TauCeti.ringKrullDim_quotient_add_one_le_of_lt`: for a prime `p` strictly contained in an ideal
  `q`, `ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p)`.
* `TauCeti.ringKrullDim_quotient_add_one_le_of_ne_bot`: in a domain, quotienting by a nonzero
  ideal lowers the dimension by at least one.
* `Ideal.ringKrullDim_quotient_le_ringKrullDim_quotient_sup_add_one`: in a noetherian ring, adding
  an element of the Jacobson radical of an ideal `q` to `q` lowers `dim (R ⧸ q)` by at most one.
* `Ideal.mem_minimalPrimes_of_forall_ringKrullDim_quotient_le`: a prime `p ⊇ I` of finite
  dimension at least that of every prime between `I` and `p` is a minimal prime of `I`.
* `Ideal.height_comap_map_quotientMk_of_surjective`: contracting both ideals along a
  surjection preserves the height of one modulo the other.
* `Ideal.height_map_quotientMk_ker_of_surjective`: for a surjection `f : R → S`, the height of
  the image of an ideal of `R` modulo `ker f` is the height of its image in `S`.
* `Ideal.height_map_quotientMk_nilradical`: reduction preserves the height of a prime ideal.
* `Ideal.height_map_quotientMk_add_one_le`: quotienting by an ideal contained in no minimal prime
  lowers the height of a prime containing it by at least one.
* `Ideal.forall_isMaximal_height_map_quotientMk_lt_iff`: in a noetherian Jacobson ring, an ideal
  `I` lies in no minimal prime exactly when `ht (m / I) < ht m` for every maximal ideal `m ⊇ I`.
* `Ideal.height_map_quotientMk_span_singleton_add_one`: in a noetherian ring, quotienting by a
  non-zero-divisor in a prime `p` lowers the height of `p` by one.
* `Ideal.ringKrullDim_localization_quotient_span_singleton_add_one`: the same in terms of the
  Krull dimensions of the local rings.
* `Ideal.height_map_quotientMk_le`: quotienting by an ideal contained in a prime `p` does not
  increase the height of `p`.
* `Ideal.height_add_height_map_quotientMk_le`: `ht I + ht (p / I) ≤ ht p` for ideals `I ≤ p`.
* `Ideal.height_map_quotientMk_le_height_map_quotientMk`: `ht (p / J) ≤ ht (p / I)` for ideals
  `I ≤ J ≤ p`.
* `Ideal.exists_mem_minimalPrimes_height_map_quotientMk_eq`: a prime `p` of finite height has the
  height of its image modulo some minimal prime `q ≤ p`.
* `PrimeSpectrum.coheight_eq_ringKrullDim_quotient`: the coheight of a point `p` of `Spec R` is the
  Krull dimension of `R ⧸ p`.
* `PrimeSpectrum.exists_le_and_le_ringKrullDim_quotient`: if `dim (R ⧸ I) ≥ n`, then
  `dim (R ⧸ p) ≥ n` for some prime `p ⊇ I`.
* `PrimeSpectrum.exists_le_and_ringKrullDim_quotient_eq`: in a noetherian ring, if
  `dim (R ⧸ I) ≥ n`, then `dim (R ⧸ p) = n` for some prime `p ⊇ I`.
* `PrimeSpectrum.topologicalKrullDimAt_le_iSup_ringKrullDim_quotient`: in a noetherian ring, the
  local Krull dimension of `Spec R` at `p` is at most the supremum of `dim (R ⧸ q)` over the
  minimal primes `q ≤ p`.
* `Ideal.height_add_ringKrullDim_quotient_le`: `ht p + dim (R ⧸ p) ≤ dim R` for an ideal `p`.
* `Ideal.krullDimLE_quotient_of_one_le_height`: if `dim R ≤ n + 1`, the quotient by an ideal of
  positive height has dimension at most `n`.
* `Ideal.krullDimLE_one_quotient_of_height_eq_one`: the case of a prime of height one in a ring of
  dimension at most two.
* `Ideal.ringKrullDim_quotient_span_pair_add_two_le_of_isRelPrime`: in a unique factorization
  domain, two relatively prime elements cut out a quotient of codimension at least two.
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

/-- For a surjection `f : R → S`, the quotient of `R ⧸ I` by the image of the kernel of `f` has the
Krull dimension of `S ⧸ f(I) S`. -/
theorem ringKrullDim_quotient_quotient_map_ker {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) (I : Ideal R) :
    ringKrullDim ((R ⧸ I) ⧸ (RingHom.ker f).map (Quotient.mk I)) = ringKrullDim (S ⧸ I.map f) := by
  have h : (RingHom.quotientKerEquivOfSurjective hf : R ⧸ RingHom.ker f →+* S).comp
      (Quotient.mk (RingHom.ker f)) = f :=
    RingHom.ext fun x ↦ RingHom.quotientKerEquivOfSurjective_apply_mk hf x
  exact (DoubleQuot.quotQuotEquivComm I (RingHom.ker f)).ringKrullDim.trans
    (quotientEquiv _ _ (RingHom.quotientKerEquivOfSurjective hf)
      (by rw [map_map, h])).ringKrullDim

end Ideal

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The spectrum of a ring `R` is pure-dimensional of dimension `d` if and only if `R ⧸ P` has
Krull dimension `d` for every minimal prime `P` of `R`. -/
theorem isPureDimensional_primeSpectrum_iff {d : ℕ} :
    IsPureDimensional d (PrimeSpectrum R) ↔ ∀ P ∈ minimalPrimes R, ringKrullDim (R ⧸ P) = d := by
  simp_rw [isPureDimensional_iff, ← PrimeSpectrum.zeroLocus_minimalPrimes, Set.forall_mem_image,
    Function.comp_apply, Ideal.topologicalKrullDim_zeroLocus]

/-- The spectrum of a domain, and more generally an irreducible spectrum, is pure of dimension `d`
exactly when the ring has Krull dimension `d`. -/
theorem isPureDimensional_primeSpectrum_iff_ringKrullDim_eq [IrreducibleSpace (PrimeSpectrum R)]
    {d : ℕ} : IsPureDimensional d (PrimeSpectrum R) ↔ ringKrullDim R = d := by
  rw [isPureDimensional_iff_topologicalKrullDim_eq,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]

variable (R)

/-- Passing to the quotient by the nilradical preserves Krull dimension. -/
@[simp]
theorem ringKrullDim_quotient_nilradical :
    ringKrullDim (R ⧸ nilradical R) = ringKrullDim R := by
  rw [ringKrullDim_quotient, PrimeSpectrum.zeroLocus_nilradical, ringKrullDim]
  exact Order.krullDim_eq_of_orderIso OrderIso.Set.univ

variable {R}

/-- The Krull dimension of `R ⧸ I` is at most that of `R ⧸ J` whenever `V(I) ⊆ V(J)`, that is,
whenever `J ≤ √I`. -/
theorem ringKrullDim_quotient_le_of_le_radical {I J : Ideal R} (h : J ≤ I.radical) :
    ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ J) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  exact Order.krullDim_le_of_strictMono
    (Set.inclusion ((PrimeSpectrum.zeroLocus_subset_zeroLocus_iff I J).mpr h))
      fun _ _ ↦ (Set.inclusion_lt_inclusion _).mpr

/-- Passing from an ideal to its radical does not change the Krull dimension of the quotient,
since both ideals have the same zero locus in `Spec R`. -/
@[simp]
theorem ringKrullDim_quotient_radical {I : Ideal R} :
    ringKrullDim (R ⧸ I.radical) = ringKrullDim (R ⧸ I) :=
  le_antisymm (ringKrullDim_quotient_le_of_le_radical (Ideal.le_radical.trans Ideal.le_radical))
    (ringKrullDim_quotient_le_of_le_radical le_rfl)

/-- The Krull dimension of `R ⧸ (I ⊓ J)` is the maximum of those of `R ⧸ I` and `R ⧸ J`, since
`V(I ⊓ J)` is the union of `V(I)` and `V(J)`. -/
theorem ringKrullDim_quotient_inf (I J : Ideal R) :
    ringKrullDim (R ⧸ I ⊓ J) = max (ringKrullDim (R ⧸ I)) (ringKrullDim (R ⧸ J)) := by
  have hup (K : Ideal R) : IsUpperSet (PrimeSpectrum.zeroLocus (K : Set R)) :=
    fun _ _ hpq hp ↦ Set.Subset.trans hp hpq
  rw [ringKrullDim_quotient, ringKrullDim_quotient, ringKrullDim_quotient,
    PrimeSpectrum.zeroLocus_inf]
  exact Order.krullDim_union_of_isUpperSet (hup I) (hup J)

/-- For a proper ideal `J` of a local ring `R`, the height of the maximal ideal of `R ⧸ J`, written
as the image of the maximal ideal of `R`, is the Krull dimension of `R ⧸ J`. -/
theorem height_map_quotientMk_maximalIdeal_eq_ringKrullDim [IsLocalRing R] {J : Ideal R}
    (hJ : J ≠ ⊤) :
    (((IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk J)).height : WithBot ℕ∞) =
      ringKrullDim (R ⧸ J) := by
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  rw [IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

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

/-- In a domain, the quotient by a nonzero ideal has dimension at least one less than the ring:
`ringKrullDim (R ⧸ I) + 1 ≤ ringKrullDim R`. -/
theorem ringKrullDim_quotient_add_one_le_of_ne_bot [IsDomain R] {I : Ideal R} (hI : I ≠ ⊥) :
    ringKrullDim (R ⧸ I) + 1 ≤ ringKrullDim R := by
  have h := ringKrullDim_quotient_add_one_le_of_lt (bot_lt_iff_ne_bot.mpr hI)
  rwa [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)] at h

/-- In a local ring, a closed subset `V(J)` of `Spec R` of dimension less than one lies in the
closed point: a prime of `V(J)` strictly below the maximal ideal would start a chain of length one
in `V(J)`. -/
theorem zeroLocus_subset_singleton_closedPoint_of_ringKrullDim_quotient_lt_one [IsLocalRing R]
    {J : Ideal R} (h : ringKrullDim (R ⧸ J) < 1) :
    PrimeSpectrum.zeroLocus (J : Set R) ⊆ {IsLocalRing.closedPoint R} := by
  intro x hx
  rw [Set.mem_singleton_iff]
  refine PrimeSpectrum.ext (by_contra fun hne ↦ h.not_ge ?_)
  have hlt : x.asIdeal < IsLocalRing.maximalIdeal R :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal x.isPrime.ne_top) hne
  exact (le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial).trans
    ((ringKrullDim_quotient_add_one_le_of_lt hlt).trans
      (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective
        ((PrimeSpectrum.mem_zeroLocus _ _).mp hx))))

end TauCeti

namespace Ideal

variable {R : Type*} [CommRing R]

/-- **Krull's principal ideal theorem modulo an ideal.** In a Noetherian ring, adding an element
`x` of the Jacobson radical of an ideal `q` to `q` lowers the dimension of the quotient by at most
one: `dim (R ⧸ q) ≤ dim (R ⧸ (q ⊔ (x))) + 1`. -/
theorem ringKrullDim_quotient_le_ringKrullDim_quotient_sup_add_one [IsNoetherianRing R]
    (q : Ideal R) {x : R} (hx : x ∈ q.jacobson) :
    ringKrullDim (R ⧸ q) ≤ ringKrullDim (R ⧸ q ⊔ span {x}) + 1 := by
  have hx' : Quotient.mk q x ∈ (⊥ : Ideal (R ⧸ q)).jacobson := by
    rw [← map_quotient_self q, ← map_jacobson_of_surjective Quotient.mk_surjective (by simp)]
    exact mem_map_of_mem _ hx
  have h := Module.supportDim_le_supportDim_quotSMulTop_succ_of_mem_jacobson (M := R ⧸ q)
    ((Module.annihilator _ _).ringJacobson_le_jacobson (by simpa using hx'))
  rwa [Module.supportDim_self_eq_ringKrullDim, Module.supportDim_quotient_eq_ringKrullDim,
    ← Submodule.ideal_span_singleton_smul, smul_eq_mul, mul_top, ← Set.image_singleton, ← map_span,
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup q (span {x}))] at h

/-- A prime ideal `p ⊇ I` whose finite dimension is at least that of every prime `q` with
`I ≤ q ≤ p` is a minimal prime of `I`: a prime `q ⊊ p` would have larger dimension. -/
theorem mem_minimalPrimes_of_forall_ringKrullDim_quotient_le {I p : Ideal R} [p.IsPrime]
    (hIp : I ≤ p) (hfin : ringKrullDim (R ⧸ p) ≠ ⊤)
    (hmax : ∀ q : Ideal R, q.IsPrime → I ≤ q → q ≤ p →
      ringKrullDim (R ⧸ q) ≤ ringKrullDim (R ⧸ p)) :
    p ∈ I.minimalPrimes := by
  refine ⟨⟨inferInstance, hIp⟩, fun q ⟨hq, hIq⟩ hqp ↦ ?_⟩
  by_contra hpq
  have hlt := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (lt_of_le_not_ge hqp hpq)
  have hle := hmax q hq hIq hqp
  -- The dimension `d` of `R ⧸ p` is a natural number, and `d + 1 ≤ d` is impossible.
  have h := hlt.trans hle
  lift ringKrullDim (R ⧸ p) to ℕ∞ using TauCeti.ringKrullDim_ne_bot_of_nontrivial (R ⧸ p) with d
  lift d to ℕ using (by simpa using hfin)
  exact h.not_gt (mod_cast Nat.lt_add_one d)

/-- For a surjection `f : R → S`, the height of the image of `q` modulo `p` is unchanged
when both ideals are pulled back to `R`. -/
theorem height_comap_map_quotientMk_of_surjective {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) (p q : Ideal S) :
    ((q.comap f).map (Quotient.mk (p.comap f))).height = (q.map (Quotient.mk p)).height := by
  let e := RingEquiv.ofBijective (quotientMap p f le_rfl)
    ⟨quotientMap_injective, quotientMap_surjective hf⟩
  have he : (e : R ⧸ p.comap f →+* S ⧸ p).comp (Quotient.mk _) =
      (Quotient.mk p).comp f := quotientMap_comp_mk le_rfl
  rw [← e.height_map, map_map, he, ← map_map, map_comap_of_surjective _ hf]

/-- For a surjection `f : R → S`, the height of the image of an ideal `I` of `R` modulo `ker f`
is the height of its image in `S`. -/
theorem height_map_quotientMk_ker_of_surjective {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) (I : Ideal R) :
    (I.map (Quotient.mk (RingHom.ker f))).height = (I.map f).height := by
  let e := RingHom.quotientKerEquivOfSurjective hf
  have he : (e : R ⧸ RingHom.ker f →+* S).comp (Quotient.mk _) = f :=
    RingHom.ext fun _ ↦ RingHom.quotientKerEquivOfSurjective_apply_mk hf _
  rw [← e.height_map, map_map, he]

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

open scoped nonZeroDivisors in
/-- For a non-zero-divisor `r` of a noetherian ring `R` and a prime `Q` of `R ⧸ (r)` lying over the
prime `p` of `R`, the Krull dimension of `(R ⧸ (r))_Q` is one less than that of `R_p`. -/
theorem ringKrullDim_localization_quotient_span_singleton_add_one [IsNoetherianRing R] {r : R}
    (hr : r ∈ R⁰) (p : Ideal R) [p.IsPrime] (Q : Ideal (R ⧸ span {r})) [Q.IsPrime]
    [Q.LiesOver p] :
    ringKrullDim (Localization.AtPrime Q) + 1 = ringKrullDim (Localization.AtPrime p) := by
  have hQ : p.map (Quotient.mk (span {r})) = Q := by
    rw [over_def Q p, under_def, Quotient.algebraMap_eq,
      map_comap_of_surjective _ Quotient.mk_surjective]
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,
    IsLocalization.AtPrime.ringKrullDim_eq_height p,
    ← height_map_quotientMk_span_singleton_add_one hr p
      ((span_singleton_le_iff_mem p).mp (le_of_liesOver_quotient Q)), hQ, WithBot.coe_add,
    WithBot.coe_one]

/-- The prime case of `Ideal.height_add_height_map_quotientMk_le`: a chain of primes of `R ⧸ I`
ending at the image of `p` pulls back to a chain of primes containing `I` ending at `p`, whose first
prime has height at least `ht I`. -/
private theorem height_add_height_map_quotientMk_le_of_isPrime {I p : Ideal R} [p.IsPrime]
    (hIp : I ≤ p) : I.height + (p.map (Quotient.mk I)).height ≤ p.height := by
  have : (p.map (Quotient.mk I)).IsPrime := isPrime_map_quotientMk_of_isPrime hIp
  let P : PrimeSpectrum (R ⧸ I) := ⟨_, this⟩
  have hP : PrimeSpectrum.comap (Quotient.mk I) P = (⟨p, ‹_›⟩ : PrimeSpectrum R) :=
    PrimeSpectrum.ext (comap_map_mk hIp)
  have hmono : StrictMono (PrimeSpectrum.comap (Quotient.mk I)) :=
    RingHom.strictMono_comap_of_surjective Quotient.mk_surjective
  rw [P.height_eq_orderHeight, Order.height_eq_iSup_last_eq,
    ENat.add_biSup' (p := fun s : LTSeries _ ↦ s.last = P) ⟨RelSeries.singleton _ P, rfl⟩]
  refine iSup₂_le fun s hs ↦ ?_
  -- The pulled-back chain `s'` starts at a prime containing `I` and ends at `p`.
  let s' := s.map _ hmono
  have hhead : I ≤ s'.head.asIdeal := by
    simpa only [s', LTSeries.head_map, PrimeSpectrum.comap_asIdeal] using
      mk_ker.ge.trans (ker_le_comap _)
  calc I.height + s.length ≤ Order.height s'.head + s'.length := by
        rw [← PrimeSpectrum.height_eq_orderHeight]
        exact add_le_add (height_mono hhead) le_rfl
    _ ≤ Order.height s'.last := Order.height_head_add_length_le_height_last s'
    _ = p.height := by
        rw [show s'.last = ⟨p, ‹_›⟩ by simp [s', hs, hP], ← PrimeSpectrum.height_eq_orderHeight]

/-- **Heights add up to at most the height**: for ideals `I ≤ p`, `ht I + ht (p / I) ≤ ht p`, where
`p / I` is the image of `p` in `R ⧸ I`. For a Cohen–Macaulay ring and a proper ideal `I`, equality
holds for some maximal ideal `p` (`Ideal.exists_isMaximal_height_add_height_map_quotientMk_eq`). -/
theorem height_add_height_map_quotientMk_le {I p : Ideal R} (hIp : I ≤ p) :
    I.height + (p.map (Quotient.mk I)).height ≤ p.height := by
  rw [height_eq_inf_minimalPrimes p]
  refine le_iInf₂ fun P hP ↦ ?_
  have := hP.1.1
  exact (add_le_add_right (height_mono (map_mono hP.1.2)) _).trans
    (height_add_height_map_quotientMk_le_of_isPrime (hIp.trans hP.1.2))

/-- Passing to the quotient by an ideal `q ≤ p` does not increase the height of the ideal `p`. -/
theorem height_map_quotientMk_le {p q : Ideal R} (hqp : q ≤ p) :
    (p.map (Quotient.mk q)).height ≤ p.height :=
  le_add_self.trans (height_add_height_map_quotientMk_le hqp)

/-- Passing to the quotient by a larger ideal does not increase heights: for ideals `I ≤ J ≤ p`,
`ht (p / J) ≤ ht (p / I)`, where `p / I` is the image of `p` in `R ⧸ I`. -/
theorem height_map_quotientMk_le_height_map_quotientMk {I J p : Ideal R} (hIJ : I ≤ J)
    (hJp : J ≤ p) : (p.map (Quotient.mk J)).height ≤ (p.map (Quotient.mk I)).height := by
  -- View `R ⧸ J` as an `R ⧸ I`-algebra through the surjection `Quotient.factor hIJ`.
  let := (Quotient.factor hIJ).toAlgebra
  have hmono : StrictMono (PrimeSpectrum.comap (algebraMap (R ⧸ I) (R ⧸ J))) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact RingHom.strictMono_comap_of_surjective (Quotient.factor_surjective hIJ)
  -- The image of `p` in `R ⧸ J` contracts to the image of `p` in `R ⧸ I`.
  have hp : (p.map (Quotient.mk J)).under (R ⧸ I) = p.map (Quotient.mk I) := by
    refine comap_injective_of_surjective _ (Quotient.mk_surjective (I := I)) ?_
    rw [under_def, RingHom.algebraMap_toAlgebra, comap_comap, Quotient.factor_comp_mk,
      comap_map_mk hJp, comap_map_mk (hIJ.trans hJp)]
  exact hp ▸ height_le_height_under_of_strictMono hmono _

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

/-- Quotienting by an ideal `I ≤ p` contained in no minimal prime of `R` strictly lowers the
height of a proper ideal `p` of finite height: `ht (p / I) < ht p`. -/
theorem height_map_quotientMk_lt {I p : Ideal R} (hp : p ≠ ⊤) [p.FiniteHeight] (hIp : I ≤ p)
    (hI : ∀ q ∈ minimalPrimes R, ¬I ≤ q) : (p.map (Quotient.mk I)).height < p.height :=
  (ENat.add_one_le_iff' (height_ne_top hp)).mp (height_map_quotientMk_add_one_le hIp hI)

/-- In a noetherian Jacobson ring, every minimal prime `q` lies in a maximal ideal `m` whose
height is not lowered by quotienting by any ideal `I ≤ q`: `ht (m / I) = ht m`. Such an `m` is
any maximal ideal over `q` containing no other minimal prime, so that the height of `m` is attained
on the irreducible component `V(q)` of `Spec R`. -/
theorem exists_isMaximal_height_map_quotientMk_eq [IsJacobsonRing R] [IsNoetherianRing R]
    {I q : Ideal R} (hq : q ∈ minimalPrimes R) (hIq : I ≤ q) :
    ∃ m : Ideal R, m.IsMaximal ∧ q ≤ m ∧ (m.map (Quotient.mk I)).height = m.height := by
  -- Some `g ∉ q` lies in every other minimal prime. Since `q` is the intersection of the maximal
  -- ideals containing it, one of them avoids `g`.
  obtain ⟨g, hgq, hg⟩ := exists_notMem_forall_le_of_mem_minimalPrimes ⊥
    (minimalPrimes.finite_of_isNoetherianRing R) hq
  obtain ⟨m, ⟨hqm, hm⟩, hgm⟩ : ∃ m ∈ {J : Ideal R | q ≤ J ∧ J.IsMaximal}, g ∉ m := by
    by_contra! h
    exact hgq ((IsJacobsonRing.out ‹_› hq.1.1.isRadical).le (mem_sInf.mpr h))
  refine ⟨m, hm, hqm, (height_map_quotientMk_le (hIq.trans hqm)).antisymm ?_⟩
  -- The height of `m` is attained modulo a minimal prime `q' ≤ m`, and `q ≤ q'` since `g ∉ q'`.
  obtain ⟨q', hq', hq'm, heq⟩ := exists_mem_minimalPrimes_height_map_quotientMk_eq m
  rw [← heq]
  exact height_map_quotientMk_le_height_map_quotientMk
    (hIq.trans (hg q' hq'.1.1 bot_le fun h ↦ hgm (hq'm h))) hq'm

/-- In a noetherian Jacobson ring, an ideal `I` lies in no minimal prime exactly when quotienting
by `I` strictly lowers the height of every maximal ideal `m ⊇ I`: `ht (m / I) < ht m`. Since
`ht m = dim R_m` and `ht (m / I) = dim (R ⧸ I)_m`, this says that `V(I)` contains no irreducible
component of `Spec R` exactly when, at each of its closed points, the local ring of `V(I)` has
smaller dimension than that of `Spec R`. -/
theorem forall_isMaximal_height_map_quotientMk_lt_iff [IsJacobsonRing R] [IsNoetherianRing R]
    (I : Ideal R) :
    (∀ m : Ideal R, m.IsMaximal → I ≤ m → (m.map (Quotient.mk I)).height < m.height) ↔
      ∀ q ∈ minimalPrimes R, ¬I ≤ q := by
  refine ⟨fun h q hq hIq ↦ ?_, fun h m hm hIm ↦ height_map_quotientMk_lt hm.ne_top hIm h⟩
  obtain ⟨m, hm, hqm, heq⟩ := exists_isMaximal_height_map_quotientMk_eq hq hIq
  exact (h m hm (hIq.trans hqm)).ne heq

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
    (Order.coheight_le_coheight_apply_of_strictMono _ (Subtype.val_strictMono _) _))

/-- In a Noetherian ring, if `R ⧸ I` has Krull dimension at least `n`, then `R ⧸ p` has Krull
dimension exactly `n` for some prime `p` of `R` containing `I`. -/
theorem exists_le_and_ringKrullDim_quotient_eq [IsNoetherianRing R] {I : Ideal R} {n : ℕ}
    (h : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I)) :
    ∃ p : PrimeSpectrum R, I ≤ p.asIdeal ∧ ringKrullDim (R ⧸ p.asIdeal) = n := by
  obtain ⟨P, ⟨hP, hIP, hnP⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R)
    {P : Ideal R | ∃ _ : P.IsPrime, I ≤ P ∧ (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P)}
    (by
      obtain ⟨p, hIp, hnp⟩ := exists_le_and_le_ringKrullDim_quotient h
      exact ⟨p.asIdeal, p.isPrime, hIp, hnp⟩)
  -- A prime `p` maximal among those containing `I` with `dim (R ⧸ p) ≥ n` is also maximal among
  -- the points of coheight at least `n`, since any larger point still contains `I`.
  let p : PrimeSpectrum R := ⟨P, hP⟩
  -- By `Order.coheight_eq_coe_iff_maximal_le_coheight`, its coheight is exactly `n`.
  have hp : Order.coheight p = n := by
    refine Order.coheight_eq_coe_iff_maximal_le_coheight.mpr
      ⟨WithBot.coe_le_coe.mp ((coheight_eq_ringKrullDim_quotient p).symm ▸ hnP),
        fun q hq hpq ↦ (hpq.eq_of_not_lt fun hlt ↦ hmax q.asIdeal ⟨q.isPrime, hIP.trans hpq,
          ?_⟩ hlt).ge⟩
    rw [← coheight_eq_ringKrullDim_quotient]
    exact WithBot.coe_le_coe.mpr hq
  refine ⟨p, hIP, ?_⟩
  rw [← coheight_eq_ringKrullDim_quotient, hp]
  norm_cast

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
    _ ≤ ringKrullDim R := Order.height_add_coheight_le_krullDim P

/-- If `R` has Krull dimension at most `n + 1`, the quotient by an ideal of positive height has
Krull dimension at most `n`. -/
theorem krullDimLE_quotient_of_one_le_height {n : ℕ} [Ring.KrullDimLE (n + 1) R] {p : Ideal R}
    (hp : 1 ≤ p.height) : Ring.KrullDimLE n (R ⧸ p) :=
  Ring.krullDimLE_iff.mpr <| ENat.WithBot.add_le_add_one_right_iff.mp <|
    calc ringKrullDim (R ⧸ p) + 1 ≤ p.height + ringKrullDim (R ⧸ p) := by
          rw [add_comm]
          gcongr
          exact_mod_cast hp
      _ ≤ ringKrullDim R := height_add_ringKrullDim_quotient_le p
      _ ≤ n + 1 := by simpa using Ring.krullDimLE_iff.mp ‹Ring.KrullDimLE (n + 1) R›

/-- In a ring of dimension at most two, the quotient by a prime of height one has dimension at most
one. -/
instance krullDimLE_one_quotient_of_height_eq_one [Ring.KrullDimLE 2 R]
    (q : {q : PrimeSpectrum R // q.asIdeal.height = 1}) :
    Ring.KrullDimLE 1 (R ⧸ q.val.asIdeal) :=
  krullDimLE_quotient_of_one_le_height q.property.ge

/-- **Two relatively prime elements cut out codimension at least two.** In a unique factorization
domain `R`, relatively prime `x` and `y` satisfy `dim (R ⧸ (x, y)) + 2 ≤ dim R`. When `(x, y)` is
the unit ideal the quotient is the zero ring, of dimension `⊥`. -/
theorem ringKrullDim_quotient_span_pair_add_two_le_of_isRelPrime [IsDomain R]
    [UniqueFactorizationMonoid R] {x y : R} (h : IsRelPrime x y) :
    ringKrullDim (R ⧸ span {x, y}) + 2 ≤ ringKrullDim R :=
  calc ringKrullDim (R ⧸ span {x, y}) + 2
      ≤ ringKrullDim (R ⧸ span {x, y}) + (span {x, y}).height := by
        gcongr
        exact WithBot.coe_le_coe.mpr (two_le_height_span_pair_of_isRelPrime h)
    _ ≤ ringKrullDim R := by
        rw [add_comm]
        exact height_add_ringKrullDim_quotient_le _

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

namespace TauCeti

/-- If each quotient of a ring by a prime ideal has Krull dimension at most `d`, then the ring has
Krull dimension at most `d`. -/
theorem ringKrullDim_le_of_forall_ringKrullDim_quotient_le {R : Type*} [CommRing R] {d : WithBot ℕ∞}
    (h : ∀ p : Ideal R, p.IsPrime → ringKrullDim (R ⧸ p) ≤ d) : ringKrullDim R ≤ d := by
  rw [ringKrullDim, Order.krullDim_eq_iSup_coheight]
  exact iSup_le fun p ↦ p.coheight_eq_ringKrullDim_quotient.trans_le (h p.asIdeal p.isPrime)

end TauCeti
