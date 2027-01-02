/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.RingTheory.Finiteness.Ideal

import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Radical
import TauCeti.Topology.Discrete

/-!
# Powers of the ideal defining an adic topology

For an ideal `I` of a commutative ring `R`, Mathlib's `Ideal.openAddSubgroup` records that each
power `I ^ n` is an open additive subgroup **of `R` carried with the topology `I.adicTopology`**.
A ring is usually met the other way round: it comes with a topology already, and `IsAdic I` is
the statement that this topology *is* the `I`-adic one. The results here transport such facts
across that equation — the openness, the complementary closedness, and the topological
nilpotence of the elements of `I` — so that a ring satisfying `IsAdic I` may be used directly.

Closedness is the form these are wanted in: an infinite sum all of whose terms lie in `I ^ n`
again lies in `I ^ n`, because `I ^ n` is closed and `tsum_mem` applies. That is how the value of a
power series at arguments of `I ^ n` is confined to `I ^ n`, provided the coefficient map sends its
constant coefficient into `I ^ n`, in `TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic`.

## Main results

* `WithIdeal.isAdic` : the topology of a ring with a registered ideal is the adic one.
* `IsAdic.comap` : an adic topology transports along an inducing ring equivalence, without
  separate assumptions that either ring has continuous operations.
* `IsAdic.isOpen_pow` : in a ring whose topology is `I`-adic, every power of `I` is open.
* `IsAdic.isOpen_of_le_radical` : in a ring whose topology is `I`-adic, for a finitely generated
  ideal `I`, an ideal is open if its radical contains `I`.
* `IsAdic.isOpen_of_pow_mem_of_pow_mem` : in a ring whose topology is `(x, y)`-adic, an ideal which
  contains a power of `x` and a power of `y` is open.
* `IsAdic.isOpen_iff_le_of_isRadical` : in a ring whose topology is `I`-adic, a radical ideal is
  open if and only if it contains `I`.
* `IsAdic.isClosed_pow` : in a ring whose topology is `I`-adic, every power of `I` is closed —
  an open additive subgroup of a topological group being closed.
* `IsAdic.tendsto_zero_of_mem_pow` : a family whose members lie in growing powers of `I` tends to
  zero, provided the exponents tend to infinity.
* `IsAdic.isTopologicallyNilpotent_of_mem` : in a ring whose topology is `I`-adic, every element
  of `I` is topologically nilpotent.
* `IsAdic.isTopologicallyNilpotent_iff_mem_radical` : conversely, a topologically nilpotent
  element has a power in `I`, so the topologically nilpotent elements are exactly the radical
  of `I`.
* `IsAdic.isTopologicallyNilpotent_sub_one_iff` : a unit differs from `1` by a topologically
  nilpotent element exactly when it reduces to `1` modulo the radical.
* `IsAdic.isLinearTopology` : a ring whose topology is `I`-adic is linearly topologized, the
  `IsAdic` counterpart of `Ideal.isLinearTopology`.
* `IsAdic.map_of_isOpenQuotientMap` : an open quotient ring map transports an adic
  topology to the adic topology of the extended ideal, without finite generation or completeness.
* `IsAdic.isOpenQuotientMap_of_surjective` : conversely, a surjection onto a ring with the adic
  topology of the extended ideal is an open quotient map.
* `IsAdic.continuous_of_map_le_radical` : a ring homomorphism from an `I`-adic ring to a `J`-adic
  ring is continuous when it carries the finitely generated ideal `I` into the radical of `J`.
* `IsAdic.continuous_iff_map_le_radical` and
  `IsAdic.continuous_iff_forall_isTopologicallyNilpotent` : when the source has a finitely
  generated ideal of definition, continuity can be tested on arbitrary ideals of definition.
* `IsAdic.continuous_iff_exists_pos_pow_map_le` : a ring homomorphism between adic rings is
  continuous iff `(I ^ k).map f ≤ J` for some `k > 0` (no finite generation or completeness).
* `IsAdic.continuous_iff_exists_pow_le_ker` characterizes continuity into a discrete ring by
  containment of a power of the ideal of definition in the kernel.
* `IsAdic.of_radical_eq` and `Ideal.adicTopology_eq_of_radical_eq` : finitely generated ideals
  with the same radical define the same adic topology.
* `Ideal.isAdic_span_pair_map_iff_of_radical_eq` : for a monoid homomorphism `t : R →* S` and
  `x : S`, being `(x, t a)`-adic depends only on `x` and the radical of `(a)`.
* `IsAdic.isAdic_iff_isOpen_and_exists_pow_le` : an ideal of definition is characterized by
  openness and containment of one of its powers in a fixed ideal of definition.
* `IsAdic.exists_pow_succ_le` : some positive power of an ideal of definition lies in any open
  ideal.
* `IsAdic.exists_pow_succ_le_comap` : a continuous ring homomorphism carries some positive power
  of an ideal of definition into any open ideal of its target.
* `IsAdic.radical_eq`, `IsAdic.le_radical`, and `IsAdic.radical` : ideals of definition have
  the same radical, and a finitely generated radical is the largest ideal of definition.
* `Ideal.adicTopology_eq_iInf_induced`, `Ideal.adicTopology_eq_iInf_induced_pow`, and
  `IsAdic.eq_iInf_induced` : `I.adicTopology` (and any `I`-adic topology) is the initial topology
  induced by the quotient maps `R → R ⧸ I ^ (n + 1)` (or `R → R ⧸ I ^ n`) into discrete rings.

## Provenance

Adapted from Michael Stoll's `EllipticCurves` (`github.com/MichaelStollBayreuth/EllipticCurves`,
Apache-2.0) at commit `66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e`, file
`EllipticCurves/Mathlib/Chabauty/AdicTopology.lean`, where these appear under the same names
among that development's Mathlib-bound material. That file describes its contents as the
`IsAdic` counterparts of `Ideal.isLinearTopology` and `WithIdeal.isTopologicallyNilpotent_of_mem`,
which is the reading taken here.

The ideal-of-definition criterion and the results about radicals additionally follow
A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, §§7.1.4–7.1.7.
The open-quotient transport theorem follows Ch. 0, (7.3.5), and the initial-topology
characterization via discrete quotients follows N. Bourbaki, *Commutative Algebra*, Ch. III, §2,
no. 6.
-/

public section

/-- The topology which `WithIdeal` puts on a ring is the adic topology of the registered ideal. -/
theorem WithIdeal.isAdic (R : Type*) [CommRing R] [WithIdeal R] : IsAdic (WithIdeal.i : Ideal R) :=
  rfl

namespace IsAdic

variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}

/-- In a ring whose topology is the `I`-adic one, every power of `I` is open. -/
theorem isOpen_pow (hI : IsAdic I) (n : ℕ) : IsOpen ((I ^ n : Ideal R) : Set R) :=
  letI := I.adicTopology
  hI ▸ (I.openAddSubgroup n).isOpen

/-- In a ring whose topology is the `I`-adic one, the ideal `I` is open. -/
protected theorem isOpen (hI : IsAdic I) : IsOpen (I : Set R) := by
  simpa using hI.isOpen_pow 1

/-- In a ring whose topology is the `I`-adic one, for a finitely generated ideal `I`, an ideal whose
radical contains `I` is open: it contains a power of `I`. -/
theorem isOpen_of_le_radical (hI : IsAdic I) (hfg : I.FG) {J : Ideal R} (hJ : I ≤ J.radical) :
    IsOpen (J : Set R) := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ hfg
  exact Ideal.isOpen_of_isOpen_subideal hn (hI.isOpen_pow n)

/-- In a ring whose topology is `(x, y)`-adic, an ideal which contains a power of `x` and a power of
`y` is open. -/
theorem isOpen_of_pow_mem_of_pow_mem {x y : R} (h : IsAdic (Ideal.span {x, y})) {J : Ideal R}
    {m n : ℕ} (hx : x ^ m ∈ J) (hy : y ^ n ∈ J) : IsOpen (J : Set R) :=
  h.isOpen_of_le_radical (Submodule.fg_span (Set.toFinite _))
    (Ideal.span_le.2 (Set.pair_subset ⟨m, hx⟩ ⟨n, hy⟩))

/-- The quotient by an ideal of definition has the discrete quotient topology. -/
theorem discreteTopology_quotient (hI : IsAdic I) : DiscreteTopology (R ⧸ I) := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  exact QuotientAddGroup.discreteTopology_iff.mpr (by simpa using hI.isOpen_pow 1)

/-- An adic topology transports along a ring equivalence that is an inducing map.

Neither ring needs an explicit topological-ring assumption: the adic topology makes the target
of the equivalence a topological ring, and the inducing map transports continuity to its source. -/
theorem comap {S : Type*} [CommRing S] [TopologicalSpace S] (hI : IsAdic I)
    (e : S ≃+* R) (he : Topology.IsInducing e) : IsAdic (I.comap (e : S →+* R)) := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have : IsTopologicalRing S := IsTopologicalSemiring.toIsTopologicalRing
    { toContinuousAdd := he.continuousAdd e, toContinuousMul := he.continuousMul e }
  have hset (n : ℕ) : ((I.comap (e : S →+* R) ^ n : Ideal S) : Set S) =
      e ⁻¹' ((I ^ n : Ideal R) : Set R) := by
    rw [← Ideal.comap_pow_of_ringEquiv, Ideal.coe_comap, RingHom.coe_coe]
  refine isAdic_iff.mpr ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hset]
    exact (hI.isOpen_pow n).preimage he.continuous
  · rw [he.nhds_eq_comap (0 : S), map_zero, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp ht
    exact ⟨n, by rw [hset]; exact fun b hb ↦ hts (hn hb)⟩

/-- In a ring whose topology is the `I`-adic one, every power of `I` is closed: it is an open
additive subgroup, and an open subgroup of a topological group is closed. -/
theorem isClosed_pow (hI : IsAdic I) (n : ℕ) : IsClosed ((I ^ n : Ideal R) : Set R) :=
  have : NonarchimedeanRing R := hI ▸ I.nonarchimedean
  AddSubgroup.isClosed_of_isOpen (I ^ n).toAddSubgroup (hI.isOpen_pow n)

/-- In a ring whose topology is the `I`-adic one, a radical ideal (for instance a prime ideal) is
open if and only if it contains `I`: an open radical ideal contains a power of `I`, hence `I`
itself. -/
theorem isOpen_iff_le_of_isRadical (hI : IsAdic I) {P : Ideal R} (hP : P.IsRadical) :
    IsOpen (P : Set R) ↔ I ≤ P := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp (h.mem_nhds P.zero_mem)
    exact fun x hx ↦ hP ⟨n, hn (Ideal.pow_mem_pow hx n)⟩
  · exact AddSubgroup.isOpen_mono (H₁ := I.toAddSubgroup) (H₂ := P.toAddSubgroup) h
      (by simpa using hI.isOpen_pow 1)

open Filter Topology in
/-- In a ring whose topology is the `I`-adic one, a family whose members lie in growing powers of
`I` tends to zero, provided the exponents tend to infinity. Only eventual membership is needed,
since convergence along `l` cannot see failures outside an `l`-large set; a pointwise caller
supplies `Filter.Eventually.of_forall`. The index filter is arbitrary: `atTop` for a sequence,
`cofinite` for the decay condition of `MvPowerSeries.HasEval`. For the powers of a single element
of `I` use `IsAdic.isTopologicallyNilpotent_of_mem` instead. -/
theorem tendsto_zero_of_mem_pow (hI : IsAdic I) {γ : Type*} {l : Filter γ} {g : γ → R} {e : γ → ℕ}
    (hg : ∀ᶠ i in l, g i ∈ I ^ e i) (he : Tendsto e l atTop) : Tendsto g l (𝓝 0) :=
  hI.hasBasis_nhds_zero.tendsto_right_iff.2 fun k _ ↦ by
    filter_upwards [hg, he.eventually_ge_atTop k] with i hi hik
    exact Ideal.pow_le_pow_right hik hi

/-- In a ring whose topology is the `I`-adic one, every element of `I` is topologically
nilpotent. -/
theorem isTopologicallyNilpotent_of_mem (hI : IsAdic I) {a : R} (ha : a ∈ I) :
    IsTopologicallyNilpotent a :=
  hI.tendsto_zero_of_mem_pow (.of_forall (Ideal.pow_mem_pow ha)) Filter.tendsto_id

/-- In a ring whose topology is the `I`-adic one, the topologically nilpotent elements are exactly
the elements of the radical of `I`: a power of a topologically nilpotent element lies in the open
ideal `I`, and if `a ^ n ∈ I` then `a ^ m ∈ I ^ k` as soon as `m ≥ n * k`. -/
theorem isTopologicallyNilpotent_iff_mem_radical (hI : IsAdic I) {a : R} :
    IsTopologicallyNilpotent a ↔ a ∈ I.radical := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨n, hn⟩ := ha.exists_pow_mem_of_mem_nhds ((hI.isOpen_pow 1).mem_nhds (by simp))
    exact Ideal.mem_radical_iff.mpr ⟨n, by simpa using hn⟩
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
    refine hI.hasBasis_nhds_zero.tendsto_right_iff.2 fun k _ ↦
      Filter.eventually_atTop.2 ⟨n * k, fun m hm ↦ ?_⟩
    rw [← Nat.add_sub_of_le hm, pow_add, pow_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hn k)

/-- In the `I`-adic topology, a unit differs from `1` by a topologically nilpotent element
exactly when it reduces to `1` modulo `I.radical`. -/
theorem isTopologicallyNilpotent_sub_one_iff (hI : IsAdic I) (u : Rˣ) :
    IsTopologicallyNilpotent ((u : R) - 1) ↔
      u ∈ (Units.map (Ideal.Quotient.mk I.radical : R →* R ⧸ I.radical)).ker := by
  rw [hI.isTopologicallyNilpotent_iff_mem_radical, MonoidHom.mem_ker, Units.ext_iff,
    Units.coe_map, Units.val_one]
  exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).symm

/-- Ideals defining the same adic topology have the same radical: both radicals consist of
the topologically nilpotent elements. -/
theorem radical_eq {J : Ideal R} (hI : IsAdic I) (hJ : IsAdic J) :
    I.radical = J.radical := by
  ext a
  exact hI.isTopologicallyNilpotent_iff_mem_radical.symm.trans
    hJ.isTopologicallyNilpotent_iff_mem_radical

/-- Every ideal of definition is contained in the radical of any other ideal of definition. -/
theorem le_radical {J : Ideal R} (hI : IsAdic I) (hJ : IsAdic J) : I ≤ J.radical := by
  rw [← hI.radical_eq hJ]
  exact Ideal.le_radical

/-- An ideal defines the `I`-adic topology exactly when it is open and some power lies in `I`.
No finite generation hypothesis is needed (EGA I, Ch. 0, 7.1.4). -/
theorem isAdic_iff_isOpen_and_exists_pow_le {J : Ideal R} (hI : IsAdic I) :
    IsAdic J ↔ IsOpen (J : Set R) ∧ ∃ n : ℕ, J ^ n ≤ I := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  constructor
  · intro hJ
    refine ⟨by simpa using hJ.isOpen_pow 1, ?_⟩
    obtain ⟨n, -, hn⟩ := hJ.hasBasis_nhds_zero.mem_iff.mp
      ((by simpa using hI.isOpen_pow 1 : IsOpen (I : Set R)).mem_nhds I.zero_mem)
    exact ⟨n, hn⟩
  · rintro ⟨hJ, k, hk⟩
    obtain ⟨m, -, hm⟩ := hI.hasBasis_nhds_zero.mem_iff.mp (hJ.mem_nhds J.zero_mem)
    rw [isAdic_iff]
    constructor
    · intro n
      refine Submodule.isOpen_mono ?_ (hI.isOpen_pow (m * n))
      rw [pow_mul]
      exact Ideal.pow_right_mono hm n
    · intro s hs
      obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hs
      refine ⟨k * n, subset_trans ?_ hn⟩
      rw [pow_mul]
      exact Ideal.pow_right_mono hk n

/-- If the extension to the target ring of one ideal of definition defines the target topology,
the extension to the target ring of every ideal of definition does. The two source ideals
contain powers of each other. -/
theorem map_of_isAdic_map {S : Type*} [CommRing S] [TopologicalSpace S] {J : Ideal R}
    (hI : IsAdic I) (hJ : IsAdic J) {g : R →+* S} (hg : IsAdic (J.map g)) :
    IsAdic (I.map g) := by
  have : IsTopologicalRing S := hg ▸ (J.map g).nonarchimedean.toIsTopologicalRing
  obtain ⟨-, m, hm⟩ := hI.isAdic_iff_isOpen_and_exists_pow_le.mp hJ
  obtain ⟨-, n, hn⟩ := hJ.isAdic_iff_isOpen_and_exists_pow_le.mp hI
  refine hg.isAdic_iff_isOpen_and_exists_pow_le.mpr
    ⟨Ideal.isOpen_of_isOpen_subideal ?_ (hg.isOpen_pow m), n, ?_⟩
  · exact (Ideal.map_pow _ _ m).symm.trans_le (Ideal.map_mono hm)
  · exact (Ideal.map_pow _ _ n).symm.trans_le (Ideal.map_mono hn)

/-- Some positive power of an ideal of definition lies in any open ideal. -/
theorem exists_pow_succ_le {J : Ideal R} (hI : IsAdic I) (hJ : IsOpen (J : Set R)) :
    ∃ n : ℕ, I ^ (n + 1) ≤ J := by
  obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp (hJ.mem_nhds J.zero_mem)
  exact ⟨n, (Ideal.pow_le_pow_right n.le_succ).trans hn⟩

/-- The product of an ideal of definition with an open ideal is an ideal of definition: it
contains a power of the first, so it is open, and it lies in the first. -/
theorem mul {J : Ideal R} (hI : IsAdic I) (hJ : IsOpen (J : Set R)) : IsAdic (I * J) := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  obtain ⟨n, hn⟩ := hI.exists_pow_succ_le hJ
  refine hI.isAdic_iff_isOpen_and_exists_pow_le.mpr
    ⟨?_, 1, by simpa using Ideal.mul_le_left (I := I) (J := J)⟩
  refine Submodule.isOpen_mono ?_ (hI.isOpen_pow (n + 2))
  rw [pow_succ']
  exact Ideal.mul_mono_right hn

/-- A continuous ring homomorphism carries some positive power of an ideal of definition of its
source into any open ideal of its target. -/
theorem exists_pow_succ_le_comap {S : Type*} [CommRing S] [TopologicalSpace S] {J : Ideal S}
    (hI : IsAdic I) (hJ : IsOpen (J : Set S)) {f : R →+* S} (hf : Continuous f) :
    ∃ n : ℕ, I ^ (n + 1) ≤ J.comap f :=
  hI.exists_pow_succ_le (hJ.preimage hf)

/-- The radical of an ideal of definition is again an ideal of definition whenever that
radical is finitely generated, in particular over a noetherian ring (EGA I, Ch. 0, 7.1.7). -/
theorem radical (hI : IsAdic I) (hfg : I.radical.FG) : IsAdic I.radical := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  apply hI.isAdic_iff_isOpen_and_exists_pow_le.mpr
  exact ⟨Submodule.isOpen_mono Ideal.le_radical (by simpa using hI.isOpen_pow 1),
    Ideal.exists_pow_le_of_le_radical_of_fg le_rfl hfg⟩

/-- A ring whose topology is the `I`-adic one is linearly topologized: the powers of `I` form a
neighbourhood basis of zero consisting of ideals. This is the `IsAdic` counterpart of
`Ideal.isLinearTopology`. -/
theorem isLinearTopology (hI : IsAdic I) : IsLinearTopology R R :=
  hI ▸ I.isLinearTopology

/-- A ring homomorphism from an `I`-adic ring to a `J`-adic ring is continuous as soon as it
carries `I` into the radical of `J`, provided `I` is finitely generated. Mapping `I` into `J`
itself is the special case `J ≤ J.radical`. -/
theorem continuous_of_map_le_radical {S : Type*} [CommRing S] [TopologicalSpace S] {J : Ideal S}
    (hI : IsAdic I) (hJ : IsAdic J) (hfg : I.FG) {f : R →+* S} (hf : I.map f ≤ J.radical) :
    Continuous f := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have : IsTopologicalRing S := hJ ▸ J.nonarchimedean.toIsTopologicalRing
  -- the image of `I` is finitely generated, so some power `(f I) ^ k` lies in `J`, and `f`
  -- carries `I ^ (k * n)` into `J ^ n`
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hf (hfg.map f)
  refine continuous_of_tendsto_nhds_zero f ?_
  rw [hI.hasBasis_nhds_zero.tendsto_iff hJ.hasBasis_nhds_zero]
  refine fun n _ ↦ ⟨k * n, trivial, fun x hx ↦ ?_⟩
  have hmem : f x ∈ (I ^ (k * n)).map f := Ideal.mem_map_of_mem f hx
  rw [Ideal.map_pow, pow_mul] at hmem
  exact Ideal.pow_right_mono hk n hmem

/-- A continuous ring homomorphism carries an ideal of definition into the radical of every
ideal of definition of its target. Unlike the converse, this needs no finite generation. -/
theorem map_le_radical_of_continuous {S : Type*} [CommRing S] [TopologicalSpace S]
    {J : Ideal S} (hI : IsAdic I) (hJ : IsAdic J) {f : R →+* S} (hf : Continuous f) :
    I.map f ≤ J.radical := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact hJ.isTopologicallyNilpotent_iff_mem_radical.mp
    ((hI.isTopologicallyNilpotent_of_mem hx).map hf)

/-- Continuity can be tested on arbitrary ideals of definition, provided some finitely
generated ideal defines the source topology. The tested ideals need not be finitely generated,
and neither ring needs to be complete. -/
theorem continuous_iff_map_le_radical {S : Type*} [CommRing S] [TopologicalSpace S]
    {J : Ideal S} {K : Ideal R} (hI : IsAdic I) (hJ : IsAdic J) (hK : IsAdic K)
    (hKfg : K.FG) {f : R →+* S} : Continuous f ↔ I.map f ≤ J.radical := by
  refine ⟨hI.map_le_radical_of_continuous hJ, fun hf ↦ ?_⟩
  apply hK.continuous_of_map_le_radical hJ hKfg
  calc
    K.map f ≤ K.radical.map f := Ideal.map_mono Ideal.le_radical
    _ = I.radical.map f := congrArg (Ideal.map f) (hK.radical_eq hI)
    _ ≤ (I.map f).radical := Ideal.map_radical_le f
    _ ≤ J.radical := Ideal.radical_le_radical_iff.mpr hf

/-- For ideals of definition `I` of `R` and `J` of `S`, a ring homomorphism `f : R →+* S` is
continuous if and only if `(I ^ k).map f ≤ J` for some positive integer `k`, without requiring
finite generation or completeness (EGA I, Ch. 0, 7.1.3–7.1.4; Ch. I, 10.2.2). -/
theorem continuous_iff_exists_pos_pow_map_le {S : Type*} [CommRing S] [TopologicalSpace S]
    {J : Ideal S} (hI : IsAdic I) (hJ : IsAdic J) {f : R →+* S} :
    Continuous f ↔ ∃ k > 0, (I ^ k).map f ≤ J := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have : IsTopologicalRing S := hJ ▸ J.nonarchimedean.toIsTopologicalRing
  refine ⟨fun hf ↦ ?_, fun ⟨k, _, hk⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hI.exists_pow_succ_le_comap (by simpa using hJ.isOpen_pow 1) hf
    exact ⟨n + 1, Nat.succ_pos n, Ideal.map_le_iff_le_comap.mpr hn⟩
  · refine continuous_of_tendsto_nhds_zero f ?_
    rw [hI.hasBasis_nhds_zero.tendsto_iff hJ.hasBasis_nhds_zero]
    refine fun n _ ↦ ⟨k * n, trivial, fun x hx ↦ Ideal.pow_right_mono hk n ?_⟩
    rw [← Ideal.map_pow, ← pow_mul]; exact Ideal.mem_map_of_mem f hx

/-- A ring homomorphism from an `I`-adic ring into a discrete ring is continuous exactly
when its kernel contains a power of `I`. -/
theorem continuous_iff_exists_pow_le_ker {S : Type*} [CommRing S] [TopologicalSpace S]
    [DiscreteTopology S] (hI : IsAdic I) {f : R →+* S} :
    Continuous f ↔ ∃ n : ℕ, I ^ n ≤ RingHom.ker f := by
  have hS : IsAdic (⊥ : Ideal S) := is_bot_adic_iff.mpr inferInstance
  rw [hI.continuous_iff_exists_pos_pow_map_le hS, RingHom.ker_eq_comap_bot]
  simp only [Ideal.map_le_iff_le_comap]
  exact ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩,
    fun ⟨n, hn⟩ ↦ ⟨n + 1, n.succ_pos, (Ideal.pow_le_pow_right n.le_succ).trans hn⟩⟩

/-- When the source topology has a finitely generated ideal of definition, a ring homomorphism
is continuous exactly when it sends every element of any ideal of definition to a
topologically nilpotent element. Neither ring needs to be complete. -/
theorem continuous_iff_forall_isTopologicallyNilpotent {S : Type*} [CommRing S]
    [TopologicalSpace S] {J : Ideal S} {K : Ideal R} (hI : IsAdic I) (hJ : IsAdic J)
    (hK : IsAdic K) (hKfg : K.FG) {f : R →+* S} :
    Continuous f ↔ ∀ a ∈ I, IsTopologicallyNilpotent (f a) := by
  rw [hI.continuous_iff_map_le_radical hJ hK hKfg, Ideal.map_le_iff_le_comap]
  simp only [IsMemLE.le_iff_mem_imp_mem, Ideal.mem_comap,
      hJ.isTopologicallyNilpotent_iff_mem_radical]

/-- A ring homomorphism is continuous if it sends an ideal of definition into an ideal
of definition of the target. -/
theorem continuous_of_map_le {S : Type*} [CommRing S] [TopologicalSpace S] {J : Ideal S}
    (hI : IsAdic I) (hJ : IsAdic J) {f : R →+* S} (hf : I.map f ≤ J) : Continuous f :=
  (hI.continuous_iff_exists_pos_pow_map_le hJ).mpr ⟨1, one_pos, by rwa [pow_one]⟩

/-- A ring whose topology is the `I`-adic one is also `J`-adic for every finitely generated ideal
`J` with the same radical as the finitely generated ideal `I`: each power of either ideal contains
a power of the other. -/
theorem of_radical_eq {J : Ideal R} (hI : IsAdic I) (hIfg : I.FG) (hJfg : J.FG)
    (h : I.radical = J.radical) : IsAdic J := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.le_radical.trans h.le) hIfg
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.le_radical.trans h.ge) hJfg
  rw [isAdic_iff]
  refine ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · -- `J ^ n` contains the open ideal `I ^ (k * n)`
    refine Submodule.isOpen_mono ?_ (hI.isOpen_pow (k * n))
    rw [pow_mul]
    exact Ideal.pow_right_mono hk n
  · -- `s` contains some `I ^ n`, which contains `J ^ (m * n)`
    obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp hs
    refine ⟨m * n, subset_trans ?_ hn⟩
    rw [pow_mul]
    exact Ideal.pow_right_mono hm n

/-- An open quotient of an adic ring has the adic topology of the extended ideal. Neither
finite generation nor completeness of the defining ideal is required, and the quotient needs no
topological-ring assumption. -/
theorem map_of_isOpenQuotientMap {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S]
    {I : Ideal R} (hI : IsAdic I) (f : R →+* S) (hf : IsOpenQuotientMap f) :
    IsAdic (I.map f) := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have hq : IsOpenQuotientMap (Prod.map f f) := hf.prodMap hf
  have : IsTopologicalRing S := IsTopologicalSemiring.toIsTopologicalRing
    { toContinuousAdd := ⟨hq.continuous_comp_iff.mp (by
        simpa [Function.comp_def] using hf.continuous.comp continuous_add)⟩
      toContinuousMul := ⟨hq.continuous_comp_iff.mp (by
        simpa [Function.comp_def] using hf.continuous.comp continuous_mul)⟩ }
  have hmap (n : ℕ) : (((I.map f) ^ n : Ideal S) : Set S) =
      f '' ((I ^ n : Ideal R) : Set R) := by
    rw [← Ideal.map_pow, Ideal.map_eq_image_of_surjective f hf.surjective]
  refine isAdic_iff.mpr ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hmap]
    exact hf.isOpenMap _ (hI.isOpen_pow n)
  · obtain ⟨n, -, hn⟩ := hI.hasBasis_nhds_zero.mem_iff.mp
      (hf.continuous.continuousAt.preimage_mem_nhds (by simpa using hs))
    refine ⟨n, ?_⟩
    rw [hmap]
    exact Set.image_subset_iff.mpr hn

/-- Conversely, a surjective ring homomorphism out of an `I`-adic ring is an open quotient map
when its target carries the adic topology of the extended ideal. Neither finite generation nor
completeness of the defining ideal is required. -/
theorem isOpenQuotientMap_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] {I : Ideal R} (hI : IsAdic I) {f : R →+* S}
    (hf : Function.Surjective f) (hS : IsAdic (I.map f)) : IsOpenQuotientMap f := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have : IsTopologicalRing S := hS ▸ (I.map f).nonarchimedean.toIsTopologicalRing
  -- `f` carries each power of `I` onto the corresponding power of `I.map f`
  have hmap (n : ℕ) : f '' ((I ^ n : Ideal R) : Set R) = (((I.map f) ^ n : Ideal S) : Set S) := by
    rw [← Ideal.map_pow, Ideal.map_eq_image_of_surjective f hf]
  refine ⟨hf, continuous_of_continuousAt_zero f ?_, ?_⟩
  · rw [ContinuousAt, map_zero]
    exact (hI.hasBasis_nhds_zero.tendsto_iff hS.hasBasis_nhds_zero).mpr fun n _ ↦
      ⟨n, trivial, fun x hx ↦ hmap n ▸ Set.mem_image_of_mem f hx⟩
  · refine (IsTopologicalAddGroup.isOpenMap_iff_nhds_zero (f := f)).mpr ?_
    exact (hS.hasBasis_nhds_zero.le_basis_iff (hI.hasBasis_nhds_zero.map f)).mpr fun n _ ↦
      ⟨n, trivial, (hmap n).ge⟩

end IsAdic

/-- Finitely generated ideals with the same radical define the same adic topology. -/
theorem Ideal.adicTopology_eq_of_radical_eq {R : Type*} [CommRing R] {I J : Ideal R}
    (hIfg : I.FG) (hJfg : J.FG) (h : I.radical = J.radical) :
    I.adicTopology = J.adicTopology :=
  letI := I.adicTopology
  -- for the `I`-adic topology, `IsAdic I` is `rfl` by the definition of `IsAdic`
  IsAdic.of_radical_eq (I := I) rfl hIfg hJfg h

/-- Let `t : R →* S` be a monoid homomorphism and `x : S`. If `a` and `b` generate ideals of `R`
with the same radical, then a topology on `S` is the `(x, t a)`-adic one exactly when it is the
`(x, t b)`-adic one. -/
theorem Ideal.isAdic_span_pair_map_iff_of_radical_eq {R S : Type*} [CommSemiring R] [CommRing S]
    [TopologicalSpace S] {a b : R} (t : R →* S) (x : S)
    (h : (Ideal.span {a}).radical = (Ideal.span {b}).radical) :
    IsAdic (Ideal.span {x, t a}) ↔ IsAdic (Ideal.span {x, t b}) :=
  have hrad := Ideal.radical_span_pair_map_eq_of_radical_eq t x h
  ⟨fun hI ↦ hI.of_radical_eq (Submodule.fg_span (by simp)) (Submodule.fg_span (by simp)) hrad,
    fun hI ↦ hI.of_radical_eq (Submodule.fg_span (by simp)) (Submodule.fg_span (by simp)) hrad.symm⟩

section InitialTopology

open Filter Topology

namespace Ideal

variable {R : Type*} [CommRing R]

/-- The `I`-adic topology on a commutative ring `R` is the initial topology induced by the quotient
maps `R → R ⧸ I ^ (n + 1)` into the discrete rings `R ⧸ I ^ (n + 1)`. -/
theorem adicTopology_eq_iInf_induced (I : Ideal R) :
    I.adicTopology =
      ⨅ n : ℕ, TopologicalSpace.induced (Ideal.Quotient.mk (I ^ (n + 1))) ⊥ := by
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  rw [nhds_iInf]
  simp only [TauCeti.nhds_induced_bot, Ideal.Quotient.preimage_mk_singleton]
  refine le_antisymm ?_ ?_
  · exact le_iInf fun n ↦ le_principal_iff.mpr
      ((I.hasBasis_nhds_adic x).mem_of_mem (i := n + 1) trivial)
  · exact (I.hasBasis_nhds_adic x).ge_iff.mpr fun n _ ↦
      mem_iInf_of_mem n (mem_principal.mpr (Set.image_mono (Ideal.pow_le_pow_right n.le_succ)))

/-- The `I`-adic topology on a commutative ring `R` is the initial topology induced by the quotient
maps `R → R ⧸ I ^ n` into the discrete rings `R ⧸ I ^ n`. -/
theorem adicTopology_eq_iInf_induced_pow (I : Ideal R) :
    I.adicTopology =
      ⨅ n : ℕ, TopologicalSpace.induced (Ideal.Quotient.mk (I ^ n)) ⊥ := by
  rw [adicTopology_eq_iInf_induced]
  refine le_antisymm (le_iInf fun n ↦ ?_) (le_iInf fun n ↦ iInf_le _ (n + 1))
  cases n with
  | zero =>
    have : Subsingleton (R ⧸ I ^ 0) :=
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ Ideal.Quotient.eq.mpr (by simp [pow_zero])⟩
    rw [Subsingleton.elim (⊥ : TopologicalSpace (R ⧸ I ^ 0)) ⊤, induced_top]
    exact le_top
  | succ n => exact iInf_le _ n

end Ideal

namespace IsAdic

variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}

/-- If an ideal `I` defines the topology of `R`, then the topology of `R` is the initial topology
induced by the quotient maps `R → R ⧸ I ^ (n + 1)` into discrete rings. -/
theorem eq_iInf_induced (hI : IsAdic I) :
    ‹TopologicalSpace R› =
      ⨅ n : ℕ, TopologicalSpace.induced (Ideal.Quotient.mk (I ^ (n + 1))) ⊥ :=
  hI.trans (Ideal.adicTopology_eq_iInf_induced I)

end IsAdic

end InitialTopology
