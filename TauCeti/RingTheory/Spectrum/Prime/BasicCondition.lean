/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Topology.LocallyClosed
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Spectral.ConstructibleTopology

/-!
# Basic locally closed conditions on a prime spectrum

A basic condition on a commutative ring `A` is a pair `(a, s)` of an ideal `a` and an element
`s`. It denotes the locally closed subset `V(a) ∩ D(s)` of `Spec A`. Its coordinate ring is
`(A ⧸ a)[1/s]`, the localization of the quotient away from the image of `s`.

Finite unions of basic conditions with finitely generated ideals are constructible, and the prime
spectrum is compact for the constructible topology. So infinitely many such conditions have a
common prime as soon as any finitely many of them do. This is applied to the conditions
`f x ∈ P ↔ x ∈ P` for a self-map `f` of the ring.

## Main definitions

* `TauCeti.BasicCondition`: a pair of an ideal (the equations) and an element (the inequation).
* `TauCeti.BasicCondition.carrier`: the primes `p` with `a ≤ p` and `s ∉ p`.
* `TauCeti.BasicCondition.coordinateRing`: the ring `(A ⧸ a)[1/s]`.
* `TauCeti.BasicCondition.coefficientMap`: the ring map `A →+* (A ⧸ a)[1/s]`.
* `TauCeti.BasicCondition.lift`: the ring map out of the coordinate ring that a ring map
  `f : A →+* B` with `f a = 0` and `f s` a unit induces.
* `TauCeti.BasicCondition.toResidueField`: the map from the coordinate ring to the residue field
  of a prime of the condition.
* `TauCeti.BasicCondition.primeSpectrumHomeomorph`: the homeomorphism between the prime spectrum
  of the coordinate ring and the carrier.

## Main statements

* `TauCeti.BasicCondition.lift_comp_coefficientMap` and `TauCeti.BasicCondition.ringHom_ext`:
  the universal property of the coordinate ring.
* `TauCeti.BasicCondition.mem_carrier_ker_iff`: a ring map `φ` to a domain satisfies the
  condition, in the sense that the point `ker φ` of `Spec A` lies in the carrier, exactly when it
  kills `a` and not `s`. For a map to a field, `mem_carrier_ker_iff_exists_comp_coefficientMap_eq`
  says that this happens exactly when `φ` factors through the coordinate ring.
* `TauCeti.BasicCondition.range_comap_coefficientMap`: the image of the prime spectrum of the
  coordinate ring in `Spec A` is the carrier, and `isEmbedding_comap_coefficientMap` says that
  the map is an embedding.
* `TauCeti.BasicCondition.isLocallyClosed_carrier`: the carrier is locally closed,
  `exists_mem_carrier_subset_of_isLocallyClosedAt` produces a basic chart around any point where
  a set is locally closed with equations its vanishing ideal, and
  `isConstructible_carrier` says that it is constructible if `a` is finitely generated.
* `TauCeti.BasicCondition.eq_zero_of_forall_toResidueField_eq_zero`: if `a` is the vanishing ideal
  of a set `S` of primes, then an element of the coordinate ring is zero as soon as it vanishes at
  the primes of `S` satisfying the condition.
* `TauCeti.BasicCondition.carrier_eq_empty_iff`: the carrier is empty if and only if the image of
  `s` in `A ⧸ a` is nilpotent, and `subsingleton_coordinateRing_iff` says that this happens
  exactly when the coordinate ring is zero.
* `TauCeti.BasicCondition.carrier_radical`: the carrier does not change when `a` is replaced by
  its radical, and `isReduced_coordinateRing` says that the coordinate ring of a radical ideal is
  reduced. Nor does it change when `s` is replaced by a positive power (`carrier_pow_succ`).
* `TauCeti.BasicCondition.carrier_sup_mul`: the carrier of `(a ⊔ b, s * t)` is the intersection
  of the carriers of `(a, s)` and `(b, t)`.
* `TauCeti.BasicCondition.compl_carrier_of_eq_span`: for `a` spanned by the family `g`, the
  complement of the carrier is `V(s) ∪ ⋃ i, D(g i)`.
* `TauCeti.BasicCondition.exists_disjoint_refinement`: finitely many basic conditions with
  finitely generated ideals have a finite refinement into pairwise disjoint basic conditions that
  cover `Spec A`.
* `Ideal.exists_isPrime_mem_forall_apply_mem_iff`: for a self-map `f` of `A`, a prime `P` with
  `f x ∈ P ↔ x ∈ P` for all `x` in a set exists as soon as one exists for each finite subset.

## References

* Michael Wibmer, *Gröbner bases for families of affine or projective schemes*, J. Symbolic
  Comput. 42 (2007), 803-834. arXiv:math/0608019v1.
-/

public section

open PrimeSpectrum Topology

namespace TauCeti

/-- A condition on the primes of `A` given by the vanishing of the elements of an ideal and the
nonvanishing of one element. -/
@[ext]
structure BasicCondition (A : Type*) [CommRing A] where
  /-- An ideal of elements required to vanish on the condition. It may be smaller than the ideal of
  all elements that vanish on the carrier. -/
  equations : Ideal A
  /-- The element that does not vanish on the condition. -/
  inequation : A

namespace BasicCondition

variable {A : Type*} [CommRing A] (c : BasicCondition A)

/-- The primes satisfying the equations and the inequation of a basic condition. -/
def carrier (c : BasicCondition A) : Set (PrimeSpectrum A) :=
  PrimeSpectrum.zeroLocus (c.equations : Set A) ∩
    (PrimeSpectrum.basicOpen c.inequation : Set (PrimeSpectrum A))

/-- A prime lies in the carrier when it contains the equations and misses the inequation. -/
@[simp]
theorem mem_carrier {c : BasicCondition A} {p : PrimeSpectrum A} :
    p ∈ c.carrier ↔ c.equations ≤ p.asIdeal ∧ c.inequation ∉ p.asIdeal := by
  rw [carrier, Set.mem_inter_iff, mem_zeroLocus, SetLike.coe_subset_coe, SetLike.mem_coe,
    mem_basicOpen]

/-- The carrier of a basic condition is locally closed. -/
theorem isLocallyClosed_carrier : IsLocallyClosed c.carrier :=
  (isClosed_zeroLocus _).isLocallyClosed.inter (basicOpen c.inequation).isOpen.isLocallyClosed

/-- If the equations form the vanishing ideal of `S`, the carrier is the basic open
defined by the inequation inside the closure of `S`. -/
theorem carrier_eq_closure_inter_basicOpen {S : Set (PrimeSpectrum A)}
    (hS : c.equations = vanishingIdeal S) :
    c.carrier = closure S ∩ (basicOpen c.inequation : Set (PrimeSpectrum A)) := by
  rw [carrier, hS, zeroLocus_vanishingIdeal_eq_closure]

omit c in
/-- Every point at which a set `S ⊆ Spec A` is locally closed lies in a basic chart with
equations `vanishingIdeal S` whose carrier is contained in `S`. -/
theorem exists_mem_carrier_subset_of_isLocallyClosedAt {S : Set (PrimeSpectrum A)}
    {p : PrimeSpectrum A} (hS : IsLocallyClosedAt S p) (hp : p ∈ S) :
    ∃ s : A, p ∈ (⟨vanishingIdeal S, s⟩ : BasicCondition A).carrier ∧
      (⟨vanishingIdeal S, s⟩ : BasicCondition A).carrier ⊆ S := by
  obtain ⟨U, hU, hsub⟩ := isLocallyClosedAt_iff_exists_inter_closure_subset.1 hS
  obtain ⟨_, ⟨s, rfl⟩, hps, hs⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.1 hU
  have he := (⟨vanishingIdeal S, s⟩ : BasicCondition A).carrier_eq_closure_inter_basicOpen
    (S := S) rfl
  refine ⟨s, he.symm ▸ ⟨subset_closure hp, hps⟩, ?_⟩
  rw [he, Set.inter_comm]
  exact (Set.inter_subset_inter_left _ hs).trans hsub

/-- The carrier of a basic condition with finitely generated equations is constructible. -/
theorem isConstructible_carrier (h : c.equations.FG) : IsConstructible c.carrier :=
  (isConstructible_compl.1 <| (isRetrocompact_zeroLocus_compl_of_fg h).isConstructible
    (isClosed_zeroLocus _).isOpen_compl).inter isConstructible_basicOpen

/-- The quotient by the equations with the image of the inequation inverted. -/
abbrev coordinateRing (c : BasicCondition A) :=
  Localization.Away (Ideal.Quotient.mk c.equations c.inequation)

/-- The coefficient map from the parameter ring to the coordinate ring of the chart. -/
noncomputable def coefficientMap (c : BasicCondition A) :
    A →+* c.coordinateRing :=
  (algebraMap (A ⧸ c.equations) c.coordinateRing).comp (Ideal.Quotient.mk c.equations)

/-- The coefficient map is the quotient map followed by the localization map. -/
theorem coefficientMap_def :
    c.coefficientMap =
      (algebraMap (A ⧸ c.equations) c.coordinateRing).comp (Ideal.Quotient.mk c.equations) := by
  rw [coefficientMap]

/-- The value of the coefficient map at an element. -/
theorem coefficientMap_apply (x : A) :
    c.coefficientMap x =
      algebraMap (A ⧸ c.equations) c.coordinateRing (Ideal.Quotient.mk c.equations x) := by
  rw [coefficientMap_def, RingHom.comp_apply]

/-- The algebra map from the parameter ring to the coordinate ring is the coefficient map. -/
theorem algebraMap_eq_coefficientMap : algebraMap A c.coordinateRing = c.coefficientMap := by
  rw [coefficientMap_def, IsScalarTower.algebraMap_eq A (A ⧸ c.equations) c.coordinateRing,
    Ideal.Quotient.algebraMap_eq]

/-- The coefficient map kills the equations. -/
@[simp]
theorem coefficientMap_eq_zero_of_mem {x : A} (hx : x ∈ c.equations) :
    c.coefficientMap x = 0 := by
  rw [coefficientMap_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- The coefficient map sends the inequation to a unit. -/
@[simp]
theorem isUnit_coefficientMap_inequation : IsUnit (c.coefficientMap c.inequation) := by
  rw [coefficientMap_apply]
  exact IsLocalization.Away.algebraMap_isUnit _

/-! ### The universal property of the coordinate ring -/

section lift

variable {B : Type*} [CommSemiring B] (f : A →+* B)

/-- The ring map out of the coordinate ring that a ring map killing the equations and sending
the inequation to a unit induces. -/
noncomputable def lift (hf : ∀ x ∈ c.equations, f x = 0) (hs : IsUnit (f c.inequation)) :
    c.coordinateRing →+* B :=
  IsLocalization.Away.lift (Ideal.Quotient.mk c.equations c.inequation)
    (g := Ideal.Quotient.lift c.equations f hf) (by rwa [Ideal.Quotient.lift_mk])

/-- The lift agrees with `f` after the coefficient map. -/
@[simp]
theorem lift_coefficientMap (hf : ∀ x ∈ c.equations, f x = 0) (hs : IsUnit (f c.inequation))
    (x : A) : c.lift f hf hs (c.coefficientMap x) = f x := by
  rw [lift, coefficientMap_apply, IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]

/-- The lift composed with the coefficient map is `f`. -/
@[simp]
theorem lift_comp_coefficientMap (hf : ∀ x ∈ c.equations, f x = 0)
    (hs : IsUnit (f c.inequation)) : (c.lift f hf hs).comp c.coefficientMap = f :=
  RingHom.ext (c.lift_coefficientMap f hf hs)

end lift

/-- Two ring maps out of the coordinate ring agree when they agree after the coefficient map. -/
theorem ringHom_ext {B : Type*} [Semiring B] {g h : c.coordinateRing →+* B}
    (hgh : g.comp c.coefficientMap = h.comp c.coefficientMap) : g = h :=
  IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk c.equations c.inequation))
    (Ideal.Quotient.ringHom_ext (by simpa only [coefficientMap_def, RingHom.comp_assoc] using hgh))

/-- The map from the coordinate ring to the residue field of a prime of the condition. -/
noncomputable def toResidueField (p : PrimeSpectrum A) (hp : p ∈ c.carrier) :
    c.coordinateRing →+* p.asIdeal.ResidueField :=
  c.lift (algebraMap A p.asIdeal.ResidueField)
    (fun _ hx ↦ Ideal.algebraMap_residueField_eq_zero.mpr ((mem_carrier.mp hp).1 hx))
    (isUnit_iff_ne_zero.mpr fun h ↦
      (mem_carrier.mp hp).2 (Ideal.algebraMap_residueField_eq_zero.mp h))

/-- The map to a residue field agrees with the algebra map after the coefficient map. -/
@[simp]
theorem toResidueField_coefficientMap (p : PrimeSpectrum A) (hp : p ∈ c.carrier) (x : A) :
    c.toResidueField p hp (c.coefficientMap x) = algebraMap A p.asIdeal.ResidueField x := by
  rw [toResidueField, lift_coefficientMap]

/-- The inequation is a unit in the residue field of every prime of the condition. -/
theorem isUnit_algebraMap_inequation (p : PrimeSpectrum A) (hp : p ∈ c.carrier) :
    IsUnit (algebraMap A p.asIdeal.ResidueField c.inequation) := by
  rw [← toResidueField_coefficientMap c p hp]
  exact c.isUnit_coefficientMap_inequation.map _

/-- **Testing vanishing on a dense set of points.** Suppose that the equations of `c` are the
elements of `A` vanishing on a set `S` of primes. An element of the coordinate ring of `c` is zero
as soon as it vanishes in the residue field of every prime of `S` satisfying `c`. -/
theorem eq_zero_of_forall_toResidueField_eq_zero {S : Set (PrimeSpectrum A)}
    (hS : c.equations = vanishingIdeal S) {x : c.coordinateRing}
    (hx : ∀ p ∈ S, ∀ hp : p ∈ c.carrier, c.toResidueField p hp x = 0) : x = 0 := by
  -- Write `x = b / sⁿ`. Then `b s` vanishes at every prime of `S`, so it is an equation of `c`.
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk c.equations c.inequation) x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← coefficientMap_apply, ← coefficientMap_apply] at hy
  have hb : b * c.inequation ∈ c.equations := by
    rw [hS, mem_vanishingIdeal]
    intro p hpS
    by_cases hs : c.inequation ∈ p.asIdeal
    · exact p.asIdeal.mul_mem_left _ hs
    have hp : p ∈ c.carrier :=
      mem_carrier.2 ⟨fun a ha ↦ (mem_vanishingIdeal S a).1 (hS ▸ ha) p hpS, hs⟩
    refine p.asIdeal.mul_mem_right _ (Ideal.algebraMap_residueField_eq_zero.1 ?_)
    rw [← toResidueField_coefficientMap c p hp, ← hy, map_mul, hx p hpS hp, zero_mul]
  have h0 := c.coefficientMap_eq_zero_of_mem hb
  rw [map_mul, c.isUnit_coefficientMap_inequation.mul_left_eq_zero, ← hy] at h0
  exact (c.isUnit_coefficientMap_inequation.pow n).mul_left_eq_zero.1 h0

/-! ### Field-valued specializations -/

/-- A ring map `φ` to a domain defines the point `ker φ` of `Spec A`. This point satisfies a basic
condition exactly when `φ` kills the equations and not the inequation. -/
theorem mem_carrier_ker_iff {K : Type*} [CommRing K] [IsDomain K] (φ : A →+* K) :
    (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum A) ∈ c.carrier ↔
      (∀ x ∈ c.equations, φ x = 0) ∧ φ c.inequation ≠ 0 := by
  simp [IsMemLE.le_iff_mem_imp_mem]

/-- A ring map to a field satisfies a basic condition, in the sense that the point given by its
kernel lies in the carrier, exactly when it factors through the coordinate ring. -/
theorem mem_carrier_ker_iff_exists_comp_coefficientMap_eq {K : Type*} [Field K] (φ : A →+* K) :
    (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum A) ∈ c.carrier ↔
      ∃ g : c.coordinateRing →+* K, g.comp c.coefficientMap = φ := by
  rw [mem_carrier_ker_iff]
  refine ⟨fun ⟨hφ, hs⟩ ↦ ⟨c.lift φ hφ (isUnit_iff_ne_zero.2 hs), c.lift_comp_coefficientMap _ _ _⟩,
    ?_⟩
  rintro ⟨g, rfl⟩
  exact ⟨fun x hx ↦ by simp [hx], (c.isUnit_coefficientMap_inequation.map g).ne_zero⟩

/-! ### The prime spectrum of the coordinate ring -/

/-- The primes of the quotient that miss the image of the inequation cover the carrier. -/
theorem image_comap_basicOpen_eq_carrier :
    comap (Ideal.Quotient.mk c.equations) ''
        (basicOpen (Ideal.Quotient.mk c.equations c.inequation) : Set _) = c.carrier := by
  rw [← comap_basicOpen, TopologicalSpace.Opens.coe_comap, ContinuousMap.coe_mk,
    Set.image_preimage_eq_inter_range, range_comap_quotientMk_eq_zeroLocus, carrier,
    Set.inter_comm]

/-- The image of the prime spectrum of the coordinate ring is the carrier. -/
theorem range_comap_coefficientMap : Set.range (comap c.coefficientMap) = c.carrier := by
  rw [coefficientMap_def, comap_comp, Set.range_comp,
    localization_away_comap_range c.coordinateRing (Ideal.Quotient.mk c.equations c.inequation),
    image_comap_basicOpen_eq_carrier]

/-- The map of prime spectra along the coefficient map is an embedding. -/
theorem isEmbedding_comap_coefficientMap : IsEmbedding (comap c.coefficientMap) := by
  rw [coefficientMap_def, comap_comp]
  exact (isEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).comp
    (localization_comap_isEmbedding c.coordinateRing
      (Submonoid.powers (Ideal.Quotient.mk c.equations c.inequation)))

/-- The prime spectrum of the coordinate ring is homeomorphic to the carrier. -/
noncomputable def primeSpectrumHomeomorph : PrimeSpectrum c.coordinateRing ≃ₜ c.carrier :=
  c.isEmbedding_comap_coefficientMap.toHomeomorph.trans
    (Homeomorph.setCongr c.range_comap_coefficientMap)

/-- After coercion to `PrimeSpectrum A`, the homeomorphism is the map of prime spectra along the
coefficient map. -/
@[simp]
theorem primeSpectrumHomeomorph_apply_coe (y : PrimeSpectrum c.coordinateRing) :
    (c.primeSpectrumHomeomorph y : PrimeSpectrum A) = comap c.coefficientMap y := by
  -- `Homeomorph.setCongr` keeps the underlying point and changes only the membership proof.
  simp only [primeSpectrumHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  exact c.isEmbedding_comap_coefficientMap.toHomeomorph_apply_coe y

/-- A basic condition is empty exactly when the image of the inequation is nilpotent modulo
the equations. -/
theorem carrier_eq_empty_iff :
    c.carrier = ∅ ↔ IsNilpotent (Ideal.Quotient.mk c.equations c.inequation) := by
  rw [← image_comap_basicOpen_eq_carrier, Set.image_eq_empty,
    TopologicalSpace.Opens.coe_eq_empty, basicOpen_eq_bot_iff]

/-- The coordinate ring is the zero ring exactly when the condition is empty. This uses that a
nonzero commutative ring has a prime ideal. -/
theorem subsingleton_coordinateRing_iff : Subsingleton c.coordinateRing ↔ c.carrier = ∅ := by
  rw [← range_comap_coefficientMap, Set.range_eq_empty_iff, isEmpty_iff_subsingleton]

/-- The condition `V(s²) ∩ D(s)` is empty. -/
example (s : A) : (⟨Ideal.span {s ^ 2}, s⟩ : BasicCondition A).carrier = ∅ :=
  (carrier_eq_empty_iff _).mpr
    ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _⟩

/-! ### The radical, intersections and complements -/

/-- Replacing the equations by their radical does not change the carrier. -/
@[simp]
theorem carrier_radical :
    (⟨c.equations.radical, c.inequation⟩ : BasicCondition A).carrier = c.carrier := by
  simp only [carrier, zeroLocus_radical]

/-- Replacing the inequation by a positive power does not change the carrier. -/
@[simp]
theorem carrier_pow_succ (N : ℕ) :
    (⟨c.equations, c.inequation ^ (N + 1)⟩ : BasicCondition A).carrier = c.carrier := by
  simp only [carrier, basicOpen_pow _ _ N.succ_pos]

/-- The coordinate ring of a condition with radical equations is reduced. With
`carrier_radical`, the condition `(√a, s)` has the same carrier as `(a, s)` and a reduced
coordinate ring. -/
theorem isReduced_coordinateRing (h : c.equations.IsRadical) : IsReduced c.coordinateRing :=
  have := (Ideal.isRadical_iff_quotient_reduced _).mp h
  inferInstance

/-- The condition `(√a, s)` has a reduced coordinate ring. -/
example : IsReduced (⟨c.equations.radical, c.inequation⟩ : BasicCondition A).coordinateRing :=
  isReduced_coordinateRing _ (Ideal.radical_isRadical _)

/-- The carrier of `(a ⊔ b, s * t)` is the intersection of the carriers of `(a, s)` and
`(b, t)`. -/
theorem carrier_sup_mul (d : BasicCondition A) :
    (⟨c.equations ⊔ d.equations, c.inequation * d.inequation⟩ : BasicCondition A).carrier =
      c.carrier ∩ d.carrier := by
  simp only [carrier, zeroLocus_sup, basicOpen_mul, TopologicalSpace.Opens.coe_inf]
  exact Set.inter_inter_inter_comm _ _ _ _

/-- If the equations are spanned by the family `g`, then the complement of the carrier is
`V(s) ∪ ⋃ i, D(g i)`. -/
theorem compl_carrier_of_eq_span {ι : Type*} {g : ι → A}
    (h : c.equations = Ideal.span (Set.range g)) :
    c.carrierᶜ = zeroLocus {c.inequation} ∪ ⋃ i, (basicOpen (g i) : Set (PrimeSpectrum A)) := by
  rw [carrier, Set.compl_inter, basicOpen_eq_zeroLocus_compl, compl_compl, h, zeroLocus_span,
    ← Set.iUnion_singleton_eq_range, zeroLocus_iUnion, Set.compl_iInter, Set.union_comm]
  simp only [basicOpen_eq_zeroLocus_compl]

/-! ### Finite disjoint refinements -/

/-- For `T ⊆ E`, a prime lies in the carrier of `(span T, ∏ e ∈ E \ T, e)` exactly when the
elements of `E` that it contains are those of `T`. -/
theorem mem_carrier_span_prod_iff [DecidableEq A] {E T : Finset A} (hT : T ⊆ E)
    (p : PrimeSpectrum A) :
    p ∈ (⟨Ideal.span T, ∏ e ∈ E \ T, e⟩ : BasicCondition A).carrier ↔
      ∀ e ∈ E, e ∈ p.asIdeal ↔ e ∈ T := by
  simp only [mem_carrier, Ideal.span_le, Ideal.IsPrime.prod_mem_iff, Finset.mem_sdiff,
    not_exists, not_and]
  constructor
  · rintro ⟨hTp, hET⟩ e he
    exact ⟨fun hep ↦ by_contra fun heT ↦ hET e ⟨he, heT⟩ hep, fun heT ↦ hTp heT⟩
  · intro hE
    exact ⟨fun e heT ↦ (hE e (hT heT)).mpr heT, fun e ⟨he, heT⟩ hep ↦ heT ((hE e he).mp hep)⟩

/-- Finitely many basic conditions whose equations are finitely generated have a refinement
into finitely many pairwise disjoint basic conditions that cover the prime spectrum: each
carrier of the refinement lies in or is disjoint from each given carrier. -/
theorem exists_disjoint_refinement {ι : Type*} [Finite ι] (c : ι → BasicCondition A)
    (hc : ∀ i, (c i).equations.FG) :
    ∃ (n : ℕ) (d : Fin n → BasicCondition A),
      (∀ p : PrimeSpectrum A, ∃ j, p ∈ (d j).carrier) ∧
      Pairwise (fun j k ↦ Disjoint (d j).carrier (d k).carrier) ∧
      ∀ i j, (d j).carrier ⊆ (c i).carrier ∨ Disjoint (d j).carrier (c i).carrier := by
  classical
  have := Fintype.ofFinite ι
  choose G hG using hc
  set E : Finset A := Finset.univ.biUnion G ∪ Finset.univ.image fun i ↦ (c i).inequation
  have hGE (i : ι) : G i ⊆ E :=
    (Finset.subset_biUnion_of_mem G (Finset.mem_univ i)).trans Finset.subset_union_left
  have hsE (i : ι) : (c i).inequation ∈ E :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let T (j : Fin E.powerset.card) : Finset A := (E.powerset.equivFin.symm j).val
  have hTE (j : Fin E.powerset.card) : T j ⊆ E :=
    Finset.mem_powerset.mp (E.powerset.equivFin.symm j).property
  refine ⟨E.powerset.card, fun j ↦ ⟨Ideal.span (T j), ∏ e ∈ E \ T j, e⟩, ?_, ?_, ?_⟩
  · intro p
    refine ⟨E.powerset.equivFin ⟨E.filter (· ∈ p.asIdeal), Finset.mem_powerset.mpr
      (Finset.filter_subset _ _)⟩, ?_⟩
    rw [mem_carrier_span_prod_iff (hTE _)]
    intro e he
    simp only [T, Equiv.symm_apply_apply, Finset.mem_filter, he, true_and]
  · intro j k hjk
    refine Set.disjoint_left.mpr fun p hj hk ↦ hjk ?_
    rw [mem_carrier_span_prod_iff (hTE j)] at hj
    rw [mem_carrier_span_prod_iff (hTE k)] at hk
    refine E.powerset.equivFin.symm.injective (Subtype.ext (Finset.ext fun e ↦ ?_))
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · exact (hk e (hTE j he)).mp ((hj e (hTE j he)).mpr he)
    · exact (hj e (hTE k he)).mp ((hk e (hTE k he)).mpr he)
  · intro i j
    by_cases hij : G i ⊆ T j ∧ (c i).inequation ∉ T j
    · left
      intro p hp
      rw [mem_carrier_span_prod_iff (hTE j)] at hp
      rw [mem_carrier, ← hG i, Ideal.span_le]
      exact ⟨fun e he ↦ (hp e (hGE i he)).mpr (hij.1 he),
        fun hsp ↦ hij.2 ((hp _ (hsE i)).mp hsp)⟩
    · right
      refine Set.disjoint_left.mpr fun p hj hi ↦ hij ?_
      rw [mem_carrier_span_prod_iff (hTE j)] at hj
      rw [mem_carrier, ← hG i, Ideal.span_le] at hi
      exact ⟨fun e he ↦ (hj e (hGE i he)).mp (hi.1 he),
        fun hsT ↦ hi.2 ((hj _ (hsE i)).mpr hsT)⟩

/-- Over a Noetherian ring, finitely many basic conditions have a finite refinement into pairwise
disjoint basic conditions that cover the prime spectrum. -/
example [IsNoetherianRing A] {ι : Type*} [Finite ι] (c : ι → BasicCondition A) :
    ∃ (n : ℕ) (d : Fin n → BasicCondition A),
      (∀ p : PrimeSpectrum A, ∃ j, p ∈ (d j).carrier) ∧
      Pairwise (fun j k ↦ Disjoint (d j).carrier (d k).carrier) ∧
      ∀ i j, (d j).carrier ⊆ (c i).carrier ∨ Disjoint (d j).carrier (c i).carrier :=
  exists_disjoint_refinement c fun i ↦ IsNoetherian.noetherian (c i).equations

end BasicCondition

/-- A basic constructible set `V(g₁, ..., gₙ) \ V(f)` is the carrier of the basic condition
`(span {g₁, ..., gₙ}, f)`. -/
theorem _root_.PrimeSpectrum.BasicConstructibleSetData.toSet_eq_carrier {A : Type*} [CommRing A]
    (C : BasicConstructibleSetData A) :
    C.toSet = (⟨Ideal.span (Set.range C.g), C.f⟩ : BasicCondition A).carrier := by
  rw [BasicConstructibleSetData.toSet, BasicCondition.carrier, zeroLocus_span,
    basicOpen_eq_zeroLocus_compl, Set.sdiff_eq]

/-! ### Compactness -/

/-- **Compactness for primes stable on a set.** Let `a` be an element and `f` a self-map of a
commutative semiring `A`. If for every finite subset `t` of `X` some prime containing `a` satisfies
`f x ∈ P ↔ x ∈ P` for all `x ∈ t`, then some prime containing `a` does so for all `x ∈ X`. -/
theorem _root_.Ideal.exists_isPrime_mem_forall_apply_mem_iff {A : Type*} [CommSemiring A] (a : A)
    (f : A → A) (X : Set A) (h : ∀ t : Finset A, ↑t ⊆ X →
      ∃ P : Ideal A, P.IsPrime ∧ a ∈ P ∧ ∀ x ∈ t, f x ∈ P ↔ x ∈ P) :
    ∃ P : Ideal A, P.IsPrime ∧ a ∈ P ∧ ∀ x ∈ X, f x ∈ P ↔ x ∈ P := by
  -- Each condition cuts out a constructible subset of `Spec A`.
  let T (x : Option X) : Set (PrimeSpectrum A) := x.elim (basicOpen a)ᶜ fun x ↦
    (basicOpen (f x) ∩ basicOpen x.val) ∪ ((basicOpen (f x))ᶜ ∩ (basicOpen x.val)ᶜ)
  have hT (x : X) (P : PrimeSpectrum A) :
      P ∈ T (some x) ↔ (f x ∈ P.asIdeal ↔ x.val ∈ P.asIdeal) := by
    simp only [T, Option.elim_some, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      SetLike.mem_coe, mem_basicOpen]
    tauto
  have ha (P : PrimeSpectrum A) : P ∈ T none ↔ a ∈ P.asIdeal := by
    simp only [T, Option.elim_none, Set.mem_compl_iff, SetLike.mem_coe, mem_basicOpen, not_not]
  obtain ⟨P, hP⟩ := IsConstructible.nonempty_iInter (T := T)
    (Option.forall.2 ⟨isConstructible_basicOpen.compl, fun _ ↦
      (isConstructible_basicOpen.inter isConstructible_basicOpen).union
        (isConstructible_basicOpen.compl.inter isConstructible_basicOpen.compl)⟩)
    fun t ↦ by
      classical
      obtain ⟨P, hP, haP, hPt⟩ := h (t.eraseNone.image Subtype.val) (by simp)
      refine ⟨⟨P, hP⟩, Set.mem_iInter₂.2 (Option.forall.2 ⟨fun _ ↦ (ha _).2 haP, fun x hx ↦ ?_⟩)⟩
      exact (hT x _).2 (hPt _ (Finset.mem_image_of_mem _ (Finset.mem_eraseNone.2 hx)))
  rw [Set.mem_iInter] at hP
  exact ⟨P.asIdeal, P.isPrime, (ha P).1 (hP none), fun x hx ↦ (hT ⟨x, hx⟩ P).1 (hP (some ⟨x, hx⟩))⟩

end TauCeti
