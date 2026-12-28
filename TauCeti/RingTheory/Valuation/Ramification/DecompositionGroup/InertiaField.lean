/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Invariant.Etale
import TauCeti.RingTheory.Invariant.Galois
import TauCeti.RingTheory.Invariant.Profinite.Inertia
import TauCeti.RingTheory.Invariant.Profinite.ValuationSubring
import TauCeti.RingTheory.Unramified.LocalRing
import TauCeti.RingTheory.Valuation.Integral.Prufer
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The inertia field and the residue extension of a place of a Galois extension

Let `O` be a valuation subring of a field `K`, let `L / K` be a Galois extension, possibly infinite,
and let `B` be a valuation subring of `L` with `B ∩ K = O`. This file proves the three basic facts
on the decomposition group `D` and the inertia group `I` of `B` in `Gal(L/K)`.

* Restriction to a normal subextension maps inertia onto inertia.
* If `O` is a discrete valuation ring, the fixed field of `I` has the same value group as `K`.
* The residue field of `B` is normal over that of `O`, and `D` maps onto its automorphism group.

No henselian or completeness hypothesis is made on `O`, and the residue extension may be
inseparable.

## Implementation notes

The statements are read at the centre `Q` of `B` on the integral closure of `O` in `L`: this is a
Prüfer domain on which the profinite group `Gal(L/K)` acts with invariants `O`, and `I` is the
inertia group of `Q`. In the discrete case, an element `x` of the fixed field of `I` lies in a
finite Galois extension `M / K`, and its stabilizer in `Gal(M/K)` contains the inertia group there,
so the ring of integral elements of `M` fixed by this stabilizer is unramified over `O` at the prime
below `Q`. A uniformizer of `O` is then a uniformizer there.

## Main results

* `ValuationSubring.map_inertiaGroup_restrictNormalHom`: restriction maps inertia onto inertia.
* `ValuationSubring.exists_valuation_algebraMap_eq_of_forall_mem_inertiaGroup`: **the inertia field
  is unramified**, every element fixed by inertia has the value of an element of `K`;
  `ValuationSubring.exists_valuation_eq_zpow_of_forall_mem_inertiaGroup`: this value is a power of
  the value of a uniformizer.
* `ValuationSubring.normal_residueField`: the residue extension is normal.
* `ValuationSubring.exists_decompositionSubgroup_smul_eq`: the decomposition group maps onto the
  automorphism group of the residue extension.

## References

* J.-P. Serre, *Local Fields*, Ch. I, §7.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §5.2.
-/

public section

open IsLocalRing IntermediateField

/-- Let `S` be a Noetherian domain, essentially of finite type over `R`, and let `q` be a prime of
`S` that lies over the principal ideal `(t)` and is unramified over `R`. Then every nonzero `s ∈ S`
is a power of `t` up to elements outside `q`. -/
theorem Algebra.IsUnramifiedAt.exists_mul_eq_pow_mul {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsDomain S] [IsNoetherianRing S] [Algebra.EssFiniteType R S] (t : R)
    (q : Ideal S) [q.IsPrime] [q.LiesOver (Ideal.span {t})] [Algebra.IsUnramifiedAt R q]
    {s : S} (hs : s ≠ 0) :
    ∃ (k : ℕ) (a b : S), a ∉ q ∧ b ∉ q ∧ b * s = algebraMap R S t ^ k * a := by
  let Sq := Localization.AtPrime q
  have hle : q.primeCompl ≤ nonZeroDivisors S := q.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap S Sq) := IsLocalization.injective Sq hle
  have : IsDomain Sq := IsLocalization.isDomain_localization hle
  have : IsNoetherianRing Sq := IsLocalization.isNoetherianRing q.primeCompl Sq inferInstance
  have hmax : maximalIdeal Sq = Ideal.span {algebraMap R Sq t} :=
    Algebra.IsUnramifiedAt.maximalIdeal_eq_span_singleton t q
  have hnu : ¬ IsUnit (algebraMap R Sq t) := by
    rw [← mem_nonunits_iff, ← mem_maximalIdeal, hmax]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hsu, hu⟩ := (FiniteMultiplicity.of_not_isUnit hnu
    ((map_ne_zero_iff _ hinj).2 hs)).exists_eq_pow_mul_and_not_dvd
  have hu : u ∉ maximalIdeal Sq := by rwa [hmax, Ideal.mem_span_singleton]
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl u
  have ha : a ∉ q := fun h ↦ hu <| (IsLocalization.AtPrime.mk'_mem_maximal_iff Sq q a b).2 h
  refine ⟨multiplicity (algebraMap R Sq t) (algebraMap S Sq s), a, b, ha, b.property, hinj ?_⟩
  rw [map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, mul_comm]
  nth_rw 1 [hsu]
  rw [mul_assoc, IsLocalization.mk'_spec]

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- If a valuation subring `B` of `L` with `B ∩ K = O` is centred at an ideal `P` of an
`O`-algebra `C`, then `P` lies over the maximal ideal of `O`. -/
theorem IsCenteredAt.liesOver_maximalIdeal {B : ValuationSubring L} {O : ValuationSubring K}
    {C : Type*} [CommRing C] [Algebra C L] [Algebra O C] [IsScalarTower O C L] {P : Ideal C}
    (h : B.IsCenteredAt P) (hB : B.comap (algebraMap K L) = O) :
    P.LiesOver (maximalIdeal O) := by
  subst hB
  refine ⟨Ideal.ext fun o ↦ ?_⟩
  rw [Ideal.mem_under, ← h.algebraMap_mem_nonunits_iff, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply _ K L, ← coe_mem_nonunits_iff, mem_nonunits_comap,
    ValuationSubring.algebraMap_apply]

variable {B : ValuationSubring L} {O : ValuationSubring K}

/-- **The inertia group of a place is the inertia group of its centre** on the integral closure of
`O`. -/
theorem IsCenteredAt.inertia_eq_inertiaGroup [Algebra.IsAlgebraic K L]
    {Q : Ideal (integralClosure O L)} (hQ : B.IsCenteredAt Q) :
    Q.inertia Gal(L/K) = B.inertiaGroup Gal(L/K) := by
  have := hQ.isPrime
  ext σ
  rw [hQ.mem_inertia_iff, mem_inertiaGroup_iff, isFrob_iff]
  simp only [pow_one, iff_and_self]
  intro h
  rw [mem_decompositionGroup_iff]
  exact hQ.mem_stabilizer_of_forall_smul_sub_pow_mem_nonunits (q := 1) (by simpa using h)

variable [IsGalois K L]

/-- **Restriction maps inertia onto inertia.** For a normal subextension `M` of `L / K`, the image
in `Gal(M/K)` of the inertia group of `B` is the inertia group of `B ∩ M`. -/
theorem map_inertiaGroup_restrictNormalHom (hB : B.comap (algebraMap K L) = O)
    (M : IntermediateField K L) [Normal K M] :
    (B.inertiaGroup Gal(L/K)).map (AlgEquiv.restrictNormalHom M) =
      (B.comap (algebraMap M L)).inertiaGroup Gal(M/K) := by
  let C := integralClosure O M
  let D := integralClosure O L
  let _ : Algebra C D := (M.val.restrictScalars O).mapIntegralClosure.toAlgebra
  -- by definition, `C → D` is the inclusion
  have : IsScalarTower C D L := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal (integralClosure O L), B.IsCenteredAt Q :=
    ⟨_, isCenteredAt_extensionEquivMaximalSpectrum ⟨B, hB⟩⟩
  have := hQ.isPrime
  have : IsGalois K M := {}
  have hQC : (B.comap (algebraMap M L)).IsCenteredAt (Q.under C) := hQ.under.comap
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  have := TauCeti.InfiniteGalois.continuousSMul_integralClosure O K L
  have : CompactSpace M.fixingSubgroup :=
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed M).isCompact
  have : Algebra.IsInvariant C D M.fixingSubgroup := ⟨fun x hx ↦ by
    have hxM : (x : L) ∈ M := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup M]
      exact fun σ ↦ congrArg Subtype.val (hx σ)
    exact ⟨⟨⟨x, hxM⟩, (isIntegral_algHom_iff (M.val.restrictScalars O) M.val.injective).1
      x.property⟩, Subtype.ext rfl⟩⟩
  have : Q.LiesOver (Q.under C) := ⟨rfl⟩
  rw [← hQ.inertia_eq_inertiaGroup, ← hQC.inertia_eq_inertiaGroup]
  exact Ideal.map_inertia_of_surjective_of_profinite _ M.fixingSubgroup _ Q
    (AlgEquiv.restrictNormalHom_surjective L) M.restrictNormalHom_ker.ge fun σ c ↦
      Subtype.ext (AlgEquiv.restrictNormalHom_apply M σ c)

/-- The value of an integral element of a finite Galois subextension that is fixed by inertia is
the value of an element of `K`. -/
private theorem exists_valuation_algebraMap_eq_of_isIntegral [IsDiscreteValuationRing O]
    (hB : B.comap (algebraMap K L) = O) {x : L}
    (hx : ∀ σ ∈ B.inertiaGroup Gal(L/K), σ x = x) (hxO : IsIntegral O x) (hx0 : x ≠ 0) :
    ∃ y : K, B.valuation (algebraMap K L y) = B.valuation x := by
  let M := FiniteGaloisIntermediateField.adjoin K {x}
  have hxM : x ∈ M.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K {x} (Set.mem_singleton x)
  let C := integralClosure O M
  let c : C := ⟨⟨x, hxM⟩,
    (isIntegral_algHom_iff (M.val.restrictScalars O) M.val.injective).1 hxO⟩
  have hBM : (B.comap (algebraMap M L)).comap (algebraMap K M) = O := by
    rw [B.comap_comap_algebraMap, hB]
  obtain ⟨Q, hQM⟩ : ∃ Q : Ideal C, (B.comap (algebraMap M L)).IsCenteredAt Q :=
    ⟨_, isCenteredAt_extensionEquivMaximalSpectrum ⟨_, hBM⟩⟩
  have hQ : B.IsCenteredAt Q := ⟨hQM.algebraMap_mem, fun b ↦ by
    rw [← hQM.algebraMap_mem_nonunits_iff, mem_nonunits_comap, ← IsScalarTower.algebraMap_apply]⟩
  have := hQ.isPrime
  -- `S` is the ring of integral elements of `M` fixed by the stabilizer `H` of `x`
  let H := MulAction.stabilizer Gal(M/K) c
  let S := FixedPoints.subalgebra O C H
  have hQH : Q.inertia Gal(M/K) ≤ H := by
    rw [hQM.inertia_eq_inertiaGroup, ← map_inertiaGroup_restrictNormalHom hB,
      Subgroup.map_le_iff_le_comap]
    refine fun σ hσ ↦ MulAction.mem_stabilizer_iff.2 (Subtype.ext (Subtype.ext ?_))
    exact (AlgEquiv.restrictNormalHom_apply M.toIntermediateField σ c).trans (hx σ hσ)
  have : Algebra.IsInvariant O C Gal(M/K) :=
    TauCeti.Algebra.isInvariant_integralClosure O K M Gal(M/K)
  have : IsNoetherian O C := IsIntegralClosure.isNoetherian O K M C
  have hS : IsNoetherian O S := isNoetherian_of_injective S.val.toLinearMap Subtype.val_injective
  have : IsNoetherianRing S := isNoetherian_of_tower O hS
  have : Module.Finite O S := Module.IsNoetherian.finite O S
  have : Algebra.EssFiniteType O S := inferInstance
  have : IsDomain S := inferInstance
  have : SMulCommClass H S C := ⟨fun h s c ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * _) (s.property h)⟩
  have : Algebra.IsInvariant S C H := ⟨fun c hc ↦ ⟨⟨c, hc⟩, rfl⟩⟩
  have : FaithfulSMul S C := (faithfulSMul_iff_algebraMap_injective S C).2 Subtype.val_injective
  have := Ideal.isUnramifiedAt_under_of_inertia_le (R := O) (S := S) H Q hQH
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : (Q.under S).LiesOver (Ideal.span {t}) :=
    ⟨by rw [← ht.maximalIdeal_eq, (hQ.liesOver_maximalIdeal hB).over, Ideal.under_under]⟩
  have hval (s : S) (hs : s ∉ Q.under S) : B.valuation (algebraMap C L s) = 1 :=
    (hQ.valuation_algebraMap_eq_one_iff _).2 hs
  let s : S := ⟨c, fun h ↦ h.property⟩
  have hs : s ≠ 0 := fun h ↦ hx0 congr(algebraMap C L ($h : S))
  obtain ⟨k, a, b, ha, hb, hab⟩ :=
    Algebra.IsUnramifiedAt.exists_mul_eq_pow_mul (S := S) t (Q.under S) hs
  refine ⟨t ^ k, ?_⟩
  have h : algebraMap C L b * x = algebraMap K L t ^ k * algebraMap C L a :=
    congr(algebraMap C L ($hab : S))
  have := congr(B.valuation $h)
  rwa [map_mul, map_mul, hval b hb, hval a ha, one_mul, mul_one, ← map_pow, eq_comm] at this

/-- **The inertia field is unramified over `K`.** Every element of `L` fixed by the inertia group
of `B` has the same value as an element of `K`. -/
theorem exists_valuation_algebraMap_eq_of_forall_mem_inertiaGroup [IsDiscreteValuationRing O]
    (hB : B.comap (algebraMap K L) = O) {x : L} (hx : ∀ σ ∈ B.inertiaGroup Gal(L/K), σ x = x) :
    ∃ y : K, B.valuation (algebraMap K L y) = B.valuation x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  -- a nonzero multiple `o • x` with `o ∈ O` is integral
  have : Algebra.IsAlgebraic O L := (IsFractionRing.comap_isAlgebraic_iff (K := K)).2 inferInstance
  obtain ⟨o, ho, hox⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := O) x).exists_integral_multiple
  have ho' : algebraMap K L o ≠ 0 := by simpa using ho
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply O K L] at hox
  obtain ⟨y, hy⟩ := exists_valuation_algebraMap_eq_of_isIntegral hB
    (fun σ hσ ↦ by rw [map_mul, hx σ hσ]; exact congrArg (· * x) (σ.commutes _)) hox
    (mul_ne_zero ho' hx0)
  refine ⟨y / o, ?_⟩
  rw [map_div₀, map_div₀, hy, map_mul]
  exact mul_div_cancel_left₀ _ ((map_ne_zero _).2 ho')

omit [IsGalois K L] in
/-- An element of `O` that is not a unit has value less than one at a valuation subring over `O`. -/
theorem valuation_algebraMap_lt_one_of_not_isUnit (hB : B.comap (algebraMap K L) = O) {a : O}
    (ha : ¬ IsUnit a) : B.valuation (algebraMap K L a) < 1 := by
  subst hB
  exact (B.mem_nonunits_iff).1 (mem_nonunits_comap.1 (coe_mem_nonunits_iff.2 ha))

/-- **The inertia field has the same uniformizers as `K`**: the value of a nonzero element of `L`
fixed by the inertia group of `B` is a power of the value of a uniformizer of `O`. -/
theorem exists_valuation_eq_zpow_of_forall_mem_inertiaGroup [IsDiscreteValuationRing O]
    (hB : B.comap (algebraMap K L) = O) {ϖ : O} (hϖ : Irreducible ϖ) {x : L} (hx0 : x ≠ 0)
    (hx : ∀ σ ∈ B.inertiaGroup Gal(L/K), σ x = x) :
    ∃ k : ℤ, B.valuation x = B.valuation (algebraMap K L ϖ) ^ k := by
  obtain ⟨y, hy⟩ := exists_valuation_algebraMap_eq_of_forall_mem_inertiaGroup hB hx
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx0 ((map_eq_zero B.valuation).1 (by rw [← hy, map_zero, map_zero]))
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hy0
  have hu : B.valuation (algebraMap K L ((u : O) : K)) = 1 :=
    (B.valuation_eq_one_iff ⟨_, mem_comap.1 (hB.ge u.val.property)⟩).1
      (u.isUnit.map ((algebraMap K L).restrict O B fun _ h ↦ mem_comap.1 (hB.ge h)))
  refine ⟨k, ?_⟩
  rw [← hy, Units.smul_def, Algebra.smul_def, map_mul, map_mul, map_zpow₀, map_zpow₀]
  exact (congrArg (· * _) hu).trans (one_mul _)

section Residue

variable [Algebra (ResidueField O) (ResidueField B)]
  (hB : B.comap (algebraMap K L) = O)
  (hk : ∀ a : O, algebraMap (ResidueField O) (ResidueField B) (residue O a) =
    residue B ⟨algebraMap K L a, mem_comap.1 (hB.ge a.property)⟩)

include hk in
/-- The residue field of `B` is the residue ring of its centre on the integral closure of `O`. -/
private theorem IsCenteredAt.exists_quotientEquivResidueField {Q : Ideal (integralClosure O L)}
    [Q.LiesOver (maximalIdeal O)] [Q.IsMaximal] (hQ : B.IsCenteredAt Q) :
    ∃ e : (integralClosure O L ⧸ Q) ≃+* ResidueField B,
      (∀ d, e (Ideal.Quotient.mk Q d) = residue B ⟨algebraMap _ L d, hQ.algebraMap_mem d⟩) ∧
      ∀ x, e (algebraMap (O ⧸ maximalIdeal O) _ x) =
        algebraMap (ResidueField O) (ResidueField B) x := by
  let e := (RingEquiv.ofBijective _ Q.bijective_algebraMap_quotient_residueField).trans
    hQ.residueFieldEquiv
  have he (d) : e (Ideal.Quotient.mk Q d) = residue B ⟨algebraMap _ L d, hQ.algebraMap_mem d⟩ := by
    rw [RingEquiv.trans_apply, RingEquiv.ofBijective_apply,
      Ideal.algebraMap_quotient_residueField_mk, hQ.residueFieldEquiv_apply,
      hQ.residueFieldMap_algebraMap]
  refine ⟨e, he, fun x ↦ ?_⟩
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective (I := maximalIdeal O) x
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver, he]
  exact (hk o).symm

include hk in
/-- **The residue extension of a place of a Galois extension is normal.** -/
theorem normal_residueField : Normal (ResidueField O) (ResidueField B) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal (integralClosure O L), B.IsCenteredAt Q :=
    ⟨_, isCenteredAt_extensionEquivMaximalSpectrum ⟨B, hB⟩⟩
  have := hQ.isPrime
  have := hQ.liesOver_maximalIdeal hB
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q (maximalIdeal O)
  obtain ⟨e, -, he⟩ := hQ.exists_quotientEquivResidueField hB hk
  let _ : TopologicalSpace (integralClosure O L) := ⊥
  have : DiscreteTopology (integralClosure O L) := ⟨rfl⟩
  have := TauCeti.InfiniteGalois.continuousSMul_integralClosure O K L
  have := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).1 (inferInstance : IsIntegrallyClosed O)
  have := TauCeti.Algebra.isInvariant_integralClosure O K L Gal(L/K)
  let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
  let _ : Field (integralClosure O L ⧸ Q) := Ideal.Quotient.field _
  have := Ideal.Quotient.normal_of_profinite Gal(L/K) (maximalIdeal O) Q
  -- the residue field of `O` is by definition the quotient by its maximal ideal
  exact Normal.of_equiv_equiv (f := (RingEquiv.refl _ : (O ⧸ maximalIdeal O) ≃+* ResidueField O))
    (g := e) (RingHom.ext fun x ↦ (he x).symm)

include hk in
/-- **The decomposition group maps onto the automorphisms of the residue extension.** Every
automorphism of the residue field of `B` over that of `O` is induced by an element of the
decomposition group. -/
theorem exists_decompositionSubgroup_smul_eq
    (τ : Gal(ResidueField B/ResidueField O)) :
    ∃ σ : B.decompositionSubgroup K, ∀ x : ResidueField B, σ • x = τ x := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal (integralClosure O L), B.IsCenteredAt Q :=
    ⟨_, isCenteredAt_extensionEquivMaximalSpectrum ⟨B, hB⟩⟩
  have := hQ.isPrime
  have := hQ.liesOver_maximalIdeal hB
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q (maximalIdeal O)
  obtain ⟨e, he, he'⟩ := hQ.exists_quotientEquivResidueField hB hk
  let _ : TopologicalSpace (integralClosure O L) := ⊥
  have : DiscreteTopology (integralClosure O L) := ⟨rfl⟩
  have := TauCeti.InfiniteGalois.continuousSMul_integralClosure O K L
  have := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).1 (inferInstance : IsIntegrallyClosed O)
  have := TauCeti.Algebra.isInvariant_integralClosure O K L Gal(L/K)
  -- transport `τ` to the residue ring of the centre
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(L/K))
    (maximalIdeal O) Q (.ofCommutes ((e.trans τ.toRingEquiv).trans e.symm) fun x ↦ by
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, RingEquiv.trans_apply, he']
      exact τ.commutes _)
  refine ⟨⟨g, hQ.stabilizer_eq.ge g.property⟩, fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : e (Ideal.Quotient.mk Q (g • d)) = τ (e (Ideal.Quotient.mk Q d)) := by
    rw [← Ideal.Quotient.stabilizerHom_apply Q (maximalIdeal O) Gal(L/K), hg]
    exact e.apply_symm_apply _
  rw [← h, he, he, ← IsLocalRing.ResidueField.residue_smul]
  -- both sides are the residue of `g • d`
  rfl

end Residue

end ValuationSubring
