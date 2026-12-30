/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.RingTheory.Valuation.Center.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.FieldTheory.Galois.Profinite
import TauCeti.RingTheory.Invariant.Etale
import TauCeti.RingTheory.Invariant.Galois
import TauCeti.RingTheory.Invariant.Profinite.Inertia
import TauCeti.RingTheory.LocalRing.ResidueField.Instances
import TauCeti.RingTheory.Valuation.Integral.Prufer
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Inertia.Subgroup
import TauCeti.RingTheory.Valuation.Ramification.Group
import TauCeti.RingTheory.Valuation.Ramification.Unramified
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The inertia field and the residue extension of a place of a Galois extension

Let `O` be a valuation subring of a field `K`, let `L / K` be a Galois extension, possibly infinite,
and let `B` be a valuation subring of `L` with `B ∩ K = O`. This file proves the three basic facts
on the decomposition group `D` and the inertia group `I` of `B` in `Gal(L/K)`.

* Restriction to a normal subextension maps inertia onto inertia.
* If `O` is a discrete valuation ring, the fixed field of `I` has the same value group as `K`.
* The residue field of `B` is normal over that of `O`, for which `L / K` need only be normal, and
  `D` maps onto its automorphism group.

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
  has ramification index one**, every element fixed by inertia has the value of an element of `K`;
  `ValuationSubring.exists_valuation_eq_zpow_of_forall_mem_inertiaGroup`: this value is a power of
  the value of a uniformizer.
* `ValuationSubring.normal_residueField`: the residue extension of a normal extension
  is normal.
* `ValuationSubring.exists_decompositionSubgroup_smul_eq`: the decomposition group maps onto the
  automorphism group of the residue extension.

## References

* J.-P. Serre, *Local Fields*, Ch. I, §7.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §5.2.
-/

public section

open IsLocalRing IntermediateField

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {B : ValuationSubring L} {O : ValuationSubring K}

/-- **The inertia group of a place is the inertia group of its centre** on the integral closure of
`O`. -/
theorem IsCenteredAt.inertia_eq_inertiaGroup [Algebra.IsAlgebraic K L]
    {Q : Ideal (integralClosure O L)} (hQ : B.IsCenteredAt Q) :
    Q.inertia Gal(L/K) = B.inertiaGroup Gal(L/K) := by
  have := hQ.isPrime
  exact hQ.map_inertiaSubgroup_eq.symm.trans B.inertiaGroup_algEquiv_eq_map_inertiaSubgroup.symm

variable [IsGalois K L]

/-! The profinite group `Gal(L/K)` acts continuously on the integral closure of `O`, with the
discrete topology, and its invariants are `O`. -/

private local instance : TopologicalSpace (integralClosure O L) := ⊥

private local instance : DiscreteTopology (integralClosure O L) := ⟨rfl⟩

private local instance : ContinuousSMul Gal(L/K) (integralClosure O L) :=
  TauCeti.InfiniteGalois.continuousSMul_integralClosure O K L

private local instance : Algebra.IsInvariant O (integralClosure O L) Gal(L/K) :=
  have := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).1 (inferInstance : IsIntegrallyClosed O)
  TauCeti.Algebra.isInvariant_integralClosure O K L Gal(L/K)

variable (B) in
/-- **Restriction maps inertia onto inertia.** For a normal subextension `M` of `L / K`, the image
in `Gal(M/K)` of the inertia group of `B` is the inertia group of `B ∩ M`. -/
theorem map_inertiaGroup_restrictNormalHom (M : IntermediateField K L) [Normal K M] :
    (B.inertiaGroup Gal(L/K)).map (AlgEquiv.restrictNormalHom M) =
      (B.comap (algebraMap M L)).inertiaGroup Gal(M/K) := by
  let O := B.comap (algebraMap K L)
  let C := integralClosure O M
  let D := integralClosure O L
  let _ : Algebra C D := (M.val.restrictScalars O).mapIntegralClosure.toAlgebra
  -- by definition, `C → D` is the inclusion
  have hCD (c : C) : ((algebraMap C D c : D) : L) = algebraMap M L c := rfl
  have : IsScalarTower C D L := .of_algebraMap_eq fun c ↦ (hCD c).symm
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal (integralClosure O L), B.IsCenteredAt Q :=
    ⟨_, isCenteredAt_extensionEquivMaximalSpectrum ⟨B, rfl⟩⟩
  have := hQ.isPrime
  have : IsGalois K M := {}
  have hQC : (B.comap (algebraMap M L)).IsCenteredAt (Q.under C) := hQ.under.comap
  have : Algebra.IsInvariant C D M.fixingSubgroup := ⟨fun x hx ↦ by
    have hxM : (x : L) ∈ M := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup M]
      exact fun σ ↦ by rw [← integralClosure.coe_smul, hx σ]
    exact ⟨⟨⟨x, hxM⟩, (isIntegral_algHom_iff (M.val.restrictScalars O) M.val.injective).1
      x.property⟩, Subtype.ext (hCD _)⟩⟩
  have : Q.LiesOver (Q.under C) := ⟨rfl⟩
  rw [← hQ.inertia_eq_inertiaGroup, ← hQC.inertia_eq_inertiaGroup]
  exact Ideal.map_inertia_of_surjective_of_profinite _ M.fixingSubgroup _ Q
    (AlgEquiv.restrictNormalHom_surjective L) M.restrictNormalHom_ker.ge fun σ c ↦
      Subtype.ext <| by
        rw [hCD, integralClosure.coe_smul, integralClosure.coe_smul, hCD, AlgEquiv.smul_def,
          AlgEquiv.smul_def, IntermediateField.algebraMap_apply, AlgEquiv.restrictNormalHom_apply,
          IntermediateField.algebraMap_apply]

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
    rw [hQM.inertia_eq_inertiaGroup, ← map_inertiaGroup_restrictNormalHom,
      Subgroup.map_le_iff_le_comap]
    refine fun σ hσ ↦ MulAction.mem_stabilizer_iff.2 (Subtype.ext (Subtype.ext ?_))
    rw [integralClosure.coe_smul, AlgEquiv.smul_def, AlgEquiv.restrictNormalHom_apply, hx σ hσ]
  have : IsNoetherian O C := IsIntegralClosure.isNoetherian O K M C
  have hS : IsNoetherian O S := isNoetherian_of_injective S.val.toLinearMap Subtype.val_injective
  have : IsNoetherianRing S := isNoetherian_of_tower O hS
  have : Module.Finite O S := Module.IsNoetherian.finite O S
  have : Algebra.EssFiniteType O S := inferInstance
  have : IsDomain S := inferInstance
  -- proved by hand, as the instance search times out in this context; `S` acts on `C` by definition
  -- through multiplication, and `H` fixes its elements
  have : SMulCommClass H S C := ⟨fun h s c ↦
    (smul_mul' h (s : C) c).trans (congrArg (· * h • c) (s.property h))⟩
  have : Algebra.IsInvariant S C H :=
    inferInstanceAs (Algebra.IsInvariant (FixedPoints.subalgebra O C H) C H)
  have : FaithfulSMul S C := (faithfulSMul_iff_algebraMap_injective S C).2 Subtype.val_injective
  have hunr := Ideal.isUnramifiedAt_under_of_inertia_le (R := O) (S := S) H Q hQH
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : (Q.under S).LiesOver (Ideal.span {t}) :=
    ⟨by rw [← ht.maximalIdeal_eq, (hQ.liesOver_maximalIdeal hB).over, Ideal.under_under]⟩
  let s : S := ⟨c, fun h ↦ by
    rw [Subgroup.smul_def]; exact MulAction.mem_stabilizer_iff.1 h.property⟩
  have hs : s ≠ 0 := fun h ↦ hx0 <| by
    simpa [s, c] using congrArg (fun z : S ↦ (((z : C) : M) : L)) h
  obtain ⟨k, hk⟩ := (hQ.under (B := S)).exists_valuation_algebraMap_eq_pow hunr t hs
  refine ⟨t ^ k, ?_⟩
  rw [map_pow, map_pow]
  -- by definition, `O` acts on `L` through `K`, and `s` is `x`
  exact hk.symm

variable (B) in
/-- **The inertia field has ramification index one over `K`**: every element of `L` fixed by the
inertia group of `B` has the same value as an element of `K`. -/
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
    (fun σ hσ ↦ by rw [map_mul, hx σ hσ, σ.commutes]) hox
    (mul_ne_zero ho' hx0)
  refine ⟨y / o, ?_⟩
  rw [map_div₀, map_div₀, hy, map_mul]
  exact mul_div_cancel_left₀ _ ((map_ne_zero _).2 ho')

variable (B) in
/-- **A uniformizer of `O` is a uniformizer of the inertia field**: the value of a nonzero element
of `L` fixed by the inertia group of `B` is a power of the value of a uniformizer of `O`. -/
theorem exists_valuation_eq_zpow_of_forall_mem_inertiaGroup [IsDiscreteValuationRing O]
    (hB : B.comap (algebraMap K L) = O) {ϖ : O} (hϖ : Irreducible ϖ) {x : L} (hx0 : x ≠ 0)
    (hx : ∀ σ ∈ B.inertiaGroup Gal(L/K), σ x = x) :
    ∃ k : ℤ, B.valuation x = B.valuation (algebraMap K L ϖ) ^ k := by
  obtain ⟨y, hy⟩ := B.exists_valuation_algebraMap_eq_of_forall_mem_inertiaGroup hB hx
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx0 ((map_eq_zero B.valuation).1 (by rw [← hy, map_zero, map_zero]))
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hy0
  have hu : B.valuation (algebraMap K L ((u : O) : K)) = 1 :=
    valuation_map_eq_one hB.ge (O.valuation_unit u)
  refine ⟨k, ?_⟩
  rw [← hy, Units.smul_def, Algebra.smul_def, ValuationSubring.algebraMap_apply,
    ValuationSubring.algebraMap_apply, map_mul, map_mul, map_zpow₀, map_zpow₀, hu, one_mul]

section Residue

variable [Algebra (ResidueField O) (ResidueField B)]
  (hB : B.comap (algebraMap K L) = O)
  (hk : ∀ a : O, algebraMap (ResidueField O) (ResidueField B) (residue O a) =
    residue B ⟨algebraMap K L a, mem_comap.1 (hB.ge a.property)⟩)

omit [IsGalois K L] in
include hk in
/-- The place `B` has a centre `Q` on the integral closure of `O`, which is a maximal ideal over
that of `O`, and the residue field of `B` is the residue ring of `Q`. -/
private theorem exists_quotientEquivResidueField [Algebra.IsAlgebraic K L] :
    ∃ (Q : Ideal (integralClosure O L)) (hQ : B.IsCenteredAt Q)
      (_ : Q.LiesOver (maximalIdeal O)) (_ : Q.IsMaximal)
      (e : (integralClosure O L ⧸ Q) ≃+* ResidueField B),
      (∀ d, e (Ideal.Quotient.mk Q d) = residue B ⟨algebraMap _ L d, hQ.algebraMap_mem d⟩) ∧
      ∀ x, e (algebraMap (O ⧸ maximalIdeal O) _ x) =
        algebraMap (ResidueField O) (ResidueField B) x := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal (integralClosure O L), B.IsCenteredAt Q :=
    ⟨_, isCenteredAt_extensionEquivMaximalSpectrum ⟨B, hB⟩⟩
  have := hQ.isPrime
  have := hQ.liesOver_maximalIdeal hB
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q (maximalIdeal O)
  let e := (RingEquiv.ofBijective _ Q.bijective_algebraMap_quotient_residueField).trans
    hQ.residueFieldEquiv
  have he (d) : e (Ideal.Quotient.mk Q d) = residue B ⟨algebraMap _ L d, hQ.algebraMap_mem d⟩ := by
    rw [RingEquiv.trans_apply, RingEquiv.ofBijective_apply,
      Ideal.algebraMap_quotient_residueField_mk, hQ.residueFieldEquiv_apply,
      hQ.residueFieldMap_algebraMap]
  refine ⟨Q, hQ, ‹_›, ‹_›, e, he, fun x ↦ ?_⟩
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective (I := maximalIdeal O) x
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver, he]
  -- by definition, `O` acts on its integral closure through `K`, and the class of `o` in the
  -- quotient by the maximal ideal is its residue
  exact (hk o).symm

variable (B) in
omit [IsGalois K L] in
include hk in
/-- **The residue extension of a place of a normal extension is normal.** -/
theorem normal_residueField [Normal K L] : Normal (ResidueField O) (ResidueField B) := by
  obtain ⟨Q, hQ, _, _, e, he, -⟩ := exists_quotientEquivResidueField hB hk
  refine TauCeti.normal_of_surjective_of_isIntegralClosure K L (f := residue O)
    (g := e.toRingHom.comp (Ideal.Quotient.mk Q))
    (e.surjective.comp Ideal.Quotient.mk_surjective) (RingHom.ext fun a ↦ ?_)
  -- by definition, `O` acts on its integral closure through `K`
  exact (hk a).trans (he (algebraMap O _ a)).symm

variable (B) in
include hk in
/-- **The decomposition group maps onto the automorphisms of the residue extension.** Every
automorphism of the residue field of `B` over that of `O` is induced by an element of the
decomposition group. -/
theorem exists_decompositionSubgroup_smul_eq
    (τ : Gal(ResidueField B/ResidueField O)) :
    ∃ σ : B.decompositionSubgroup K, ∀ x : ResidueField B, σ • x = τ x := by
  obtain ⟨Q, hQ, _, _, e, he, he'⟩ := exists_quotientEquivResidueField hB hk
  -- transport `τ` to the residue ring of the centre
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(L/K))
    (maximalIdeal O) Q (.ofCommutes ((e.trans τ.toRingEquiv).trans e.symm) fun x ↦ by
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, RingEquiv.trans_apply, he',
        AlgEquiv.coe_toRingEquiv]
      -- by definition, the residue field of `O` is its quotient by the maximal ideal
      exact τ.commutes _)
  refine ⟨⟨g, hQ.stabilizer_eq.ge g.property⟩, fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : e (Ideal.Quotient.mk Q (g • d)) = τ (e (Ideal.Quotient.mk Q d)) := by
    rw [← Ideal.Quotient.stabilizerHom_apply Q (maximalIdeal O) Gal(L/K), hg,
      AlgEquiv.ofCommutes_apply, RingEquiv.trans_apply, RingEquiv.trans_apply,
      RingEquiv.apply_symm_apply, AlgEquiv.coe_toRingEquiv]
  rw [← h, he, he, ← IsLocalRing.ResidueField.residue_smul]
  -- both sides are the residue of `g d`
  refine congrArg _ (Subtype.ext ?_)
  simp only [coe_decompositionSubgroup_smul, Subalgebra.algebraMap_def, Subgroup.smul_def,
    integralClosure.coe_smul, AlgEquiv.smul_def, Algebra.algebraMap_self_apply]

end Residue

end ValuationSubring
