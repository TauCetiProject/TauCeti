/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.GeometricPrimeDivisor
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import TauCeti.RingTheory.Valuation.Abhyankar
import TauCeti.RingTheory.Valuation.Ramification.FundamentalInequality
import TauCeti.RingTheory.Valuation.ResidueCharacteristic
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The Kronecker dimension of a residue field

Let `O ≠ K` be a proper valuation subring of a field `K`. The Kronecker dimension of its residue
field is at least one less than that of `K`:
`kroneckerDimension (ResidueField O) + 1 ≤ kroneckerDimension K`. Thus in a field of finite
Kronecker dimension, such as a finitely generated field, the residue field of every proper
valuation subring has strictly smaller Kronecker dimension, and the prime divisors
(`ValuationSubring.IsPrimeDivisor`) are the discrete valuation rings for which the drop is exactly
one. For instance the `p`-adic valuation ring of `ℚ` and the
`t`-adic valuation ring of `ℚ(t)` drop the Kronecker dimension by one, from `1` to `0` and from
`2` to `1`.

Both cases come from Abhyankar's independence lemma over the prime subfield `F` of `K`
(`Valuation.HasExtension.algebraicIndependent_sumElim`). Lift a transcendence basis of the residue
field of `O` over the residue field of `F` to elements `y` of `O`. The residue field of a valuation
subring of a prime field is algebraic over its prime subfield
(`ValuationSubring.isAlgebraic_residueField_of_subsingleton`), so these elements count the
Kronecker dimension of the residue field, up to the characteristic-zero term.

* If `O` contains `F`, equivalently if the residue field has the characteristic of `K`, then any
  `z ∉ O` has a value that is not a value of `F`, so `(z, y)` is algebraically independent over `F`
  and the transcendence degree drops by one.
* Otherwise `K` has characteristic zero and positive residue characteristic, and `y` alone is
  algebraically independent over `F`. The drop by one comes from the characteristic-zero term.

When `K` is finitely generated and `O` contains `F`, equality forces `O` to be a discrete valuation
ring. In that case no element outside `O` is algebraic over `E = F(y)`, so `O` contains `E`, and `K`
has transcendence degree one over `E`. Thus `K` is an algebraic function field of one variable over
`E` and `O` is the valuation ring of one of its places. Hence, among the valuation subrings of a
finitely generated field, the geometric prime divisors are characterized by the residue
characteristic and the Kronecker dimension alone.

Along an algebraic extension `L / K` the residue field of a valuation subring `A` of `L` is
algebraic over that of its restriction `A ∩ K`
(`Valuation.HasExtension.isAlgebraic_residueField`), so the two residue fields have the same
Kronecker dimension.

## Main results

* `ValuationSubring.kroneckerDimension_residueField_add_one_le`: a proper valuation subring has a
  residue field of Kronecker dimension at least one less than the field.
* `ValuationSubring.kroneckerDimension_residueField_lt`: when the Kronecker dimension is finite, it
  drops strictly under passage to the residue field of a proper valuation subring.
* `ValuationSubring.kroneckerDimension_residueField_top`: the trivial valuation subring does not
  change the Kronecker dimension.
* `ValuationSubring.isDiscreteValuationRing_of_kroneckerDimension_residueField_add_one_eq`: in a
  finitely generated field, a valuation subring with residue field of the same characteristic
  whose Kronecker dimension drops by exactly one is a discrete valuation ring.
* `ValuationSubring.isGeometricPrimeDivisor_iff_of_fg`: hence the geometric prime divisors of a
  finitely generated field are the valuation subrings whose residue fields keep the
  characteristic and drop the Kronecker dimension by exactly one.
* `ValuationSubring.lift_kroneckerDimension_residueField_comap` and
  `ValuationSubring.kroneckerDimension_residueField_comap`: along an algebraic extension,
  restricting a valuation subring does not change the Kronecker dimension of its residue field.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227,
  [arXiv:2012.01307](https://arxiv.org/abs/2012.01307), §1, p. 2, and the proof of
  Proposition 3.2(3), p. 7.
* S. Abhyankar, *On the valuations centered in a local domain*, Amer. J. Math. 78 (1956),
  321–348.
-/

public section

universe u v

open IsLocalRing TauCeti

namespace ValuationSubring

variable {K : Type u} [Field K]

section Valuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- If the valuation ring of `v` contains the prime subfield and `z` lies outside it, then no
nonzero power of `z` has the value of an element of the prime subfield: those values are `0` and
`1`, while `v z > 1`. -/
private lemma map_prod_ne_of_bot_subset
    (hF : ((⊥ : Subfield K) : Set K) ⊆ v.valuationSubring) {z : K}
    (hz : z ∉ v.valuationSubring) (n : PUnit.{u + 1} →₀ ℤ) (hn : n ≠ 0)
    (a : (⊥ : Subfield K)) :
    v (n.prod fun _ k ↦ z ^ k) ≠ v (algebraMap (⊥ : Subfield K) K a) := by
  have hz1 : 1 < v z := not_le.1 hz
  have hz0 : 0 < v z := zero_lt_one.trans hz1
  have hn' : n default ≠ 0 := fun h ↦ hn (Finsupp.unique_ext h)
  rw [Finsupp.prod_unique (by simp), map_zpow₀]
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using zpow_ne_zero _ hz0.ne'
  -- An element of the prime subfield and its inverse both lie in the valuation ring.
  have h1 : v (a : K) ≤ 1 := hF a.property
  have h2 : v (a : K)⁻¹ ≤ 1 := hF (inv_mem a.property)
  rw [map_inv₀, inv_le_one₀ (v.pos_iff.2 (by simpa using ha0))] at h2
  rw [Algebra.algebraMap_ofSubsemiring_apply, le_antisymm h1 h2, Ne,
    zpow_eq_one_iff_right₀ hz0.le hz1.ne']
  exact hn'

/-- The common input of both Kronecker dimension estimates: a family `y` in the valuation ring of
`v` that counts the Kronecker dimension of its residue field, up to the characteristic-zero term,
and stays algebraically independent over the prime subfield together with any family whose values
are independent modulo the values of the prime subfield. -/
private lemma exists_algebraicIndependent_sumElim :
    ∃ (s : Set (ResidueField v.valuationSubring)) (y : s → K),
      kroneckerDimension (ResidueField v.valuationSubring) =
        (if ringChar (ResidueField v.valuationSubring) = 0 then 1 else 0) + Cardinal.mk s ∧
      ∀ {ι : Type u} {x : ι → K}, (∀ n : ι →₀ ℤ, n ≠ 0 → ∀ a : (⊥ : Subfield K),
        v (n.prod fun i k ↦ x i ^ k) ≠ v (algebraMap (⊥ : Subfield K) K a)) →
        AlgebraicIndependent (⊥ : Subfield K) (Sum.elim x y) := by
  -- Lift a transcendence basis of the residue field over the residue field of the prime subfield,
  -- which is algebraic over its own prime subfield.
  let vF := v.comap (algebraMap (⊥ : Subfield K) K)
  have : vF.HasExtension v := ⟨Valuation.IsEquiv.refl⟩
  let kF := ResidueField vF.valuationSubring
  let kL := ResidueField v.valuationSubring
  have : Algebra.IsAlgebraic (⊥ : Subfield kF) kF := isAlgebraic_residueField_of_subsingleton _
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis kF kL
  choose y hy using fun j : s ↦ residue_surjective (R := v.valuationSubring) (j : kL)
  refine ⟨s, fun j ↦ y j, ?_, fun hx ↦ ?_⟩
  · rw [← kroneckerDimension_add_trdeg kF kL, kroneckerDimension_of_isAlgebraic_bot,
      Algebra.ringChar_eq kF kL, hs.cardinalMk_eq_trdeg]
  · refine Valuation.HasExtension.algebraicIndependent_sumElim vF v hx ?_
    rw [show (fun j ↦ residue _ (y j)) = ((↑) : s → kL) from funext hy]
    exact hs.1

/-- The Abhyankar bound `kroneckerDimension_residueField_add_one_le`, stated for the valuation
ring of a valuation. -/
private lemma kroneckerDimension_residueField_valuationSubring_add_one_le
    (hv : v.valuationSubring ≠ ⊤) :
    kroneckerDimension (ResidueField v.valuationSubring) + 1 ≤ kroneckerDimension K := by
  obtain ⟨s, y, hdim, hind⟩ := exists_algebraicIndependent_sumElim v
  rw [hdim, kroneckerDimension_def K, add_assoc]
  by_cases hF : ((⊥ : Subfield K) : Set K) ⊆ v.valuationSubring
  · -- An element `z ∉ O` is algebraically independent of the lifts `y`.
    obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_lt hv.lt_top
    have hle := (hind (map_prod_ne_of_bot_subset v hF hz)).cardinalMk_le_trdeg
    simp only [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_id] at hle
    rw [(ringChar_residueField_eq_iff_bot_subset _).2 hF, add_comm]
    gcongr
    rwa [add_comm]
  · -- Otherwise `K` has characteristic zero and the residue field has positive characteristic.
    have h0 : ringChar K = 0 := by
      by_contra h
      exact hF ((ringChar_residueField_eq_iff_bot_subset _).1
        (ringChar_residueField_of_ringChar_ne_zero _ h))
    have hchar : ringChar (ResidueField v.valuationSubring) ≠ 0 := fun h ↦
      hF ((ringChar_residueField_eq_iff_bot_subset _).1 (h.trans h0.symm))
    have hle := (hind (x := (PEmpty.elim : PEmpty.{u + 1} → K))
      fun n hn ↦ (hn (Subsingleton.elim _ _)).elim).cardinalMk_le_trdeg
    simp only [Cardinal.mk_sum, Cardinal.mk_pempty, Cardinal.lift_id, zero_add] at hle
    rw [ite_eq_right hchar, ite_eq_left h0, zero_add]
    gcongr

/-- The equality case `isDiscreteValuationRing_of_kroneckerDimension_residueField_add_one_eq`,
stated for the valuation ring of a valuation. -/
private lemma isDiscreteValuationRing_valuationSubring [Field.FG K]
    (hv : v.valuationSubring ≠ ⊤)
    (hchar : ringChar (ResidueField v.valuationSubring) = ringChar K)
    (h : kroneckerDimension (ResidueField v.valuationSubring) + 1 = kroneckerDimension K) :
    IsDiscreteValuationRing v.valuationSubring := by
  let F := (⊥ : Subfield K)
  have hF := (ringChar_residueField_eq_iff_bot_subset _).1 hchar
  obtain ⟨s, y, hdim, hind⟩ := exists_algebraicIndependent_sumElim v
  obtain ⟨z₀, -, hz₀⟩ := exists_mem_notMem_of_lt hv.lt_top
  -- No element outside `O` is algebraic over `F[y]`, and `y` is algebraically independent.
  have hind' {z : K} (hz : z ∉ v.valuationSubring) :=
    AlgebraicIndependent.sumElim_iff.1 (hind (map_prod_ne_of_bot_subset v hF hz))
  let E := IntermediateField.adjoin F (Set.range y)
  have hE (c : E) : algebraMap E K c ∈ v.valuationSubring := by
    by_contra hc
    have htr := IntermediateField.transcendental_adjoin_iff.2
      (algebraicIndependent_unique_type_iff.1 (hind' hc).2)
    exact htr (isAlgebraic_algebraMap c)
  -- The transcendence degree of `K / F` is one more than the size of `y`.
  have hite : (if ringChar K = 0 then 1 else 0 : Cardinal) < Cardinal.aleph0 := by
    split_ifs
    exacts [Cardinal.one_lt_aleph0, Cardinal.aleph0_pos]
  have htr : Cardinal.mk s + 1 = Algebra.trdeg F K := by
    rw [hdim, kroneckerDimension_def K, hchar, add_comm _ (Cardinal.mk s), add_right_comm] at h
    exact (Cardinal.add_right_inj_of_lt_aleph0 hite).1 h
  have : Algebra.EssFiniteType F K := Field.fg_iff_essFiniteType.mp inferInstance
  have hs : Cardinal.mk s < Cardinal.aleph0 :=
    (le_self_add.trans_eq htr).trans_lt (trdeg_lt_aleph0 F K)
  -- Hence `K` has transcendence degree one over `E = F(y)`.
  have htrE : Algebra.trdeg E K = 1 := by
    have hyE : AlgebraicIndependent F fun j ↦
        (⟨y j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ : E) :=
      .of_comp (IsScalarTower.toAlgHom F E K) (hind' hz₀).1
    have hle : Cardinal.mk s + Algebra.trdeg E K ≤ Cardinal.mk s + 1 := by
      rw [htr, ← trdeg_add_eq F E (A := K)]
      gcongr
      exact hyE.cardinalMk_le_trdeg
    rw [add_comm, add_comm _ 1, Cardinal.add_le_add_iff_of_lt_aleph0 hs] at hle
    refine le_antisymm hle (Cardinal.one_le_iff_ne_zero.2 (trdeg_ne_zero_iff.2 ?_))
    exact ⟨z₀, fun halg ↦ hz₀ (mem_of_isAlgebraic _ hE halg)⟩
  have : Algebra.EssFiniteType E K := .of_comp F E K
  exact isDiscreteValuationRing_of_isFunctionField (isFunctionField_iff_trdeg_eq_one.2 htrE) hE hv

end Valuation

/-- The trivial valuation subring `⊤` of `K` has residue field `K`, so it does not change the
Kronecker dimension. -/
@[simp]
theorem kroneckerDimension_residueField_top :
    kroneckerDimension (ResidueField (⊤ : ValuationSubring K)) = kroneckerDimension K := by
  let O := (⊤ : ValuationSubring K)
  let e : O ≃+* K := .ofBijective O.subtype ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, mem_top x⟩, rfl⟩⟩
  -- `O` is a field, so its residue map is an isomorphism.
  have hmax : maximalIdeal O = ⊥ :=
    isField_iff_maximalIdeal_eq.1 (e.toMulEquiv.isField (Field.toIsField K))
  have hinj : Function.Injective (residue O) := by
    rw [RingHom.injective_iff_ker_eq_bot, ker_residue, hmax]
  exact ((RingEquiv.ofBijective (residue O) ⟨hinj, residue_surjective⟩).symm.trans
    e).kroneckerDimension_eq

variable {O : ValuationSubring K}

/-- **The Abhyankar bound on residue fields.** The residue field of a proper valuation subring `O`
of `K` has Kronecker dimension at least one less than `K` (Dittmann–Pop, §1, p. 2). -/
theorem kroneckerDimension_residueField_add_one_le (hO : O ≠ ⊤) :
    kroneckerDimension (ResidueField O) + 1 ≤ kroneckerDimension K := by
  have := kroneckerDimension_residueField_valuationSubring_add_one_le O.valuation
    (by rwa [valuationSubring_valuation])
  rwa [valuationSubring_valuation] at this

/-- When `K` has finite Kronecker dimension, for instance when it is finitely generated, the
residue field of a proper valuation subring has strictly smaller Kronecker dimension. -/
theorem kroneckerDimension_residueField_lt (hO : O ≠ ⊤)
    (hK : kroneckerDimension K < Cardinal.aleph0) :
    kroneckerDimension (ResidueField O) < kroneckerDimension K := by
  have h := kroneckerDimension_residueField_add_one_le hO
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 ((le_self_add.trans h).trans_lt hK)
  rw [hn] at h ⊢
  exact (by exact_mod_cast n.lt_succ_self : (n : Cardinal) < n + 1).trans_le h

/-- In a finitely generated field, a valuation subring whose residue field has the
characteristic of the field and Kronecker dimension exactly one less is a discrete valuation
ring. -/
theorem isDiscreteValuationRing_of_kroneckerDimension_residueField_add_one_eq [Field.FG K]
    (hchar : ringChar (ResidueField O) = ringChar K)
    (h : kroneckerDimension (ResidueField O) + 1 = kroneckerDimension K) :
    IsDiscreteValuationRing O := by
  -- The valuation subring `⊤` does not change the Kronecker dimension, which is finite.
  have hO : O ≠ ⊤ := by
    rintro rfl
    rw [kroneckerDimension_residueField_top] at h
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (kroneckerDimension_lt_aleph0_of_fg K)
    rw [hn] at h
    exact n.succ_ne_self (by exact_mod_cast h)
  have := isDiscreteValuationRing_valuationSubring O.valuation
    (by rwa [valuationSubring_valuation]) (by rwa [valuationSubring_valuation])
    (by rwa [valuationSubring_valuation])
  rwa [valuationSubring_valuation] at this

/-- In a finitely generated field, the geometric prime divisors are the valuation subrings whose
residue fields have the characteristic of the field and Kronecker dimension one less than the
field: the discreteness required of a prime divisor is automatic. -/
theorem isGeometricPrimeDivisor_iff_of_fg [Field.FG K] :
    O.IsGeometricPrimeDivisor ↔ ringChar (ResidueField O) = ringChar K ∧
      kroneckerDimension (ResidueField O) + 1 = kroneckerDimension K :=
  ⟨fun h ↦ ⟨h.ringChar_residueField, h.kroneckerDimension_residueField_add_one⟩,
    fun ⟨hchar, h⟩ ↦
      ⟨⟨isDiscreteValuationRing_of_kroneckerDimension_residueField_add_one_eq hchar h, h⟩, hchar⟩⟩

/-! ### Restriction along algebraic extensions -/

section Comap

variable {L : Type v} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (A : ValuationSubring L)

/-- Along an algebraic extension `L / K`, the residue field of a valuation subring `A` of `L` and
that of its restriction `A ∩ K` have the same Kronecker dimension, after lifting to a common
cardinal universe. -/
theorem lift_kroneckerDimension_residueField_comap :
    Cardinal.lift.{v} (kroneckerDimension (ResidueField (A.comap (algebraMap K L)))) =
      Cardinal.lift.{u} (kroneckerDimension (ResidueField A)) := by
  have : (A.valuation.comap (algebraMap K L)).HasExtension A.valuation := ⟨.refl⟩
  have := lift_kroneckerDimension_eq_of_isAlgebraic
    (ResidueField (A.valuation.comap (algebraMap K L)).valuationSubring)
    (ResidueField A.valuation.valuationSubring)
  rwa [Valuation.valuationSubring_comap, valuationSubring_valuation] at this

end Comap

/-- Along an algebraic extension `L / K` of fields in the same universe, the residue field of a
valuation subring `A` of `L` and that of its restriction `A ∩ K` have the same Kronecker
dimension. -/
theorem kroneckerDimension_residueField_comap {L : Type u} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (A : ValuationSubring L) :
    kroneckerDimension (ResidueField (A.comap (algebraMap K L))) =
      kroneckerDimension (ResidueField A) := by
  simpa only [Cardinal.lift_id] using lift_kroneckerDimension_residueField_comap (K := K) A

end ValuationSubring
