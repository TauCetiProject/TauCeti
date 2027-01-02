/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import TauCeti.RingTheory.Valuation.LocalizationAtCenter
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Valuation.Algebraic
import TauCeti.RingTheory.Localization.Normal
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.ValuationRing.Criterion
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The integral closure of a valuation ring in an algebraic extension

Let `O` be a valuation subring of a field `K` and `L / K` an algebraic extension. This file shows
that the integral closure `B` of `O` in `L` is a Prüfer domain, that is, its localization at every
prime is a valuation ring, and that its maximal ideals correspond to the extensions of `O` to `L`,
the extension at a maximal ideal `𝔪` being the localization `B_𝔪`. When `L / K` is finite there
are at most `[L : K]` such extensions, so `B` has finitely many maximal ideals. No finiteness of
`B` as an `O`-module is used or claimed: for a nondiscrete valuation it can fail.

The Prüfer property holds more generally for every `O`-algebra `A` that is an integrally closed
domain whose fraction field `L` is algebraic over `K`; `A` itself need not be local, nor equal to
the integral closure of `O` in `L`.

## Method

The engine is Kaplansky's criterion in the form `ValuationRing.of_isAlgebraic`: an integrally
closed local domain containing a valuation ring and algebraic over it is a valuation ring. A
localization `A_𝔮` is such a domain over `O`, since `A` lies in `L`, which is algebraic over `K`
and hence over `O`. Since `B` is Prüfer, a valuation subring of `L` containing `B` is the
localization of `B` at its centre (`ValuationSubring.IsCenteredAt.eq_valuationSubringAtPrime`).
Such a subring restricts to `O` exactly when its centre lies over the maximal ideal of `O`, that
is, since `B` is integral over `O`, exactly when the centre is a maximal ideal.

The bound on the number of maximal ideals is the bound `[L : K]` on the number of extensions of
`O` to `L` (`ValuationSubring.ncard_setOf_comap_eq_le_finrank`).

As the extensions of `O` are localizations of `B`, they can be separated by elements of `B`, also
relative to a given `x ≠ 0` in `L`. Let `W` be an extension. Some power `x ^ m` has the value at `W`
of an element `a` of `K`, so `x ^ m / a` is a unit of `W`, and `x ^ m / a = d / s` with `d, s ∈ B`
and `s` a unit of `W`. At any other extension `d` and `s` have value at most `1`, so the value of
`(s x) ^ m = s ^ (m - 1) d a` is at most that of `a`. An additional factor that is a unit of `W` and
a nonunit of the other extensions makes the inequality strict.

## Main results

* `ValuationSubring.preValuationRing_atPrime`: the localizations at primes of an integrally closed
  `O`-algebra with fraction field algebraic over `K` are valuation rings.
* `ValuationSubring.extensionEquivMaximalSpectrum`: the extensions of `O` to `L` correspond to
  the maximal ideals of the integral closure of `O` in `L`.
* `ValuationSubring.finite_maximalSpectrum_integralClosure`,
  `ValuationSubring.card_maximalSpectrum_integralClosure_le_finrank`: for `L / K` finite, the
  integral closure has finitely many, indeed at most `[L : K]`, maximal ideals.
* `Valuation.exists_map_eq_one_and_forall_map_mul_lt`: separation of finitely many extensions of a
  valuation relative to a finite set of elements.

## References

* [I. Kaplansky, *Commutative Rings*], Theorem 67, for the valuation ring criterion.
* [R. Gilmer, *Multiplicative Ideal Theory*], Theorem 22.1 and §19, for Prüfer domains and the
  integral closure of a valuation ring.
* [A. J. Engler and A. Prestel, *Valued Fields*], §3.2, for the extensions of a valuation to an
  algebraic extension and the bound on their number.
* M. Temkin, *Tame distillation and desingularization by p-alterations*, Annals of Mathematics 186
  (2017), Lemma 2.3.4.
-/

public section

open Polynomial

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K)

/-- **Integrally closed algebras over a valuation ring are Prüfer domains.** Let `O` be a
valuation subring of `K`, and `A` an `O`-algebra that is an integrally closed domain with
fraction field `L` algebraic over `K`. Then the localization of `A` at every prime is a valuation
ring. -/
theorem preValuationRing_atPrime [Algebra.IsAlgebraic K L] {A : Type*} [CommRing A]
    [IsIntegrallyClosed A] [Algebra A L] [IsFractionRing A L] [Algebra O A] [IsScalarTower O A L]
    (P : Ideal A) [P.IsPrime] : PreValuationRing (Localization.AtPrime P) := by
  have : IsDomain A := (IsFractionRing.injective A L).isDomain
  -- `A_P` is an integrally closed local domain containing `O` and algebraic over it, as `A` is:
  -- `A` lies in `L`, which is algebraic over `K` and so over `O`
  have : Algebra.IsAlgebraic O L :=
    (IsFractionRing.comap_isAlgebraic_iff (K := K)).mpr inferInstance
  have : FaithfulSMul O A := .tower_bot O A L
  have : FaithfulSMul A (Localization.AtPrime P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)
  have : FaithfulSMul O (Localization.AtPrime P) := .trans O A _
  have : Algebra.IsAlgebraic O A :=
    .of_injective (IsScalarTower.toAlgHom O A L) (IsFractionRing.injective A L)
  have : Algebra.IsAlgebraic A (Localization.AtPrime P) :=
    IsLocalization.isAlgebraic _ P.primeCompl
  have : Algebra.IsAlgebraic O (Localization.AtPrime P) := .trans O A _
  exact (ValuationRing.of_isAlgebraic O).toPreValuationRing

section IntegralClosure

variable [Algebra.IsAlgebraic K L]

/-- The integral closure of a valuation subring `O` of `K` in an algebraic extension `L` has
fraction field `L`. -/
instance isFractionRing_integralClosure : IsFractionRing (integralClosure O L) L :=
  have : Algebra.IsAlgebraic O L :=
    (IsFractionRing.comap_isAlgebraic_iff (K := K)).mpr inferInstance
  integralClosure.isFractionRing_of_algebraic fun _ hx ↦ Subtype.val_injective <|
    (map_eq_zero (algebraMap K L)).mp ((IsScalarTower.algebraMap_apply O K L _).symm.trans hx)

/-- **The integral closure of a valuation ring in an algebraic extension is a Prüfer domain**:
its localization at every prime is a valuation ring. -/
instance preValuationRing_atPrime_integralClosure (P : Ideal (integralClosure O L)) [P.IsPrime] :
    PreValuationRing (Localization.AtPrime P) :=
  have := IsIntegrallyClosed.of_isIntegrallyClosedIn (integralClosure O L) L
  O.preValuationRing_atPrime (L := L) P

end IntegralClosure

/-! ### Extensions of `O` and maximal ideals of its integral closure -/

section Extension

variable {O}

/-- An element of `O`, mapped into its integral closure in `L` and read in `L`, is its image under
`K → L`. -/
private theorem algebraMap_integralClosure_algebraMap (o : O) :
    algebraMap (integralClosure O L) L (algebraMap O (integralClosure O L) o) =
      algebraMap K L o := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply O K L, algebraMap_apply]

/-- The valuation of a valuation subring of `L` whose restriction to `K` is `O` is at most `1` on
the integral closure of `O` in `L`. -/
private theorem valuation_algebraMap_integralClosure_le_one_of_comap_eq
    (W : {W : ValuationSubring L // W.comap (algebraMap K L) = O}) (b : integralClosure O L) :
    W.val.valuation (algebraMap (integralClosure O L) L b) ≤ 1 :=
  (W.val.valuation_le_one_iff _).mpr
    ((integralClosure_toSubring_le_iff W.val).mpr W.property.ge b.property)

/-- **Extensions are centred at maximal ideals.** A valuation subring `W` of `L` centred at a prime
`P` of the integral closure of `O` in `L` restricts to `O` exactly when `P` is maximal. -/
theorem IsCenteredAt.comap_eq_iff_isMaximal {W : ValuationSubring L}
    {P : Ideal (integralClosure O L)} (h : W.IsCenteredAt P) :
    W.comap (algebraMap K L) = O ↔ P.IsMaximal := by
  have := h.isPrime
  -- an element of `O` lies under `P` exactly when it is a nonunit of the restriction of `W`
  have hmem (o : O) : o ∈ P.under O ↔ (o : K) ∈ (W.comap (algebraMap K L)).nonunits := by
    rw [Ideal.mem_under, ← h.algebraMap_mem_nonunits_iff, mem_nonunits_comap,
      algebraMap_integralClosure_algebraMap]
  have hle : O ≤ W.comap (algebraMap K L) := fun o ho ↦ by
    rw [mem_comap, ← algebraMap_integralClosure_algebraMap ⟨o, ho⟩]
    exact h.algebraMap_mem _
  refine ⟨fun hW ↦ Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O) P ?_, fun hP ↦ ?_⟩
  · have : P.under O = IsLocalRing.maximalIdeal O := by
      ext o
      rw [hmem, hW, coe_mem_nonunits_iff]
    exact this ▸ IsLocalRing.maximalIdeal.isMaximal O
  · have hunder : P.under O = IsLocalRing.maximalIdeal O :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal P)
    refine (eq_of_le_of_nonunits_le hle fun x hx ↦ ?_).symm
    obtain ⟨hxO, hxm⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
    exact (hmem ⟨x, hxO⟩).mp (hunder ▸ hxm)

variable (O) [Algebra.IsAlgebraic K L]

/-- **Extensions of a valuation subring are the maximal ideals of its integral closure.** For an
algebraic extension `L / K`, sending a valuation subring of `L` restricting to `O` to its centre
on the integral closure `B` of `O` in `L` is a bijection onto the maximal ideals of `B`, with
inverse `𝔪 ↦ B_𝔪`. -/
noncomputable def extensionEquivMaximalSpectrum :
    {W : ValuationSubring L // W.comap (algebraMap K L) = O} ≃
      MaximalSpectrum (integralClosure O L) where
  toFun W :=
    ⟨W.val.valuation.centerIdeal _ (valuation_algebraMap_integralClosure_le_one_of_comap_eq W),
      (W.val.isCenteredAt_centerIdeal _).comap_eq_iff_isMaximal.mp W.property⟩
  invFun 𝔪 :=
    have := 𝔪.isMaximal
    ⟨𝔪.asIdeal.valuationSubringAtPrime L,
      Ideal.isCenteredAt_valuationSubringAtPrime.comap_eq_iff_isMaximal.mpr 𝔪.isMaximal⟩
  left_inv W :=
    have := Valuation.isPrime_centerIdeal
      (valuation_algebraMap_integralClosure_le_one_of_comap_eq W)
    Subtype.ext (W.val.isCenteredAt_centerIdeal _).eq_valuationSubringAtPrime.symm
  right_inv 𝔪 :=
    have := 𝔪.isMaximal
    MaximalSpectrum.ext Ideal.isCenteredAt_valuationSubringAtPrime.eq_centerIdeal.symm

variable {O}

/-- An extension of `O` is centred at the maximal ideal it corresponds to. -/
theorem isCenteredAt_extensionEquivMaximalSpectrum
    (W : {W : ValuationSubring L // W.comap (algebraMap K L) = O}) :
    W.val.IsCenteredAt (extensionEquivMaximalSpectrum O W).asIdeal :=
  W.val.isCenteredAt_centerIdeal _

/-- The extension of `O` corresponding to a maximal ideal `𝔪` of the integral closure `B` is the
localization `B_𝔪`. -/
@[simp]
theorem coe_extensionEquivMaximalSpectrum_symm_apply (𝔪 : MaximalSpectrum (integralClosure O L)) :
    haveI := 𝔪.isMaximal
    ((extensionEquivMaximalSpectrum O).symm 𝔪 : ValuationSubring L) =
      𝔪.asIdeal.valuationSubringAtPrime L :=
  (rfl)

end Extension

/-! ### Finitely many extensions to a finite extension -/

section Finite

variable [FiniteDimensional K L]

/-- **The integral closure of a valuation ring in a finite extension is semilocal.** -/
instance finite_maximalSpectrum_integralClosure : Finite (MaximalSpectrum (integralClosure O L)) :=
  have := (finite_setOf_comap_eq O (L := L)).to_subtype
  .of_equiv _ (extensionEquivMaximalSpectrum O)

/-- The integral closure of a valuation ring in a finite extension `L / K` has at most `[L : K]`
maximal ideals. -/
theorem card_maximalSpectrum_integralClosure_le_finrank :
    Nat.card (MaximalSpectrum (integralClosure O L)) ≤ Module.finrank K L := by
  rw [← Nat.card_congr (extensionEquivMaximalSpectrum O)]
  exact ncard_setOf_comap_eq_le_finrank O

end Finite

end ValuationSubring

/-! ### Separating extensions relative to a finite set -/

namespace Valuation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L] {Γ ι : Type*} [LinearOrderedCommGroupWithZero Γ] [Finite ι]
  {u : ι → Valuation L Γ} {i : ι}

/-- The case of one element of `Valuation.exists_map_eq_one_and_forall_map_mul_lt`, with an element
`z` of value at most `1` for all the valuations. -/
private theorem exists_map_eq_one_and_forall_map_mul_lt_of_ne_zero
    (hu : ∀ j (a : K), u j (algebraMap K L a) = u i (algebraMap K L a))
    (hne : ∀ j ≠ i, ¬ (u j).IsEquiv (u i)) {x : L}
    (hx : x ≠ 0) :
    ∃ z : L, u i z = 1 ∧ (∀ j, u j z ≤ 1) ∧ ∀ j ≠ i, u j (z * x) < u i x := by
  let W : ValuationSubring L := (u i).valuationSubring
  let O : ValuationSubring K := W.comap (algebraMap K L)
  -- Some power of `x` has the value of some `a ∈ K`; then `x ^ n / a` is a unit of `W`.
  obtain ⟨n, a, hn, -, ha⟩ := (u i).exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  have ha0 : u i (algebraMap K L a) ≠ 0 := ha ▸ pow_ne_zero n ((u i).ne_zero_iff.2 hx)
  have haL : algebraMap K L a ≠ 0 := (u i).ne_zero_iff.1 ha0
  have hy : x ^ n / algebraMap K L a ∈ W := by simp [W, ha, div_self ha0]
  -- As `W` is a localization of the integral closure `D` of `O`, `x ^ n / a = d / s` with
  -- `d, s ∈ D` and `s` a unit of `W`.
  have hD (j : ι) (d : integralClosure O L) : u j (algebraMap _ L d) ≤ 1 :=
    ValuationSubring.algebraMap_integralClosure_mem (A := (u j).valuationSubring)
      (fun b hb ↦ by simpa [O, W, hu j] using hb) d
  have hc := W.isCenteredAt_centerIdeal fun d : integralClosure O L ↦
    (W.valuation_le_one_iff _).2 (hD i d)
  have := hc.isPrime
  obtain ⟨d, s, hs, hds⟩ := hc.exists_eq_mul_inv hy
  have hs1 : u i (algebraMap _ L s) = 1 := hc.apply_algebraMap_eq_one_iff.2 hs
  have hs0 : algebraMap _ L s ≠ 0 := (u i).ne_zero_iff.1 (hs1 ▸ one_ne_zero)
  have hxs : x ^ n * algebraMap _ L s = algebraMap _ L d * algebraMap K L a := by
    field_simp at hds
    linear_combination hds
  -- Multiply `s` by an element separating `W` from the other prolongations.
  obtain ⟨t, ht1, ht⟩ := exists_map_eq_one_and_forall_map_lt_one (K := K)
    (fun j a b ↦ by simp only [comap_apply, hu j]) hne
  refine ⟨algebraMap _ L s * t, by rw [map_mul, hs1, ht1, one_mul], fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [map_mul]
    refine mul_le_one (hD j s) ?_
    rcases eq_or_ne j i with rfl | hj
    exacts [ht1.le, (ht j hj).le]
  · -- `(s t x) ^ n = s ^ (n - 1) d t ^ n a` has value less than that of `a` for `u j`.
    refine lt_of_pow_lt_pow_left₀ n zero_le ?_
    have hstx : (algebraMap _ L s * t * x) ^ n =
        algebraMap _ L s ^ (n - 1) * algebraMap _ L d * (t ^ n * algebraMap K L a) := by
      rw [mul_pow, mul_pow, ← pow_sub_one_mul hn.ne' (algebraMap _ L s)]
      linear_combination algebraMap _ L s ^ (n - 1) * t ^ n * hxs
    rw [ha, ← hu j, ← map_pow, hstx]
    simp only [map_mul, map_pow]
    refine (mul_le_of_le_one_left' (mul_le_one (pow_le_one (hD j s) _) (hD j d))).trans_lt ?_
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 ((hu j a).symm ▸ ha0))
      (pow_lt_one₀ zero_le (ht j hj) hn.ne')

/-- **Separating prolongations relative to a finite set.** Let `L / K` be algebraic and let `u j` be
finitely many valuations on `L`, with values in one group, that agree on `K`. Suppose that `u i` is
not equivalent to any other `u j`. For each finite set `s` of elements of `L` there is `z` with
`u i z = 1` such that every nonzero `x ∈ s` satisfies `u j (z * x) < u i x` for all `j ≠ i`.
The valuations may have any height, and may have common coarsenings. -/
theorem exists_map_eq_one_and_forall_map_mul_lt
    (hu : ∀ j (a : K), u j (algebraMap K L a) = u i (algebraMap K L a))
    (hne : ∀ j ≠ i, ¬ (u j).IsEquiv (u i)) (s : Finset L) :
    ∃ z : L, u i z = 1 ∧ ∀ j ≠ i, ∀ x ∈ s, x ≠ 0 → u j (z * x) < u i x := by
  classical
  suffices h : ∃ z : L, u i z = 1 ∧ (∀ j, u j z ≤ 1) ∧ ∀ j ≠ i, ∀ x ∈ s, x ≠ 0 →
      u j (z * x) < u i x from h.imp fun z hz ↦ ⟨hz.1, hz.2.2⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x s hxs ih =>
    obtain ⟨z, hz1, hz, hzs⟩ := ih
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨z, hz1, hz, fun j hj y hy hy0 ↦
        hzs j hj y ((Finset.mem_insert.1 hy).resolve_left hy0) hy0⟩
    obtain ⟨z', hz1', hz', hzx⟩ := exists_map_eq_one_and_forall_map_mul_lt_of_ne_zero hu hne hx
    refine ⟨z * z', by rw [map_mul, hz1, hz1', one_mul],
      fun j ↦ (map_mul (u j) z z').trans_le (mul_le_one (hz j) (hz' j)), fun j hj y hy hy0 ↦ ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [mul_assoc, map_mul]
      exact (mul_le_of_le_one_left' (hz j)).trans_lt (hzx j hj)
    · rw [mul_right_comm, map_mul]
      exact (mul_le_of_le_one_right' (hz' j)).trans_lt (hzs j hj y hy hy0)

end Valuation
