/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.CharP.Frobenius.Fixed

import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Absolutely integrally closed rings

A commutative ring `A` is *absolutely integrally closed* when every monic polynomial of positive
degree over `A` has a root in `A`. No domain or nontriviality hypothesis is built in: the zero ring
is absolutely integrally closed, and so is any product of algebraically closed fields. For a field
the notion is algebraic closedness, and for a domain it means being integrally closed with
algebraically closed fraction field. Absolutely integrally closed valuation domains are the test
objects of the v- and arc-topologies, which is why the notion is needed for general rings: it must
be stable under the quotients and localizations used to cut a valuation ring into prime intervals.

## Main definitions

* `TauCeti.IsAbsolutelyIntegrallyClosed A`: every monic polynomial of positive degree over `A` has
  a root in `A`.

## Main results

* `TauCeti.IsAbsolutelyIntegrallyClosed.splits` and
  `TauCeti.isAbsolutelyIntegrallyClosed_iff_forall_splits`: `A` is absolutely integrally closed if
  and only if every monic polynomial over `A` is a product of monic linear factors.
* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq`: every element has `n`-th roots for
  all `n > 0`.
* `TauCeti.IsAbsolutelyIntegrallyClosed.natCard_frobeniusFixedSubring`: in an absolutely
  integrally closed domain of characteristic `p`, the subring fixed by the `p ^ n`-power
  Frobenius, `n ≠ 0`, has exactly `p ^ n` elements.
* `TauCeti.isAbsolutelyIntegrallyClosed_iff_isAlgClosed`: for a field, the notion is
  `IsAlgClosed`.
* `TauCeti.IsAbsolutelyIntegrallyClosed.of_surjective` and
  `TauCeti.IsAbsolutelyIntegrallyClosed.of_isLocalization`: quotients and localizations of an
  absolutely integrally closed ring are absolutely integrally closed.
* `TauCeti.IsAbsolutelyIntegrallyClosed.pi`: an arbitrary product of absolutely integrally closed
  rings is absolutely integrally closed.
* `TauCeti.isAbsolutelyIntegrallyClosed_iff_isIntegrallyClosed_and_isAlgClosed`: a domain is
  absolutely integrally closed if and only if it is integrally closed and its fraction field is
  algebraically closed.
* `TauCeti.IsAbsolutelyIntegrallyClosed.isAlgClosed_residueField`: the residue field of an
  absolutely integrally closed local ring is algebraically closed.
* `Subfield.isAbsolutelyIntegrallyClosed_comap`: the trace of an integrally closed domain on an
  algebraically closed subfield of its fraction field is absolutely integrally closed.
* `TauCeti.IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn`: an absolutely integrally closed ring
  is integrally closed in any integral domain into which it embeds faithfully.
* `Subring.integralClosureAdjoin`, `Subring.isLocalization_away_integralClosureAdjoin`,
  `Subring.isLocalization_away_sup_integralClosureAdjoin_left`,
  `Subring.isAbsolutelyIntegrallyClosed_sup_integralClosureAdjoin`: integral closures of `S[s]` in
  a field and their localization properties.
* `TauCeti.not_isAbsolutelyIntegrallyClosed_rat`: `ℚ` is not absolutely integrally closed, as
  `X ^ 2 - 2` has no rational root.

## References

* B. Bhatt, A. Mathew, *The arc-topology*, Forum Math. Pi 9 (2021), Definition 3.26.
* The Stacks Project, *More on Algebra*, the section on absolutely integrally closed rings.
-/

public section

open Polynomial

namespace TauCeti

/-- A commutative ring `A` is *absolutely integrally closed* if every monic polynomial of positive
degree over `A` has a root in `A`. The positive-degree restriction excludes the constants, which
have no root in a nontrivial ring; the zero ring qualifies vacuously, since no polynomial over it
has positive degree. See `IsAbsolutelyIntegrallyClosed.splits` for the equivalent formulation
that every monic polynomial is a product of linear factors. -/
@[stacks 0DCL "in the equivalent form of 0DCM (2)"]
class IsAbsolutelyIntegrallyClosed (A : Type*) [CommRing A] : Prop where
  /-- Every monic polynomial of positive degree has a root. -/
  exists_root (p : A[X]) (hp : p.Monic) (hdeg : 0 < p.natDegree) : ∃ x, p.IsRoot x

variable {A B : Type*} [CommRing A] [CommRing B]

namespace IsAbsolutelyIntegrallyClosed

/-- Over an absolutely integrally closed ring every monic polynomial splits: it is a product of
monic linear factors `X - C a`. -/
theorem splits [IsAbsolutelyIntegrallyClosed A] {p : A[X]} (hp : p.Monic) : p.Splits := by
  induction h : p.natDegree generalizing p with
  | zero => simp [eq_one_of_monic_natDegree_zero hp h]
  | succ n ih =>
    obtain _ | _ := subsingleton_or_nontrivial A
    · simp [natDegree_of_subsingleton] at h
    obtain ⟨a, ha⟩ := exists_root p hp (by omega)
    have hq : (X - C a) * (p /ₘ (X - C a)) = p := mul_divByMonic_eq_iff_isRoot.mpr ha
    have hqdeg : (p /ₘ (X - C a)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C, h, Nat.add_sub_cancel]
    exact hq ▸ (Splits.X_sub_C a).mul
      (ih ((monic_X_sub_C a).of_mul_monic_left (hq.symm ▸ hp)) hqdeg)

/-- In an absolutely integrally closed ring every element has an `n`-th root for every `n > 0`. -/
theorem exists_pow_nat_eq [IsAbsolutelyIntegrallyClosed A] (x : A) {n : ℕ} (hn : 0 < n) :
    ∃ z, z ^ n = x := by
  obtain _ | _ := subsingleton_or_nontrivial A
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨z, hz⟩ := exists_root (X ^ n - C x) (monic_X_pow_sub_C x hn.ne')
    (by rwa [natDegree_X_pow_sub_C])
  exact ⟨z, by simpa [sub_eq_zero] using hz⟩

/-- **The field of `q` elements inside an absolutely integrally closed domain.** In an absolutely
integrally closed domain of characteristic `p` and for `n ≠ 0`, the subring of elements fixed by the
`p ^ n`-power Frobenius has exactly `p ^ n` elements, since `X ^ p ^ n - X` splits. -/
theorem natCard_frobeniusFixedSubring [IsAbsolutelyIntegrallyClosed A] [IsDomain A] (p : ℕ)
    [Fact p.Prime] [CharP A p] {n : ℕ} (hn : n ≠ 0) :
    Nat.card ↥(frobeniusFixedSubring A p n) = p ^ n :=
  natCard_frobeniusFixedSubring_of_splits A p hn <| splits <| monic_X_pow_sub <| by
    rw [degree_X]
    exact_mod_cast Nat.one_lt_pow hn (Fact.out : p.Prime).one_lt

/-- The zero ring is absolutely integrally closed: no polynomial over it has positive degree. -/
theorem of_subsingleton [Subsingleton A] : IsAbsolutelyIntegrallyClosed A where
  exists_root p _ hdeg := by simp [natDegree_of_subsingleton] at hdeg

/-- The image of an absolutely integrally closed ring under a surjective ring homomorphism is
absolutely integrally closed. -/
@[stacks 0DCN "first assertion"]
theorem of_surjective [IsAbsolutelyIntegrallyClosed A] (f : A →+* B)
    (hf : Function.Surjective f) : IsAbsolutelyIntegrallyClosed B where
  exists_root q hq hdeg := by
    -- Lift `q` to a monic polynomial of the same degree and map one of its roots.
    obtain ⟨p, rfl, hpdeg, hp⟩ := lifts_and_natDegree_eq_and_monic
      ((lifts_iff_coeff_lifts q).mpr fun _ ↦ hf _) hq
    obtain ⟨a, ha⟩ := exists_root p hp (hpdeg ▸ hdeg)
    exact ⟨f a, ha.map f⟩

/-- A quotient of an absolutely integrally closed ring is absolutely integrally closed. -/
instance quotient [IsAbsolutelyIntegrallyClosed A] (I : Ideal A) :
    IsAbsolutelyIntegrallyClosed (A ⧸ I) :=
  of_surjective _ Ideal.Quotient.mk_surjective

/-- A localization of an absolutely integrally closed ring is absolutely integrally closed. -/
@[stacks 0DCN "second assertion"]
theorem of_isLocalization [IsAbsolutelyIntegrallyClosed A] [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] : IsAbsolutelyIntegrallyClosed B where
  exists_root q hq hdeg := by
    -- Rescaling the roots of `q` by a common denominator `s` of its coefficients gives a monic
    -- polynomial over `A`; a root `y` of it gives the root `y / s` of `q`.
    set s := IsLocalization.commonDenom M q.support q.coeff
    have hu : IsUnit (algebraMap A B s) := IsLocalization.map_units B s
    have hlifts := IsLocalization.scaleRoots_commonDenom_mem_lifts M q
      (by rw [hq.leadingCoeff]; exact one_mem _)
    obtain ⟨p, hpq, hpdeg, hp⟩ :=
      lifts_and_natDegree_eq_and_monic hlifts ((monic_scaleRoots_iff _).mpr hq)
    rw [natDegree_scaleRoots] at hpdeg
    obtain ⟨y, hy⟩ := exists_root p hp (hpdeg ▸ hdeg)
    refine ⟨IsLocalization.mk' B y s, (hu.pow q.natDegree).mul_right_eq_zero.mp ?_⟩
    rw [← scaleRoots_eval_mul, mul_comm, IsLocalization.mk'_spec, ← hpq]
    exact hy.map (algebraMap A B)

instance localization [IsAbsolutelyIntegrallyClosed A] (M : Submonoid A) :
    IsAbsolutelyIntegrallyClosed (Localization M) :=
  of_isLocalization M

/-- An arbitrary product of absolutely integrally closed rings is absolutely integrally closed.
In particular a finite product of algebraically closed fields is absolutely integrally closed,
although it is not a domain. -/
instance pi {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    [∀ i, IsAbsolutelyIntegrallyClosed (R i)] : IsAbsolutelyIntegrallyClosed (∀ i, R i) where
  exists_root q hq hdeg := by
    have key (i : ι) : ∃ x, (q.map (Pi.evalRingHom R i)).IsRoot x := by
      obtain _ | _ := subsingleton_or_nontrivial (R i)
      · exact ⟨0, Subsingleton.elim _ _⟩
      · exact exists_root _ (hq.map _) ((hq.natDegree_map (Pi.evalRingHom R i)).symm ▸ hdeg)
    choose x hx using key
    refine ⟨x, funext fun i ↦ ?_⟩
    have h := (hx i).eq_zero
    rw [← Pi.evalRingHom_apply R i x, eval_map_apply, Pi.evalRingHom_apply] at h
    rw [Pi.zero_apply, h]

end IsAbsolutelyIntegrallyClosed

/-- A ring is absolutely integrally closed if and only if every monic polynomial over it splits
into monic linear factors. -/
theorem isAbsolutelyIntegrallyClosed_iff_forall_splits :
    IsAbsolutelyIntegrallyClosed A ↔ ∀ p : A[X], p.Monic → p.Splits :=
  ⟨fun _ _ ↦ IsAbsolutelyIntegrallyClosed.splits, fun h ↦ ⟨fun p hp hdeg ↦
    (h p hp).exists_eval_eq_zero (natDegree_pos_iff_degree_pos.mp hdeg).ne'⟩⟩

/-- An algebraically closed field is absolutely integrally closed. -/
instance (priority := 100) IsAbsolutelyIntegrallyClosed.of_isAlgClosed {K : Type*} [Field K]
    [IsAlgClosed K] : IsAbsolutelyIntegrallyClosed K where
  exists_root p _ hdeg := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hdeg).ne'

/-- A field is absolutely integrally closed if and only if it is algebraically closed. -/
theorem isAbsolutelyIntegrallyClosed_iff_isAlgClosed {K : Type*} [Field K] :
    IsAbsolutelyIntegrallyClosed K ↔ IsAlgClosed K :=
  ⟨fun _ ↦ IsAlgClosed.of_exists_root K fun p hp hirr ↦
    IsAbsolutelyIntegrallyClosed.exists_root p hp hirr.natDegree_pos, fun _ ↦ inferInstance⟩

/-- Over an absolutely integrally closed ring `A`, if a monic polynomial `p : A[X]` evaluates to
`0` at `x : B` along a ring homomorphism `f : A →+* B` into an integral domain `B`, then `p` has a
root `a : A` with `f a = x`. -/
theorem IsAbsolutelyIntegrallyClosed.exists_isRoot_of_eval₂_eq_zero
    [IsAbsolutelyIntegrallyClosed A] [IsDomain B] (f : A →+* B) {p : A[X]} (hp : p.Monic) {x : B}
    (hx : p.eval₂ f x = 0) : ∃ a : A, p.IsRoot a ∧ f a = x := by
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp (IsAbsolutelyIntegrallyClosed.splits hp)
  rw [hp.leadingCoeff, map_one, one_mul] at hm
  have h0 := congrArg (eval₂ f x) hm
  rw [hx, eval₂_multiset_prod] at h0
  simp only [Multiset.map_map, Function.comp_def, eval₂_sub, eval₂_X, eval₂_C] at h0
  obtain ⟨a, ha, hax⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0.symm)
  refine ⟨a, ?_, (sub_eq_zero.mp hax).symm⟩
  rw [IsRoot, hm, eval_multiset_prod]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
    ⟨X - C a, Multiset.mem_map.mpr ⟨a, ha, rfl⟩, by simp⟩)

/-- An absolutely integrally closed ring is integrally closed in any integral domain into which it
embeds via an injective algebra map. -/
instance (priority := 100) IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn
    [IsAbsolutelyIntegrallyClosed A] [IsDomain B] [Algebra A B] [FaithfulSMul A B] :
    IsIntegrallyClosedIn A B := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨FaithfulSMul.algebraMap_injective A B, fun {x} ⟨p, hp, hpx⟩ ↦ ?_⟩
  obtain ⟨a, -, ha⟩ :=
    IsAbsolutelyIntegrallyClosed.exists_isRoot_of_eval₂_eq_zero (algebraMap A B) hp hpx
  exact ⟨a, ha⟩

/-- An absolutely integrally closed domain is integrally closed. -/
instance (priority := 100) IsAbsolutelyIntegrallyClosed.isIntegrallyClosed [IsDomain A]
    [IsAbsolutelyIntegrallyClosed A] : IsIntegrallyClosed A := by
  -- An integral element of the fraction field is a root of a monic polynomial over `A`, which is
  -- a product of linear factors over `A`.
  refine (isIntegrallyClosed_iff (FractionRing A)).mpr fun {x} ⟨p, hp, hpx⟩ ↦ ?_
  obtain ⟨a, -, ha⟩ :=
    IsAbsolutelyIntegrallyClosed.exists_isRoot_of_eval₂_eq_zero (algebraMap A (FractionRing A))
      hp hpx
  exact ⟨a, ha⟩

section FractionRing

variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

/-- The fraction field of an absolutely integrally closed domain is algebraically closed. -/
theorem IsAbsolutelyIntegrallyClosed.isAlgClosed [IsAbsolutelyIntegrallyClosed A] :
    IsAlgClosed K :=
  have := IsAbsolutelyIntegrallyClosed.of_isLocalization (B := K) (nonZeroDivisors A)
  isAbsolutelyIntegrallyClosed_iff_isAlgClosed.mp this

/-- An integrally closed domain with algebraically closed fraction field is absolutely integrally
closed. -/
theorem IsAbsolutelyIntegrallyClosed.of_isIntegrallyClosed_of_isAlgClosed [IsIntegrallyClosed A]
    [IsAlgClosed K] : IsAbsolutelyIntegrallyClosed A where
  exists_root p hp hdeg := by
    -- A root of `p` in the fraction field is integral over `A`, hence lies in `A`.
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map (algebraMap A K))
      (natDegree_pos_iff_degree_pos.mp ((hp.natDegree_map (algebraMap A K)).symm ▸ hdeg)).ne'
    obtain ⟨y, rfl⟩ :=
      (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed A› ⟨p, hp, by rwa [← eval_map]⟩
    refine ⟨y, IsFractionRing.injective A K ?_⟩
    simpa [eval_map, eval₂_at_apply] using hx

/-- A domain is absolutely integrally closed if and only if it is integrally closed and its
fraction field is algebraically closed. -/
theorem isAbsolutelyIntegrallyClosed_iff_isIntegrallyClosed_and_isAlgClosed :
    IsAbsolutelyIntegrallyClosed A ↔ IsIntegrallyClosed A ∧ IsAlgClosed K :=
  have := (IsFractionRing.isDomain_iff_isField (R := A) (K := K)).mpr (Field.toIsField K)
  ⟨fun _ ↦ ⟨inferInstance, IsAbsolutelyIntegrallyClosed.isAlgClosed (A := A) K⟩,
    fun ⟨_, _⟩ ↦ IsAbsolutelyIntegrallyClosed.of_isIntegrallyClosed_of_isAlgClosed K⟩

end FractionRing

/-- The integral closure of a commutative ring `R` in an absolutely integrally closed ring `K`, for
instance an algebraically closed field, is absolutely integrally closed: a root in `K` of a monic
polynomial over the integral closure is integral over it, hence over `R`. -/
instance IsAbsolutelyIntegrallyClosed.integralClosure {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [IsAbsolutelyIntegrallyClosed K] :
    IsAbsolutelyIntegrallyClosed (_root_.integralClosure R K) where
  exists_root p hp hdeg := by
    let O := _root_.integralClosure R K
    nontriviality K
    obtain ⟨x, hx⟩ := exists_root (p.map (algebraMap O K)) (hp.map _)
      ((hp.natDegree_map (algebraMap O K)).symm ▸ hdeg)
    rw [IsRoot, eval_map] at hx
    refine ⟨⟨x, isIntegral_trans x ⟨p, hp, hx⟩⟩, FaithfulSMul.algebraMap_injective O K ?_⟩
    rwa [← eval₂_at_apply, map_zero, Subalgebra.algebraMap_apply]

/-- The fraction field of an absolutely integrally closed domain is algebraically closed. -/
instance IsAbsolutelyIntegrallyClosed.isAlgClosed_fractionRing [IsDomain A]
    [IsAbsolutelyIntegrallyClosed A] : IsAlgClosed (FractionRing A) :=
  IsAbsolutelyIntegrallyClosed.isAlgClosed (A := A) _

/-- The residue field of an absolutely integrally closed local ring is algebraically closed, being
a quotient of the ring. With `IsAbsolutelyIntegrallyClosed.localization` this shows that the
residue field `p.ResidueField` at a prime `p` of an absolutely integrally closed ring is
algebraically closed. -/
instance IsAbsolutelyIntegrallyClosed.isAlgClosed_residueField [IsLocalRing A]
    [IsAbsolutelyIntegrallyClosed A] : IsAlgClosed (IsLocalRing.ResidueField A) :=
  isAbsolutelyIntegrallyClosed_iff_isAlgClosed.mp
    (.of_surjective _ IsLocalRing.residue_surjective)

/-- `ℚ` is not absolutely integrally closed: the monic polynomial `X ^ 2 - 2` has no rational
root. -/
theorem not_isAbsolutelyIntegrallyClosed_rat : ¬ IsAbsolutelyIntegrallyClosed ℚ := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_root (X ^ 2 - C 2) (monic_X_pow_sub_C 2 two_ne_zero)
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  have hx2 : x ^ 2 = 2 := by simpa [sub_eq_zero] using hx
  refine irrational_sqrt_two ⟨|x|, ?_⟩
  have hx2' : (x : ℝ) ^ 2 = 2 := by exact_mod_cast hx2
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hx2']

end TauCeti

namespace Subfield

variable {V K : Type*} [CommRing V] [Field K] [Algebra V K] (L : Subfield K)

/-- The trace `V ∩ L` of an integrally closed domain `V`, for instance a valuation ring, on an
algebraically closed subfield `L` of its fraction field is absolutely integrally closed. -/
instance isAbsolutelyIntegrallyClosed_comap [IsIntegrallyClosed V] [IsFractionRing V K]
    [IsAlgClosed L] :
    TauCeti.IsAbsolutelyIntegrallyClosed (L.toSubring.comap (algebraMap V K)) where
  exists_root p hp hdeg := by
    -- A root of `p` in `L` is integral over `V`, hence lies in `V`, hence in `V ∩ L`.
    let φ : L.toSubring.comap (algebraMap V K) →+* K :=
      (algebraMap V K).comp (L.toSubring.comap (algebraMap V K)).subtype
    have hφL (x) : φ x ∈ L := (L.mem_toSubring _).mp (Subring.mem_comap.mp x.property)
    let g : L.toSubring.comap (algebraMap V K) →+* L := φ.codRestrict L hφL
    have hg : L.subtype.comp g = φ := RingHom.ext (φ.codRestrict_apply L hφL)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (p.map g)
      (natDegree_pos_iff_degree_pos.mp ((hp.natDegree_map g).symm ▸ hdeg)).ne'
    have hy' : p.eval₂ φ (y : K) = 0 := by
      simpa [eval_map, hom_eval₂, hg] using congrArg L.subtype hy
    obtain ⟨v, hv⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (⟨p.map (L.toSubring.comap (algebraMap V K)).subtype, hp.map _, by
        rwa [eval₂_map]⟩ : IsIntegral V (y : K))
    have hφinj : Function.Injective φ :=
      (IsFractionRing.injective V K).comp Subtype.val_injective
    have hmem : v ∈ L.toSubring.comap (algebraMap V K) := by simp [Subring.mem_comap, hv]
    have hφv : φ ⟨v, hmem⟩ = y := by
      rw [RingHom.comp_apply, Subring.coe_subtype, hv]
    refine ⟨⟨v, hmem⟩, hφinj ?_⟩
    rwa [map_zero, ← eval₂_at_apply, hφv]

end Subfield

namespace Subring

open TauCeti

variable {K : Type*} [Field K] {S T U : Subring K}

/-- Any element not lying in a subring `S` is nonzero. -/
theorem ne_zero_of_notMem {t : K} (ht : t ∉ S) : t ≠ 0 :=
  fun h0 ↦ ht (h0 ▸ S.zero_mem)

/-- Field identity: if `t ≠ 0` and `b * (1 - t) = 1` in a field `K`, then
`(1 - b) * (1 - t⁻¹) = 1`. -/
theorem one_sub_mul_one_sub_inv_eq_one {b t : K} (ht : t ≠ 0) (hb : b * (1 - t) = 1) :
    (1 - b) * (1 - t⁻¹) = 1 := by
  have ht1 : 1 - t ≠ 0 := fun h ↦ by simp [h] at hb
  have hbK : b = (1 - t)⁻¹ := eq_inv_of_mul_eq_one_left hb
  rw [hbK]
  field_simp [ht, ht1]
  ring

/-- The integral closure in `K` of the subring `S[s]` generated by `S` and `s`. -/
def integralClosureAdjoin (S : Subring K) (s : K) : Subring K :=
  (_root_.integralClosure ↥(S ⊔ Subring.closure {s}) K).toSubring

/-- An element of `K` lies in `S.integralClosureAdjoin s` if and only if it is integral over
`S ⊔ Subring.closure {s}`. -/
theorem mem_integralClosureAdjoin_iff (S : Subring K) (s x : K) :
    x ∈ S.integralClosureAdjoin s ↔ IsIntegral ↥(S ⊔ Subring.closure {s}) x :=
  Iff.rfl

/-- `S` is contained in `S.integralClosureAdjoin s`. -/
@[simp]
theorem le_integralClosureAdjoin (S : Subring K) (s : K) :
    S ≤ S.integralClosureAdjoin s :=
  fun x hx ↦ (_root_.integralClosure ↥(S ⊔ Subring.closure {s}) K).algebraMap_mem
    ⟨x, (le_sup_left : S ≤ S ⊔ Subring.closure {s}) hx⟩

/-- `s` belongs to `S.integralClosureAdjoin s`. -/
@[simp]
theorem mem_integralClosureAdjoin (S : Subring K) (s : K) :
    s ∈ S.integralClosureAdjoin s :=
  (_root_.integralClosure ↥(S ⊔ Subring.closure {s}) K).algebraMap_mem
    ⟨s, (le_sup_right : Subring.closure {s} ≤ S ⊔ Subring.closure {s})
      (Subring.subset_closure rfl)⟩

/-- For a subring `U` of `K` that is integrally closed in `K`, `S.integralClosureAdjoin s ≤ U`
if and only if `S ≤ U` and `s ∈ U`. -/
theorem integralClosureAdjoin_le_iff {s : K} [IsIntegrallyClosedIn U K] :
    S.integralClosureAdjoin s ≤ U ↔ S ≤ U ∧ s ∈ U := by
  refine ⟨fun h ↦ ⟨(S.le_integralClosureAdjoin s).trans h, h (S.mem_integralClosureAdjoin s)⟩,
    fun ⟨hSU, hsU⟩ x hx ↦ ?_⟩
  have hle : S ⊔ Subring.closure {s} ≤ U :=
    sup_le hSU (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hsU))
  obtain ⟨p, hp, hpx⟩ := hx
  have hqx : (p.map (Subring.inclusion hle)).eval₂ (algebraMap U K) x = 0 := by
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨u, rfl⟩ := (isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn U K›).2
    ⟨p.map (Subring.inclusion hle), hp.map _, hqx⟩
  exact u.property

/-- In an algebraically closed field `K`, `S.integralClosureAdjoin s` is absolutely integrally
closed. -/
instance isAbsolutelyIntegrallyClosed_integralClosureAdjoin [IsAlgClosed K] (S : Subring K)
    (s : K) : IsAbsolutelyIntegrallyClosed (S.integralClosureAdjoin s) :=
  inferInstanceAs
    (IsAbsolutelyIntegrallyClosed (_root_.integralClosure ↥(S ⊔ Subring.closure {s}) K))

/-- Let `S ≤ T` be subrings of `K` with `S` absolutely integrally closed, and let `y ∈ T` be the
inverse of `x : S`. If `T` lies in every absolutely integrally closed subring containing `S` and
`y`, then `T` is `Localization.Away x` for the inclusion algebra structure. -/
theorem isLocalization_away_of_isAbsolutelyIntegrallyClosed {hST : S ≤ T}
    [IsAbsolutelyIntegrallyClosed S] (x : S) {y : K} (hy : y ∈ T) (hinv : (x : K) * y = 1)
    (hmin : ∀ {U : Subring K}, IsAbsolutelyIntegrallyClosed U → S ≤ U → y ∈ U → T ≤ U) :
    @IsLocalization.Away S _ x T _ (Subring.inclusion hST).toAlgebra := by
  let : Algebra S T := (Subring.inclusion hST).toAlgebra
  have hx_unit : IsUnit (S.subtype x) := isUnit_iff_exists_inv.mpr ⟨y, hinv⟩
  let φ : Localization.Away x →+* K := IsLocalization.Away.lift x hx_unit
  have hφ_alg : ∀ r : S, φ (algebraMap S (Localization.Away x) r) = r :=
    IsLocalization.Away.lift_eq x hx_unit
  have hφ_inv : φ (IsLocalization.Away.invSelf x) = y := by
    rw [eq_inv_of_mul_eq_one_right hinv, ← hφ_alg]
    exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one])
  have : IsAbsolutelyIntegrallyClosed (Localization.Away x) :=
    IsAbsolutelyIntegrallyClosed.of_isLocalization (Submonoid.powers x)
  have hclosed : IsAbsolutelyIntegrallyClosed φ.range :=
    IsAbsolutelyIntegrallyClosed.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hle : T ≤ φ.range :=
    hmin hclosed (fun r hr ↦ ⟨_, hφ_alg ⟨r, hr⟩⟩) ⟨IsLocalization.Away.invSelf x, hφ_inv⟩
  refine IsLocalization.Away.mk x (isUnit_iff_exists_inv.mpr ⟨⟨y, hy⟩, Subtype.ext hinv⟩)
    (fun z ↦ ?_) (fun a b hab ↦ ?_)
  · obtain ⟨u, hu⟩ : ∃ u : Localization.Away x, φ u = z := hle z.property
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj x u
    have hclear : (z : K) * (x : K) ^ n = r := by
      rw [← hu, ← hφ_alg x, ← map_pow, ← map_mul, hr, hφ_alg]
    exact ⟨n, r, Subtype.ext hclear⟩
  · exact ⟨0, by rw [Subring.inclusion_injective hST hab]⟩

/-- If `S` is an absolutely integrally closed subring of `K` and `b * (1 - t) = 1` for `b : S` and
`t : K`, then `S.integralClosureAdjoin t` is the localization of `S` away from `b`. -/
theorem isLocalization_away_integralClosureAdjoin
    [IsAbsolutelyIntegrallyClosed S] {t : K} (b : S) (hb : (b : K) * (1 - t) = 1) :
    @IsLocalization.Away S _ b (S.integralClosureAdjoin t) _
      (Subring.inclusion (S.le_integralClosureAdjoin t)).toAlgebra := by
  refine isLocalization_away_of_isAbsolutelyIntegrallyClosed
    (hST := S.le_integralClosureAdjoin t) b
    (sub_mem (one_mem _) (S.mem_integralClosureAdjoin t)) hb fun {U} _ hSU hmem ↦ ?_
  exact integralClosureAdjoin_le_iff.mpr ⟨hSU, by simpa using sub_mem (one_mem U) hmem⟩

/-- If `S` is an absolutely integrally closed subring of `K` and `b * (1 - t) = 1` for `b : S` and
`t : K` with `t ≠ 0`, then `S.integralClosureAdjoin t⁻¹` is the localization of `S` away from
`1 - b`. -/
theorem isLocalization_away_integralClosureAdjoin_inv
    [IsAbsolutelyIntegrallyClosed S] {t : K} (ht : t ≠ 0) (b : S) (hb : (b : K) * (1 - t) = 1) :
    @IsLocalization.Away S _ (1 - b) (S.integralClosureAdjoin t⁻¹) _
      (Subring.inclusion (S.le_integralClosureAdjoin t⁻¹)).toAlgebra :=
  isLocalization_away_integralClosureAdjoin (1 - b)
    (by push_cast; exact one_sub_mul_one_sub_inv_eq_one ht hb)

/-- For an algebraically closed field `K`, a subring `S ≤ K`, and `t : K` with `t ≠ 0`, the join
`S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹` is the localization of
`S.integralClosureAdjoin t` away from `t`. -/
theorem isLocalization_away_sup_integralClosureAdjoin_left [IsAlgClosed K] (S : Subring K) {t : K}
    (ht : t ≠ 0) :
    @IsLocalization.Away (S.integralClosureAdjoin t) _ ⟨t, S.mem_integralClosureAdjoin t⟩
      ↥(S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹) _
      (Subring.inclusion le_sup_left).toAlgebra := by
  refine isLocalization_away_of_isAbsolutelyIntegrallyClosed (hST := le_sup_left)
    ⟨t, S.mem_integralClosureAdjoin t⟩
    ((le_sup_right : S.integralClosureAdjoin t⁻¹ ≤
      S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹) (S.mem_integralClosureAdjoin t⁻¹))
    (mul_inv_cancel₀ ht) fun {U} _ hS₁U htinv ↦ ?_
  exact sup_le hS₁U (integralClosureAdjoin_le_iff.mpr
    ⟨(S.le_integralClosureAdjoin t).trans hS₁U, htinv⟩)

/-- For an algebraically closed field `K`, a subring `S ≤ K`, and `t : K` with `t ≠ 0`, the join
`S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹` is the localization of
`S.integralClosureAdjoin t⁻¹` away from `t⁻¹`. -/
theorem isLocalization_away_sup_integralClosureAdjoin_right [IsAlgClosed K] (S : Subring K) {t : K}
    (ht : t ≠ 0) :
    @IsLocalization.Away (S.integralClosureAdjoin t⁻¹) _ ⟨t⁻¹, S.mem_integralClosureAdjoin t⁻¹⟩
      ↥(S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹) _
      (Subring.inclusion le_sup_right).toAlgebra := by
  refine isLocalization_away_of_isAbsolutelyIntegrallyClosed (hST := le_sup_right)
    ⟨t⁻¹, S.mem_integralClosureAdjoin t⁻¹⟩
    ((le_sup_left : S.integralClosureAdjoin t ≤
      S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹) (S.mem_integralClosureAdjoin t))
    (inv_mul_cancel₀ ht) fun {U} _ hS₂U htmem ↦ ?_
  exact sup_le (integralClosureAdjoin_le_iff.mpr
    ⟨(S.le_integralClosureAdjoin t⁻¹).trans hS₂U, htmem⟩) hS₂U

/-- For an algebraically closed field `K`, a subring `S ≤ K`, and `t : K` with `t ≠ 0`, the join
`S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹` is absolutely integrally closed. -/
theorem isAbsolutelyIntegrallyClosed_sup_integralClosureAdjoin [IsAlgClosed K] (S : Subring K)
    {t : K} (ht : t ≠ 0) :
    IsAbsolutelyIntegrallyClosed ↥(S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹) := by
  let : Algebra (S.integralClosureAdjoin t)
      ↥(S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹) :=
    (Subring.inclusion le_sup_left).toAlgebra
  have : IsLocalization.Away (⟨t, S.mem_integralClosureAdjoin t⟩ : S.integralClosureAdjoin t)
      ↥(S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹) :=
    S.isLocalization_away_sup_integralClosureAdjoin_left ht
  exact IsAbsolutelyIntegrallyClosed.of_isLocalization
    (Submonoid.powers (⟨t, S.mem_integralClosureAdjoin t⟩ : S.integralClosureAdjoin t))

/-- If `S` is an absolutely integrally closed subring of `K` and `b * (1 - t) = 1` for `b : S` and
`t : K` with `t ≠ 0`, then `S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹` is the
localization of `S` away from `b * (1 - b)`. -/
theorem isLocalization_away_sup_integralClosureAdjoin
    [IsAbsolutelyIntegrallyClosed S] {t : K} (ht : t ≠ 0) (b : S) (hb : (b : K) * (1 - t) = 1) :
    @IsLocalization.Away S _ (b * (1 - b))
      ↥(S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹) _
      (Subring.inclusion ((S.le_integralClosureAdjoin t).trans le_sup_left)).toAlgebra := by
  have h1b : ((1 - b : S) : K) * (1 - t⁻¹) = 1 := by
    push_cast; exact one_sub_mul_one_sub_inv_eq_one ht hb
  have hmem : (1 - t) * (1 - t⁻¹) ∈ S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹ :=
    mul_mem
      ((le_sup_left : S.integralClosureAdjoin t ≤
        S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹)
        (sub_mem (one_mem _) (S.mem_integralClosureAdjoin t)))
      ((le_sup_right : S.integralClosureAdjoin t⁻¹ ≤
        S.integralClosureAdjoin t ⊔ S.integralClosureAdjoin t⁻¹)
        (sub_mem (one_mem _) (S.mem_integralClosureAdjoin t⁻¹)))
  have hinv : ((b * (1 - b) : S) : K) * ((1 - t) * (1 - t⁻¹)) = 1 := by
    rw [Subring.coe_mul]
    calc (b : K) * ((1 - b : S) : K) * ((1 - t) * (1 - t⁻¹))
        = ((b : K) * (1 - t)) * (((1 - b : S) : K) * (1 - t⁻¹)) := by ring
      _ = 1 := by rw [hb, h1b, mul_one]
  refine isLocalization_away_of_isAbsolutelyIntegrallyClosed
    (hST := (S.le_integralClosureAdjoin t).trans le_sup_left) (b * (1 - b)) hmem hinv
    fun {U} _ hSU hprod ↦ ?_
  have h1t : 1 - t ∈ U := by
    have heq : 1 - t = ((1 - b : S) : K) * ((1 - t) * (1 - t⁻¹)) := by
      calc 1 - t = (1 - t) * (((1 - b : S) : K) * (1 - t⁻¹)) := by rw [h1b, mul_one]
        _ = ((1 - b : S) : K) * ((1 - t) * (1 - t⁻¹)) := by ring
    rw [heq]
    exact U.mul_mem (hSU (1 - b).property) hprod
  have h1tinv : 1 - t⁻¹ ∈ U := by
    have heq : 1 - t⁻¹ = (b : K) * ((1 - t) * (1 - t⁻¹)) := by
      calc 1 - t⁻¹ = ((b : K) * (1 - t)) * (1 - t⁻¹) := by rw [hb, one_mul]
        _ = (b : K) * ((1 - t) * (1 - t⁻¹)) := by ring
    rw [heq]
    exact U.mul_mem (hSU b.property) hprod
  exact sup_le (integralClosureAdjoin_le_iff.mpr ⟨hSU, by simpa using U.sub_mem U.one_mem h1t⟩)
    (integralClosureAdjoin_le_iff.mpr ⟨hSU, by simpa using U.sub_mem U.one_mem h1tinv⟩)

/-- If `S ≤ T` are subrings of `K` and `T ≤ S.integralClosureAdjoin s ⊔ S.integralClosureAdjoin t`
for `s, t : T`, then every element of `T` is integral over `S[s, t]`. -/
theorem isIntegral_adjoin_pair_of_le_sup {hST : S ≤ T} (s t : T)
    (hT : T ≤ S.integralClosureAdjoin (s : K) ⊔ S.integralClosureAdjoin (t : K)) (x : T) :
    letI : Algebra S T := (Subring.inclusion hST).toAlgebra
    IsIntegral (Algebra.adjoin S ({s, t} : Set T)) x := by
  let : Algebra S T := (Subring.inclusion hST).toAlgebra
  let L : Subalgebra S T := Algebra.adjoin S ({s, t} : Set T)
  let : Algebra L K := ((T.subtype).comp L.val).toAlgebra
  have : IsScalarTower L T K := IsScalarTower.of_algebraMap_eq' rfl
  let N : Subalgebra L K := _root_.integralClosure L K
  have hS_le_N : S ≤ N.toSubring := fun b hb ↦ N.algebraMap_mem (algebraMap S L ⟨b, hb⟩)
  have hle_N : ∀ u : T, u ∈ L → S.integralClosureAdjoin (u : K) ≤ N.toSubring := fun u hu ↦ by
    have : IsIntegrallyClosedIn N.toSubring K :=
      inferInstanceAs (IsIntegrallyClosedIn (_root_.integralClosure L K) K)
    exact integralClosureAdjoin_le_iff.mpr ⟨hS_le_N, N.algebraMap_mem ⟨u, hu⟩⟩
  have hsup : S.integralClosureAdjoin (s : K) ⊔ S.integralClosureAdjoin (t : K) ≤ N.toSubring :=
    sup_le (hle_N s (Algebra.subset_adjoin (by simp))) (hle_N t (Algebra.subset_adjoin (by simp)))
  obtain ⟨p, hp, hpeval⟩ : IsIntegral L (T.subtype x) := hsup (hT x.property)
  refine ⟨p, hp, T.subtype_injective ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  exact hpeval

/-- If `S₁ ⊓ S₂ = S` for subrings `S ≤ S₁, S₂ ≤ T` of `K`, then any pair `(x, y) : S₁ × S₂`
whose components agree in `T` lifts to a common element of `S`. -/
theorem exists_inclusion_eq_and_inclusion_eq_of_inf_eq {S₁ S₂ : Subring K} (h₁ : S ≤ S₁)
    (h₂ : S ≤ S₂) (h₁T : S₁ ≤ T) (h₂T : S₂ ≤ T) (hinf : S₁ ⊓ S₂ = S) (x : S₁) (y : S₂)
    (hxy : Subring.inclusion h₁T x = Subring.inclusion h₂T y) :
    ∃ a : S, Subring.inclusion h₁ a = x ∧ Subring.inclusion h₂ a = y := by
  have hval : (x : K) = y := congrArg Subtype.val hxy
  have hx : (x : K) ∈ S := hinf.le ⟨x.property, hval ▸ y.property⟩
  exact ⟨⟨x, hx⟩, Subtype.ext rfl, Subtype.ext hval⟩

end Subring
