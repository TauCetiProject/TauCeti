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
public import TauCeti.Algebra.CharP.Frobenius.Fixed

import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Subring.Basic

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
* `TauCeti.not_isAbsolutelyIntegrallyClosed_rat`: `ℚ` is not absolutely integrally closed, as
  `X ^ 2 - 2` has no rational root.
* `TauCeti.IsAbsolutelyIntegrallyClosed.exists_isRoot_of_eval₂_eq_zero`: over an absolutely
  integrally closed ring `A`, if a monic polynomial `p : A[X]` satisfies `p.eval₂ f x = 0` along a
  ring homomorphism `f : A →+* B` into an integral domain `B`, then `p` has a root `a : A` with
  `f a = x`.
* `Subring.exists_notMem_and_inv_notMem_of_isAbsolutelyIntegrallyClosed`: splitting dichotomy for a
  non-valuation absolutely integrally closed subring `S ≤ K` and an ideal `I` of `S`.

## References

* B. Bhatt, A. Mathew, *The arc-topology*, Forum Math. Pi 9 (2021), Definition 3.26.
* The Stacks Project, *More on Algebra*, the section on absolutely integrally closed rings.

## Provenance

`Subring.exists_notMem_and_inv_notMem_of_isAbsolutelyIntegrallyClosed` is adapted from
`New.Variety.IsAbsIntegrallyClosed.exists_notMem_and_inv_notMem` in
`src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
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

/-- **Splitting dichotomy for an absolutely integrally closed subring.** If `S` is an absolutely
integrally closed subring of a field `K` that is not a valuation ring (`¬∀ x : K, x ∈ S ∨ x⁻¹ ∈ S`)
and `I` is an ideal of `S`, then there exists `t : K` with `t ∉ S` and `t⁻¹ ∉ S` such that either
`S` is local, or some `b : S` satisfies `(b : K) * (1 - t) = 1` and either `b * (b - 1) ∈ I` or
every `r ∈ I` admits `ε : S` with `ε + r * ε ^ 2 = 1`. -/
theorem exists_notMem_and_inv_notMem_of_isAbsolutelyIntegrallyClosed {K : Type*} [Field K]
    (S : Subring K) [hS : TauCeti.IsAbsolutelyIntegrallyClosed S] (I : Ideal S)
    (hnot : ¬∀ x : K, x ∈ S ∨ x⁻¹ ∈ S) :
    ∃ t : K, t ∉ S ∧ t⁻¹ ∉ S ∧
      ((∃ b : S, (b : K) * (1 - t) = 1 ∧
          (b * (b - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1)) ∨
        IsLocalRing S) := by
  by_contra hnone
  have hunit : ∀ b : S, (b * (b - 1) ∈ I ∨ ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1) →
      IsUnit b ∨ IsUnit (1 - b) := fun b hb ↦ by
    by_contra h
    push Not at h
    obtain ⟨t, ht, ht_inv, hmul⟩ := Subring.exists_notMem_and_inv_notMem_of_not_isUnit b h.1 h.2
    exact hnone ⟨t, ht, ht_inv, Or.inl ⟨b, hmul, hb⟩⟩
  have hsolve : ∀ r ∈ I, ∃ ε : S, ε + r * ε ^ 2 = 1 := fun r hr ↦ by
    nontriviality S
    let p : Polynomial S := Polynomial.X ^ 2 - Polynomial.X - Polynomial.C r
    have hp_monic : p.Monic := by dsimp only [p]; monicity!
    have hp_deg : 0 < p.natDegree := by
      have : p.natDegree = 2 := by dsimp only [p]; compute_degree!
      omega
    obtain ⟨ρ, hρ⟩ := hS.exists_root p hp_monic hp_deg
    have hprod : ρ * (ρ - 1) = r := by
      have h0 : ρ ^ 2 - ρ - r = 0 := by simpa [p, Polynomial.IsRoot] using hρ
      linear_combination h0
    obtain hu | hu := hunit ρ (Or.inl (by rwa [hprod]))
    · obtain ⟨ε, hε⟩ := hu.exists_right_inv
      exact ⟨ε, by linear_combination (ρ * ε - ε + 1) * hε - ε ^ 2 * hprod⟩
    · obtain ⟨ε, hε⟩ := hu.exists_right_inv
      exact ⟨ε, by linear_combination (1 - ρ * ε) * hε - ε ^ 2 * hprod⟩
  have hlocal : IsLocalRing S :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ hunit a (Or.inr hsolve)
  push Not at hnot
  obtain ⟨t, ht, ht_inv⟩ := hnot
  exact hnone ⟨t, ht, ht_inv, Or.inr hlocal⟩

end Subring
