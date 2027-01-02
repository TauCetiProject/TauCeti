/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Monic irreducible polynomials of a fixed degree

The monic irreducible polynomials of a given degree over a semiring `R` form a set depending
only on `R` and the degree. When `R` is finite that set is finite, because a monic polynomial of
degree `d` is determined by its lower coefficients: `Polynomial.monicEquivDegreeLT` matches such
polynomials with `Polynomial.degreeLT`, which `Polynomial.degreeLTEquiv` identifies with the
finite function space `Fin d → R`.

The file also records irreducibility criteria for monic cubics and quartics over an integrally
closed domain: irreducibility over the fraction field reduces to the absence of roots, and of
monic quadratic factors, in the domain itself.

## Main definitions

* `Polynomial.monicIrreduciblesOfDegree`: the monic irreducible polynomials of degree `d`.
* `TauCeti.Polynomial.MonicIrreducible`: the type of monic irreducible polynomials.
* `TauCeti.Polynomial.monicIrreducibleX`, `TauCeti.Polynomial.monicIrreducibleXSubC`: the
  polynomials `X` and `X - C a` over a domain, as elements of this type.

## Main results

* `Polynomial.mem_monicIrreduciblesOfDegree_iff`: the defining membership condition.
* `Polynomial.finite_monicIrreduciblesOfDegree`: over a finite coefficient ring there are
  finitely many.
* `TauCeti.Polynomial.monicIrreducible_dvd_iff_eq`: a monic irreducible polynomial divides another
  one exactly when they are equal.
* `TauCeti.Polynomial.isCoprime_of_monicIrreducible_ne`: distinct monic irreducible polynomials over
  a field are coprime.
* `TauCeti.finite_monicIrreducible_natDegree_le`: over a finite semiring there are finitely many
  monic irreducibles of bounded degree.
* `TauCeti.ncard_setOf_monicIrreducible_natDegree_eq`: counting the monic irreducibles of degree
  `d` in the subtype of monic irreducibles gives `(monicIrreduciblesOfDegree R d).ncard`.
* `TauCeti.Polynomial.exists_finset_monic_irreducible_mem_of_natDegree_le`: over a finite
  coefficient ring, a finite set of monic irreducibles contains every monic irreducible of degree
  at most `n`.
* `Polynomial.monicIrreduciblesOfDegree_zero`: there are no monic irreducibles of degree zero.
* `Polynomial.ncard_monicIrreduciblesOfDegree_one`: over a domain the monic irreducibles of degree
  one are the `X - C a`, as many as the elements of the coefficient ring.
* `Polynomial.monicIrreduciblesOfDegree_sdiff_singleton_X`: the monic irreducibles other than `X`
  are those with nonzero constant term.
* `Polynomial.ncard_monicIrreduciblesOfDegree_sdiff_singleton_X_add`: over a finite domain,
  removing `X` lowers the count by one in degree one and leaves it unchanged otherwise.
* `Polynomial.monicIrreduciblesOfDegree_sdiff_singleton_X_of_ne_one`: in a degree `d ≠ 1`,
  excluding `X` changes nothing.
* `Polynomial.ncard_monicIrreduciblesOfDegree_one_sdiff_singleton_X`: over a finite domain with `q`
  elements there are `q - 1` monic irreducible polynomials of degree one other than `X`; over an
  infinite domain both sides of this `ncard` identity are `0` by convention.
* `Polynomial.ncard_monicIrreduciblesOfDegree_eq_zero_of_infinite`: over an infinite domain the
  monic irreducibles of each degree form an empty or infinite set, so their `ncard` is `0`.
* `Polynomial.ncard_monicIrreduciblesOfDegree_sdiff_singleton_X_eq_zero_of_infinite`: the same
  for the monic irreducibles other than `X`.
* `Polynomial.Monic.irreducible_map_of_natDegree_eq_three`: a monic cubic over an integrally
  closed domain with no root in it is irreducible over the fraction field.
* `Polynomial.Monic.irreducible_map_of_natDegree_eq_four`: a monic quartic over an integrally
  closed domain with no root and no monic quadratic factor is irreducible over the fraction field.
* `Polynomial.Monic.exists_monic_mul_eq_irreducible_map`: a monic polynomial of positive degree
  over an integrally closed domain has a monic factor, with monic cofactor, that is irreducible
  over the fraction field.
* `Polynomial.Monic.isPrimePow_map_fraction_map_iff`: a monic polynomial over an integrally
  closed domain is a prime power over the fraction field iff it is a positive power of a
  monic irreducible over the domain.
-/

public section

namespace Polynomial

section Semiring

variable (R : Type*) [Semiring R]

/-- The monic irreducible polynomials of degree `d` over `R`.

The set depends only on `R` and `d`, which is what lets a counting argument compare it with an
unrelated family without assuming a bound on either. -/
def monicIrreduciblesOfDegree (d : ℕ) : Set R[X] :=
  {g | g.Monic ∧ Irreducible g ∧ g.natDegree = d}

variable {R} in
/-- Membership in `monicIrreduciblesOfDegree` is the conjunction defining it. -/
@[simp]
theorem mem_monicIrreduciblesOfDegree_iff {d : ℕ} {g : R[X]} :
    g ∈ monicIrreduciblesOfDegree R d ↔ g.Monic ∧ Irreducible g ∧ g.natDegree = d :=
  Iff.rfl

/-- **Over a finite coefficient ring there are finitely many monic irreducibles of each
degree.** -/
theorem finite_monicIrreduciblesOfDegree [Finite R] (d : ℕ) :
    (monicIrreduciblesOfDegree R d).Finite :=
  (finite_setOf_monic_natDegree_eq R d).subset fun _ hg => ⟨hg.1, hg.2.2⟩

variable {R} in
/-- The monic irreducible polynomials of degree `n` other than `X` are those with nonzero constant
term: a monic irreducible polynomial divisible by `X` is `X`. -/
theorem monicIrreduciblesOfDegree_sdiff_singleton_X (n : ℕ) :
    monicIrreduciblesOfDegree R n \ {X} = {f ∈ monicIrreduciblesOfDegree R n | f.coeff 0 ≠ 0} := by
  ext f
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    mem_monicIrreduciblesOfDegree_iff]
  refine and_congr_right fun ⟨hm, hi, _⟩ ↦ ⟨fun hX h0 ↦ hX ?_, fun h0 hX ↦ h0 (by simp [hX])⟩
  nontriviality R
  exact eq_of_monic_of_associated hm monic_X
    ((hi.dvd_iff.mp (X_dvd_iff.mpr h0)).resolve_left not_isUnit_X)

variable {R} in
/-- Excluding `X` does not change the monic irreducible polynomials of a degree `d ≠ 1`, since
`X` has degree one. Over the zero ring `X` is a unit, not irreducible, so it lies in no such set. -/
@[simp]
theorem monicIrreduciblesOfDegree_sdiff_singleton_X_of_ne_one {d : ℕ} (hd : d ≠ 1) :
    monicIrreduciblesOfDegree R d \ {X} = monicIrreduciblesOfDegree R d :=
  Set.sdiff_singleton_eq_self fun h ↦ by
    obtain ⟨-, hi, hdeg⟩ := mem_monicIrreduciblesOfDegree_iff.mp h
    cases subsingleton_or_nontrivial R
    · exact hi.not_isUnit (isUnit_of_subsingleton X)
    · exact hd (hdeg.symm.trans natDegree_X)

end Semiring

section Domain

/-- There are no monic irreducible polynomials of degree zero: a monic polynomial of degree zero
is `1`, a unit. -/
@[simp]
theorem monicIrreduciblesOfDegree_zero (R : Type*) [Semiring R] :
    monicIrreduciblesOfDegree R 0 = ∅ := by
  ext g
  simp only [mem_monicIrreduciblesOfDegree_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hmon, hirr, hdeg⟩
  rw [eq_one_of_monic_natDegree_zero hmon hdeg] at hirr
  exact not_irreducible_one hirr

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over a domain, the monic irreducible polynomials of degree one are exactly the `X - C a`. -/
theorem monicIrreduciblesOfDegree_one :
    monicIrreduciblesOfDegree R 1 = Set.range fun a : R => X - C a := by
  ext g
  rw [mem_monicIrreduciblesOfDegree_iff, Set.mem_range]
  constructor
  · rintro ⟨hmon, -, hdeg⟩
    exact ⟨-g.coeff 0, by rw [C_neg, sub_neg_eq_add, ← hmon.eq_X_add_C hdeg]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨monic_X_sub_C a, irreducible_X_sub_C a, natDegree_X_sub_C a⟩

variable (R) in
/-- Over a domain there are as many monic irreducible polynomials of degree one as elements of
the coefficient ring. -/
@[simp] theorem ncard_monicIrreduciblesOfDegree_one :
    (monicIrreduciblesOfDegree R 1).ncard = Nat.card R := by
  rw [monicIrreduciblesOfDegree_one]
  exact Set.ncard_range_of_injective (sub_right_injective.comp C_injective)

/-- Over a finite domain, removing `X` lowers the number of monic irreducible polynomials of
degree `d` by one exactly when `d = 1`, since `X` is monic irreducible of degree `1`. -/
theorem ncard_monicIrreduciblesOfDegree_sdiff_singleton_X_add [Finite R] (d : ℕ) :
    (monicIrreduciblesOfDegree R d \ {X}).ncard + (if d = 1 then 1 else 0) =
      (monicIrreduciblesOfDegree R d).ncard := by
  split_ifs with hd
  · subst hd
    exact Set.ncard_sdiff_singleton_add_one
      (mem_monicIrreduciblesOfDegree_iff.mpr ⟨monic_X, irreducible_X, natDegree_X⟩)
      (finite_monicIrreduciblesOfDegree R 1)
  · rw [add_zero, monicIrreduciblesOfDegree_sdiff_singleton_X_of_ne_one hd]

variable (R) in
/-- Over a finite domain with `q` elements there are `q - 1` monic irreducible polynomials of
degree one other than `X`. The identity of `Set.ncard` also holds over an infinite domain, where
both sides are `0` by convention (`ncard` of an infinite set and `Nat.card R` are `0`). -/
@[simp] theorem ncard_monicIrreduciblesOfDegree_one_sdiff_singleton_X :
    (monicIrreduciblesOfDegree R 1 \ {X}).ncard = Nat.card R - 1 := by
  rw [Set.ncard_sdiff_singleton_of_mem
    (mem_monicIrreduciblesOfDegree_iff.mpr ⟨monic_X, irreducible_X, natDegree_X⟩),
    ncard_monicIrreduciblesOfDegree_one R]

/-- Over an infinite domain `R`, the set of monic irreducible polynomials of degree `d` is empty
or infinite, so its `ncard` is `0`. -/
@[simp] theorem ncard_monicIrreduciblesOfDegree_eq_zero_of_infinite [Infinite R] (d : ℕ) :
    (monicIrreduciblesOfDegree R d).ncard = 0 := by
  rcases (monicIrreduciblesOfDegree R d).eq_empty_or_nonempty with h | ⟨f, hf⟩
  · simp [h]
  obtain ⟨hm, hi, hd⟩ := mem_monicIrreduciblesOfDegree_iff.mp hf
  refine Set.Infinite.ncard fun hfin ↦ ?_
  -- The translates `f(X + a)` lie in the set, and their constant terms are the values `f(a)`.
  have hsub : Set.range f.eval ⊆ eval 0 '' monicIrreduciblesOfDegree R d := by
    rintro _ ⟨a, rfl⟩
    refine ⟨taylor a f, mem_monicIrreduciblesOfDegree_iff.mpr
      ⟨(leadingCoeff_taylor ..).trans hm,
        by simpa only [← coe_taylorEquiv, AlgEquiv.toLinearMap_apply] using
          (MulEquiv.irreducible_iff (f := taylorEquiv a)).mpr hi,
        (natDegree_taylor f a).trans hd⟩, by simp [taylor_eval]⟩
  -- A nonconstant polynomial has finite fibers, so the preimage `univ` of its range is finite.
  have := f.tendstoCofinite_of_natDegree_ne_zero (hm.natDegree_pos_of_not_isUnit hi.not_isUnit).ne'
  have hpre := Filter.TendstoCofinite.finite_preimage f.eval ((hfin.image _).subset hsub)
  rw [Set.preimage_range] at hpre
  exact Set.infinite_univ hpre

/-- Over an infinite domain `R`, the set of monic irreducible polynomials of degree `d` other than
`X` is empty or infinite, so its `ncard` is `0`. -/
@[simp] theorem ncard_monicIrreduciblesOfDegree_sdiff_singleton_X_eq_zero_of_infinite [Infinite R]
    (d : ℕ) : (monicIrreduciblesOfDegree R d \ {X}).ncard = 0 := by
  simpa using Set.ncard_sdiff_singleton_le (monicIrreduciblesOfDegree R d) X

end Domain

end Polynomial

namespace TauCeti

/-- There are finitely many monic irreducibles of bounded degree over a finite semiring. -/
theorem finite_monicIrreducible_natDegree_le (R : Type*) [Semiring R] [Finite R] (m : ℕ) :
    {p : {p : Polynomial R // p.Monic ∧ Irreducible p} |
      (p : Polynomial R).natDegree ≤ m}.Finite := by
  apply (Set.finite_Iic m).preimage'
  intro d _
  exact ((Polynomial.finite_setOf_monic_natDegree_eq R d).preimage
    Subtype.val_injective.injOn).subset fun p hp ↦ ⟨p.property.1, hp⟩

/-- The monic irreducibles of degree `d`, taken in the subtype of monic irreducibles, are as many
as the elements of `Polynomial.monicIrreduciblesOfDegree R d`. -/
theorem ncard_setOf_monicIrreducible_natDegree_eq (R : Type*) [Semiring R] (d : ℕ) :
    {p : {p : Polynomial R // p.Monic ∧ Irreducible p} |
      (p : Polynomial R).natDegree = d}.ncard =
      (Polynomial.monicIrreduciblesOfDegree R d).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
    Polynomial.mem_monicIrreduciblesOfDegree_iff]
  tauto

end TauCeti

namespace TauCeti.Polynomial

open _root_.Polynomial

/-- Monic irreducible polynomials over a semiring. -/
abbrev MonicIrreducible (R : Type*) [Semiring R] := {q : R[X] // q.Monic ∧ Irreducible q}

/-- A monic irreducible polynomial divides another one exactly when they are equal. -/
theorem monicIrreducible_dvd_iff_eq {R : Type*} [Semiring R] {p q : MonicIrreducible R} :
    p.val ∣ q.val ↔ p = q :=
  ⟨fun h ↦ Subtype.ext <| eq_of_monic_of_associated p.property.1 q.property.1 <|
    p.property.2.associated_of_dvd q.property.2 h, fun h ↦ h ▸ dvd_rfl⟩

/-- Distinct monic irreducible polynomials over a field are coprime. -/
theorem isCoprime_of_monicIrreducible_ne {K : Type*} [Field K] {p q : MonicIrreducible K}
    (h : p ≠ q) : IsCoprime p.val q.val :=
  p.property.2.coprime_iff_not_dvd.2 (mt monicIrreducible_dvd_iff_eq.1 h)

section Domain

variable (R : Type*) [CommRing R] [IsDomain R]

/-- The polynomial `X` over a domain, as a monic irreducible polynomial. -/
noncomputable def monicIrreducibleX : MonicIrreducible R :=
  ⟨X, monic_X, irreducible_X⟩

/-- The polynomial underlying `monicIrreducibleX R` is `X`. -/
@[simp]
theorem val_monicIrreducibleX : (monicIrreducibleX R).val = X :=
  (rfl)

variable {R}

/-- The polynomial `X - C a` over a domain, as a monic irreducible polynomial. -/
noncomputable def monicIrreducibleXSubC (a : R) : MonicIrreducible R :=
  ⟨X - C a, monic_X_sub_C a, irreducible_X_sub_C a⟩

/-- The polynomial underlying `monicIrreducibleXSubC a` is `X - C a`. -/
@[simp]
theorem val_monicIrreducibleXSubC (a : R) : (monicIrreducibleXSubC a).val = X - C a :=
  (rfl)

/-- At `a = 0` the monic irreducible polynomial `X - C a` is `X`. -/
@[simp]
theorem monicIrreducibleXSubC_zero : monicIrreducibleXSubC (0 : R) = monicIrreducibleX R :=
  Subtype.ext <| by simp

/-- The monic irreducible polynomials `X - C a` are distinct for distinct `a`. -/
theorem monicIrreducibleXSubC_injective :
    Function.Injective (monicIrreducibleXSubC : R → MonicIrreducible R) := fun a b h ↦ by
  simpa using congrArg Subtype.val h

end Domain

variable (R : Type*) [Semiring R]

/-- The degree-`d` stratum of monic irreducibles is equivalent to the subtype of
`Polynomial.monicIrreduciblesOfDegree R d`. -/
def monicIrreducibleDegreeEquiv (d : ℕ) :
    {q : MonicIrreducible R // q.val.natDegree = d} ≃ monicIrreduciblesOfDegree R d :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun q : R[X] ↦ q.Monic ∧ Irreducible q)
    (fun q ↦ q.natDegree = d)).trans (Equiv.subtypeEquivRight fun q ↦ by
      rw [mem_monicIrreduciblesOfDegree_iff, and_assoc])

/-- The degree-stratum equivalence preserves the underlying polynomial. -/
@[simp]
theorem monicIrreducibleDegreeEquiv_apply {d : ℕ}
    (q : {q : MonicIrreducible R // q.val.natDegree = d}) :
    (monicIrreducibleDegreeEquiv R d q).val = q.val.val := by
  simp [monicIrreducibleDegreeEquiv]

/-- The inverse degree-stratum equivalence retains the monic irreducible polynomial. -/
@[simp]
theorem monicIrreducibleDegreeEquiv_symm_apply {d : ℕ} (q : monicIrreduciblesOfDegree R d) :
    ((monicIrreducibleDegreeEquiv R d).symm q).val =
      ⟨q.val, (mem_monicIrreduciblesOfDegree_iff.mp q.property).1,
        (mem_monicIrreduciblesOfDegree_iff.mp q.property).2.1⟩ := by
  apply Subtype.ext
  simp [monicIrreducibleDegreeEquiv]

/-- Over a finite semiring, some finite set of monic irreducible polynomials contains every monic
irreducible polynomial of degree at most `n`. -/
theorem exists_finset_monic_irreducible_mem_of_natDegree_le [Finite R] (n : ℕ) :
    ∃ S : Finset R[X], (∀ P ∈ S, P.Monic ∧ Irreducible P) ∧
      ∀ P : R[X], P.Monic → Irreducible P → P.natDegree ≤ n → P ∈ S := by
  classical
  refine ⟨(Finset.range (n + 1)).biUnion fun e ↦ (finite_monicIrreduciblesOfDegree R e).toFinset,
    fun P hP ↦ ?_, fun P hPm hPirr hPn ↦ ?_⟩
  · obtain ⟨e, -, hPe⟩ := Finset.mem_biUnion.1 hP
    obtain ⟨hPm, hPirr, -⟩ :=
      mem_monicIrreduciblesOfDegree_iff.1 ((Set.Finite.mem_toFinset _).1 hPe)
    exact ⟨hPm, hPirr⟩
  · exact Finset.mem_biUnion.2 ⟨P.natDegree, Finset.mem_range.2 (by omega),
      (Set.Finite.mem_toFinset _).2 (mem_monicIrreduciblesOfDegree_iff.2 ⟨hPm, hPirr, rfl⟩)⟩

end TauCeti.Polynomial

namespace Polynomial.Monic

variable {R K : Type*} [CommRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
  [IsFractionRing R K] {g : R[X]}

/-- A monic cubic over an integrally closed domain `R` with no root in `R` is irreducible over
the fraction field `K` of `R`. -/
theorem irreducible_map_of_natDegree_eq_three (hg : g.Monic) (hdeg : g.natDegree = 3)
    (hroot : ∀ m : R, g.eval m ≠ 0) : Irreducible (g.map (algebraMap R K)) := by
  refine irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_map_eq_of_injective (IsFractionRing.injective R K), hdeg]; decide)
    fun x hx => ?_
  -- A root in `K` of the monic `g` is integral over `R`, hence lies in `R`.
  obtain ⟨m, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := K)).mp
    ⟨g, hg, by rwa [← eval_map]⟩
  exact hroot m ((isRoot_map_iff (IsFractionRing.injective R K)).mp hx)

/-- A monic quartic over an integrally closed domain `R` with no root in `R` and no monic
quadratic factor over `R` is irreducible over the fraction field `K` of `R`. -/
theorem irreducible_map_of_natDegree_eq_four (hg : g.Monic) (hdeg : g.natDegree = 4)
    (hroot : ∀ m : R, g.eval m ≠ 0) (hquad : ∀ a b : R, ¬ X ^ 2 + C a * X + C b ∣ g) :
    Irreducible (g.map (algebraMap R K)) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) (IsFractionRing.injective R K)
  rw [← hg.irreducible_iff_irreducible_map_fraction_map]
  exact hg.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd (by rw [hdeg]; decide)
    hroot hquad

variable (K) in
/-- A monic polynomial of positive degree over an integrally closed domain `R` has a monic factor
over `R` that is irreducible over the fraction field `K`, with monic cofactor. -/
theorem exists_monic_mul_eq_irreducible_map {f : R[X]} (hf : f.Monic) (hdeg : f.natDegree ≠ 0) :
    ∃ g q : R[X], g.Monic ∧ q.Monic ∧ g * q = f ∧ Irreducible (g.map (algebraMap R K)) := by
  have hinj := IsFractionRing.injective R K
  have hu : ¬IsUnit (f.map (algebraMap R K)) := fun h ↦
    hdeg <| by rw [← hf.natDegree_map (algebraMap R K), natDegree_eq_zero_of_isUnit h]
  obtain ⟨G, hGm, hGirr, hGdvd⟩ := exists_monic_irreducible_factor _ hu
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hf hGdvd
  rw [hGm.leadingCoeff, C_1, mul_one] at hg
  have hgm : g.Monic :=
    hinj <| by rw [← leadingCoeff_map_of_injective hinj, hg, hGm.leadingCoeff, map_one]
  obtain ⟨q, rfl⟩ := hf.dvd_of_fraction_map_dvd_fraction_map hgm (hg ▸ hGdvd)
  exact ⟨g, q, hgm, hgm.of_mul_monic_left hf, rfl, hg ▸ hGirr⟩

/-- A monic polynomial over an integrally closed domain is a prime power over the fraction
field exactly when it is a positive power of a monic irreducible over the domain. -/
theorem isPrimePow_map_fraction_map_iff {R : Type*} [CommRing R] [IsIntegrallyClosed R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] {P : R[X]} (hP : P.Monic) :
    IsPrimePow (P.map (algebraMap R K)) ↔
      ∃ (g : R[X]) (n : ℕ), g.Monic ∧ Irreducible g ∧ 0 < n ∧ g ^ n = P := by
  constructor
  · intro h
    have hdeg : P.natDegree ≠ 0 := fun h₀ =>
      h.ne_one (by rw [eq_one_of_monic_natDegree_zero hP h₀, Polynomial.map_one])
    obtain ⟨g, q, hgm, -, hgq, hgi⟩ := hP.exists_monic_mul_eq_irreducible_map K hdeg
    obtain ⟨f, n, hf, hn, he⟩ := h
    have hdvd : g.map (algebraMap R K) ∣ f ^ n := by
      rw [he, ← hgq, Polynomial.map_mul]
      exact dvd_mul_right _ _
    have hassoc := hgi.associated_of_dvd hf.irreducible (hgi.prime.dvd_of_dvd_pow hdvd)
    refine ⟨g, n, hgm, hgm.irreducible_iff_irreducible_map_fraction_map.mpr hgi,
      hn, map_injective _ (IsFractionRing.injective R K) ?_⟩
    rw [Polynomial.map_pow]
    apply eq_of_monic_of_associated ((hgm.map _).pow n) (hP.map _)
    rw [← he]
    exact hassoc.pow_pow
  · rintro ⟨g, n, hg, hi, hn, rfl⟩
    rw [Polynomial.map_pow]
    exact ⟨_, n, irreducible_iff_prime.mp
      (hg.irreducible_iff_irreducible_map_fraction_map.mp hi), hn, rfl⟩

end Polynomial.Monic

end
