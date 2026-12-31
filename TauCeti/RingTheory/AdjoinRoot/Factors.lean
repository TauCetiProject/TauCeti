/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.ChineseRemainder
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
public import TauCeti.RingTheory.Polynomial.Factors

import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.ENat.BigOperators
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.GroupTheory.QuotientGroup.UnitsModPow
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.Card
import TauCeti.RingTheory.Ideal.Quotient.Totient
import TauCeti.RingTheory.NormTrace.Pi
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.UniqueFactorizationDomain.SubsetProduct

/-!
# The field factors of `K[X] ⧸ (f)` and its square classes

For `f` a nonzero squarefree polynomial over a field `K`, the Chinese Remainder Theorem identifies
`K[X] ⧸ (f)` with the product of the fields `K[X] ⧸ (p)` over the distinct monic irreducible
factors `p` of `f` (`Polynomial.Factors f`). This file records that decomposition, the
projections onto the factors, and the induced decomposition of the group of `n`-th power classes
of units — the group underlying the `2`-Selmer group of an étale algebra. For any nonzero `f`,
`K[X] ⧸ (f)` is the product of the local rings `K[X] ⧸ (p ^ e)`, `e` the multiplicity of `p` in `f`.

Throughout, the group of `n`-th power classes of units of a commutative monoid `α` is spelled
as the quotient `αˣ ⧸ (powMonoidHom n).range`, matching
`Mathlib.RingTheory.DedekindDomain.SelmerGroup` and Mathlib's abbreviation `Units.ModPow`; the
transport of that quotient along an equivalence is in
`TauCeti.GroupTheory.QuotientGroup.PowMonoidHom`, and its compatibility with products is Mathlib's
`Units.ModPow.piEquiv`.

## Main definitions

* `AdjoinRoot.equivPiFactors`: `K[X] ⧸ (f) ≃ₐ[K] Π p, K[X] ⧸ (p)`.
* `AdjoinRoot.equivPiPrimePowers`: for `f` nonzero, not necessarily squarefree,
  `K[X] ⧸ (f) ≃ₐ[K] Π p, K[X] ⧸ (p ^ e)`, with `e` the multiplicity of `p` in `f`.
* `AdjoinRoot.projFactor`: the projection onto the factor `K[X] ⧸ (p)`, as a `K`-algebra map.
* `AdjoinRoot.modPowEquivPiFactors`: the `n`-th power classes of units of `K[X] ⧸ (f)` are the
  product of those of its field factors.

## Main results

* `AdjoinRoot.isSeparable_of_separable`: each field factor is a separable extension of `K` when
  `f` is separable — the hypothesis `IsIntegralClosure.isDedekindDomain` needs.
* `AdjoinRoot.isLocalRing_pow`: for `g` irreducible and `e ≠ 0`, `K[X] ⧸ (g ^ e)` is a local ring.
  `AdjoinRoot.isLocalRing_pow_multiplicity` is the case of the factors of `equivPiPrimePowers`.
* `AdjoinRoot.norm_eq_prod_norm_projFactor`: the norm of `K[X] ⧸ (f)` over `K` is the product of
  the norms of the field factors.
* `AdjoinRoot.modPow_mk_eq_one_iff_forall_factors`: a class of units is trivial exactly when all
  its components at the field factors are.
* `AdjoinRoot.exists_forall_mk_eq_primeFactors`: residues at the prime factors of a polynomial
  come from one polynomial.
* `AdjoinRoot.ncard_degree_lt_forall_mk_mem`: the polynomials of degree less than `deg f` with
  prescribed sets of classes at the field factors are counted by the product of the set sizes.
* `Polynomial.ncard_degree_lt_isCoprime` counts residues coprime to a squarefree `f` by the product
  `∏ (q ^ deg g - 1)` over its monic irreducible factors `g`, where `q = Nat.card K`.

## Motivation

The `2`-descent map of the weak Mordell–Weil theorem lands in the square classes of `K[X] ⧸ (f)`
for `f` the Weierstrass cubic, and is controlled one field factor at a time;
`modPowEquivPiFactors` and `modPow_mk_eq_one_iff_forall_factors` are what let a statement about the
classes be checked componentwise. Nothing here mentions a curve. The rings `K[X] ⧸ (p ^ e)` handle
repeated factors, for example in the Frobenius-fixed subalgebra of Berlekamp's algorithm.

## Provenance

The declarations on `f.Factors` are adapted, with the author's proofs, from Michael Stoll's project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, at commit `66889eada51a`),
`EllipticCurves/Mathlib/Basic.lean`, section `EtaleDecomposition`. The source abbreviates the
group of `n`-th power classes as `Units.modPow`; here it is the quotient directly. The source is
written against Lean `v4.32.0`; this is a forward port. `norm_eq_prod_norm_projFactor` is the
source's lemma of that name at its later revision `3bfe124`.
`exists_forall_mk_eq_primeFactors` follows from `Polynomial.exists_forall_map_dvd_sub_primeFactors`.

The coprime residue count `Polynomial.ncard_degree_lt_isCoprime` is adapted from B. Braams,
`lean-POLY`, `POLY/FactorizationAlgorithms/CantorZassenhaus.lean`.
-/

public section

open Polynomial

/-! ### The field factors of `K[X] ⧸ (f)` -/

namespace AdjoinRoot

variable {K : Type*} [Field K] {f : K[X]}

instance instFactIrreducible (p : f.Factors) : Fact (Irreducible (p : K[X])) := ⟨p.irreducible⟩

instance instFiniteDimensional (p : f.Factors) : FiniteDimensional K (AdjoinRoot (p : K[X])) :=
  (powerBasis p.irreducible.ne_zero).finite

/-- For an irreducible polynomial `g` over a field and `e ≠ 0`, the quotient `K[X] ⧸ (g ^ e)` is a
local ring. -/
theorem isLocalRing_pow {g : K[X]} (hg : Irreducible g) {e : ℕ} (he : e ≠ 0) :
    IsLocalRing (AdjoinRoot (g ^ e)) := by
  have : (Ideal.span {g}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hg
  have := Ideal.isLocalRing_quotient_pow (Ideal.span {g}) he
  exact (powQuotEquiv g e).symm.toRingEquiv.isLocalRing

lemma minpoly_root_factor (p : f.Factors) : minpoly K (root (p : K[X])) = (p : K[X]) := by
  simpa using AdjoinRoot.minpoly_powerBasis_gen_of_monic p.monic

open IntermediateField in
/-- If `f` is separable, then each field factor of `K[X] ⧸ (f)` is a separable extension of `K`.
This is what `IsIntegralClosure.isDedekindDomain` needs. -/
lemma isSeparable_of_separable (hf : f.Separable) (p : f.Factors) :
    Algebra.IsSeparable K (AdjoinRoot (p : K[X])) := by
  have hsep : IsSeparable K (root (p : K[X])) := by
    rw [IsSeparable, minpoly_root_factor p]
    exact p.separable hf
  have htop : K⟮root (p : K[X])⟯ = ⊤ :=
    adjoin_eq_top_of_algebra (F := K) (S := {root (p : K[X])}) adjoinRoot_eq_top
  have h := (isSeparable_adjoin_simple_iff_isSeparable K (AdjoinRoot (p : K[X]))).2 hsep
  rw [htop] at h
  exact (isSeparable_top (F := K) (E := AdjoinRoot (p : K[X]))).mp h

/-- **Chinese Remainder Theorem** for `AdjoinRoot`: for `f` nonzero and squarefree,
`K[X] ⧸ (f)` is the product of the fields `K[X] ⧸ (p)` over the monic irreducible factors `p`
of `f`. -/
noncomputable def equivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) :
    AdjoinRoot f ≃ₐ[K] ((p : f.Factors) → AdjoinRoot (p : K[X])) :=
  letI : Fintype f.Factors := @Fintype.ofFinite _ (Factors.finite hf)
  equivPiOfPairwiseCoprime (fun _ _ h ↦ Factors.isCoprime h) (Factors.associated_prod hsq).symm

@[simp]
lemma equivPiFactors_mk (hf : f ≠ 0) (hsq : Squarefree f) (q : K[X]) (p : f.Factors) :
    equivPiFactors hf hsq (mk f q) p = mk (p : K[X]) q := by
  let : Fintype f.Factors := @Fintype.ofFinite _ (Factors.finite hf)
  exact equivPiOfPairwiseCoprime_mk (fun _ _ h ↦ Factors.isCoprime h)
    (Factors.associated_prod hsq).symm q p

open UniqueFactorizationMonoid in
/-- **Chinese Remainder Theorem** for `AdjoinRoot`: for `f` nonzero, `K[X] ⧸ (f)` is the product
of the rings `K[X] ⧸ (p ^ e)` over the monic irreducible factors `p` of `f`, where `e` is the
multiplicity of `p` in `f`. -/
noncomputable def equivPiPrimePowers [DecidableEq K] (hf : f ≠ 0) :
    AdjoinRoot f ≃ₐ[K]
      ((p : primeFactors f) → AdjoinRoot ((p : K[X]) ^ multiplicity (p : K[X]) f)) :=
  equivPiOfPairwiseCoprime (TauCeti.pairwise_isCoprime_pow_primeFactors f (multiplicity · f))
    ((TauCeti.associated_prod_primeFactors_pow_multiplicity hf).symm.trans
      (.of_eq ((primeFactors f).prod_coe_sort fun p ↦ p ^ multiplicity p f).symm))

/-- `equivPiPrimePowers` reduces a polynomial modulo each prime power. -/
@[simp]
theorem equivPiPrimePowers_mk [DecidableEq K] (hf : f ≠ 0) (q : K[X])
    (p : UniqueFactorizationMonoid.primeFactors f) :
    equivPiPrimePowers hf (mk f q) p = mk ((p : K[X]) ^ multiplicity (p : K[X]) f) q :=
  equivPiOfPairwiseCoprime_mk _ _ q p

open UniqueFactorizationMonoid in
/-- For a monic irreducible factor `p` of `f`, with multiplicity `e` in `f`, the factor
`K[X] ⧸ (p ^ e)` of `equivPiPrimePowers` is a local ring. -/
theorem isLocalRing_pow_multiplicity [DecidableEq K] {p : K[X]} (hp : p ∈ primeFactors f) :
    IsLocalRing (AdjoinRoot (p ^ multiplicity p f)) :=
  isLocalRing_pow (irreducible_of_mem_primeFactors hp)
    ((multiplicity_ne_zero (finiteMultiplicity_of_mem_primeFactors hp)).mpr
      (dvd_of_mem_primeFactors hp))

/-- **Counting residues by their components.** For `f` squarefree and a set `s p` of classes in
each field factor `K[X] ⧸ (p)`, the polynomials `a` of degree less than `deg f` whose class modulo
every monic irreducible factor `p` lies in `s p` are as many as the product of the sizes of the
`s p`. Here an infinite set has `ncard` zero. -/
theorem ncard_degree_lt_forall_mk_mem [Fintype f.Factors] (hsq : Squarefree f)
    (s : ∀ p : f.Factors, Set (AdjoinRoot (p : K[X]))) :
    {a : K[X] | a.degree < f.natDegree ∧ ∀ p : f.Factors, mk (p : K[X]) a ∈ s p}.ncard =
      ∏ p, (s p).ncard := by
  have hf := hsq.ne_zero
  -- Reduction modulo `f`, followed by the Chinese remainder map, is a bijection from the
  -- polynomials of degree `< deg f` onto the product of the field factors.
  have hbij : Set.BijOn (fun (a : K[X]) (p : f.Factors) ↦ mk (p : K[X]) a)
      {a | a.degree < f.natDegree} Set.univ := by
    rw [← degree_eq_natDegree hf]
    exact ((equivPiFactors hf hsq).bijective.bijOn_univ.comp
      (bijOn_mk_degree_lt (leadingCoeff_ne_zero.mpr hf).isUnit)).congr
      fun a _ ↦ funext (equivPiFactors_mk hf hsq a)
  have hset : {a : K[X] | a.degree < f.natDegree ∧ ∀ p : f.Factors, mk (p : K[X]) a ∈ s p} =
      {a : K[X] | a.degree < f.natDegree} ∩
        (fun (a : K[X]) (p : f.Factors) ↦ mk (p : K[X]) a) ⁻¹' Set.univ.pi s := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi]
  rw [hset, (hbij.subset_right (Set.subset_univ _)).ncard_eq]
  simp only [Set.ncard_def, Set.encard_pi_eq_prod_encard, ENat.toNat_prod]

/-- The projection of `K[X] ⧸ (f)` onto the field factor `K[X] ⧸ (p)`, as a `K`-algebra map. -/
noncomputable def projFactor (hf : f ≠ 0) (hsq : Squarefree f) (p : f.Factors) :
    AdjoinRoot f →ₐ[K] AdjoinRoot (p : K[X]) :=
  (Pi.evalAlgHom K _ p).comp (equivPiFactors hf hsq).toAlgHom

@[simp]
lemma projFactor_mk (hf : f ≠ 0) (hsq : Squarefree f) (q : K[X]) (p : f.Factors) :
    projFactor hf hsq p (mk f q) = mk (p : K[X]) q :=
  equivPiFactors_mk hf hsq q p

/-- The norm of an element of `K[X] ⧸ (f)` is the product of the norms of its components in the
field factors. -/
theorem norm_eq_prod_norm_projFactor [Fintype f.Factors] (hf : f ≠ 0) (hsq : Squarefree f)
    (a : AdjoinRoot f) :
    Algebra.norm K a = ∏ p : f.Factors, Algebra.norm K (projFactor hf hsq p a) := by
  rw [← Algebra.norm_eq_of_algEquiv (equivPiFactors hf hsq) a, TauCeti.Algebra.norm_pi]
  rfl

/-! ### Square classes, and `n`-th power classes, of the factors -/

/-- The `n`-th power classes of units of `K[X] ⧸ (f)` are the product of those of its
field factors. -/
noncomputable def modPowEquivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) :
    (AdjoinRoot f)ˣ ⧸ (powMonoidHom n : (AdjoinRoot f)ˣ →* _).range ≃*
      ((p : f.Factors) → (AdjoinRoot (p : K[X]))ˣ ⧸
        (powMonoidHom n : (AdjoinRoot (p : K[X]))ˣ →* _).range) :=
  (QuotientGroup.congrRangePowMonoidHom (Units.mapEquiv (equivPiFactors hf hsq).toMulEquiv) n).trans
    (Units.ModPow.piEquiv (fun p : f.Factors ↦ AdjoinRoot (p : K[X])) n)

/-- On the class of a unit, `modPowEquivPiFactors` is componentwise projection to the factors. -/
@[simp]
lemma modPowEquivPiFactors_mk (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ)
    (u : (AdjoinRoot f)ˣ) (p : f.Factors) :
    modPowEquivPiFactors hf hsq n (QuotientGroup.mk u) p =
      QuotientGroup.mk (Units.map (projFactor hf hsq p).toRingHom.toMonoidHom u) := by
  simp only [modPowEquivPiFactors, MulEquiv.trans_apply, QuotientGroup.congrRangePowMonoidHom_mk,
    Units.ModPow.piEquiv_mk]
  exact congrArg QuotientGroup.mk (Units.ext rfl)

/-- On the class of a unit, `modPowEquivPiFactors` is componentwise projection to the factors
(`IsUnit.unit` version of `modPowEquivPiFactors_mk`). -/
lemma modPowEquivPiFactors_unit (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) {a : AdjoinRoot f}
    (ha : IsUnit a) (p : f.Factors) :
    modPowEquivPiFactors hf hsq n (QuotientGroup.mk ha.unit) p =
      QuotientGroup.mk (ha.map (projFactor hf hsq p)).unit := by
  rw [modPowEquivPiFactors_mk]
  exact congrArg QuotientGroup.mk (Units.ext rfl)

/-- The class of a unit of `K[X] ⧸ (f)` is trivial exactly when its components at all field
factors are trivial. -/
lemma modPow_mk_eq_one_iff_forall_factors (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ)
    (u : (AdjoinRoot f)ˣ) :
    (QuotientGroup.mk u : (AdjoinRoot f)ˣ ⧸ (powMonoidHom n : (AdjoinRoot f)ˣ →* _).range) = 1 ↔
      ∀ p : f.Factors,
        (QuotientGroup.mk (Units.map (projFactor hf hsq p).toRingHom.toMonoidHom u) :
          (AdjoinRoot (p : K[X]))ˣ ⧸
            (powMonoidHom n : (AdjoinRoot (p : K[X]))ˣ →* _).range) = 1 := by
  rw [← map_eq_one_iff (modPowEquivPiFactors hf hsq n) (modPowEquivPiFactors hf hsq n).injective,
    funext_iff]
  exact forall_congr' fun p ↦ by rw [modPowEquivPiFactors_mk, Pi.one_apply]

/-- **The Chinese remainder theorem at the prime factors.** Values in the fields `K[X] ⧸ (q)` at
the prime factors `q` of `P` are the residues of one polynomial over `K`. -/
theorem exists_forall_mk_eq_primeFactors [DecidableEq K] {P : K[X]}
    (y : ∀ q : UniqueFactorizationMonoid.primeFactors P, AdjoinRoot q.val) :
    ∃ w : K[X], ∀ q : UniqueFactorizationMonoid.primeFactors P, mk q.val w = y q := by
  choose w₀ hw₀ using fun q : UniqueFactorizationMonoid.primeFactors P ↦
    mk_surjective (g := q.val) (y q)
  obtain ⟨w, hw⟩ := exists_forall_map_dvd_sub_primeFactors (RingHom.id K) P w₀
  refine ⟨w, fun q ↦ ?_⟩
  rw [← hw₀, mk_eq_mk]
  simpa only [Polynomial.map_id] using hw q

end AdjoinRoot

namespace Polynomial

open UniqueFactorizationMonoid

variable {K : Type*} [Field K] {f : K[X]}

/- Adapted from B. Braams, `lean-POLY`, `POLY/FactorizationAlgorithms/CantorZassenhaus.lean`. -/
/-- **The number of coprime residues.** For `f` squarefree, the number of polynomials of degree less
than `deg f` that are coprime to `f` is `∏ (q ^ deg g - 1)` over the irreducible factors `g` of `f`,
where `q` is the number of elements of `K`. For infinite `K` both sides are `0` unless `f` is a
constant, when both are `1`. -/
theorem ncard_degree_lt_isCoprime [DecidableEq K] (hsq : Squarefree f) :
    {a : K[X] | a.degree < f.natDegree ∧ IsCoprime a f}.ncard =
      ((normalizedFactors f).map fun g ↦ Nat.card K ^ g.natDegree - 1).prod := by
  have hf := hsq.ne_zero
  have := Factors.finite hf
  let := Fintype.ofFinite f.Factors
  have hset : {a : K[X] | a.degree < f.natDegree ∧ IsCoprime a f} =
      {a : K[X] | a.degree < f.natDegree ∧ ∀ p : f.Factors,
        AdjoinRoot.mk (p : K[X]) a ∈ {y | y ≠ 0}} := by
    ext a
    simp only [Set.mem_ofPred_eq, Factors.isCoprime_iff_forall_not_dvd,
      Ne, AdjoinRoot.mk_eq_zero]
  rw [hset, AdjoinRoot.ncard_degree_lt_forall_mk_mem hsq,
    Factors.normalizedFactors_eq_map_univ_val hsq, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Function.comp_apply, ← AdjoinRoot.natCard_eq_pow_natDegree_of_monic p.monic,
    ← Nat.card_units, ← Nat.card_coe_set_eq]
  exact Nat.card_congr unitsEquivNeZero.symm

end Polynomial

end
