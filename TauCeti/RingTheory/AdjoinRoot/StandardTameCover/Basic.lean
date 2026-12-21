/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.FieldTheory.IsSepClosed
public import TauCeti.RingTheory.AdjoinRoot.RootChart.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Etale.AdjoinRoot
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.LocalRing.Localization
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.OfQuotient
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.Unramified.RootExtraction

/-!
# Standard tamely ramified covers

For a commutative ring `A`, an element `f` and an exponent `e`, the *standard tamely ramified
cover* of `Spec A` along `f` is `Spec A[x]/(x^e − f)` (Stacks, Example 58.31.4 (0EYF)). Stacks
assumes `A` Noetherian, `f` a nonzerodivisor with `A/fA` reduced and `e ≥ 1` invertible in `A`;
the algebra itself is defined without these hypotheses, and each statement carries the ones it
uses. This file defines the cover and proves that it is free of rank `e` and étale away from `f`
when `e` is invertible there. For `e ≥ 1` the root `x` is a nonzerodivisor when `f` is, with
quotient `A ⧸ (f)`. So `V(x)` has the same underlying closed set as the preimage of `V(f)`,
although the scheme-theoretic preimage is `V(x^e)`. The file also defines the shape of the
conclusions of Stacks, Lemmas 58.31.5 (0EYG) and 58.31.6 (0EYH).

If `e ≥ 1`, `f` is a nonzerodivisor and `A/(f)` is reduced, the cover is the integral closure
of `A` in its localization away from `f`. If moreover `A` is Noetherian and `A/(f)` is regular,
the cover is regular at every prime containing the image of `f`. These properties of the local
models in Stacks, Lemma 58.31.6 (0EYH), do not require `e` to be invertible. They follow from
`IsIntegrallyClosedIn.of_isLocalization_of_le_powers` and
`IsRegularLocalRing.localization_of_isRegularRing_quotient` (Stacks 00NU).

Over a local ring `A` with `f` in the maximal ideal, the cover is itself local, since every
maximal ideal lies over the maximal ideal of `A` and contains the root. So when `A` is moreover
Noetherian, `f` is a nonzerodivisor and `A/(f)` is regular, the cover is a regular local ring,
hence a normal domain, again for every `e ≥ 1`. This is the regularity of the root algebra
`A[x]/(x^e - f)` used in the proof of Stacks, Lemma 58.31.5 (0EYG), where `A` is a strictly
henselian regular local ring and `f` a local equation of the divisor. The cover has the same
residue field as `A`; to use the residue-field API, first install
`standardTameCover_isLocalRing` as a local instance.

## Main definitions

* `TauCeti.standardTameCover A f e`: the algebra `A[x]/(x^e − f)`, as `AdjoinRoot (X ^ e - C f)`.
* `TauCeti.IsFiniteProductOfStandardTameCovers A C f`: `C` is `A`-isomorphic to a finite product
  of standard tamely ramified covers along `f` with exponents invertible in `A`.
* `TauCeti.standardTameCoverQuotientSpanRootAlgEquiv`: for `e ≥ 1`, the quotient of the cover by
  the root is `A ⧸ (f)`.
* `TauCeti.standardTameCoverBaseChangeAlgEquiv`: base change of `A[x]/(x^e − f)` to `B` is
  `B[x]/(x^e − f)`.
* `TauCeti.standardTameCoverPiBaseChangeAlgEquiv`: base change of a finite product of standard
  covers to `B` is the corresponding product of standard covers over `B`.
* `TauCeti.standardTameCoverAwayAlgEquiv`, `TauCeti.standardTameCoverPiAwayAlgEquiv`: the
  localization of a standard cover (or a finite product of standard covers) away from `f` is the
  corresponding cover (or product of covers) of `A_f` along the image of `f`.
* `TauCeti.standardTameCoverAut`: the action `x ↦ ζ x` of the `e`-th roots of unity of `A` on
  `A[x]/(x^e − f)`.
* `TauCeti.standardTameCoverAlgEquivOfMulPowEq`: for a unit `u` with `u ^ e * g = f`, scaling
  identifies `R[x]/(x^e − g)` with `R[x]/(x^e − f)`.
* `TauCeti.standardTameCoverLift`: the `A`-algebra map `A[x]/(x^e − f) →ₐ[A] S` sending the root
  `x` to a chosen `e`-th root `γ` of `f` in `S`.

## Main results

* `TauCeti.standardTameCover_free`, `TauCeti.standardTameCover_finrank_fractionRing`: for `e ≥ 1`
  the cover is free of rank `e`, and any fraction ring of it has `finrank` equal to `e` over any
  fraction ring of `A`.
* `TauCeti.finrank_dvd_of_algHom_standardTameCover`,
  `TauCeti.not_dvd_natCast_finrank_of_algHom_standardTameCover`: if a field `L` embeds over `K`
  into a fraction field of `A[x]/(x^e − f)`, then `[L : K]` divides `e` (when `e ≥ 1`), so `f`
  does not divide `[L : K]` in `A` when `¬ f ∣ (e : A)`.
* For `e ≠ 0` the cover is a finite free `A`-module (instances).
* `TauCeti.isFiniteProductOfStandardTameCovers_iff`: unfolding of the predicate.
* `TauCeti.IsFiniteProductOfStandardTameCovers.finite`,
  `TauCeti.IsFiniteProductOfStandardTameCovers.free`: a finite product of standard covers is
  finite free over `A`, including the empty product and the zero base ring.
* `TauCeti.IsFiniteProductOfStandardTameCovers.of_algEquiv`,
  `TauCeti.IsFiniteProductOfStandardTameCovers.baseChange`,
  `TauCeti.IsFiniteProductOfStandardTameCovers.away`: invariance under `A`-algebra isomorphisms,
  base change, and localization away from `f`.
* `TauCeti.IsFiniteProductOfStandardTameCovers.etale`,
  `TauCeti.IsFiniteProductOfStandardTameCovers.etale_away`: étaleness of a finite product of
  standard covers when `f` is a unit, and away from `f`.
* `TauCeti.isFiniteProductOfStandardTameCovers_standardTameCover`: a single standard cover with
  invertible exponent is a finite product of standard covers.
* `TauCeti.standardTameCover_root_mem_nonZeroDivisors_iff`: for `e ≥ 1`, the root is a
  nonzerodivisor iff `f` is.
* `TauCeti.standardTameCover_exists_sub_algebraMap_mem_span_root`,
  `TauCeti.standardTameCover_algebraMap_mem_span_root_iff`: for `e ≥ 1`, every element of the cover
  is congruent modulo the root to an element of `A`, and an element of `A` lies in the ideal
  generated by the root iff it lies in `(f)`.
* `TauCeti.standardTameCover_etale`: if `f` and `e` are units, the cover is étale; it is a
  standard étale algebra by `Polynomial.Monic.isStandardEtale_adjoinRoot`.
* `TauCeti.surjective_productLeftAlgHom_standardTameCoverLift_of_adjoin_eq_top`: if a field
  extension `L / K` of `A`-algebras is generated over `K` by an `e`-th root of `f` with `e ≠ 0`,
  then the canonical map `K ⊗[A] A[x]/(x^e − f) →ₐ[K] L` is surjective.
* `TauCeti.standardTameCover_etale_away`: if `e` is invertible in `A_f`, the cover is étale over
  `A_f` after inverting `f`.
* `TauCeti.standardTameCover_etale_away_iff`: for `e ≥ 1`, étaleness away from `f` is equivalent
  to invertibility of `e` in `A_f`. The converse uses the exponent criterion
  `TauCeti.isUnit_natCast_of_formallyUnramified_adjoinRoot_X_pow_sub_C` from
  `TauCeti.RingTheory.Unramified.RootExtraction`.
* `TauCeti.standardTameCover_isIntegralClosure`: if `f` is a nonzerodivisor and `A/(f)` is
  reduced, the cover for `e ≥ 1` is the integral closure of `A` in its localization away from `f`.
* `TauCeti.standardTameCover_isRegularLocalRing_localization`: if `A` is Noetherian, `f` is a
  nonzerodivisor and `A/(f)` is regular, the cover for `e ≥ 1` is regular at primes over `(f)`.
* `TauCeti.standardTameCover_isLocalRing`: over a local ring with `f` in the maximal ideal, the
  cover for `e ≥ 1` is local.
* `TauCeti.standardTameCover_isRegularLocalRing`, `TauCeti.standardTameCover_isIntegrallyClosed`:
  over a Noetherian local ring with `f ∈ 𝔪` a nonzerodivisor and `A/(f)` regular, the cover for
  `e ≥ 1` is a regular local ring, and so integrally closed.

## References

* [Stacks Project, Example 58.31.4](https://stacks.math.columbia.edu/tag/0EYF).
* [Stacks Project, Lemma 58.31.5](https://stacks.math.columbia.edu/tag/0EYG).
* [Stacks Project, Lemma 58.31.6](https://stacks.math.columbia.edu/tag/0EYH).
* [Stacks Project, Lemma 10.157.5](https://stacks.math.columbia.edu/tag/0567).
* [Stacks Project, Lemma 10.106.7](https://stacks.math.columbia.edu/tag/00NU).
* Ported from T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0): `standardTameCover_free` is
  `Pcf.Kummer.finrank_adjoinRoot_kummerPoly` (`lean/Pcf/Kummer.lean`), there for a unit constant
  term.
-/

public section

universe u v w

open Polynomial TensorProduct IsLocalRing

namespace TauCeti

variable (A : Type u) [CommRing A]

/-- The standard tamely ramified cover `A[x]/(x^e − f)`. Stacks, Example 58.31.4 (0EYF). The
algebra is defined without the example's hypotheses; statements carry the ones they use. -/
@[stacks 0EYF "the algebra A[x]/(x^e − f)"]
abbrev standardTameCover (f : A) (e : ℕ) : Type u :=
  AdjoinRoot (X ^ e - C f)

/-- For `e ≥ 1` the standard cover is free of rank `e`: the "finite locally free" assertion of
Stacks, Example 58.31.4 (0EYF). -/
@[stacks 0EYF "finite locally free"]
theorem standardTameCover_free [Nontrivial A] (f : A) (e : ℕ) (he : 1 ≤ e) :
    Module.Free A (standardTameCover A f e) ∧ Module.finrank A (standardTameCover A f e) = e := by
  have hmonic : (X ^ e - C f).Monic := monic_X_pow_sub_C f (Nat.one_le_iff_ne_zero.mp he)
  refine ⟨hmonic.free_adjoinRoot, ?_⟩
  rw [(AdjoinRoot.powerBasis' hmonic).finrank, AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]

variable {A}

/-- In any scalar tower `A → A[x]/(x^e − f) → B`, the image of the root `x` in `B` has `e`-th
power equal to the image of `f`. -/
@[simp]
theorem standardTameCover_algebraMap_root_pow {B : Type*} [CommRing B] [Algebra A B] {f : A}
    {e : ℕ} [Algebra (standardTameCover A f e) B] [IsScalarTower A (standardTameCover A f e) B] :
    algebraMap (standardTameCover A f e) B (AdjoinRoot.root _) ^ e = algebraMap A B f := by
  rw [← map_pow, AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply A (standardTameCover A f e) B]

/-- For `e ≥ 1`, any fraction ring `L` of `A[x]/(x^e − f)` has `finrank` equal to `e` over any
nontrivial fraction ring `K` of `A`. -/
theorem standardTameCover_finrank_fractionRing (f : A) {e : ℕ} (he : 1 ≤ e) (K L : Type*)
    [CommRing K] [Nontrivial K] [CommRing L] [Module K L] [Algebra A K] [Algebra A L]
    [IsScalarTower A K L] [Algebra (standardTameCover A f e) L]
    [IsScalarTower A (standardTameCover A f e) L] [IsFractionRing A K]
    [IsFractionRing (standardTameCover A f e) L] :
    Module.finrank K L = e := by
  have : Nontrivial A := (algebraMap A K).domain_nontrivial
  exact (IsFractionRing.finrank_eq A K (standardTameCover A f e) L).trans
    (standardTameCover_free A f e he).2

/-- If a field `L` embeds over a fraction field `K` of `A` into a fraction field `K'` of
`A[x]/(x^e − f)` with `1 ≤ e`, then `[L : K]` divides `e`. -/
theorem finrank_dvd_of_algHom_standardTameCover (f : A) {e : ℕ} (he : 1 ≤ e)
    {K K' L : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    [Field K'] [Algebra A K'] [Algebra K K'] [IsScalarTower A K K']
    [Algebra (standardTameCover A f e) K'] [IsScalarTower A (standardTameCover A f e) K']
    [IsFractionRing (standardTameCover A f e) K']
    [Field L] [Algebra K L] (φ : L →ₐ[K] K') :
    Module.finrank K L ∣ e := by
  let _ : Algebra L K' := φ.toRingHom.toAlgebra
  have : IsScalarTower K L K' := .of_algHom φ
  rw [← standardTameCover_finrank_fractionRing f he K K']
  exact Module.finrank_dvd_finrank_right K L K'

/-- If a field `L` embeds over a fraction field `K` of `A` into a fraction field `K'` of
`A[x]/(x^e − f)` with `¬ f ∣ (e : A)`, then `f` does not divide `[L : K]` in `A`. -/
theorem not_dvd_natCast_finrank_of_algHom_standardTameCover {f : A} {e : ℕ}
    (hfe : ¬ f ∣ (e : A)) {K K' L : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    [Field K'] [Algebra A K'] [Algebra K K'] [IsScalarTower A K K']
    [Algebra (standardTameCover A f e) K'] [IsScalarTower A (standardTameCover A f e) K']
    [IsFractionRing (standardTameCover A f e) K']
    [Field L] [Algebra K L] (φ : L →ₐ[K] K') :
    ¬ f ∣ (Module.finrank K L : A) := by
  have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr fun h ↦ hfe (by simp [h])
  intro hdvd
  obtain ⟨k, hk⟩ := finrank_dvd_of_algHom_standardTameCover f he φ
  exact hfe (by rw [hk, Nat.cast_mul]; exact dvd_mul_of_dvd_left hdvd _)

variable (A) in
/-- `C` is `A`-isomorphic to a finite product of standard tamely ramified covers along `f` with
exponents invertible in `A`. No tag: it is the shape of the conclusions of Stacks, Lemmas 58.31.5
(0EYG) and 58.31.6 (0EYH). -/
def IsFiniteProductOfStandardTameCovers (C : Type v) [CommRing C] [Algebra A C]
    (f : A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ), (∀ i, 1 ≤ e i) ∧ (∀ i, IsUnit (e i : A)) ∧
    Nonempty (C ≃ₐ[A] ∀ i, standardTameCover A f (e i))

/-- Characterization of finite products of standard tame covers by their indexed family. -/
theorem isFiniteProductOfStandardTameCovers_iff {C : Type v} [CommRing C] [Algebra A C] (f : A) :
    IsFiniteProductOfStandardTameCovers A C f ↔
      ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ), (∀ i, 1 ≤ e i) ∧
        (∀ i, IsUnit (e i : A)) ∧ Nonempty (C ≃ₐ[A] ∀ i, standardTameCover A f (e i)) :=
  Iff.rfl

/-- A finite product of standard tame covers is finite over the base. -/
theorem IsFiniteProductOfStandardTameCovers.finite {C : Type v} [CommRing C] [Algebra A C]
    {f : A} (h : IsFiniteProductOfStandardTameCovers A C f) : Module.Finite A C := by
  obtain ⟨ι, _, e, he, -, ⟨σ⟩⟩ := (isFiniteProductOfStandardTameCovers_iff f).mp h
  have (i : ι) : Module.Finite A (standardTameCover A f (e i)) :=
    (monic_X_pow_sub_C f (Nat.ne_of_gt (he i))).finite_adjoinRoot
  exact Module.Finite.equiv σ.symm.toLinearEquiv

/-- A finite product of standard tame covers is free over the base, including the empty
product and the zero base ring. -/
theorem IsFiniteProductOfStandardTameCovers.free {C : Type v} [CommRing C] [Algebra A C]
    {f : A} (h : IsFiniteProductOfStandardTameCovers A C f) : Module.Free A C := by
  obtain ⟨ι, _, e, he, -, ⟨σ⟩⟩ := (isFiniteProductOfStandardTameCovers_iff f).mp h
  have (i : ι) : Module.Free A (standardTameCover A f (e i)) :=
    (monic_X_pow_sub_C f (Nat.ne_of_gt (he i))).free_adjoinRoot
  exact Module.Free.of_equiv σ.symm.toLinearEquiv

/-- Being a finite product of standard covers is invariant under `A`-algebra isomorphisms. -/
theorem IsFiniteProductOfStandardTameCovers.of_algEquiv {C : Type v} {C' : Type w} [CommRing C]
    [Algebra A C] [CommRing C'] [Algebra A C'] {f : A}
    (h : IsFiniteProductOfStandardTameCovers A C f) (φ : C ≃ₐ[A] C') :
    IsFiniteProductOfStandardTameCovers A C' f := by
  obtain ⟨ι, _, e, he, heu, ⟨ψ⟩⟩ := (isFiniteProductOfStandardTameCovers_iff f).mp h
  exact (isFiniteProductOfStandardTameCovers_iff f).mpr
    ⟨ι, inferInstance, e, he, heu, ⟨φ.symm.trans ψ⟩⟩

/-- A single standard cover whose exponent is invertible in `A` is a finite product of standard
covers, indexed by a point.  Over a nontrivial ring the exponent is then positive; over the zero
ring every cover is the zero ring, so the cover of exponent `1` serves. -/
theorem isFiniteProductOfStandardTameCovers_standardTameCover (f : A) {e : ℕ}
    (heu : IsUnit (e : A)) :
    IsFiniteProductOfStandardTameCovers A (standardTameCover A f e) f := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h₁ : Subsingleton (standardTameCover A f e) := Module.subsingleton A _
    have h₂ : Subsingleton (standardTameCover A f 1) := Module.subsingleton A _
    exact (isFiniteProductOfStandardTameCovers_iff f).mpr
      ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ by simp,
        ⟨default⟩⟩
  · have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr fun h ↦ by simp [h] at heu
    exact (isFiniteProductOfStandardTameCovers_iff f).mpr
      ⟨Unit, inferInstance, fun _ ↦ e, fun _ ↦ he, fun _ ↦ heu,
        ⟨(AlgEquiv.funUnique A Unit (standardTameCover A f e)).symm⟩⟩

/-- For `e ≥ 1` the root `x` of the standard cover is a nonzerodivisor if and only if `f` is a
nonzerodivisor of `A`. -/
theorem standardTameCover_root_mem_nonZeroDivisors_iff {f : A} {e : ℕ} (he : e ≠ 0) :
    AdjoinRoot.root (X ^ e - C f) ∈ nonZeroDivisors (standardTameCover A f e) ↔
      f ∈ nonZeroDivisors A := by
  have hmonic : (X ^ e - C f).Monic := monic_X_pow_sub_C f he
  have := hmonic.free_adjoinRoot
  constructor
  · intro h
    nontriviality A
    refine mem_nonZeroDivisors_of_injective (AdjoinRoot.of.injective_of_monic_of_degree_pos
      hmonic (by rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero he)]; exact_mod_cast
        Nat.pos_of_ne_zero he)) ?_
    rw [← AdjoinRoot.root_X_pow_sub_C_pow]
    exact pow_mem h e
  · intro hf
    have hreg : IsSMulRegular (standardTameCover A f e) f :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors hf
    refine mem_nonZeroDivisors_iff_right.mpr fun y hy ↦ hreg (?_ : f • y = f • 0)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero he
    rw [smul_zero, Algebra.smul_def, AdjoinRoot.algebraMap_eq,
      ← AdjoinRoot.root_X_pow_sub_C_pow (k + 1) f, pow_succ (AdjoinRoot.root _), mul_assoc,
      mul_comm _ y, hy, mul_zero]

/-- For `e ≥ 1` the quotient of the standard cover `A[x]/(x^e − f)` by the root `x` is
`A ⧸ (f)`. Thus `V(x)` has the same underlying closed set as the preimage of `V(f)`; the
scheme-theoretic preimage is `V(x^e)`. -/
noncomputable def standardTameCoverQuotientSpanRootAlgEquiv (f : A) {e : ℕ} (he : e ≠ 0) :
    (standardTameCover A f e ⧸ Ideal.span {AdjoinRoot.root (X ^ e - C f)}) ≃ₐ[A]
      A ⧸ Ideal.span {f} :=
  have hφ : (X ^ e - C f).eval₂
      (Ideal.Quotient.mkₐ A (Ideal.span {f}) : A →+* A ⧸ Ideal.span {f}) 0 = 0 := by
    simp [zero_pow he]
  let φ := AdjoinRoot.liftAlgHom _ (Ideal.Quotient.mkₐ A (Ideal.span {f})) 0 hφ
  let F := Ideal.Quotient.liftₐ _ φ fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [φ]
  let G := Ideal.Quotient.liftₐ (Ideal.span {f})
    ((Ideal.Quotient.mkₐ A _).comp (Algebra.ofId A (standardTameCover A f e))) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero he
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
        Algebra.ofId_apply, map_mul, AdjoinRoot.algebraMap_eq,
        ← AdjoinRoot.root_X_pow_sub_C_pow (k + 1) f, pow_succ (AdjoinRoot.root _)]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  AlgEquiv.ofAlgHom F G
    (Ideal.Quotient.algHom_ext A (Subsingleton.elim _ _))
    (Ideal.Quotient.algHom_ext A (AdjoinRoot.algHom_ext (by simp [F, G, φ])))

/-- The isomorphism `A[x]/(x^e − f, x) ≃ A ⧸ (f)` is the identity on the image of `A`. -/
@[simp]
theorem standardTameCoverQuotientSpanRootAlgEquiv_mk_of (f : A) {e : ℕ} (he : e ≠ 0) (a : A) :
    standardTameCoverQuotientSpanRootAlgEquiv f he (Ideal.Quotient.mk _ (AdjoinRoot.of _ a)) =
      Ideal.Quotient.mk _ a := by
  rw [← AdjoinRoot.algebraMap_eq, Ideal.Quotient.mk_algebraMap, AlgEquiv.commutes,
    Ideal.Quotient.algebraMap_eq]

/-- The inverse of `A[x]/(x^e − f, x) ≃ A ⧸ (f)` sends the class of `a` to the class of `a`. -/
@[simp]
theorem standardTameCoverQuotientSpanRootAlgEquiv_symm_mk (f : A) {e : ℕ} (he : e ≠ 0) (a : A) :
    (standardTameCoverQuotientSpanRootAlgEquiv f he).symm (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (AdjoinRoot.of _ a) := by
  rw [← Ideal.Quotient.algebraMap_eq, AlgEquiv.commutes, ← Ideal.Quotient.mk_algebraMap,
    AdjoinRoot.algebraMap_eq]

/-- For `e ≥ 1`, every element of `A[x]/(x^e − f)` is congruent modulo the root `x` to an element
of `A`. -/
theorem standardTameCover_exists_sub_algebraMap_mem_span_root {f : A} {e : ℕ} (he : e ≠ 0)
    (s : standardTameCover A f e) :
    ∃ a : A, s - algebraMap A _ a ∈ Ideal.span {AdjoinRoot.root (X ^ e - C f)} := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (standardTameCoverQuotientSpanRootAlgEquiv f he (Ideal.Quotient.mk _ s))
  refine ⟨a, Ideal.Quotient.eq.mp ?_⟩
  rw [AdjoinRoot.algebraMap_eq, ← standardTameCoverQuotientSpanRootAlgEquiv_symm_mk f he, ha,
    AlgEquiv.symm_apply_apply]

/-- For `e ≥ 1`, an element of `A` lies in the ideal of `A[x]/(x^e − f)` generated by the root
exactly when it lies in `(f)`. -/
theorem standardTameCover_algebraMap_mem_span_root_iff {f : A} {e : ℕ} (he : e ≠ 0) (a : A) :
    algebraMap A (standardTameCover A f e) a ∈ Ideal.span {AdjoinRoot.root (X ^ e - C f)} ↔
      a ∈ Ideal.span {f} := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    ← map_eq_zero_iff _ (standardTameCoverQuotientSpanRootAlgEquiv f he).injective,
    AdjoinRoot.algebraMap_eq, standardTameCoverQuotientSpanRootAlgEquiv_mk_of]

/-- If `f` and `e` are units of `A`, the standard cover `A[x]/(x^e − f)` is étale over `A`. -/
theorem standardTameCover_etale {f : A} {e : ℕ} (hf : IsUnit f) (he : IsUnit (e : A)) :
    Algebra.Etale A (standardTameCover A f e) := by
  have hmonic : (X ^ e - C f).Monic := by
    rcases eq_or_ne e 0 with rfl | he₀
    · have : Subsingleton A := subsingleton_of_zero_eq_one (by simpa using he)
      exact monic_of_subsingleton _
    · exact monic_X_pow_sub_C _ he₀
  have := hmonic.isStandardEtale_adjoinRoot (separable_X_pow_sub_C_unit hf.unit he)
  infer_instance

/-- If `f` is a unit of `A`, any finite product of standard tame covers along `f` is étale over
`A`. -/
theorem IsFiniteProductOfStandardTameCovers.etale {C : Type v} [CommRing C] [Algebra A C]
    {f : A} (h : IsFiniteProductOfStandardTameCovers A C f) (hf : IsUnit f) :
    Algebra.Etale A C := by
  obtain ⟨ι, _, e, -, heu, ⟨σ⟩⟩ := (isFiniteProductOfStandardTameCovers_iff f).mp h
  have (i : ι) : Algebra.Etale A (standardTameCover A f (e i)) :=
    standardTameCover_etale hf (heu i)
  exact .of_equiv σ.symm

/-- For `e ≠ 0` the standard cover `A[x]/(x^e − f)` is a finite `A`-module, since `x ^ e - f` is
monic. -/
instance (f : A) (e : ℕ) [NeZero e] : Module.Finite A (standardTameCover A f e) :=
  (monic_X_pow_sub_C f (NeZero.ne e)).finite_adjoinRoot

/-- For `e ≠ 0` the standard cover `A[x]/(x^e − f)` is a free `A`-module, since `x ^ e - f` is
monic. -/
instance (f : A) (e : ℕ) [NeZero e] : Module.Free A (standardTameCover A f e) :=
  (monic_X_pow_sub_C f (NeZero.ne e)).free_adjoinRoot

/-- Lift an `e`-th root `γ` of `f ∈ A` in an `A`-algebra `S` to an `A`-algebra homomorphism out of
the standard cover `A[x]/(x^e − f)`. -/
noncomputable def standardTameCoverLift {S : Type*} [CommRing S] [Algebra A S] {f : A} {e : ℕ}
    {γ : S} (hγ : γ ^ e = algebraMap A S f) :
    standardTameCover A f e →ₐ[A] S :=
  AdjoinRoot.liftAlgHom (X ^ e - C f) (Algebra.ofId A S) γ (by simp [hγ])

/-- `standardTameCoverLift` sends the canonical root to the chosen root `γ`. -/
@[simp]
theorem standardTameCoverLift_root {S : Type*} [CommRing S] [Algebra A S] {f : A} {e : ℕ}
    {γ : S} (hγ : γ ^ e = algebraMap A S f) :
    standardTameCoverLift hγ (AdjoinRoot.root (X ^ e - C f)) = γ :=
  AdjoinRoot.liftAlgHom_root ..

/-- If a field extension `L / K` of `A`-algebras is generated over `K` by an `e`-th root `γ` of
`f ∈ A` with `e ≠ 0`, then the canonical `K`-algebra homomorphism
`K ⊗[A] standardTameCover A f e →ₐ[K] L` is surjective. -/
theorem surjective_productLeftAlgHom_standardTameCoverLift_of_adjoin_eq_top
    {K L : Type*} [Field K] [Field L]
    [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L] {f : A} {e : ℕ} (he : e ≠ 0)
    {γ : L} (hγ : γ ^ e = algebraMap A L f) (hgen : IntermediateField.adjoin K {γ} = ⊤) :
    Function.Surjective
      (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K L) (standardTameCoverLift hγ)) := by
  let χ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K L) (standardTameCoverLift hγ)
  have hγ_int : IsIntegral K γ :=
    (IsIntegral.of_pow (Nat.pos_of_ne_zero he) (hγ ▸ isIntegral_algebraMap (R := A))).tower_top
  have hadj : Algebra.adjoin K ({γ} : Set L) = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hγ_int.isAlgebraic).mp hgen
  have hmem : γ ∈ χ.range :=
    ⟨1 ⊗ₜ[A] AdjoinRoot.root (X ^ e - C f), by simp [χ]⟩
  have htop : χ.range = ⊤ :=
    top_unique (hadj ▸ Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem))
  intro x
  have hx : x ∈ χ.range := htop ▸ Algebra.mem_top
  exact (AlgHom.mem_range χ).mp hx

section Maps

variable (f : A) {e e' : ℕ}

/-- The `A`-algebra endomorphism `x ↦ ζ x` of `A[x]/(x^e − f)`, for an `e`-th root of unity `ζ`
of `A`. -/
private noncomputable def standardTameCoverMulAlgHom (ζ : rootsOfUnity e A) :
    standardTameCover A f e →ₐ[A] standardTameCover A f e :=
  (AdjoinRoot.algHomEquiv _ _).symm ⟨algebraMap A _ (ζ : Aˣ) * AdjoinRoot.root _, by
    have hζ : ((ζ : Aˣ) : A) ^ e = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity e _).mp ζ.property, Units.val_one]
    simp [mul_pow, ← map_pow (AdjoinRoot.of _), hζ]⟩

private theorem standardTameCoverMulAlgHom_root (ζ : rootsOfUnity e A) :
    standardTameCoverMulAlgHom f ζ (AdjoinRoot.root _) =
      algebraMap A (standardTameCover A f e) (ζ : Aˣ) * AdjoinRoot.root _ :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

private theorem standardTameCoverMulAlgHom_comp (ζ ξ : rootsOfUnity e A) :
    (standardTameCoverMulAlgHom f ζ).comp (standardTameCoverMulAlgHom f ξ) =
      standardTameCoverMulAlgHom f (ζ * ξ) :=
  AdjoinRoot.algHom_ext (by
    simp only [AlgHom.comp_apply, standardTameCoverMulAlgHom_root, map_mul, AlgHom.commutes,
      Subgroup.coe_mul, Units.val_mul]
    ring)

private theorem standardTameCoverMulAlgHom_one :
    standardTameCoverMulAlgHom f (1 : rootsOfUnity e A) = AlgHom.id A _ :=
  AdjoinRoot.algHom_ext (by simp [standardTameCoverMulAlgHom_root])

/-- The action of the `e`-th roots of unity of `A` on `A[x]/(x^e − f)` by the `A`-algebra
automorphisms `x ↦ ζ x`. Over a field, this is Mathlib's `autAdjoinRootXPowSubC`. -/
noncomputable def standardTameCoverAut :
    rootsOfUnity e A →* (standardTameCover A f e ≃ₐ[A] standardTameCover A f e) where
  toFun ζ := AlgEquiv.ofAlgHom (standardTameCoverMulAlgHom f ζ)
    (standardTameCoverMulAlgHom f ζ⁻¹)
    (by rw [standardTameCoverMulAlgHom_comp, mul_inv_cancel, standardTameCoverMulAlgHom_one])
    (by rw [standardTameCoverMulAlgHom_comp, inv_mul_cancel, standardTameCoverMulAlgHom_one])
  map_one' := AlgEquiv.ext fun x ↦ DFunLike.congr_fun (standardTameCoverMulAlgHom_one f) x
  map_mul' ζ ξ := AlgEquiv.ext fun x ↦
    (DFunLike.congr_fun (standardTameCoverMulAlgHom_comp f ζ ξ) x).symm

/-- The automorphism `standardTameCoverAut f ζ` sends the root `x` to `ζ x`. -/
@[simp]
theorem standardTameCoverAut_root (ζ : rootsOfUnity e A) :
    standardTameCoverAut f ζ (AdjoinRoot.root _) =
      algebraMap A (standardTameCover A f e) (ζ : Aˣ) * AdjoinRoot.root _ :=
  standardTameCoverMulAlgHom_root f ζ

/-- For `e ∣ e'`, the map `x ↦ x ^ (e' / e)` intertwines the action of an `e'`-th root of unity
`ζ` with that of the `e`-th root of unity `ζ ^ (e' / e)`. -/
theorem standardTameCoverAut_comp_rootChartTransition (h : e ∣ e')
    (ζ : rootsOfUnity e' A) (ξ : rootsOfUnity e A) (hξ : (ξ : Aˣ) = ζ ^ (e' / e)) :
    (standardTameCoverAut f ζ : standardTameCover A f e' →ₐ[A] _).comp
        (rootChartTransition A f h) =
      (rootChartTransition A f h).comp (standardTameCoverAut f ξ) :=
  AdjoinRoot.algHom_ext (by simp [mul_pow, hξ, -AdjoinRoot.algebraMap_eq])

/-- If `u` is a unit of `R` with `u ^ e * g = f`, scaling the root by `u` identifies
`R[x]/(x^e − g)` with `R[x]/(x^e − f)`: the root of `X^e − g` maps to `u⁻¹ · root`, and the
inverse sends the root of `X^e − f` to `u · root`. -/
noncomputable def standardTameCoverAlgEquivOfMulPowEq {R : Type*} [CommRing R] {g f u : R}
    {e : ℕ} (hu : IsUnit u) (huf : u ^ e * g = f) :
    standardTameCover R g e ≃ₐ[R] standardTameCover R f e :=
  let uinv : R := ↑hu.unit⁻¹
  have huinv_pow : uinv ^ e * f = g := by
    simp [uinv, ← huf, ← mul_assoc, ← mul_pow, hu.val_inv_mul]
  have hroot {a b c : R} (hc : c ^ e * b = a) :
      aeval (algebraMap R (standardTameCover R b e) c * AdjoinRoot.root _) (X ^ e - C a) = 0 := by
    simp [← hc, mul_pow]
  let F : standardTameCover R g e →ₐ[R] standardTameCover R f e :=
    (AdjoinRoot.algHomEquiv _ _).symm ⟨algebraMap R _ uinv * AdjoinRoot.root _, hroot huinv_pow⟩
  let G : standardTameCover R f e →ₐ[R] standardTameCover R g e :=
    (AdjoinRoot.algHomEquiv _ _).symm ⟨algebraMap R _ u * AdjoinRoot.root _, hroot huf⟩
  AlgEquiv.ofAlgHom F G
    (AdjoinRoot.algHom_ext <| by
      simp [F, G, uinv, ← Algebra.smul_def, smul_smul, hu.mul_val_inv, -AdjoinRoot.algebraMap_eq])
    (AdjoinRoot.algHom_ext <| by
      simp [F, G, uinv, ← Algebra.smul_def, smul_smul, hu.val_inv_mul, -AdjoinRoot.algebraMap_eq])

/-- `standardTameCoverAlgEquivOfMulPowEq` sends the root of `X^e − g` to `u⁻¹ · root`. -/
@[simp]
theorem standardTameCoverAlgEquivOfMulPowEq_root {R : Type*} [CommRing R] {g f u : R} {e : ℕ}
    (hu : IsUnit u) (huf : u ^ e * g = f) :
    standardTameCoverAlgEquivOfMulPowEq hu huf (AdjoinRoot.root _) =
      algebraMap R _ (↑hu.unit⁻¹ : R) * AdjoinRoot.root _ :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

/-- The inverse of `standardTameCoverAlgEquivOfMulPowEq` sends the root of `X^e − f` to
`u · root`. -/
@[simp]
theorem standardTameCoverAlgEquivOfMulPowEq_symm_root {R : Type*} [CommRing R] {g f u : R}
    {e : ℕ} (hu : IsUnit u) (huf : u ^ e * g = f) :
    (standardTameCoverAlgEquivOfMulPowEq hu huf).symm (AdjoinRoot.root _) =
      algebraMap R _ u * AdjoinRoot.root _ :=
  AdjoinRoot.algHomEquiv_symm_apply_root _

end Maps

section BaseChange

/-- Base change of a standard tamely ramified cover `A[x]/(x^e − f)` to an `A`-algebra `B` gives
the standard cover `B[x]/(x^e − f)` over `B`, sending `1 ⊗ x` to `x`. -/
noncomputable def standardTameCoverBaseChangeAlgEquiv (B : Type*) [CommRing B] [Algebra A B]
    (f : A) (e : ℕ) :
    B ⊗[A] standardTameCover A f e ≃ₐ[B] standardTameCover B (algebraMap A B f) e :=
  (AdjoinRoot.algebraTensorAlgEquiv B (X ^ e - C f)).trans
    (AdjoinRoot.mapAlgEquiv AlgEquiv.refl _ _ (.of_eq (by simp)))

/-- The base-change equivalence sends `1 ⊗ root` to `root`. -/
@[simp]
theorem standardTameCoverBaseChangeAlgEquiv_one_tmul_root (B : Type*) [CommRing B] [Algebra A B]
    (f : A) (e : ℕ) :
    standardTameCoverBaseChangeAlgEquiv B f e (1 ⊗ₜ AdjoinRoot.root _) = AdjoinRoot.root _ := by
  simp [standardTameCoverBaseChangeAlgEquiv]

/-- The inverse of `standardTameCoverBaseChangeAlgEquiv` sends `root` to `1 ⊗ root`. -/
@[simp]
theorem standardTameCoverBaseChangeAlgEquiv_symm_root (B : Type*) [CommRing B] [Algebra A B]
    (f : A) (e : ℕ) :
    (standardTameCoverBaseChangeAlgEquiv B f e).symm (AdjoinRoot.root _) =
      1 ⊗ₜ AdjoinRoot.root _ := by
  rw [AlgEquiv.symm_apply_eq, standardTameCoverBaseChangeAlgEquiv_one_tmul_root]

/-- `standardTameCoverBaseChangeAlgEquiv` sends `1 ⊗ mk _ p` to `mk _ (p.map (algebraMap A B))`. -/
@[simp]
theorem standardTameCoverBaseChangeAlgEquiv_one_tmul_mk (B : Type*) [CommRing B] [Algebra A B]
    (f : A) (e : ℕ) (p : A[X]) :
    standardTameCoverBaseChangeAlgEquiv B f e (1 ⊗ₜ AdjoinRoot.mk _ p) =
      AdjoinRoot.mk _ (p.map (algebraMap A B)) := by
  simp [standardTameCoverBaseChangeAlgEquiv]

/-- Base change of a finite product `∀ i, A[x]/(x^{e i} − f)` of standard tamely ramified covers to
an `A`-algebra `B` is the product `∀ i, B[x]/(x^{e i} − f)` of the standard covers over `B`. -/
noncomputable def standardTameCoverPiBaseChangeAlgEquiv {ι : Type*} [Finite ι]
    (B : Type*) [CommRing B] [Algebra A B] (f : A) (e : ι → ℕ) :
    B ⊗[A] (∀ i, standardTameCover A f (e i)) ≃ₐ[B]
      ∀ i, standardTameCover B (algebraMap A B f) (e i) := by
  classical
  let _ := Fintype.ofFinite ι
  exact (Algebra.TensorProduct.piRight A B B _).trans <|
    AlgEquiv.piCongrRight fun i ↦ standardTameCoverBaseChangeAlgEquiv B f (e i)

/-- `standardTameCoverPiBaseChangeAlgEquiv` sends `b ⊗ x` at `i` to the base change `b ⊗ x i` of
`x i`. -/
@[simp]
theorem standardTameCoverPiBaseChangeAlgEquiv_tmul {ι : Type*} [Finite ι]
    (B : Type*) [CommRing B] [Algebra A B] (f : A) (e : ι → ℕ) (b : B)
    (x : ∀ i, standardTameCover A f (e i)) (i : ι) :
    standardTameCoverPiBaseChangeAlgEquiv B f e (b ⊗ₜ x) i =
      standardTameCoverBaseChangeAlgEquiv B f (e i) (b ⊗ₜ x i) := by
  classical
  let _ := Fintype.ofFinite ι
  simp [standardTameCoverPiBaseChangeAlgEquiv]

/-- Being a finite product of standard tame covers is stable under base change to any `A`-algebra
`B`. -/
theorem IsFiniteProductOfStandardTameCovers.baseChange (B : Type*) [CommRing B] [Algebra A B]
    {C : Type v} [CommRing C] [Algebra A C] {f : A}
    (h : IsFiniteProductOfStandardTameCovers A C f) :
    IsFiniteProductOfStandardTameCovers B (B ⊗[A] C) (algebraMap A B f) := by
  classical
  obtain ⟨ι, _, e, he, heu, ⟨σ⟩⟩ := (isFiniteProductOfStandardTameCovers_iff f).mp h
  refine (isFiniteProductOfStandardTameCovers_iff _).mpr
    ⟨ι, inferInstance, e, he, fun i ↦ by simpa using (heu i).map (algebraMap A B), ⟨?_⟩⟩
  exact (Algebra.TensorProduct.congr AlgEquiv.refl σ).trans <|
    standardTameCoverPiBaseChangeAlgEquiv B f e

end BaseChange

section Away

variable (f : A) (e : ℕ) (Af Cf : Type*) [CommRing Af] [Algebra A Af] [IsLocalization.Away f Af]
  [CommRing Cf] [Algebra (standardTameCover A f e) Cf]
  [IsLocalization.Away (algebraMap A (standardTameCover A f e) f) Cf] [Algebra A Cf]
  [IsScalarTower A (standardTameCover A f e) Cf] [Algebra Af Cf] [IsScalarTower A Af Cf]

/-- Localizing the standard cover `A[x]/(x^e − f)` away from `f` gives the standard cover of
`A_f` along the image of `f`. It composes `standardTameCoverBaseChangeAlgEquiv.symm` with the
pushout square of the localization. -/
noncomputable def standardTameCoverAwayAlgEquiv :
    standardTameCover Af (algebraMap A Af f) e ≃ₐ[Af] Cf :=
  have := (Algebra.isPushout_of_isLocalization (.powers f) Af (standardTameCover A f e) Cf).symm
  (standardTameCoverBaseChangeAlgEquiv Af f e).symm.trans (Algebra.IsPushout.equiv A Af _ Cf)

/-- The isomorphism `A_f[x]/(x^e − f) ≃ A[x]/(x^e − f)_f` sends the root to the root. -/
@[simp]
theorem standardTameCoverAwayAlgEquiv_root :
    standardTameCoverAwayAlgEquiv f e Af Cf (AdjoinRoot.root _) =
      algebraMap (standardTameCover A f e) Cf (AdjoinRoot.root _) := by
  rw [standardTameCoverAwayAlgEquiv, AlgEquiv.trans_apply,
    standardTameCoverBaseChangeAlgEquiv_symm_root, Algebra.IsPushout.equiv_tmul, map_one, one_mul]

variable {e} in
include f in
/-- The standard cover `A[x]/(x^e − f)` is étale away from `f` as soon as `e` is invertible there:
if `e` is a unit of `A_f`, the localization of the cover at `f` is étale over `A_f`. This holds in
particular when `e` is invertible in `A`, as in Stacks. -/
@[stacks 0EYF "étale over D(f)"]
theorem standardTameCover_etale_away (he : IsUnit (e : Af)) : Algebra.Etale Af Cf :=
  have := standardTameCover_etale (IsLocalization.Away.algebraMap_isUnit (S := Af) f) he
  Algebra.Etale.of_equiv (standardTameCoverAwayAlgEquiv f e Af Cf)

variable {e} in
include f in
/-- A positive-degree root cover is étale off the divisor exactly when its exponent is
invertible off the divisor. This applies to arbitrary models of the two localizations. -/
theorem standardTameCover_etale_away_iff (he : e ≠ 0) :
    Algebra.Etale Af Cf ↔ IsUnit (e : Af) := by
  constructor
  · intro h
    have := Algebra.Etale.of_equiv (standardTameCoverAwayAlgEquiv f e Af Cf).symm
    exact isUnit_natCast_of_formallyUnramified_adjoinRoot_X_pow_sub_C (algebraMap A Af f) he
  · exact standardTameCover_etale_away f Af Cf

/-- Localizing an `A`-algebra `C ≃ₐ[A] ∀ i, A[x]/(x^{e i} − f)` away from `f` identifies its
localization `Sf` with `∀ i, A_f[x]/(x^{e i} − f)` over `A_f`. -/
noncomputable def standardTameCoverPiAwayAlgEquiv {C : Type*} (Sf : Type*) [CommRing C]
    [Algebra A C] [CommRing Sf] [Algebra A Sf] [Algebra Af Sf] [IsScalarTower A Af Sf]
    [Algebra C Sf] [IsScalarTower A C Sf]
    [IsLocalization (Algebra.algebraMapSubmonoid C (.powers f)) Sf]
    {ι : Type*} [Finite ι] {e_idx : ι → ℕ}
    (Φ : C ≃ₐ[A] ∀ i : ι, standardTameCover A f (e_idx i)) :
    Sf ≃ₐ[Af] ∀ i : ι, standardTameCover Af (algebraMap A Af f) (e_idx i) := by
  classical
  let _ := Fintype.ofFinite ι
  have := (Algebra.isPushout_of_isLocalization (.powers f) Af C Sf).symm
  exact (Algebra.IsPushout.equiv A Af C Sf).symm.trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl Φ).trans <|
      standardTameCoverPiBaseChangeAlgEquiv Af f e_idx

/-- `standardTameCoverPiAwayAlgEquiv` sends `algebraMap C Sf c` at `i` to the base-changed image of
`Φ c i`. -/
@[simp]
theorem standardTameCoverPiAwayAlgEquiv_algebraMap {C : Type*} (Sf : Type*) [CommRing C]
    [Algebra A C] [CommRing Sf] [Algebra A Sf] [Algebra Af Sf] [IsScalarTower A Af Sf]
    [Algebra C Sf] [IsScalarTower A C Sf]
    [IsLocalization (Algebra.algebraMapSubmonoid C (.powers f)) Sf]
    {ι : Type*} [Finite ι] {e_idx : ι → ℕ}
    (Φ : C ≃ₐ[A] ∀ i : ι, standardTameCover A f (e_idx i)) (c : C) (i : ι) :
    standardTameCoverPiAwayAlgEquiv f Af Sf Φ (algebraMap C Sf c) i =
      standardTameCoverBaseChangeAlgEquiv Af f (e_idx i) (1 ⊗ₜ Φ c i) := by
  classical
  let _ := Fintype.ofFinite ι
  have := (Algebra.isPushout_of_isLocalization (.powers f) Af C Sf).symm
  simp [standardTameCoverPiAwayAlgEquiv, Algebra.IsPushout.equiv_symm_algebraMap_right]

/-- Localizing a finite product of standard tame covers away from `f` yields a finite product of
standard tame covers over `A_f` along the image of `f`. -/
theorem IsFiniteProductOfStandardTameCovers.away {C : Type v} [CommRing C] [Algebra A C] {f : A}
    (h : IsFiniteProductOfStandardTameCovers A C f) (Af Cf : Type*) [CommRing Af] [Algebra A Af]
    [IsLocalization.Away f Af] [CommRing Cf] [Algebra A Cf] [Algebra Af Cf]
    [IsScalarTower A Af Cf] [Algebra C Cf] [IsScalarTower A C Cf]
    [IsLocalization.Away (algebraMap A C f) Cf] :
    IsFiniteProductOfStandardTameCovers Af Cf (algebraMap A Af f) := by
  have := (Algebra.isPushout_of_isLocalization (.powers f) Af C Cf).symm
  exact (h.baseChange Af).of_algEquiv (Algebra.IsPushout.equiv A Af C Cf)

/-- Localizing a finite product of standard tame covers away from `f` produces an étale
`A_f`-algebra. -/
theorem IsFiniteProductOfStandardTameCovers.etale_away {C : Type v} [CommRing C] [Algebra A C]
    {f : A} (h : IsFiniteProductOfStandardTameCovers A C f) (Af Cf : Type*) [CommRing Af]
    [Algebra A Af] [IsLocalization.Away f Af] [CommRing Cf] [Algebra A Cf] [Algebra Af Cf]
    [IsScalarTower A Af Cf] [Algebra C Cf] [IsScalarTower A C Cf]
    [IsLocalization.Away (algebraMap A C f) Cf] :
    Algebra.Etale Af Cf :=
  (h.away Af Cf).etale (IsLocalization.Away.algebraMap_isUnit (S := Af) f)

end Away

variable {f : A} {e : ℕ}

/-- If `f` is a nonzerodivisor and `A/(f)` is reduced, the root algebra `A[x]/(x^e - f)`
for `e > 0` is the integral closure of `A` in its localization away from `f`.
No invertibility assumption on `e` or Noetherianity assumption on `A` is needed. -/
theorem standardTameCover_isIntegralClosure (hf : f ∈ nonZeroDivisors A) (he : e ≠ 0)
    [IsReduced (A ⧸ Ideal.span {f})] (Cf : Type*) [CommRing Cf]
    [Algebra (standardTameCover A f e) Cf]
    [IsLocalization.Away (algebraMap A (standardTameCover A f e) f) Cf]
    [Algebra A Cf] [IsScalarTower A (standardTameCover A f e) Cf] :
    IsIntegralClosure (standardTameCover A f e) A Cf := by
  have := (monic_X_pow_sub_C f he).finite_adjoinRoot
  have : IsReduced
      (standardTameCover A f e ⧸ Ideal.span {AdjoinRoot.root (X ^ e - C f)}) :=
    isReduced_of_injective (standardTameCoverQuotientSpanRootAlgEquiv f he)
      (standardTameCoverQuotientSpanRootAlgEquiv f he).injective
  have : IsIntegrallyClosedIn (standardTameCover A f e) Cf :=
    .of_isLocalization_of_le_powers
      ((standardTameCover_root_mem_nonZeroDivisors_iff he).mpr hf)
      (Submonoid.powers (algebraMap A (standardTameCover A f e) f))
      (Submonoid.powers_le.mpr (by
        rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.root_X_pow_sub_C_pow]
        exact Submonoid.pow_mem _ (Submonoid.mem_powers _) e))
  exact IsIntegralClosure.of_isIntegrallyClosedIn

/-- If `A` is Noetherian, `f` is a nonzerodivisor and `A/(f)` is regular, then
`A[x]/(x^e - f)` is regular at every prime over the divisor `(f)`, for every `e > 0`.
In particular, this applies even when the residue characteristic divides `e`. -/
theorem standardTameCover_isRegularLocalRing_localization [IsNoetherianRing A]
    (hf : f ∈ nonZeroDivisors A) (he : e ≠ 0) [IsRegularRing (A ⧸ Ideal.span {f})]
    (P : Ideal (standardTameCover A f e)) [P.IsPrime]
    (hfP : algebraMap A (standardTameCover A f e) f ∈ P) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have := (monic_X_pow_sub_C f he).finite_adjoinRoot
  have := IsNoetherianRing.of_finite A (standardTameCover A f e)
  have : IsRegularRing
      (standardTameCover A f e ⧸ Ideal.span {AdjoinRoot.root (X ^ e - C f)}) :=
    .of_ringEquiv (standardTameCoverQuotientSpanRootAlgEquiv f he).symm.toRingEquiv
  apply IsRegularLocalRing.localization_of_isRegularRing_quotient
    ((standardTameCover_root_mem_nonZeroDivisors_iff he).mpr hf) P
  apply Ideal.IsPrime.mem_of_pow_mem inferInstance e
  rwa [AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq]

section IsLocalRing

variable [IsLocalRing A]

/-- Over a local ring `A`, if `f` lies in the maximal ideal and `e > 0`, the cover
`A[x]/(x^e - f)` is a local ring. -/
theorem standardTameCover_isLocalRing (hf : f ∈ IsLocalRing.maximalIdeal A) (he : e ≠ 0) :
    IsLocalRing (standardTameCover A f e) := by
  have := (monic_X_pow_sub_C f he).finite_adjoinRoot
  -- `χ` is the composite `A[x]/(x^e - f) → A ⧸ (f) → κ_A`; its kernel is the maximal ideal.
  let φ : standardTameCover A f e →ₐ[A] A ⧸ Ideal.span {f} :=
    (standardTameCoverQuotientSpanRootAlgEquiv f he).toAlgHom.comp (Ideal.Quotient.mkₐ A _)
  have hφ : Function.Surjective φ :=
    (standardTameCoverQuotientSpanRootAlgEquiv f he).surjective.comp
      (Ideal.Quotient.mkₐ_surjective A _)
  have hf' : ∀ a ∈ Ideal.span {f}, IsLocalRing.residue A a = 0 := fun a ha ↦
    (IsLocalRing.residue_eq_zero_iff a).mpr ((Ideal.span_singleton_le_iff_mem _).mpr hf ha)
  let χ := (Ideal.Quotient.lift _ (IsLocalRing.residue A) hf').comp φ.toRingHom
  have hK : (RingHom.ker χ).IsMaximal := RingHom.ker_isMaximal_of_surjective χ <|
    (Ideal.Quotient.lift_surjective_of_surjective _ hf' IsLocalRing.residue_surjective).comp hφ
  refine IsLocalRing.of_unique_max_ideal
    ⟨RingHom.ker χ, hK, fun M hM ↦ (hK.eq_of_le hM.ne_top ?_).symm⟩
  -- Every maximal ideal `M` lies over `𝔪_A`, so it contains `x` and the image of `𝔪_A`.
  have hcomap : M.under A = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal inferInstance
  have hroot : AdjoinRoot.root (X ^ e - C f) ∈ M := by
    refine hM.isPrime.mem_of_pow_mem e ?_
    rwa [AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq, ← Ideal.mem_comap,
      ← Ideal.under_def, hcomap]
  intro x hx
  obtain ⟨a, hxa⟩ := standardTameCover_exists_sub_algebraMap_mem_span_root he x
  have hφ : φ x = Ideal.Quotient.mk _ a := by
    rw [← Ideal.Quotient.algebraMap_eq, ← AlgHom.commutes φ, ← sub_eq_zero, ← map_sub]
    -- `φ` is the quotient map by the root followed by an isomorphism.
    change standardTameCoverQuotientSpanRootAlgEquiv f he (Ideal.Quotient.mk _ _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hxa, map_zero]
  have haM : algebraMap A _ a ∈ M := by
    rw [← Ideal.mem_comap, ← Ideal.under_def, hcomap, ← IsLocalRing.residue_eq_zero_iff]
    simpa [χ, hφ] using hx
  simpa using M.add_mem ((Ideal.span_singleton_le_iff_mem M).mpr hroot hxa) haM

section ResidueField

variable [IsLocalRing (standardTameCover A f e)]

/-- If the cover along an element of the maximal ideal is local, its exponent is positive: the
cover of exponent `0` is `A / (1 - f)`, which is the zero ring because `1 - f` is a unit. -/
private theorem ne_zero_of_isLocalRing_standardTameCover (hf : f ∈ maximalIdeal A) : e ≠ 0 := by
  rintro rfl
  have hu : IsUnit (1 - f) := isUnit_one_sub_self_of_mem_nonunits f hf
  have h0 : algebraMap A (standardTameCover A f 0) (1 - f) = 0 := by
    have := AdjoinRoot.eval₂_root (X ^ 0 - C f : A[X])
    simpa [AdjoinRoot.algebraMap_eq] using this
  exact not_isUnit_zero (h0 ▸ hu.map (algebraMap A (standardTameCover A f 0)))

/-- The root of a cover along an element of the maximal ideal vanishes in its residue field. -/
@[simp]
theorem standardTameCover_residue_root (hf : f ∈ maximalIdeal A) :
    residue (standardTameCover A f e) (AdjoinRoot.root (X ^ e - C f)) = 0 := by
  have he := ne_zero_of_isLocalRing_standardTameCover (A := A) (f := f) (e := e) hf
  have := (monic_X_pow_sub_C f he).finite_adjoinRoot
  have hcomap : (maximalIdeal (standardTameCover A f e)).under A = maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal inferInstance
  rw [residue_eq_zero_iff]
  apply Ideal.IsPrime.mem_of_pow_mem inferInstance e
  rw [AdjoinRoot.root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq]
  rwa [← Ideal.mem_comap, ← Ideal.under_def, hcomap]

/-- The residue field of a local root cover along the maximal ideal is canonically isomorphic to
that of the base. The root reduces to zero, and constants reduce as in `A`. No hypothesis on the
exponent is needed: the cover of exponent `0` is the zero ring, which is not local. -/
noncomputable def standardTameCoverResidueFieldEquiv (hf : f ∈ maximalIdeal A) :
    ResidueField (standardTameCover A f e) ≃+* ResidueField A := by
  let φ : standardTameCover A f e →+* ResidueField A :=
    AdjoinRoot.lift (residue A) 0 (by
      simp [ne_zero_of_isLocalRing_standardTameCover hf, (residue_eq_zero_iff f).mpr hf])
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨a, rfl⟩ := residue_surjective z
    exact ⟨AdjoinRoot.of _ a, by simp [φ]⟩
  have hker : RingHom.ker φ = maximalIdeal (standardTameCover A f e) :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hφ)
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)

/-- The residue-field identification of a root cover preserves the residues of constants. -/
@[simp]
theorem standardTameCoverResidueFieldEquiv_residue_of (hf : f ∈ maximalIdeal A) (a : A) :
    standardTameCoverResidueFieldEquiv hf
      (residue (standardTameCover A f e) (AdjoinRoot.of _ a)) = residue A a := by
  unfold standardTameCoverResidueFieldEquiv
  -- `erw` identifies the residue-field wrapper with the quotient used by the two comparisons.
  erw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, AdjoinRoot.lift_of]

/-- In the inverse residue-field identification, a constant is sent to the same constant. -/
@[simp]
theorem standardTameCoverResidueFieldEquiv_symm_residue (hf : f ∈ maximalIdeal A) (a : A) :
    (standardTameCoverResidueFieldEquiv hf).symm (residue A a) =
      residue (standardTameCover A f e) (AdjoinRoot.of _ a) := by
  apply (standardTameCoverResidueFieldEquiv hf).injective
  simp

/-- A root cover along the maximal ideal has separably closed residue field whenever the
base does. This does not require the exponent to be invertible. -/
theorem standardTameCover_isSepClosed_residueField [IsSepClosed (ResidueField A)]
    (hf : f ∈ maximalIdeal A) :
    IsSepClosed (ResidueField (standardTameCover A f e)) :=
  IsSepClosed.of_ringEquiv (standardTameCoverResidueFieldEquiv hf).symm

end ResidueField

/-- If `A` is a Noetherian local ring, `f ∈ 𝔪_A` is a nonzerodivisor and `A ⧸ (f)` is regular,
then `A[x]/(x^e - f)` is a regular local ring for every `e > 0`, whether or not `e` is invertible
in `A`. In particular it is a domain and a regular ring. -/
theorem standardTameCover_isRegularLocalRing [IsNoetherianRing A]
    (hf : f ∈ IsLocalRing.maximalIdeal A) (hf₀ : f ∈ nonZeroDivisors A) (he : e ≠ 0)
    [IsRegularRing (A ⧸ Ideal.span {f})] :
    IsRegularLocalRing (standardTameCover A f e) := by
  have := standardTameCover_isLocalRing hf he
  have := (monic_X_pow_sub_C f he).finite_adjoinRoot
  have hfm : algebraMap A (standardTameCover A f e) f ∈ IsLocalRing.maximalIdeal _ := by
    rwa [← Ideal.mem_comap, ← Ideal.under_def,
      IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under A (IsLocalRing.maximalIdeal _))]
  have := standardTameCover_isRegularLocalRing_localization hf₀ he _ hfm
  exact .of_ringEquiv
    (IsLocalRing.algEquivLocalizationAtMaximalIdeal A (standardTameCover A f e)).symm.toRingEquiv

/-- If `A` is a Noetherian local ring, `f ∈ 𝔪_A` is a nonzerodivisor and `A ⧸ (f)` is regular,
then `A[x]/(x^e - f)` is integrally closed for every `e > 0`: it is a regular local ring, hence
normal (Stacks, Lemma 10.157.5 (0567)). -/
theorem standardTameCover_isIntegrallyClosed [IsNoetherianRing A]
    (hf : f ∈ IsLocalRing.maximalIdeal A) (hf₀ : f ∈ nonZeroDivisors A) (he : e ≠ 0)
    [IsRegularRing (A ⧸ Ideal.span {f})] :
    IsIntegrallyClosed (standardTameCover A f e) :=
  have := standardTameCover_isRegularLocalRing hf hf₀ he
  inferInstance

end IsLocalRing

end TauCeti
