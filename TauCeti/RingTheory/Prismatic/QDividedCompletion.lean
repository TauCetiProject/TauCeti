/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardBasisCompletion
public import TauCeti.RingTheory.Prismatic.QDividedFrobenius
public import TauCeti.RingTheory.Prismatic.RootExponents

import Mathlib.Algebra.CharP.Lemmas
import TauCeti.Algebra.Ring.QIntegerUnit
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# The completed q-divided root algebra

We compute the Nygaard steps of the completed algebra on the monomials
`Y^i / [⌊i⌋]_q!`, for `i ∈ ℕ[1/p]`, with Frobenius induced from the ambient field
and multiplication by `p` on exponents. The graded image is cut out by the
half-open interval `[0, p * (n+1))` of exponents. This is the algebra calculation in
Bhatt and Scholze, *Prisms and prismatic cohomology*, Lemma 12.7.
-/

public noncomputable section

namespace TauCeti.Prismatic

open QCrys Ideal Nygaard rootExponents

variable {A : Type*} [CommRing A] {q : A} {p : ℕ} {φ : A ≃+* A}

private theorem qInteger_pow_sub_mem (hp : p.Prime) (q : A) (n : ℕ) :
    qInteger q n ^ p - qInteger (q ^ p) n ∈ span {(p : A)} := by
  induction n with
  | zero => simp [hp.ne_zero]
  | succ n ih =>
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (qInteger q n) (q ^ n)
    rw [qInteger_succ, qInteger_succ, hr, ← pow_mul, mul_comm n p, pow_mul,
      add_sub_right_comm, add_sub_add_right_eq_sub]
    refine add_mem ih (mem_span_singleton.mpr ?_)
    rw [mul_assoc, mul_assoc]
    exact dvd_mul_right _ _

/-- Frobenius and its inverse are continuous for the `(p, [p]_q)`-adic topology. -/
theorem map_span_qInteger (hp : p.Prime) (hq : φ q = q ^ p) :
    let I := span {(p : A), qInteger q p}
    I.map φ ≤ I ∧ I ^ (1 + p) ≤ I.map φ := by
  intro I
  have hc : qInteger q p ^ p - φ (qInteger q p) ∈ span {(p : A)} := by
    rw [map_qInteger, hq]
    exact qInteger_pow_sub_mem hp q p
  refine ⟨?_, span_pair_pow_le_map_of_sub_mem (φ := φ.toRingHom) (map_natCast φ p) hc⟩
  have hpI : (p : A) ∈ I := subset_span (by simp)
  have hdI : qInteger q p ∈ I := subset_span (by simp)
  have h := (span_singleton_le_iff_mem I).mpr hpI hc
  change (span {(p : A), qInteger q p}).map φ ≤ I
  rw [map_span, Set.image_pair, RingHom.coe_coe, map_natCast, span_insert, sup_le_iff,
    span_singleton_le_iff_mem, span_singleton_le_iff_mem]
  exact ⟨hpI, (Submodule.sub_mem_iff_right _ (I.pow_mem_of_mem hdI p hp.pos)).mp h⟩

/-- Multiplication by `p` carries all blocks through weight `n` to the indicated interval. -/
theorem rootExponents.scale_image (hp : 0 < p) (n : ℕ) :
    (scale hp).toEquiv '' {i | weight i ≤ n} =
      {i : rootExponents p | (i : ℚ≥0) < ↑(p * (n + 1))} := by
  ext i
  obtain ⟨j, rfl⟩ := (scale hp).surjective i
  rw [Equiv.image_eq_preimage_symm]
  change weight ((scale hp).symm (scale hp j)) ≤ n ↔ _
  rw [AddEquiv.symm_apply_apply, Set.mem_ofPred_eq, ← weight_lt_iff, mul_comm p,
    ← Nat.div_lt_iff_lt_mul hp, weight_scale_div]
  omega

namespace QDividedAlgebra

variable (hp : p.Prime) (hq : φ q = q ^ p) (hd : IsLeftRegular (qInteger q p))

local notation "δ" => qInteger q p
local notation "I" => span {(p : A), δ}

/-- The completion ideal is finitely generated. -/
theorem fg_span_qInteger (p : ℕ) (q : A) : (span {(p : A), qInteger q p}).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)

variable [IsAdicComplete (span {(p : A), qInteger q p}) A]

include hp in
/-- The denominators prime to `p` are units by adic completeness. -/
theorem isUnit_qInteger (k : ℕ) (hk : ¬p ∣ k) : IsUnit (qInteger q k) :=
  isUnit_qInteger_of_mem_jacobson (IsAdicComplete.le_jacobson I (subset_span (by simp)))
    (hp.coprime_iff_not_dvd.mpr hk).symm

variable (K : Type*) [Field K] [Algebra A K]

include hp hq hd in
/-- Regularity of the prism generator rules out zero factorials in the base. -/
theorem qFactorial_ne_zero [Nontrivial A] (n : ℕ) : qFactorial q n ≠ 0 :=
  (isLeftRegular_qFactorial hp.ne_one hq (isUnit_qInteger hp) hd n).ne_zero

variable [FaithfulSMul A K]

local notation "B" => algebra K q (@weight p)
local notation "C" => AdicCompletion (Ideal.map (algebraMap A B) I) B
local notation "D" => algebraMap A C δ
local notation "σₚ" => scale hp.pos
local notation "b" => basis K add_weight_le (fun i : rootExponents p ↦
  @qFactorial_ne_zero A _ q p φ hp hq hd _ (RingHom.domain_nontrivial (algebraMap A K)) (weight i))

/-- The normalized monomials give a topological basis after completion. -/
def completedBasis : AdicBasis (rootExponents p) I C :=
  extendedBasis (b) (fg_span_qInteger p q)

@[simp]
theorem completedBasis_b (i : rootExponents p) :
    (completedBasis hp hq hd K).b i = algebraMap B C (generator K q weight i) := by
  rw [completedBasis, extendedBasis_b, basis_apply]

@[simp]
theorem completedBasis_coord_algebraMap (i : rootExponents p) (x : B) :
    (completedBasis hp hq hd K).coord i (algebraMap B C x) = (b).repr x i :=
  extendedBasis_coord_algebraMap _ _ i x

/-- Multiplication by the normalized monomial of exponent `p * m` carries each
basis element of the bottom block to the corresponding basis element of block
`m`, up to a unit of the base ring. -/
theorem completedBasis_block_mul
    (m : ℕ) (j : {j : rootExponents p // weight j < p}) :
    let c := completedBasis hp hq hd K
    let e := blockEquiv hp.pos
    ∃ u : Aˣ, c.b (e (0, j)) * c.b (↑(p * m)) = (u : A) • c.b (e (m, j)) := by
  have := (algebraMap A K).domain_nontrivial
  have hu : ∀ k : ℕ, ¬p ∣ k → IsUnit (qInteger q k) := isUnit_qInteger hp
  have hj := isUnit_qFactorial_of_div_eq_zero hu (Nat.div_eq_of_lt j.property)
  have ha : Associated (qFactorial q (weight j.val) * qFactorial q (p * m))
      (qFactorial q (weight j.val + p * m)) := by
    rw [Nat.mul_comm p m, Nat.add_comm (weight j.val)]
    exact (associated_unit_mul_left _ _ hj).trans
      (associated_qFactorial_mul_add hu m j.property).symm
  obtain ⟨u, hu'⟩ := ha
  have hm : generator K q weight j.val * generator K q weight (↑(p * m) : rootExponents p) =
      (u : A) • generator K q weight (j.val + (↑(p * m) : rootExponents p)) := by
    apply generator_mul K (qFactorial_ne_zero hp hq hd _)
    rw [weight_add_natCast, weight_natCast, hu']
  intro c e
  refine ⟨u, ?_⟩
  unfold c e
  rw [blockEquiv_apply, blockEquiv_apply, mul_zero, Nat.cast_zero, add_zero, completedBasis_b,
    completedBasis_b, completedBasis_b, ← map_mul, hm, Algebra.smul_def, map_mul,
    Algebra.smul_def, ← IsScalarTower.algebraMap_apply A (algebra K q (@weight p))]

include hp hq hd in
/-- Regularity of the generator persists in the completed root algebra. -/
theorem isRegular_completed : IsRegular D := by
  have : IsAdicComplete I C := (IsAdicComplete.map_algebraMap_iff I C (S := B)).mp
    (AdicCompletion.isAdicComplete ((fg_span_qInteger p q).map _))
  rw [Commute.isRegular_iff (Commute.all _), isLeftRegular_iff, isSMulRegular_algebraMap_iff]
  exact (completedBasis hp hq hd K).isSMulRegular hd

variable {K} {f : K →+* K} (hf : ∀ a, f (algebraMap A K a) = algebraMap A K (φ a))

/-- The endomorphism of the integral root algebra induced from the coefficient field. -/
def rootFrobenius : B →+* B := by
  have := (algebraMap A K).domain_nontrivial
  exact frobenius (φ := φ.toRingHom) (σ := (σₚ).toAddMonoidHom) hf
    (fun i ↦ qFactorial_ne_zero hp hq hd (weight (σₚ i))) hq (isUnit_qInteger hp)
    (weight_scale_div hp.pos)

local notation "Φ" => rootFrobenius hp hq hd hf

@[simp]
theorem rootFrobenius_algebraMap (a : A) :
    Φ (algebraMap A B a) = algebraMap A B (φ a) := by
  unfold rootFrobenius
  exact frobenius_algebraMap _ _ _ _ _ a

private theorem rootFrobenius_basis (i : rootExponents p) :
    ∃ u : Aˣ, Φ ((b) i) = ((u : A) * δ ^ weight i) • (b) (σₚ i) := by
  rw [basis_apply, basis_apply, rootFrobenius]
  exact frobenius_generator _ _ _ _ _ i

/-- Extension to the `(p, [p]_q)`-adic completion. -/
def completedFrobenius : C →+* C :=
  extension (rootFrobenius_algebraMap hp hq hd hf) (map_span_qInteger hp hq).1

local notation "Ψ" => completedFrobenius hp hq hd hf

@[simp]
theorem completedFrobenius_algebraMap (x : B) :
    Ψ (algebraMap B C x) = algebraMap B C (Φ x) :=
  extension_algebraMap _ _ _

/-- The extended Frobenius carries each normalized monomial to its scaled monomial
times a unit and exactly the predicted power of the prism generator. -/
theorem completedFrobenius_generator (i : rootExponents p) :
    ∃ u : Aˣ, Ψ (algebraMap B C (generator K q weight i)) =
      ((u : A) * δ ^ weight i) • algebraMap B C (generator K q weight (σₚ i)) := by
  obtain ⟨u, hu⟩ := rootFrobenius_basis hp hq hd hf i
  rw [basis_apply, basis_apply] at hu
  refine ⟨u, ?_⟩
  rw [completedFrobenius_algebraMap, hu, Algebra.smul_def, map_mul, Algebra.smul_def,
    IsScalarTower.algebraMap_apply A B C]

/-- Every normalized monomial belongs to its predicted step in the completed algebra. -/
theorem generator_mem_fil_completed (i : rootExponents p) :
    algebraMap B C (generator K q weight i) ∈ fil Ψ (span {D}) (weight i) := by
  obtain ⟨u, he⟩ := completedFrobenius_generator hp hq hd hf i
  rw [mem_fil_span_singleton_iff, he, Algebra.smul_def, map_mul, map_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

variable (hdiv : ∀ k : ℕ, ∃ l : ℕ, ∀ a, qInteger q p * a ∈
  span {(p : A), qInteger q p} ^ l → a ∈ span {(p : A), qInteger q p} ^ k)

include hdiv in
/-- The completed step is freely parametrized by decaying families indexed by the
root exponents. Continuous division holds for a regular pair by
`RingTheory.Sequence.IsWeaklyRegular.exists_pow_mem_of_mul_mem`. -/
theorem mem_fil_completed_iff {x : C} {n : ℕ} :
    let c := completedBasis hp hq hd K
    x ∈ fil Ψ (span {D}) n ↔ ∃! z, ∀ i,
      c.coord i x = qInteger (φ.symm q) p ^ (n - weight i) * c.coord i z := by
  intro c
  rw [← map_qInteger]
  exact mem_fil_extension_iff (rootFrobenius_algebraMap hp hq hd hf) (map_span_qInteger hp hq).1
    (b) (fg_span_qInteger p q) (σ := (σₚ).toEquiv) (rootFrobenius_basis hp hq hd hf)
    hdiv (map_span_qInteger hp hq).2

include hdiv in
/-- The graded image is the closed span of the reductions of exactly those monomials
with exponent in `[0, p * (n+1))`, in the full completed q-divided root algebra. -/
theorem range_grDividedFrobenius_completed (n : ℕ) :
    let π := Ideal.Quotient.mk (span {D})
    Set.range (grDividedFrobenius Ψ (isRegular_completed hp hq hd K) n) =
      (↑(⨅ k : ℕ, Submodule.span A ((fun i ↦ π (algebraMap B C (generator K q weight i))) ''
        {i : rootExponents p | (i : ℚ≥0) < ↑(p * (n + 1))}) ⊔
          I ^ k • (⊤ : Submodule A (C ⧸ span {D}))) : Set (C ⧸ span {D})) := by
  have h := range_grDividedFrobenius_extension (rootFrobenius_algebraMap hp hq hd hf)
    (map_span_qInteger hp hq).1 (b) (fg_span_qInteger p q) (σ := (σₚ).toEquiv)
    (rootFrobenius_basis hp hq hd hf) hdiv (map_span_qInteger hp hq).2
    (isRegular_completed hp hq hd K) n
  simp only [scale_image, basis_apply] at h
  exact h

end QDividedAlgebra

end TauCeti.Prismatic
