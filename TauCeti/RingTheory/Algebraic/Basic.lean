/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import TauCeti.Algebra.Module.Submodule.Saturation
import Mathlib.Algebra.Polynomial.Roots

/-!
# Transcendental elements under translations, algebra maps, and automorphisms

Adding a base-ring constant does not change transcendence, over an arbitrary commutative ring and
in an arbitrary ring algebra (`TauCeti.transcendental_add_algebraMap_iff`). Neither does applying an
injective algebra homomorphism (`TauCeti.transcendental_algHom_iff`), the transcendental counterpart
of Mathlib's `isAlgebraic_algHom_iff`, nor, in a field, inversion
(`TauCeti.transcendental_inv_iff`, `Transcendental.inv`). A transcendental element over a nontrivial
ring is not a root of unity (`Transcendental.pow_ne_one`). In a division ring, a dilation `a y` of a
transcendental element `y` never agrees with an inversion `b / y`
(`Transcendental.algebraMap_mul_ne_algebraMap_div`).
An algebraic extension of scalars without zero divisors also preserves transcendence
under an injective algebra map into a common overring, and so does a nonconstant polynomial
with coefficients in a field, mapped into an algebra (`Transcendental.aeval_map`).
An element of an algebra finite free over a commutative `k`-algebra `F` that is transcendental over
the field `k` has a characteristic polynomial over `F` with a coefficient transcendental over `k`
(`Transcendental.exists_transcendental_coeff_charpoly_lmul`).
Dually, every root in `A` of a polynomial over `R` is algebraic over `R`
(`isAlgebraic_of_mem_aroots`).
The kernel of an algebra map into a domain algebraic over the base field is a maximal ideal
(`AlgHom.ker_isMaximal_of_isAlgebraic`).
In a domain `A` faithful over `R`, the iterates of an `R`-algebra endomorphism on an algebraic
element eventually collide (`IsAlgebraic.exists_pow_apply_eq_of_algHom`), every algebraic element is
fixed by some positive power of any `R`-algebra automorphism
(`IsAlgebraic.exists_pow_apply_eq_self_of_algEquiv`), and an element moved by every positive power
of an `R`-algebra automorphism is transcendental over `R`
(`AlgEquiv.transcendental_of_forall_pow_algEquiv_ne_self`).
In a linearly ordered algebra over a field `K`, a positive element algebraic over `K` is not
infinitesimal over `K`: it is greater than `|x|` for some nonzero `x` in `K`
(`IsAlgebraic.exists_ne_zero_abs_algebraMap_lt`).
Over a domain, a finite sum of algebraic elements is algebraic (`IsAlgebraic.sum`).
A retract `R` of a ring `A` without zero divisors is algebraically closed in `A`: a retraction
`A → R` fixes every element algebraic over `R` (`IsAlgebraic.algebraMap_apply_of_leftInverse`).
If `x` is a root of a polynomial `P` of degree `d` whose leading coefficient is a nonzerodivisor,
then every element of `R[x]` has a multiple by a nonzerodivisor of `R` in the `R`-span of
`1, x, …, x ^ (d - 1)` (`Submodule.adjoin_le_saturation_span_range_natDegree`), the
counterpart for non-monic `P` of Mathlib's `Submodule.span_range_natDegree_eq_adjoin`. The same
holds for the `R[x]`-span of a family `v` in a module and the `R`-span of the elements `x ^ i • v j`
(`Submodule.span_adjoin_le_saturation_span_range_natDegree`).
-/

public section

open Polynomial

/-- A root in `A` of a polynomial over `R` is algebraic over `R`. -/
theorem isAlgebraic_of_mem_aroots {R A : Type*} [CommRing R] [CommRing A] [IsDomain A]
    [Algebra R A] {p : R[X]} {x : A} (hx : x ∈ p.aroots A) : IsAlgebraic R x :=
  ⟨p, fun hp ↦ by simp [hp] at hx, (mem_aroots'.1 hx).2⟩

/-- The kernel of an `F`-algebra map into a (not necessarily commutative) domain algebraic over
the field `F` is a maximal ideal, since every nonzero element of the image is integral over `F`,
hence a unit in the image. -/
theorem AlgHom.ker_isMaximal_of_isAlgebraic {F A E : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring E] [IsDomain E] [Algebra F E] [Algebra.IsAlgebraic F E] (ψ : A →ₐ[F] E) :
    (RingHom.ker (ψ : A →+* E)).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [RingHom.mem_ker], fun J a hle ha haJ ↦ ?_⟩
  -- `ψ a` is a nonzero element of the domain `ψ.range` integral over `F`, so a unit there.
  have hint : IsIntegral F (ψ.rangeRestrict a) :=
    (isIntegral_algHom_iff ψ.range.val Subtype.val_injective).1
      (Algebra.IsAlgebraic.isAlgebraic (ψ a)).isIntegral
  obtain ⟨⟨_, hb'⟩, hb⟩ :=
    (hint.isUnit (by simpa [Subtype.ext_iff, RingHom.mem_ker] using ha)).exists_left_inv
  obtain ⟨b, rfl⟩ := ψ.mem_range.1 hb'
  have hba : b * a - 1 ∈ RingHom.ker (ψ : A →+* E) := by
    simpa [RingHom.mem_ker, sub_eq_zero, Subtype.ext_iff] using hb
  simpa using J.sub_mem (J.mul_mem_left b haJ) (hle hba)

section Transcendental

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {x : A}

namespace TauCeti

/-- Translating an element by a constant does not change whether it is transcendental. -/
@[simp]
theorem transcendental_add_algebraMap_iff (c : R) :
    Transcendental R (x + algebraMap R A c) ↔ Transcendental R x := by
  have key {y : A} (c : R) (hy : Transcendental R y) : Transcendental R (y + algebraMap R A c) := by
    rw [transcendental_iff] at hy ⊢
    intro p hp
    apply (comp_X_add_C_eq_zero_iff (t := c)).mp
    apply hy
    simpa only [aeval_comp, map_add, aeval_X, aeval_C] using hp
  exact ⟨fun h ↦ by simpa using key (-c) h, key c⟩

/-- An injective algebra homomorphism does not change whether an element is transcendental. -/
theorem transcendental_algHom_iff {B G : Type*} [Ring B] [Algebra R B] [FunLike G A B]
    [AlgHomClass G R A B] (f : G) (hf : Function.Injective f) :
    Transcendental R (f x) ↔ Transcendental R x :=
  (isAlgebraic_algHom_iff (AlgHom.ofClass f) hf).not

/-- In a field, the inverse of an element is transcendental exactly when the element is: the
transcendental counterpart of Mathlib's `IsAlgebraic.inv_iff`. -/
@[simp]
theorem transcendental_inv_iff {K : Type*} [Field K] [Algebra R K] {y : K} :
    Transcendental R y⁻¹ ↔ Transcendental R y :=
  IsAlgebraic.inv_iff.not

end TauCeti

namespace Transcendental

/-- The inverse of a transcendental element of a field is transcendental. -/
theorem inv {K : Type*} [Field K] [Algebra R K] {y : K} (hy : Transcendental R y) :
    Transcendental R y⁻¹ :=
  TauCeti.transcendental_inv_iff.mpr hy

/-- **A transcendental element is not a root of unity**: if `x` is transcendental over a nontrivial
commutative ring `R`, then `x ^ n ≠ 1` for every `n > 0`. -/
theorem pow_ne_one [Nontrivial R] (hx : Transcendental R x) {n : ℕ} (hn : 0 < n) : x ^ n ≠ 1 :=
  fun h ↦ hx.pow hn (h ▸ isAlgebraic_one)

/-- **A dilation never agrees with an inversion at a transcendental element.** For `y`
transcendental over a commutative ring `R` in a division ring `K` and `a ≠ 0`, `a y ≠ b / y`:
otherwise the nonzero polynomial `a X² - b` would vanish at `y`. -/
theorem algebraMap_mul_ne_algebraMap_div {K : Type*} [DivisionRing K] [Algebra R K] {y : K}
    (hy : Transcendental R y) {a : R} (ha : a ≠ 0) (b : R) :
    algebraMap R K a * y ≠ algebraMap R K b / y := by
  have := nontrivial_of_ne a 0 ha
  intro h
  have heval : Polynomial.aeval y (C a * X ^ 2) = Polynomial.aeval y (C b) := by
    simpa [pow_two, mul_assoc] using (eq_div_iff hy.ne_zero).mp h
  have hcoeff := congrArg (·.coeff 2) ((transcendental_iff_injective.mp hy) heval)
  exact ha (by simpa using hcoeff)

/-- An algebraic extension of scalars without zero divisors preserves transcendence after an
injective algebra map into a common overring. -/
theorem algebraMap_of_isAlgebraic {R S A B : Type*}
    [CommRing R] [CommRing S] [NoZeroDivisors S] [CommRing A] [Ring B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B] [Algebra.IsAlgebraic R S]
    [FaithfulSMul A B] {x : A} (hx : Transcendental R x) :
    Transcendental S (algebraMap A B x) :=
  ((transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective A B)).2 hx).extendScalars S

/-- A nonconstant polynomial with coefficients in a field `K`, mapped into a `K`-algebra `R`,
carries an element transcendental over `R` to a transcendental element. -/
theorem aeval_map {K : Type*} [Field K] [Algebra K R] (hx : Transcendental R x)
    {q : K[X]} (hq : 0 < q.natDegree) :
    Transcendental R (Polynomial.aeval x (q.map (algebraMap K R))) := by
  cases subsingleton_or_nontrivial R
  · exact is_transcendental_of_subsingleton (R := R) _
  exact hx.aeval _ (by rw [natDegree_map]; exact hq.ne') (by
    rw [leadingCoeff_map]
    exact IsUnit.mem_nonZeroDivisors <|
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hq)).isUnit.map _)

/-- **A transcendental element has a transcendental characteristic coefficient**: if `z` lies in a
(not necessarily commutative) algebra `A` that is finite free over a commutative `k`-algebra `F`,
and is transcendental over the field `k`, then some coefficient of the characteristic polynomial of
`z` over `F` is transcendental over `k`. Otherwise `z` would be a root of a monic polynomial with
coefficients integral over `k`. -/
theorem exists_transcendental_coeff_charpoly_lmul {k F A : Type*} [Field k] [CommRing F]
    [Ring A] [Algebra k F] [Algebra F A] [Algebra k A] [IsScalarTower k F A] [Module.Free F A]
    [Module.Finite F A] {z : A} (hz : Transcendental k z) :
    ∃ i, Transcendental k ((Algebra.lmul F A z).charpoly.coeff i) := by
  by_contra! h
  -- As in Mathlib's `IsIntegral.of_aeval_monic_of_isIntegral_coeff`, the characteristic
  -- polynomial lifts to a monic polynomial over the integral closure of `k` in `F`, which has
  -- `z` as a root.
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic
    (f := algebraMap (integralClosure k F) F) (p := (Algebra.lmul F A z).charpoly)
    ((lifts_iff_coeff_lifts _).2 fun i ↦
      ⟨⟨_, (mem_integralClosure_iff k F).2 (h i).isIntegral⟩, rfl⟩)
    (LinearMap.charpoly_monic _)
  refine hz (IsIntegral.isAlgebraic (isIntegral_trans (A := integralClosure k F) z
    ⟨q, hqm, ?_⟩))
  rw [← aeval_def, ← aeval_map_algebraMap F, hq, Algebra.aeval_self_charpoly_lmul]

end Transcendental

end Transcendental

/-- Over a domain `R`, a finite sum of elements algebraic over `R` is algebraic over `R`. -/
theorem IsAlgebraic.sum {R S ι : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    {s : Finset ι} {f : ι → S} (hf : ∀ i ∈ s, IsAlgebraic R (f i)) :
    IsAlgebraic R (∑ i ∈ s, f i) :=
  Subalgebra.sum_mem (Subalgebra.algebraicClosure R S) hf

/-- **A retract of a ring without zero divisors is algebraically closed in it**: a ring homomorphism
`ψ : A → R` that is a left inverse of `algebraMap R A` fixes every element of `A` algebraic over
`R`. In particular such an element lies in the image of `R`. -/
theorem IsAlgebraic.algebraMap_apply_of_leftInverse {R A : Type*} [CommRing R] [Ring A]
    [NoZeroDivisors A] [Algebra R A] {ψ : A →+* R} (hψ : Function.LeftInverse ψ (algebraMap R A))
    {a : A} (ha : IsAlgebraic R a) : algebraMap R A (ψ a) = a := by
  by_contra h
  have hx : a + algebraMap R A (-ψ a) ≠ 0 := by
    rwa [map_neg, ← sub_eq_add_neg, sub_ne_zero, ne_comm]
  -- `a - ψ a` is algebraic over `R` and killed by `ψ`, but divides a nonzero element of `R`
  have halg : IsAlgebraic R (a + algebraMap R A (-ψ a)) :=
    of_not_not fun h ↦ (TauCeti.transcendental_add_algebraMap_iff _).mp h ha
  obtain ⟨r, hr, hdvd⟩ := halg.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hx)
  refine hr ?_
  simpa [hψ _] using map_dvd ψ hdvd

namespace IsAlgebraic

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A]

/-- In a domain `A` faithful over `R`, the iterates of an `R`-algebra endomorphism `σ : A →ₐ[R] A`
on an algebraic element `x` eventually repeat. -/
theorem exists_pow_apply_eq_of_algHom {x : A} (hx : IsAlgebraic R x) (σ : A →ₐ[R] A) :
    ∃ i j : ℕ, i < j ∧ (σ ^ i) x = (σ ^ j) x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  have hx_mem : x ∈ p.rootSet A :=
    mem_rootSet'.2 ⟨(Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective R A)).2 hp0, hpx⟩
  obtain ⟨i, j, hij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (⟨(σ ^ n) x, rootSet_maps_to' id (σ ^ n) hx_mem⟩ : p.rootSet A))
  rcases lt_or_gt_of_ne hij.1 with hlt | hgt
  · exact ⟨i, j, hlt, congrArg Subtype.val hij.2⟩
  · exact ⟨j, i, hgt, (congrArg Subtype.val hij.2).symm⟩

/-- In a domain `A` faithful over `R`, every element algebraic over `R` is fixed by some nonzero
power of any `R`-algebra automorphism `σ : A ≃ₐ[R] A`. -/
theorem exists_pow_apply_eq_self_of_algEquiv {x : A} (hx : IsAlgebraic R x) (σ : A ≃ₐ[R] A) :
    ∃ n : ℕ, n ≠ 0 ∧ (σ ^ n) x = x := by
  obtain ⟨i, j, hij, heq⟩ := hx.exists_pow_apply_eq_of_algHom σ.toAlgHom
  simp only [AlgHom.coe_pow, AlgEquiv.coe_toAlgHom, ← AlgEquiv.coe_pow] at heq
  refine ⟨j - i, Nat.sub_ne_zero_of_lt hij, (σ ^ i).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hij.le, heq]

/-- Let `A` be a linearly ordered ring that is an algebra over a field `K`. For every positive
`ε` in `A` algebraic over `K` there is a nonzero `x` in `K` with `|x| < ε` in `A`. No order on `K`
is involved. -/
theorem exists_ne_zero_abs_algebraMap_lt {K A : Type*} [Field K] [Ring A] [LinearOrder A]
    [IsStrictOrderedRing A] [Algebra K A] {ε : A} (hε : IsAlgebraic K ε) (hε0 : 0 < ε) :
    ∃ x : K, x ≠ 0 ∧ |algebraMap K A x| < ε := by
  rcases lt_or_ge 1 ε with h1 | h1
  · exact ⟨1, one_ne_zero, by simpa using h1⟩
  -- Since `0 < ε ≤ 1`, every polynomial expression in `ε` is bounded by an element of `K`.
  have hbound (q : K[X]) : ∃ y : K, |aeval ε q| ≤ algebraMap K A y := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨⟨y, hy⟩, z, hz⟩ := hp, hq
      exact ⟨y + z, by simpa only [map_add] using (abs_add_le _ _).trans (add_le_add hy hz)⟩
    | monomial n a =>
      refine ⟨a ^ 2 + 1, ?_⟩
      rw [aeval_monomial, abs_mul, abs_pow, abs_of_pos hε0, map_add, map_pow, map_one, ← sq_abs]
      refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hε0.le h1)).trans ?_
      rcases le_total |algebraMap K A a| 1 with ha | ha
      · exact ha.trans (le_add_of_nonneg_left (sq_nonneg _))
      · exact (le_self_pow₀ ha two_ne_zero).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨t, ht, r, hr0, hr⟩ :=
    hε.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hε0.ne')
  obtain ⟨q, rfl⟩ := Algebra.adjoin_mem_exists_aeval K _ ht
  obtain ⟨y, hy⟩ := hbound q
  have hlt : |aeval ε q| < algebraMap K A (y + 1) := by
    simpa only [map_add, map_one] using hy.trans_lt (lt_add_one _)
  have hy0 : 0 < algebraMap K A (y + 1) := (abs_nonneg _).trans_lt hlt
  have hy1 : y + 1 ≠ 0 := fun h ↦ by simp [h] at hy0
  -- The image of `r` in `A` is `ε q(ε)`; divide `r` by the bound `y + 1`.
  refine ⟨r / (y + 1), div_ne_zero hr0 hy1, lt_of_mul_lt_mul_right ?_ hy0.le⟩
  calc |algebraMap K A (r / (y + 1))| * algebraMap K A (y + 1)
      = |algebraMap K A r| := by
        rw [← abs_of_pos hy0, ← abs_mul, ← map_mul, div_mul_cancel₀ _ hy1]
    _ = ε * |aeval ε q| := by rw [← hr, abs_mul, abs_of_pos hε0]
    _ < ε * algebraMap K A (y + 1) := mul_lt_mul_of_pos_left hlt hε0

end IsAlgebraic

namespace AlgEquiv

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A]

/-- In a domain `A` faithful over `R`, an element moved by every positive power of an `R`-algebra
automorphism `σ : A ≃ₐ[R] A` is transcendental over `R`. -/
theorem transcendental_of_forall_pow_algEquiv_ne_self (σ : A ≃ₐ[R] A) {x : A}
    (h : ∀ n : ℕ, n ≠ 0 → (σ ^ n) x ≠ x) : Transcendental R x :=
  fun hx ↦ let ⟨n, hn0, hnx⟩ := hx.exists_pow_apply_eq_self_of_algEquiv σ; h n hn0 hnx

end AlgEquiv

/-- An element transcendental over the source ring cannot come from an algebraic
intermediate ring. -/
theorem RingHom.notMem_range_of_isAlgebraic_of_transcendental_comp
    {K L M : Type*} [CommRing K] [CommRing L] [CommRing M]
    (φ : K →+* L) (ψ : L →+* M)
    (halg : letI := φ.toAlgebra; Algebra.IsAlgebraic K L) {t : M}
    (htr : letI := (ψ.comp φ).toAlgebra
      Transcendental K t) :
    t ∉ Set.range ψ := by
  rintro ⟨u, rfl⟩
  let := φ.toAlgebra; let := (ψ.comp φ).toAlgebra; let := ψ.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact htr ((halg.isAlgebraic u).algebraMap (A := M))

open scoped nonZeroDivisors in
/-- If `x` is a root of a polynomial `P` whose leading coefficient is a nonzerodivisor, then every
element of `R[x]` has a multiple by a nonzerodivisor of `R` in the `R`-span of the powers `x ^ i`,
`i < P.natDegree`. This is the counterpart for non-monic `P` of
`Submodule.span_range_natDegree_eq_adjoin`. -/
theorem Submodule.adjoin_le_saturation_span_range_natDegree {R A : Type*} [CommRing R]
    [Ring A] [Algebra R A] {x : A} {P : R[X]} (hP : P.leadingCoeff ∈ R⁰)
    (hPx : aeval x P = 0) :
    Subalgebra.toSubmodule (Algebra.adjoin R {x}) ≤
      saturation R⁰ (span R (Set.range fun i : Fin P.natDegree ↦ x ^ (i : ℕ))) := by
  set T := saturation R⁰ (span R (Set.range fun i : Fin P.natDegree ↦ x ^ (i : ℕ)))
  have hpow (n : ℕ) : x ^ n ∈ T := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    by_cases hn : n < P.natDegree
    · exact mem_saturation_of_mem (subset_span ⟨⟨n, hn⟩, rfl⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
    -- Multiplying `P(x) = 0` by `x ^ m` expresses `c • x ^ (d + m)` through lower powers.
    have key : P.leadingCoeff • x ^ (P.natDegree + m) =
        -∑ i ∈ Finset.range P.natDegree, P.coeff i • x ^ (m + i) := by
      have h := congrArg (x ^ m * ·) hPx
      simp only [aeval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, mul_zero] at h
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, pow_add]
      · rw [mul_smul_comm, ← pow_add, add_comm]
    refine mem_saturation_of_smul_mem (dvd_refl _) hP ?_
    rw [key]
    exact T.neg_mem (T.sum_mem fun i hi ↦
      T.smul_mem _ (ih _ (by have := Finset.mem_range.mp hi; omega)))
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  rintro _ ⟨Q, rfl⟩
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]
  exact T.sum_mem fun i _ ↦ T.smul_mem _ (hpow i)

open scoped nonZeroDivisors in
/-- If `x` is a root of a polynomial `P` whose leading coefficient is a nonzerodivisor, then every
element of the `R[x]`-span of a family `v` in an `A`-module has a multiple by a nonzerodivisor of
`R` in the `R`-span of the elements `x ^ i • v j`, `i < P.natDegree`. -/
theorem Submodule.span_adjoin_le_saturation_span_range_natDegree {R A M ι : Type*} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {x : A} {P : R[X]} (hP : P.leadingCoeff ∈ R⁰) (hPx : aeval x P = 0) (v : ι → M) :
    (span (Algebra.adjoin R {x}) (Set.range v)).restrictScalars R ≤
      saturation R⁰
        (span R (Set.range fun ij : Fin P.natDegree × ι ↦ x ^ (ij.1 : ℕ) • v ij.2)) := by
  intro y hy
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  obtain ⟨r, hr, hra⟩ := mem_saturation_iff.mp
    (adjoin_le_saturation_span_range_natDegree hP hPx (a j).property)
  refine mem_saturation_iff.mpr ⟨r, hr, ?_⟩
  dsimp only
  rw [Subalgebra.smul_def, ← smul_assoc]
  simpa only [Set.range_smul_range] using
    smul_mem_span_smul_of_mem hra (Set.mem_range_self (f := v) j)
