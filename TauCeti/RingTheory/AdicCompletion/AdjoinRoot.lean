/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import TauCeti.Algebra.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Coprime
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.RegularSequence
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Adic completeness and completion of `A[X] / (f)`

For a monic polynomial `f` over an `I`-adically complete ring `A`, the quotient `AdjoinRoot f` is
finite and free over `A`, hence complete for the extension of `I`.

For any polynomial `f` over a commutative ring `R`, divisibility by a nonzero integer in
`AdjoinRoot f` can be tested after passing to the `p`-adic completions of `R`, for all primes `p`.
For torsion-free `R` and a cyclotomic polynomial `f = Φ_m`, with root `ζ_m`, the same holds for the
divisibility of power series in `q - ζ_m` over `AdjoinRoot f` by `q - 1`, if for `m = 1` the series
vanishes at `q = 1`. Conversely, elements over all these completions can be approximated modulo a
nonzero integer by one element of `AdjoinRoot f`.

The affine blowup `A[X] / (p X - ξ)` is in general not finite over `A`. For a commutative ring `A`
and elements `p, ξ : A`, consider `S = AdjoinRoot (C p * X - C ξ)` and its `(p)`-adic completion
`Â = AdicCompletion (Ideal.span {AdjoinRoot.of _ p}) S`, the general algebraic model of Colmez's
period ring `A_max`.

## Main definitions and results

* `Polynomial.Monic.isAdicComplete_adjoinRoot`: for `f` monic over an `I`-adically complete ring,
  `AdjoinRoot f` is complete for the extension of `I`.
* `AdjoinRoot.natCast_dvd_iff_forall_prime`: divisibility by a nonzero integer in `AdjoinRoot f` is
  detected over the `p`-adic completions of the base.
* `AdjoinRoot.X_add_C_root_cyclotomic_sub_one_dvd_of_forall_adicCompletion`: for `m ≠ 1`, and
  for `m = 1` if the series vanishes at `q = 1`, the divisibility of a power series in `q - ζ_m` by
  `q - 1` can be tested over the `p`-adic completions of the base.
* `AdjoinRoot.exists_forall_natCast_dvd_sub_map`: elements over quotients of all the
  `p`-adic completions of the base are approximated modulo a nonzero integer by one element of
  `AdjoinRoot f`.
* `AdicCompletion.algebraMap_mul_root_eq_adjoinRoot_C_mul_X_sub_C`: `p · (ξ / p) = ξ` in `Â`.
* `RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_adicCompletion_adjoinRoot_C_mul_X_sub_C`,
  `RingTheory.Sequence.IsWeaklyRegular.isRegular_adicCompletion_adjoinRoot_C_mul_X_sub_C`:
  `[p, ξ]` weakly regular in `A` implies `p` regular on `Â`.
* `AdicCompletion.pow_dvd_of_mem_span_pair_pow_adjoinRoot_C_mul_X_sub_C`: elements of
  `(p, ξ) ^ n` are divisible by `p ^ n` in `Â`.
* `AdicCompletion.exists_pow_dvd_sub_eval₂_root_adjoinRoot_C_mul_X_sub_C`,
  `AdicCompletion.exists_algebraMap_eq_pow_mul_sub_adjoinRoot_C_mul_X_sub_C`: polynomial
  approximation and denominator clearing modulo `p ^ n`.
* `AdicCompletion.liftAdjoinRootCMulXSubC`, `liftAdjoinRootCMulXSubC_algebraMap_of`,
  `liftAdjoinRootCMulXSubC_algebraMap_root`, `ringHom_ext_adjoinRoot_C_mul_X_sub_C`,
  `existsUnique_lift_adjoinRoot_C_mul_X_sub_C`: universal property of `Â`.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.p_mul_X`,
  `New.Period.Amax.p_mem_nonZeroDivisors`, `New.Period.Amax.exists_lift`,
  `New.Period.Amax.p_pow_dvd_of_mem_pow`, `New.Period.Amax.exists_p_pow_dvd_sub_aeval`,
  `New.Period.Amax.exists_algebraMap_eq_p_pow_mul_sub`).
-/

public section

open AdicCompletion Polynomial

/-- For a monic polynomial `f` over an `I`-adically complete ring `A`, the finite free `A`-algebra
`AdjoinRoot f` is complete for the extension of `I`. -/
theorem Polynomial.Monic.isAdicComplete_adjoinRoot {A : Type*} [CommRing A] {f : A[X]}
    (hf : f.Monic) (I : Ideal A) [IsAdicComplete I A] :
    IsAdicComplete (I.map (algebraMap A (AdjoinRoot f))) (AdjoinRoot f) := by
  have := hf.free_adjoinRoot
  have := hf.finite_adjoinRoot
  exact (IsAdicComplete.map_algebraMap_iff _ _).mpr (.of_finite_projective I (AdjoinRoot f))

/-- **Local detection of divisibility by an integer.** Let `f` be a polynomial over `R`, and let
`g p` be its image over the `p`-adic completion `R̂_p` of `R`. A nonzero integer `n` divides an
element of `R[X]/(f)` exactly when, for every prime `p`, it divides its image in `R̂_p[X]/(g p)`. -/
theorem AdjoinRoot.natCast_dvd_iff_forall_prime {R : Type*} [CommRing R] {f : R[X]}
    {g : ∀ p : Nat.Primes, (AdicCompletion (.span {((p : ℕ) : R)}) R)[X]}
    (hg : ∀ p, g p = f.map (algebraMap R _)) {n : ℕ} (hn : n ≠ 0) {a : AdjoinRoot f} :
    (n : AdjoinRoot f) ∣ a ↔
      ∀ p, (n : AdjoinRoot (g p)) ∣ AdjoinRoot.map (algebraMap R _) f (g p) (hg p).dvd a := by
  refine ⟨fun h p ↦ by simpa using _root_.map_dvd (AdjoinRoot.map _ f _ (hg p).dvd) h, fun h ↦
    (TauCeti.natCast_dvd_iff_forall_pow_multiplicity_dvd hn).2 fun p hp ↦ ?_⟩
  -- The reduction of `a` modulo `p ^ k` factors through `R̂_p` and vanishes.
  let P : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
  let k := multiplicity p n
  let π := Ideal.Quotient.mk (Ideal.span {((P : ℕ) : R)} ^ k)
  let ε : AdicCompletion (.span {((P : ℕ) : R)}) R →+* R ⧸ Ideal.span {((P : ℕ) : R)} ^ k :=
    RingHomClass.toRingHom (evalₐ (Ideal.span {((P : ℕ) : R)}) k)
  have hπ : ε.comp (algebraMap R _) = π := RingHom.ext fun r ↦ (evalₐ _ k).commutes r
  have hgπ : f.map π = (g P).map ε := by rw [hg, Polynomial.map_map, hπ]
  have h0 : (p : AdjoinRoot (f.map π)) ^ multiplicity p n = 0 := by
    rw [← map_natCast ((AdjoinRoot.of _).comp π), ← map_pow, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k),
      _root_.map_zero]
  have hcomp : (AdjoinRoot.map ε _ _ hgπ.dvd).comp (AdjoinRoot.map _ f _ (hg P).dvd) =
      AdjoinRoot.map π f _ dvd_rfl := by
    simp only [AdjoinRoot.map_comp_map, hπ]
  have ha : a ∈ RingHom.ker (AdjoinRoot.map π f _ dvd_rfl) := by
    simpa [← hcomp, h0] using _root_.map_dvd (AdjoinRoot.map ε _ _ hgπ.dvd)
      ((TauCeti.natCast_pow_multiplicity_dvd p n).trans (h P))
  rw [AdjoinRoot.ker_map_map_of_surjective Ideal.Quotient.mk_surjective] at ha
  simpa [P, k, Ideal.span_singleton_pow, Ideal.map_span, Ideal.mem_span_singleton] using ha

private theorem X_add_C_root_cyclotomic_sub_one {R : Type*} [CommRing R] (m : ℕ) :
    (PowerSeries.X + PowerSeries.C (AdjoinRoot.root (cyclotomic m R)) - 1 : PowerSeries _) =
      PowerSeries.X - PowerSeries.C (1 - AdjoinRoot.root (cyclotomic m R)) := by
  rw [map_sub, map_one]
  ring

/-- **Divisibility by `q - 1` is local.** Let `R` be torsion-free as a `ℤ`-module. A power series
over `R[X]/(Φ_m)` in the variable `q - ζ_m`, which vanishes at `q = 1` if `m = 1`, is divisible by
`q - 1` as soon as its image over the `p`-adic completion of `R` is, for every prime `p`. -/
theorem AdjoinRoot.X_add_C_root_cyclotomic_sub_one_dvd_of_forall_adicCompletion
    {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R] {m : ℕ}
    {f : PowerSeries (AdjoinRoot (cyclotomic m R))}
    (h1 : m = 1 → PowerSeries.constantCoeff f = 0)
    (h : ∀ p : Nat.Primes, PowerSeries.X + PowerSeries.C (AdjoinRoot.root _) - 1 ∣
      PowerSeries.map (AdjoinRoot.map (algebraMap R (AdicCompletion (.span {((p : ℕ) : R)}) R)) _ _
        (map_cyclotomic m _).symm.dvd) f) :
    PowerSeries.X + PowerSeries.C (AdjoinRoot.root (cyclotomic m R)) - 1 ∣ f := by
  obtain rfl | hm0 := eq_or_ne m 0
  · have := subsingleton_adjoinRoot_cyclotomic_zero R
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain rfl | hm := eq_or_ne m 1
  · rw [root_adjoinRoot_cyclotomic_one, map_one, add_sub_cancel_right]
    exact PowerSeries.X_dvd_iff.2 (h1 rfl)
  -- For `m ≠ 1`, the element `1 - ζ_m` divides the integer `m`, and divisibility by a nonzero
  -- integer is local.
  let j (p : Nat.Primes) := AdjoinRoot.map
    (algebraMap R (AdicCompletion (.span {((p : ℕ) : R)}) R)) _ _ (map_cyclotomic m _).symm.dvd
  have hj (p : Nat.Primes) : j p (1 - AdjoinRoot.root _) = 1 - AdjoinRoot.root _ := by simp [j]
  rw [X_add_C_root_cyclotomic_sub_one]
  refine PowerSeries.X_sub_C_dvd_of_forall_X_sub_C_dvd_map j (fun p ↦ ?_) (fun b hb ↦ ?_) fun p ↦ ?_
  · have := AdicCompletion.isTorsionFree_int_span_natCast (M := R) (p : ℕ) (R := R)
    rw [hj]
    exact ((cyclotomic.monic _ _).isRegular_natCast_adjoinRoot hm0).left.of_dvd
      (one_sub_root_adjoinRoot_cyclotomic_dvd _ hm)
  · -- If `m = (1 - ζ_m) d`, then `1 - ζ_m` divides `b` exactly when `m` divides `d b`.
    obtain ⟨d, hd⟩ := one_sub_root_adjoinRoot_cyclotomic_dvd R hm
    have hd' : IsLeftRegular d := ((cyclotomic.monic m R).isRegular_natCast_adjoinRoot
      hm0).left.of_dvd (Dvd.intro_left _ hd.symm)
    obtain ⟨c, hc⟩ := (AdjoinRoot.natCast_dvd_iff_forall_prime (a := d * b)
        (fun _ ↦ (map_cyclotomic m _).symm) hm0).2 fun p ↦ by
      rw [← map_natCast (j p), hd, map_mul, mul_comm, map_mul]
      exact mul_dvd_mul_left _ (hb p)
    exact ⟨c, hd' (by dsimp only; rw [hc, hd]; ring)⟩
  · rw [hj, ← X_add_C_root_cyclotomic_sub_one]
    exact h p

/-- **Simultaneous approximation modulo an integer.** Let `f` be a polynomial over `R`. For every
prime `p` let `σ p : R̂_p → B p` be a surjective ring homomorphism from the `p`-adic completion of
`R`, and let `g p` be the image of `f` over `B p`. For every nonzero integer `n` and all elements
`z p` of `(B p)[X]/(g p)`, some element of `R[X]/(f)` is congruent to every `z p` modulo `n`. -/
theorem AdjoinRoot.exists_forall_natCast_dvd_sub_map {R : Type*} [CommRing R] {f : R[X]}
    {B : Nat.Primes → Type*} [∀ p, CommRing (B p)]
    {σ : ∀ p : Nat.Primes, AdicCompletion (.span {((p : ℕ) : R)}) R →+* B p}
    (hσ : ∀ p, Function.Surjective (σ p)) {g : ∀ p, (B p)[X]}
    (hg : ∀ p, g p = f.map ((σ p).comp (algebraMap R _))) {n : ℕ} (hn : n ≠ 0)
    (z : ∀ p, AdjoinRoot (g p)) :
    ∃ a : AdjoinRoot f, ∀ p, (n : AdjoinRoot (g p)) ∣
      z p - AdjoinRoot.map ((σ p).comp (algebraMap R _)) f (g p) (hg p).dvd a := by
  -- Represent every `z p` by a polynomial `h p`, and approximate the coefficients of degree less
  -- than `N`, which are all coefficients of the finitely many `h p` with `p ∣ n`.
  choose h hh using fun p ↦ AdjoinRoot.mk_surjective (z p)
  have hfin : {p : Nat.Primes | (p : ℕ) ∣ n}.Finite :=
    ((Set.finite_le_nat n).preimage Subtype.val_injective.injOn).subset
      fun p hp ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp
  obtain ⟨N, hN⟩ := (hfin.image fun p ↦ (h p).natDegree).bddAbove
  choose b hb using fun p i ↦ hσ p ((h p).coeff i)
  choose c hc using fun i ↦ exists_forall_natCast_dvd_sub_algebraMap hn fun p ↦ b p i
  refine ⟨∑ i ∈ Finset.range (N + 1), AdjoinRoot.of f (c i) * AdjoinRoot.root f ^ i, fun p ↦ ?_⟩
  by_cases hp : (p : ℕ) ∣ n
  · have hz : z p = ∑ i ∈ Finset.range (N + 1),
        AdjoinRoot.of (g p) (σ p (b p i)) * AdjoinRoot.root (g p) ^ i := by
      rw [← hh p, (h p).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hN ⟨p, hp, rfl⟩))]
      simp [hb]
    -- The difference is a sum over `i` of multiples of the images of `b p i - c i`.
    have hsub : z p - AdjoinRoot.map ((σ p).comp (algebraMap R _)) f (g p) (hg p).dvd
        (∑ i ∈ Finset.range (N + 1), AdjoinRoot.of f (c i) * AdjoinRoot.root f ^ i) =
          ∑ i ∈ Finset.range (N + 1),
            (AdjoinRoot.of (g p)).comp (σ p) (b p i - algebraMap R _ (c i)) *
              AdjoinRoot.root (g p) ^ i := by
      simp [hz, sub_mul]
    rw [hsub]
    refine Finset.dvd_sum fun i _ ↦ .mul_right ?_ _
    simpa using _root_.map_dvd ((AdjoinRoot.of (g p)).comp (σ p)) (hc i p)
  · -- If `p ∤ n`, then `n` is a unit in the `p`-adic completion.
    have hu : IsUnit (n : AdicCompletion (.span {((p : ℕ) : R)}) R) :=
      TauCeti.Ring.isUnit_natCast_of_coprime_of_mem_jacobson
        (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self _))
        ((Nat.Prime.coprime_iff_not_dvd p.property).2 hp)
    simpa using (hu.map ((AdjoinRoot.of (g p)).comp (σ p))).dvd

section

variable {A : Type*} [CommRing A] (p ξ : A)

local notation3 "S" => AdjoinRoot (C p * X - C ξ)
local notation3 "pS" => AdjoinRoot.of (C p * X - C ξ) p
local notation3 "J" => Ideal.span ({pS} : Set S)
local notation3 "Â" => AdicCompletion J S

/-- In the `(p)`-adic completion of `A[X] / (p X - ξ)`, `p` times the root equals `ξ`. -/
theorem AdicCompletion.algebraMap_mul_root_eq_adjoinRoot_C_mul_X_sub_C :
    algebraMap S Â pS * algebraMap S Â (AdjoinRoot.root (C p * X - C ξ)) =
      algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) ξ) := by
  rw [← map_mul, AdjoinRoot.of_mul_root_C_mul_X_sub_C]

variable {p ξ}

/-- If `[p, ξ]` is weakly regular in `A`, then `p` is regular on the `(p)`-adic completion `Â`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_adicCompletion_adjoinRoot_C_mul_X_sub_C
    (hreg : RingTheory.Sequence.IsWeaklyRegular A [p, ξ]) : IsSMulRegular Â pS := by
  have hS : IsSMulRegular S pS := by
    simpa [IsSMulRegular, Algebra.smul_def, AdjoinRoot.algebraMap_eq] using
      hreg.isSMulRegular_adjoinRoot_C_mul_X_sub_C
  exact hS.adicCompletion

/-- If `[p, ξ]` is weakly regular in `A`, then the image of `p` is a regular element of `Â`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isRegular_adicCompletion_adjoinRoot_C_mul_X_sub_C
    (hreg : RingTheory.Sequence.IsWeaklyRegular A [p, ξ]) :
    _root_.IsRegular (algebraMap S Â pS) := by
  have hreg' : IsSMulRegular Â pS :=
    RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_adicCompletion_adjoinRoot_C_mul_X_sub_C hreg
  exact (Commute.isRegular_iff fun _ ↦ Commute.all _ _).mpr fun _ _ h ↦
    hreg' (by simpa [Algebra.smul_def] using h)

/-- Elements of `(p, ξ) ^ n` in `A` become divisible by `p ^ n` in `Â`. -/
theorem AdicCompletion.pow_dvd_of_mem_span_pair_pow_adjoinRoot_C_mul_X_sub_C {n : ℕ} {a : A}
    (ha : a ∈ Ideal.span ({p, ξ} : Set A) ^ n) :
    algebraMap S Â pS ^ n ∣ algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a) := by
  let φ : A →+* Â := (algebraMap S Â).comp (AdjoinRoot.of (C p * X - C ξ))
  have hle : Ideal.span ({p, ξ} : Set A) ≤ (Ideal.span {algebraMap S Â pS}).comap φ := by
    rw [Ideal.span_le]
    rintro x (hx | hx)
    · rw [hx]; exact Ideal.mem_span_singleton_self _
    · rw [hx, SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
      exact ⟨algebraMap S Â (AdjoinRoot.root (C p * X - C ξ)),
        (algebraMap_mul_root_eq_adjoinRoot_C_mul_X_sub_C p ξ).symm⟩
  simpa [φ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
    Ideal.le_comap_pow φ n (Ideal.pow_right_mono hle n ha)

/-- Every element of `Â` is congruent modulo `p ^ n` to a polynomial in `ξ / p` over `A`. -/
theorem AdicCompletion.exists_pow_dvd_sub_eval₂_root_adjoinRoot_C_mul_X_sub_C (y : Â) (n : ℕ) :
    ∃ P : A[X], algebraMap S Â pS ^ n ∣
      y - P.eval₂ ((algebraMap S Â).comp (AdjoinRoot.of (C p * X - C ξ)))
        (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ))) := by
  obtain ⟨s, hs⟩ := AdicCompletion.exists_algebraMap_pow_dvd_sub y n
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective s
  have hP : P.eval₂ (AdjoinRoot.of (C p * X - C ξ)) (AdjoinRoot.root (C p * X - C ξ)) =
      AdjoinRoot.mk (C p * X - C ξ) P := by
    rw [← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  exact ⟨P, by rwa [← Polynomial.hom_eval₂, hP]⟩

/-- For every `y : Â` and `n : ℕ`, some `p ^ d * (y - p ^ n * w)` lies in the image of `A`. -/
theorem AdicCompletion.exists_algebraMap_eq_pow_mul_sub_adjoinRoot_C_mul_X_sub_C (y : Â) (n : ℕ) :
    ∃ (d : ℕ) (a : A) (w : Â),
      algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a) =
        algebraMap S Â pS ^ d * (y - algebraMap S Â pS ^ n * w) := by
  obtain ⟨s, hs⟩ := AdicCompletion.exists_algebraMap_pow_dvd_sub y n
  obtain ⟨w, hw⟩ := hs
  obtain ⟨d, a, ha⟩ := AdjoinRoot.exists_of_pow_mul_eq_of_C_mul_X_sub_C s
  refine ⟨d, a, w, ?_⟩
  have hmap := congrArg (algebraMap S Â) ha
  rw [map_mul, map_pow, map_pow] at hmap
  rw [← hmap, ← hw, sub_sub_cancel]

/-- The canonical lift `Â →+* R` of a ring map `f : A →+* R` into an `(f p)`-adically complete ring
`R`, sending `ξ / p` to `x` when `f ξ = f p * x`. -/
noncomputable def AdicCompletion.liftAdjoinRootCMulXSubC {R : Type*} [CommRing R] (f : A →+* R)
    [IsAdicComplete (Ideal.span {f p}) R] (x : R) (hξ : f ξ = f p * x) : Â →+* R :=
  let F₀ : S →+* R := AdjoinRoot.lift f x (by simp [hξ])
  have hle : J ≤ (Ideal.span {f p}).comap F₀.toIntAlgHom := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]; simp [F₀]
  (AdicCompletion.ofAlgEquiv (Ideal.span {f p})).symm.toRingHom.comp
    (AdicCompletion.mapₐ F₀.toIntAlgHom hle).toRingHom

/-- `liftAdjoinRootCMulXSubC` extends `f` on the image of `A`. -/
@[simp]
theorem AdicCompletion.liftAdjoinRootCMulXSubC_algebraMap_of {R : Type*} [CommRing R] (f : A →+* R)
    [IsAdicComplete (Ideal.span {f p}) R] (x : R) (hξ : f ξ = f p * x) (a : A) :
    liftAdjoinRootCMulXSubC f x hξ (algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a)) = f a := by
  unfold liftAdjoinRootCMulXSubC
  exact (congrArg (AdicCompletion.ofAlgEquiv (Ideal.span {f p})).symm
    (AdicCompletion.mapₐ_of _ _ (AdjoinRoot.of (C p * X - C ξ) a))).trans (by simp)

/-- `liftAdjoinRootCMulXSubC` sends the image of the root `ξ / p` to `x`. -/
@[simp]
theorem AdicCompletion.liftAdjoinRootCMulXSubC_algebraMap_root {R : Type*} [CommRing R]
    (f : A →+* R) [IsAdicComplete (Ideal.span {f p}) R] (x : R) (hξ : f ξ = f p * x) :
    liftAdjoinRootCMulXSubC f x hξ (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ))) = x := by
  unfold liftAdjoinRootCMulXSubC
  exact (congrArg (AdicCompletion.ofAlgEquiv (Ideal.span {f p})).symm
    (AdicCompletion.mapₐ_of _ _ (AdjoinRoot.root (C p * X - C ξ)))).trans (by simp)

/-- Two ring maps `G, H : Â →+* R` into an `(r)`-adically separated ring `R` sending `p` into
`(r)` are equal if they agree on `A` and on the root `ξ / p`. -/
theorem AdicCompletion.ringHom_ext_adjoinRoot_C_mul_X_sub_C {R : Type*} [CommRing R] {r : R}
    [IsHausdorff (Ideal.span {r}) R] {G H : Â →+* R} (hGp : G (algebraMap S Â pS) = r)
    (hA : ∀ a : A, G (algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a)) =
      H (algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a)))
    (hroot : G (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ))) =
      H (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ)))) : G = H := by
  have hHp : H (algebraMap S Â pS) = r := (hA p).symm.trans hGp
  have hG : Ideal.map (algebraMap S Â) J ≤ (Ideal.span {r}).comap G := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hGp]
    exact Ideal.mem_span_singleton_self r
  have hH : Ideal.map (algebraMap S Â) J ≤ (Ideal.span {r}).comap H := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hHp]
    exact Ideal.mem_span_singleton_self r
  exact AdicCompletion.ringHom_ext (Submodule.fg_span_singleton pS) hG hH
    (AdjoinRoot.ringHom_ext (RingHom.ext hA) hroot)

/-- **Universal property of `Â`.** A ring map `f : A →+* R` into an `(f p)`-adically complete ring
with `f ξ = f p * x` extends uniquely to `Â →+* R` sending `ξ / p` to `x`. -/
theorem AdicCompletion.existsUnique_lift_adjoinRoot_C_mul_X_sub_C {R : Type*} [CommRing R]
    (f : A →+* R) [IsAdicComplete (Ideal.span {f p}) R] (x : R) (hξ : f ξ = f p * x) :
    ∃! F : Â →+* R,
      (∀ a : A, F (algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a)) = f a) ∧
        F (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ))) = x :=
  ⟨liftAdjoinRootCMulXSubC f x hξ,
    ⟨liftAdjoinRootCMulXSubC_algebraMap_of f x hξ, liftAdjoinRootCMulXSubC_algebraMap_root f x hξ⟩,
    fun _ ⟨hGa, hGr⟩ ↦ ringHom_ext_adjoinRoot_C_mul_X_sub_C (hGa p)
      (fun a ↦ (hGa a).trans (liftAdjoinRootCMulXSubC_algebraMap_of f x hξ a).symm)
      (hGr.trans (liftAdjoinRootCMulXSubC_algebraMap_root f x hξ).symm)⟩

end
