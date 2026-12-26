/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Regular.RegularSequence

import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Coprime.Lemmas

/-!
# Adic completeness and completion of `A[X] / (f)`

For a monic polynomial `f` over an `I`-adically complete ring `A`, the quotient `AdjoinRoot f` is
finite and free over `A`, hence complete for the extension of `I`.

For any polynomial `f` over a commutative ring `R`, divisibility by a nonzero integer in
`AdjoinRoot f` can be tested after passing to the `p`-adic completions of `R`, for all primes `p`.

The affine blowup `A[X] / (p X - ξ)` is in general not finite over `A`. For a commutative ring `A`
and elements `p, ξ : A`, consider `S = AdjoinRoot (C p * X - C ξ)` and its `(p)`-adic completion
`Â = AdicCompletion (Ideal.span {AdjoinRoot.of _ p}) S`, the general algebraic model of Colmez's
period ring `A_max`.

## Main definitions and results

* `Polynomial.Monic.isAdicComplete_adjoinRoot`: for `f` monic over an `I`-adically complete ring,
  `AdjoinRoot f` is complete for the extension of `I`.
* `AdjoinRoot.natCast_dvd_iff_forall_prime`: divisibility by a nonzero integer in `AdjoinRoot f` is
  detected over the `p`-adic completions of the base.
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
  rw [← map_mul]; congr 1
  have hmk := AdjoinRoot.mk_self (f := C p * X - C ξ)
  rwa [map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, sub_eq_zero] at hmk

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
  obtain ⟨s, hs⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton pS) n y
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective s
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hs
  have hP : P.eval₂ (AdjoinRoot.of (C p * X - C ξ)) (AdjoinRoot.root (C p * X - C ξ)) =
      AdjoinRoot.mk (C p * X - C ξ) P := by
    rw [← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  exact ⟨P, by rwa [← Polynomial.hom_eval₂, hP]⟩

/-- For every `y : Â` and `n : ℕ`, some `p ^ d * (y - p ^ n * w)` lies in the image of `A`. -/
theorem AdicCompletion.exists_algebraMap_eq_pow_mul_sub_adjoinRoot_C_mul_X_sub_C (y : Â) (n : ℕ) :
    ∃ (d : ℕ) (a : A) (w : Â),
      algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a) =
        algebraMap S Â pS ^ d * (y - algebraMap S Â pS ^ n * w) := by
  obtain ⟨s, hs⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton pS) n y
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hs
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
