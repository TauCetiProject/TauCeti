/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Principal-adic completion of the affine blowup `A[X] / (p X - ξ)`

For a commutative ring `A` and elements `p, ξ : A`, consider `S = AdjoinRoot (C p * X - C ξ)` and
its `(p)`-adic completion `Â = AdicCompletion (Ideal.span {AdjoinRoot.of _ p}) S`, the general
algebraic model of Colmez's period ring `A_max`.

## Main results

* `AdicCompletion.algebraMap_mul_root_eq`: `p · (ξ / p) = ξ` in `Â`.
* `AdicCompletion.isSMulRegular_adjoinRoot_C_mul_X_sub_C`,
  `AdicCompletion.isRegular_adjoinRoot_C_mul_X_sub_C`: `[p, ξ]` weakly regular implies `p` regular.
* `AdicCompletion.pow_dvd_of_mem_span_pair_pow`: elements of `(p, ξ) ^ n` are divisible by `p ^ n`.
* `AdicCompletion.exists_pow_dvd_sub_eval₂_root`, `AdicCompletion.exists_algebraMap_eq_pow_mul_sub`:
  polynomial approximation and denominator clearing modulo `p ^ n`.
* `AdicCompletion.existsUnique_lift_adjoinRoot_C_mul_X_sub_C`: universal property of `Â`.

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

namespace AdicCompletion

variable {A : Type*} [CommRing A] (p ξ : A)

local notation3 "S" => AdjoinRoot (C p * X - C ξ)
local notation3 "pS" => AdjoinRoot.of (C p * X - C ξ) p
local notation3 "J" => Ideal.span ({pS} : Set S)
local notation3 "Â" => AdicCompletion J S

/-- In the `(p)`-adic completion of `A[X] / (p X - ξ)`, `p` times the root equals `ξ`. -/
theorem algebraMap_mul_root_eq :
    algebraMap S Â pS * algebraMap S Â (AdjoinRoot.root (C p * X - C ξ)) =
      algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) ξ) := by
  rw [← map_mul]; congr 1
  have hmk := AdjoinRoot.mk_self (f := C p * X - C ξ)
  rwa [map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, sub_eq_zero] at hmk

variable {p ξ}

/-- If `[p, ξ]` is weakly regular in `A`, then `p` is regular on `Â`. -/
theorem isSMulRegular_adjoinRoot_C_mul_X_sub_C
    (hreg : RingTheory.Sequence.IsWeaklyRegular A [p, ξ]) : IsSMulRegular Â pS := by
  have hS : IsSMulRegular S pS := by
    simpa [IsSMulRegular, Algebra.smul_def, AdjoinRoot.algebraMap_eq] using
      hreg.isSMulRegular_adjoinRoot_C_mul_X_sub_C
  exact hS.adicCompletion

/-- If `[p, ξ]` is weakly regular in `A`, then the image of `p` is a regular element of `Â`. -/
theorem isRegular_adjoinRoot_C_mul_X_sub_C
    (hreg : RingTheory.Sequence.IsWeaklyRegular A [p, ξ]) : IsRegular (algebraMap S Â pS) :=
  IsRegular.adicCompletion <|
    (Commute.isRegular_iff fun _ ↦ Commute.all _ _).mpr fun _ _ h ↦
      hreg.isSMulRegular_adjoinRoot_C_mul_X_sub_C (by
        simpa [Algebra.smul_def, AdjoinRoot.algebraMap_eq] using h)

/-- Elements of `(p, ξ) ^ n` in `A` become divisible by `p ^ n` in `Â`. -/
theorem pow_dvd_of_mem_span_pair_pow {n : ℕ} {a : A} (ha : a ∈ Ideal.span ({p, ξ} : Set A) ^ n) :
    algebraMap S Â pS ^ n ∣ algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a) := by
  let φ : A →+* Â := (algebraMap S Â).comp (AdjoinRoot.of (C p * X - C ξ))
  have hle : Ideal.span ({p, ξ} : Set A) ≤ (Ideal.span {algebraMap S Â pS}).comap φ := by
    rw [Ideal.span_le]
    rintro x (hx | hx)
    · rw [hx]; exact Ideal.mem_span_singleton_self _
    · rw [hx, SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
      exact ⟨algebraMap S Â (AdjoinRoot.root (C p * X - C ξ)), (algebraMap_mul_root_eq p ξ).symm⟩
  simpa [φ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
    Ideal.le_comap_pow φ n (Ideal.pow_right_mono hle n ha)

/-- Every element of `Â` is congruent modulo `p ^ n` to a polynomial in `ξ / p` over `A`. -/
theorem exists_pow_dvd_sub_eval₂_root (y : Â) (n : ℕ) :
    ∃ P : A[X], algebraMap S Â pS ^ n ∣
      y - P.eval₂ ((algebraMap S Â).comp (AdjoinRoot.of (C p * X - C ξ)))
        (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ))) := by
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (eval J S n y)
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective s
  have hev : eval J S n (algebraMap S Â (AdjoinRoot.mk (C p * X - C ξ) P)) =
      Submodule.Quotient.mk (AdjoinRoot.mk (C p * X - C ξ) P) := eval_of J S n _
  have hmem : y - algebraMap S Â (AdjoinRoot.mk (C p * X - C ξ) P) ∈
      J ^ n • (⊤ : Submodule S Â) := by
    rw [pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton pS), LinearMap.mem_ker, map_sub,
      hev, hs, sub_self]
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨w, -, hw⟩ := hmem
  have hP : P.eval₂ (AdjoinRoot.of (C p * X - C ξ)) (AdjoinRoot.root (C p * X - C ξ)) =
      AdjoinRoot.mk (C p * X - C ξ) P := by
    rw [← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  exact ⟨P, w, by rw [← Polynomial.hom_eval₂, hP, ← hw, Algebra.smul_def, map_pow]⟩

/-- For every `y : Â` and `n : ℕ`, some `p ^ d * (y - p ^ n * w)` lies in the image of `A`. -/
theorem exists_algebraMap_eq_pow_mul_sub (y : Â) (n : ℕ) :
    ∃ (d : ℕ) (a : A) (w : Â),
      algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a) =
        algebraMap S Â pS ^ d * (y - algebraMap S Â pS ^ n * w) := by
  obtain ⟨P, w, hw⟩ := exists_pow_dvd_sub_eval₂_root (p := p) (ξ := ξ) y n
  let φ : A →+* Â := (algebraMap S Â).comp (AdjoinRoot.of (C p * X - C ξ))
  have hscale := scaleRoots_eval₂_mul (p := P) φ (algebraMap S Â (AdjoinRoot.root _)) p
  have hφ : φ p * algebraMap S Â (AdjoinRoot.root (C p * X - C ξ)) = φ ξ :=
    algebraMap_mul_root_eq p ξ
  rw [hφ, Polynomial.eval₂_hom] at hscale
  exact ⟨P.natDegree, (P.scaleRoots p).eval ξ, w, by simpa [φ, sub_sub_cancel, ← hw] using hscale⟩

/-- **Universal property of `Â`.** A ring map `f : A →+* R` into an `(f p)`-adically complete ring
with `f ξ = f p * x` extends uniquely to `Â →+* R` sending `ξ / p` to `x`. -/
theorem existsUnique_lift_adjoinRoot_C_mul_X_sub_C {R : Type*} [CommRing R] (f : A →+* R)
    [IsAdicComplete (Ideal.span {f p}) R] (x : R) (hξ : f ξ = f p * x) :
    ∃! F : Â →+* R,
      (∀ a : A, F (algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a)) = f a) ∧
        F (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ))) = x := by
  let F₀ : S →+* R := AdjoinRoot.lift f x (by simp [hξ])
  have hle : J ≤ (Ideal.span {f p}).comap F₀.toIntAlgHom := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]; simp [F₀]
  let e : R ≃ₐ[R] AdicCompletion (Ideal.span {f p}) R :=
    AdicCompletion.ofAlgEquiv (Ideal.span {f p})
  let F : Â →+* R := e.symm.toRingHom.comp (AdicCompletion.mapₐ F₀.toIntAlgHom hle).toRingHom
  have hFS (s : S) : F (algebraMap S Â s) = F₀ s :=
    (congrArg e.symm (AdicCompletion.mapₐ_of F₀.toIntAlgHom hle s)).trans (e.symm_apply_apply _)
  have hFa (a : A) : F (algebraMap S Â (AdjoinRoot.of (C p * X - C ξ) a)) = f a := by
    simp [hFS, F₀]
  have hFr : F (algebraMap S Â (AdjoinRoot.root (C p * X - C ξ))) = x := by simp [hFS, F₀]
  refine ⟨F, ⟨hFa, hFr⟩, fun G ⟨hGa, hGr⟩ ↦ RingHom.ext fun y ↦
    (IsHausdorff.eq_iff_smodEq (I := Ideal.span {f p})).mpr fun n ↦ ?_⟩
  obtain ⟨P, w, hw⟩ := exists_pow_dvd_sub_eval₂_root (p := p) (ξ := ξ) y n
  rw [SModEq.sub_mem, eq_add_of_sub_eq' hw, map_add, map_mul, map_pow, map_add, map_mul, map_pow,
    Polynomial.hom_eval₂, Polynomial.hom_eval₂, hGa p, hFa p, hGr, hFr,
    RingHom.ext (f := G.comp _) hGa, RingHom.ext (f := F.comp _) hFa,
    add_sub_add_left_eq_sub, ← mul_sub, smul_eq_mul, Ideal.mul_top]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (f p)) n)

end AdicCompletion
