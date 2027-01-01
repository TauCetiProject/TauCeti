/-
Copyright (c) 2027 TauCeti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.AMax.Frobenius
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax.Basic

/-!
# Injectivity of Frobenius on localized maximal period rings

Frobenius injectivity passes through rationalization and localization at the nonzero
elements of the period line.
In particular, this applies to the integers of a complete algebraically closed perfectoid
field of mixed characteristic `(0, p)`.

## References

* O. Brinon, *On the injectivity of Frobenius on p-adic period rings*,
  Proc. Amer. Math. Soc. **150** (2022), 75–78, Theorem 1.
-/

public noncomputable section

open scoped _root_.NormedField Valued Padic

namespace TauCeti.Perfectoid

section BaseRing

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- Over a `p`-adically complete commutative ring in which the prime `p` is noninvertible,
injectivity
of the integral Frobenius implies injectivity after inverting `p`. -/
theorem BMaxPlus.frobenius_injective_of_injective_frobenius
    (h : Function.Injective (AMax.frobenius p R)) :
    Function.Injective (BMaxPlus.frobenius p R) := by
  rw [BMaxPlus.frobenius_def, Localization.coe_awayNatCastMapₐ]
  exact Localization.awayNatCastMap_injective p h

/-- Over a `p`-adically complete commutative ring in which the prime `p` is noninvertible,
injectivity
of Frobenius on the rational maximal period ring implies injectivity after inverting the nonzero
elements of the period line. -/
theorem BMax.frobenius_injective_of_injective_frobenius
    (h : Function.Injective (BMaxPlus.frobenius p R)) :
    Function.Injective (BMax.frobenius p R) := by
  rw [BMax.frobenius_def]
  apply AlgHom.nonzeroClosureMap_injective_of_map_eq BMaxPlus.mapsTo_frobenius_periodLine h
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    rw [AlgHom.toLinearMap_apply, BMaxPlus.frobenius_eq_of_mem_periodLine p hx]
    simpa only [Algebra.smul_def, map_natCast] using
      (BMaxPlus.periodLine p R).smul_mem (p : ℚ_[p]) hx
  · intro y hy
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hz := (BMaxPlus.periodLine p R).smul_mem (p : ℚ_[p])⁻¹ hy
    refine Submodule.mem_map.mpr ⟨_, hz, ?_⟩
    rw [AlgHom.toLinearMap_apply, BMaxPlus.frobenius_eq_of_mem_periodLine p hz]
    have hcancel : (p : ℚ_[p]) • ((p : ℚ_[p])⁻¹ • y) = y := by
      simp only [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hp, map_one,
        one_mul]
    simpa only [Algebra.smul_def, map_natCast] using hcancel

end BaseRing

variable (p : ℕ) [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [Fact ¬IsUnit (p : 𝒪[K])]

/-- For a complete nontrivially normed ultrametric algebraically closed field of characteristic
zero in which the prime `p` is a nonunit of its valuation ring, Frobenius on the
rational maximal period ring of that
valuation ring is injective. -/
theorem BMaxPlus.frobenius_injective [IsAlgClosed K] :
    Function.Injective (BMaxPlus.frobenius p (𝒪[K])) :=
  BMaxPlus.frobenius_injective_of_injective_frobenius p (AMax.frobenius_injective (K := K) p)

/-- For a complete nontrivially normed ultrametric algebraically closed field of characteristic
zero in which the prime `p` is a nonunit of its valuation ring, Frobenius on the
period localization of the rational maximal period ring of that
valuation ring is injective. -/
theorem BMax.frobenius_injective [IsAlgClosed K] :
    Function.Injective (BMax.frobenius p (𝒪[K])) :=
  BMax.frobenius_injective_of_injective_frobenius p
    (BMaxPlus.frobenius_injective (K := K) p)

end TauCeti.Perfectoid
