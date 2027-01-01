/-
Copyright (c) 2027 TauCeti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.AMax.Frobenius
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax.Basic
import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.Perfectoid.Pair

/-!
# Injectivity of Frobenius on localized maximal period rings

For the integers of a complete algebraically closed perfectoid field, Frobenius stays injective
after inverting p and after inverting the period line.

## References

* O. Brinon, *On the injectivity of Frobenius on p-adic period rings*,
  Proc. Amer. Math. Soc. **150** (2022), 75–78, Theorem 1.
-/

public noncomputable section

open _root_.WittVector
open scoped _root_.NormedField Valued

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidTateRing p K] [CharZero K]
  [Fact ¬IsUnit (p : 𝒪[K])] [IsAdicComplete (Ideal.span {(p : 𝒪[K])}) (𝒪[K])]

local notation "D" => AMax p (𝒪[K])

/-- Frobenius on the rational maximal period ring of the integers of a complete algebraically
closed perfectoid field is injective. -/
theorem BMaxPlus.frobenius_injective [IsAlgClosed K] :
    Function.Injective (BMaxPlus.frobenius p (𝒪[K])) := by
  refine IsLocalization.injective_of_map_algebraMap_zero
    (M := Submonoid.powers (p : D)) (BMaxPlus p (𝒪[K]))
    (BMaxPlus.frobenius p (𝒪[K])).toRingHom fun a ha => ?_
  have hφ : AMax.frobenius p (𝒪[K]) a = 0 := by
    apply BMaxPlus.algebraMap_injective p (𝒪[K])
    rw [map_zero, ← BMaxPlus.frobenius_algebraMap]
    exact ha
  have ha₀ : a = 0 := by
    apply AMax.frobenius_injective (K := K) p
    rw [map_zero]
    exact hφ
  rw [ha₀, map_zero]

/-- Frobenius on the localized maximal period ring of the integers of a complete algebraically
closed perfectoid field is injective. -/
theorem BMax.frobenius_injective [IsAlgClosed K] :
    Function.Injective (BMax.frobenius p (𝒪[K])) := by
  obtain ⟨ξ, _, _, hξ⟩ :=
    Huber.IsRingOfIntegralElements.exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta
      (p := p) (Huber.isRingOfIntegralElements_integer K)
  have hker : (RingHom.ker (fontaineTheta (𝒪[K]) p)).IsPrincipal := ⟨ξ, hξ⟩
  refine IsLocalization.injective_of_map_algebraMap_zero
    (M := (BMaxPlus.periodLine p (𝒪[K])).nonzeroClosure) (BMax p (𝒪[K]))
    (BMax.frobenius p (𝒪[K])).toRingHom fun a ha => ?_
  have hφ : BMaxPlus.frobenius p (𝒪[K]) a = 0 := by
    apply BMax.algebraMap_injective p hker
    rw [map_zero, ← BMax.frobenius_algebraMap]
    exact ha
  have ha₀ : a = 0 := by
    apply BMaxPlus.frobenius_injective (K := K) p
    rw [map_zero]
    exact hφ
  rw [ha₀, map_zero]

end TauCeti.Perfectoid
