/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Unital retractions and extended-coordinate approximation for `I`-adic topological bases

This file develops algebra retractions and extended-coordinate approximation for an `I`-adic
topological basis `c : TauCeti.AdicBasis ι I A`.

* `TauCeti.AdicBasis.coord_one`, `TauCeti.AdicBasis.coord_algebraMap`,
  `TauCeti.AdicBasis.coord_algebraMap_ne`, `TauCeti.AdicBasis.algebraMap_injective`,
  `TauCeti.exists_adicBasis_b_eq_one`: unital `I`-adic topological bases (`c.b i₀ = 1`) and the
  resulting `S`-linear retraction `c.coord i₀` of `algebraMap S A`.
* `TauCeti.AdicBasis.pow_smul_eq_algebraMap_add_of_le`,
  `TauCeti.AdicBasis.eventually_sub_sum_extendedCoord_mem`,
  `TauCeti.AdicBasis.mem_of_extendedCoord_mem`,
  `TauCeti.AdicBasis.eq_zero_of_forall_extendedCoord_eq_zero`,
  `TauCeti.AdicBasis.eq_of_forall_extendedCoord_eq`: extended-coordinate approximation, submodule
  membership, and uniqueness on an enlargement `B` with an `A`-submodule `M` and a scalar `r : S`
  acting regularly on `B`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicHodge/Kisin/Charts.lean` (`New.Lift.Chart.exists_adicBasis_coord_eq_self`,
`New.Lift.Chart.coord₀_coe`) and `src/Lib/PadicHodge/Kisin/Bicommutant.lean`
(`New.Lift.Chart.eventually_approx_sum_extendedCoord`), generalized from `c.S`, `A_inf`, `A_max`,
and `B⁺` to arbitrary algebras, `A`-submodules, and scalars acting regularly on `B`.
-/

public section

open Ideal Submodule

namespace TauCeti.AdicBasis

section Algebra

variable {ι S A : Type*} [CommRing S] [Ring A] [Algebra S A] {I : Ideal S} (c : AdicBasis ι I A)

/-- If `c.b i₀ = 1`, then `c.coord i₀` evaluates to `1` at `1 : A`. -/
@[simp]
theorem coord_one {i₀ : ι} (hi₀ : c.b i₀ = 1) : c.coord i₀ 1 = 1 :=
  hi₀ ▸ c.coord_b_self i₀

/-- If `c.b i₀ = 1`, then `c.coord i₀` is an `S`-linear left inverse of `algebraMap S A`. -/
@[simp]
theorem coord_algebraMap {i₀ : ι} (hi₀ : c.b i₀ = 1) (s : S) :
    c.coord i₀ (algebraMap S A s) = s := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, c.coord_one hi₀, smul_eq_mul, mul_one]

/-- If `c.b i₀ = 1`, then every coordinate `c.coord i` with `i ≠ i₀` vanishes on
`algebraMap S A`. -/
theorem coord_algebraMap_ne {i₀ i : ι} (hi₀ : c.b i₀ = 1) (hi : i ≠ i₀) (s : S) :
    c.coord i (algebraMap S A s) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← hi₀, c.coord_b_ne hi, smul_zero]

/-- If `1` occurs among the basis vectors of an `I`-adic topological basis of `A` over `S`, then
`algebraMap S A` is injective. -/
theorem algebraMap_injective {i₀ : ι} (hi₀ : c.b i₀ = 1) : Function.Injective (algebraMap S A) :=
  Function.LeftInverse.injective (c.coord_algebraMap hi₀)

end Algebra

/-- Scaling an approximation `r ^ j • z = algebraMap A B a + r ^ (j + m) • w` up to any
exponent `k ≥ j`. -/
theorem pow_smul_eq_algebraMap_add_of_le {S A B : Type*} [CommRing S] [CommRing A] [Ring B]
    [Algebra S A] [Algebra S B] [Algebra A B] [IsScalarTower S A B]
    {r : S} {z w : B} {a : A} {j k m : ℕ} (hj : j ≤ k)
    (hz : r ^ j • z = algebraMap A B a + r ^ (j + m) • w) :
    r ^ k • z = algebraMap A B (r ^ (k - j) • a) + r ^ (k + m) • w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hmap : algebraMap A B (r ^ d • a) = r ^ d • algebraMap A B a :=
    map_smul (IsScalarTower.toAlgHom S A B) (r ^ d) a
  simp only [add_tsub_cancel_left, hmap, pow_add, mul_comm (r ^ j), mul_smul, hz, smul_add,
    add_assoc]

section ExtendedCoord

variable {ι S A B : Type*} [CommRing S] [CommRing A] [Ring B] [Algebra S A] [Algebra S B]
  [Algebra A B] [IsScalarTower S A B] {I : Ideal S} (c : AdicBasis ι I A)
  {M : Submodule A B} {r : S} {extCoord : ι → B →ₗ[S] B}
  (hr : IsSMulRegular B r)
  (hext_alg : ∀ i (a : A), extCoord i (algebraMap A B a) = algebraMap S B (c.coord i a))
  (hext_mem : ∀ i {w : B}, w ∈ M → extCoord i w ∈ M)
  (hI : ∀ n : ℕ, ∃ N : ℕ,
    ∀ a ∈ I ^ N • (⊤ : Submodule S A), ∃ b ∈ M, algebraMap A B a = r ^ n • b)

include hr hext_alg hext_mem hI

/-- **Extended-coordinate approximation.** If each `r ^ n • M` contains the image of `I ^ N • A`
for some `N` and `r ^ k • y = algebraMap A B a + r ^ (k + m) • w` with `w ∈ M`, then eventually
`y - ∑ i ∈ F, c.b i • extCoord i y ∈ r ^ m • M`. -/
theorem eventually_sub_sum_extendedCoord_mem {y : B} {m : ℕ}
    (happrox : ∃ (k : ℕ) (a : A), ∃ w ∈ M, r ^ k • y = algebraMap A B a + r ^ (k + m) • w) :
    ∀ᶠ F : Finset ι in Filter.atTop,
      ∃ w' ∈ M, y - ∑ i ∈ F, c.b i • extCoord i y = r ^ m • w' := by
  obtain ⟨k, a, w, hw, hy⟩ := happrox
  obtain ⟨N, hN⟩ := hI (k + m)
  filter_upwards [c.eventually_sub_sum_mem a N] with F hF
  obtain ⟨b, hbM, hb⟩ := hN _ hF
  let T : B →ₗ[S] B :=
    LinearMap.id - ∑ i ∈ F, (Algebra.lmul S B (algebraMap A B (c.b i))).comp (extCoord i)
  have hT_apply (x : B) : T x = x - ∑ i ∈ F, c.b i • extCoord i x := by simp [T, Algebra.smul_def]
  have hT_alg : T (algebraMap A B a) = r ^ (k + m) • b := by
    rw [hT_apply, ← hb, map_sub, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hmap : algebraMap A B (c.coord i a • c.b i) = c.coord i a • algebraMap A B (c.b i) :=
      map_smul (IsScalarTower.toAlgHom S A B) _ _
    rw [hext_alg, hmap, Algebra.smul_def, Algebra.smul_def, Algebra.commutes]
  refine ⟨T w + b,
    add_mem (hT_apply w ▸ sub_mem hw (sum_mem fun i _ ↦ M.smul_mem _ (hext_mem i hw))) hbM, ?_⟩
  rw [← hT_apply]
  have hEq : r ^ k • T y = r ^ k • (r ^ m • (T w + b)) := by
    rw [← T.map_smul, hy, map_add, hT_alg, T.map_smul]
    simp only [smul_add, pow_add, mul_smul]
    abel
  exact hr.pow k hEq

/-- If `r ^ k • y` agrees with an element of `A` modulo `r ^ (k + m) • M` for some `k`, then any
`A`-submodule `P : Submodule A B` containing `r ^ m • M` and every `extCoord i y` contains `y`. -/
theorem mem_of_extendedCoord_mem {P : Submodule A B} {y : B} {m : ℕ}
    (happrox : ∃ (k : ℕ) (a : A), ∃ w ∈ M, r ^ k • y = algebraMap A B a + r ^ (k + m) • w)
    (hP : ∀ w ∈ M, r ^ m • w ∈ P) (hy : ∀ i : ι, extCoord i y ∈ P) : y ∈ P := by
  obtain ⟨F, w', hw', hF⟩ :=
    (c.eventually_sub_sum_extendedCoord_mem hr hext_alg hext_mem hI happrox).exists
  exact (sub_mem_iff_left P (sum_mem fun i _ ↦ P.smul_mem _ (hy i))).mp (hF ▸ hP w' hw')

/-- If `M` is `r`-adically separated (`IsHausdorff (Ideal.span {r}) M`) and `y : B` is approximable
from `A` modulo every `r ^ m • M`, then `y = 0` as soon as all its extended coordinates
`extCoord i y` vanish. -/
theorem eq_zero_of_forall_extendedCoord_eq_zero [H : IsHausdorff (Ideal.span {r}) M] {y : B}
    (happrox : ∀ m : ℕ,
      ∃ (k : ℕ) (a : A), ∃ w ∈ M, r ^ k • y = algebraMap A B a + r ^ (k + m) • w)
    (hy : ∀ i : ι, extCoord i y = 0) : y = 0 := by
  have hdiv : ∀ m : ℕ, ∃ w ∈ M, y = r ^ m • w := fun m ↦ by
    obtain ⟨F, w', hw', hF⟩ :=
      (c.eventually_sub_sum_extendedCoord_mem hr hext_alg hext_mem hI (happrox m)).exists
    exact ⟨w', hw', by simpa [hy] using hF⟩
  obtain ⟨w₀, hw₀, hy₀⟩ := hdiv 0
  have hyM : y ∈ M := by simpa [hy₀] using hw₀
  refine congrArg Subtype.val (H.haus ⟨y, hyM⟩ fun m ↦ SModEq.zero.2 ?_)
  obtain ⟨w, hw, hwm⟩ := hdiv m
  have hmem : (⟨y, hyM⟩ : M) = r ^ m • (⟨w, hw⟩ : M) := Subtype.ext hwm
  rw [hmem, Ideal.span_singleton_pow]
  exact smul_mem_smul (Ideal.subset_span rfl) mem_top

/-- If `M` is `r`-adically separated (`IsHausdorff (Ideal.span {r}) M`) and `x, y : B` are both
approximable from `A` modulo every `r ^ m • M`, then `x = y` as soon as they have the same extended
coordinates. -/
theorem eq_of_forall_extendedCoord_eq [IsHausdorff (Ideal.span {r}) M] {x y : B}
    (hx : ∀ m : ℕ, ∃ (k : ℕ) (a : A), ∃ w ∈ M, r ^ k • x = algebraMap A B a + r ^ (k + m) • w)
    (hy : ∀ m : ℕ, ∃ (k : ℕ) (a : A), ∃ w ∈ M, r ^ k • y = algebraMap A B a + r ^ (k + m) • w)
    (hxy : ∀ i : ι, extCoord i x = extCoord i y) : x = y := by
  refine sub_eq_zero.mp <|
    c.eq_zero_of_forall_extendedCoord_eq_zero hr hext_alg hext_mem hI (fun m ↦ ?_) fun i ↦ by
      rw [map_sub, hxy, sub_self]
  obtain ⟨k₁, a₁, w₁, hw₁, hx₁⟩ := hx m
  obtain ⟨k₂, a₂, w₂, hw₂, hy₂⟩ := hy m
  set k := max k₁ k₂
  exact ⟨k, r ^ (k - k₁) • a₁ - r ^ (k - k₂) • a₂, w₁ - w₂, sub_mem hw₁ hw₂, by
    rw [smul_sub, pow_smul_eq_algebraMap_add_of_le (le_max_left k₁ k₂) hx₁,
      pow_smul_eq_algebraMap_add_of_le (le_max_right k₁ k₂) hy₂, map_sub, smul_sub,
      add_sub_add_comm]⟩

end ExtendedCoord

end TauCeti.AdicBasis

namespace TauCeti

/-- Under the hypotheses of `TauCeti.exists_adicBasis`, if `A` is an `S`-algebra with
`(1 : A) ∉ I • (⊤ : Submodule S A)`, then `A` admits an `I`-adic topological basis containing `1`
as one of its basis vectors (whose coordinate functional is an `S`-linear retraction of
`algebraMap S A`). -/
theorem exists_adicBasis_b_eq_one {S : Type*} {A : Type v} [CommRing S] [Ring A] [Algebra S A]
    {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z}) [I.IsMaximal] [IsAdicComplete I S]
    (hp : p = 0 ∨ IsSMulRegular A p) (hz : IsSMulRegular (QuotSMulTop p A) z)
    (h1 : (1 : A) ∉ I • (⊤ : Submodule S A)) :
    ∃ (ι : Type v) (c : AdicBasis ι I A) (i₀ : ι), c.b i₀ = 1 := by
  let : Field (S ⧸ I) := Ideal.Quotient.field I
  obtain ⟨ι, c, hrange⟩ := exists_adicBasis hI hp hz {1} <| by
    rw [linearIndepOn_singleton_iff]
    exact fun hzero ↦ h1 ((Submodule.Quotient.mk_eq_zero _).mp hzero)
  exact ⟨ι, c, hrange (Set.mem_singleton (1 : A))⟩

end TauCeti
