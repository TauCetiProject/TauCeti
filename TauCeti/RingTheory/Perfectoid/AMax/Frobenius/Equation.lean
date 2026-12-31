/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Theta
public import TauCeti.RingTheory.WittVector.ArtinSchreier.Basic

import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Perfectoid.AMax.Frobenius.Twist

/-!
# Frobenius equations on `A_max` and `B⁺_max`

Let `S` be a perfect ring of characteristic `p` and `ε : S`, with `ξ = xi p ε`, `μ = mu p ε`,
`A_max = AMax p ε` and `B⁺_max = BMaxPlus p ε`, and let `φ` be the Frobenius. This file solves the
linear Frobenius equations `c - u φ(c) = w` with `p ∣ u` by `p`-adic completeness of `A_max`, and
combines them with the Artin-Schreier-Witt equations over `W(S)` to write every element of
`B⁺_max`, up to a power of `p`, in the shape that the surjectivity of `φ - 1` on `B_max` needs.

## Main results

* `TauCeti.Perfectoid.AMax.existsUnique_sub_mul_frobenius_eq`: if `p ∣ u` in `A_max`, then
  `c - u φ(c) = w` has exactly one solution `c ∈ A_max` for every `w ∈ A_max`.
* `TauCeti.Perfectoid.BMaxPlus.exists_sub_mul_frobenius_eq`: if `p ∣ u` in `A_max`, then
  `c - u φ(c) = w` has a solution `c ∈ B⁺_max` for every `w ∈ B⁺_max`.
* `TauCeti.Perfectoid.BMaxPlus.exists_natCast_pow_mul_eq_frobenius_sub`: if every monic polynomial
  of positive degree over `S` has a root, then for every `m` every `b ∈ B⁺_max` has a multiple
  `p ^ n b = (φ(c) - ξ ^ m c) + μ ^ (m + 1) (d - φ(ξ) φ(d))` with `c ∈ W(S)` and `d ∈ B⁺_max`.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC, descending from `grh-lean`, https://github.com/lsernau/grh-lean):
`src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean`
(`New.Period.Amax.existsUnique_sub_mul_frobEnd_eq`, and the first steps of the proof of
`New.Period.Bmax.exists_frobEnd_sub_eq_and_coe_eq`), rewritten for `AMax p ε` over an arbitrary
perfect ring `S`. The successive approximation is `IsDerivedComplete.mem_range_of_approx`,
and the equation over `W(S)` is `WittVector.surjective_frobenius_sub_mul`, which replaces the
community `New.Period.Ainf.exists_frobEnd_sub_xi_pow_mul_eq` of `PeriodRings/Ainf.lean`.
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)

/-- If `p` divides `u` in `A_max`, then the equation `c - u φ(c) = w` has exactly one solution
`c ∈ A_max`, for every `w ∈ A_max`. -/
theorem AMax.existsUnique_sub_mul_frobenius_eq {u : AMax p ε} (hu : (p : AMax p ε) ∣ u)
    (w : AMax p ε) : ∃! c, c - u * frobenius p ε c = w := by
  let f : AMax p ε →+ AMax p ε :=
    AddMonoidHom.id _ - (AddMonoidHom.mulLeft u).comp (frobenius p ε).toAddMonoidHom
  have hf (c : AMax p ε) : f c = c - u * frobenius p ε c := by simp [f]
  have hcomplete : IsDerivedComplete (Ideal.span {(p : AMax p ε)}) (AMax p ε) :=
    .of_isAdicComplete
  -- modulo `p`, the map `c ↦ c - u φ(c)` is the identity
  obtain ⟨c, hc⟩ := hcomplete.mem_range_of_approx
    (f' := (p : AMax p ε)) (Ideal.mem_span_singleton_self _) f
    (fun x ↦ by simp only [hf, smul_eq_mul, map_mul, map_natCast]; ring) id
    (fun x ↦ by
      obtain ⟨d, hd⟩ := hu
      exact ⟨x, d * frobenius p ε x, by rw [hf, hd, smul_eq_mul, id, id]; ring⟩) w
  replace hc : c - u * frobenius p ε c = w := (hf c).symm.trans hc
  refine ⟨c, hc, fun d hd ↦ ?_⟩
  -- the difference `e` of two solutions satisfies `e = u φ(e)`, so all powers of `p` divide it
  have he : d - c = u * frobenius p ε (d - c) := by
    rw [map_sub]
    linear_combination hd - hc
  have hdvd (n : ℕ) : (p : AMax p ε) ^ n ∣ d - c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [he, pow_succ']
      exact mul_dvd_mul hu (by simpa using map_dvd (frobenius p ε) ih)
  exact sub_eq_zero.mp (IsHausdorff.eq_zero_of_forall_pow_dvd (p : AMax p ε) hdvd)

/-- If `p` divides `u` in `A_max`, then the equation `c - u φ(c) = w` has a solution `c ∈ B⁺_max`,
for every `w ∈ B⁺_max`. -/
theorem BMaxPlus.exists_sub_mul_frobenius_eq {u : AMax p ε} (hu : (p : AMax p ε) ∣ u)
    (w : BMaxPlus p ε) :
    ∃ c, c - algebraMap (AMax p ε) (BMaxPlus p ε) u * frobenius p ε c = w := by
  obtain ⟨n, w₀, hw⟩ := IsLocalization.Away.surj (p : AMax p ε) w
  obtain ⟨c₀, hc₀, -⟩ := AMax.existsUnique_sub_mul_frobenius_eq p ε hu w₀
  set q := IsLocalization.Away.invSelf (S := BMaxPlus p ε) (p : AMax p ε)
  have hq : (algebraMap (AMax p ε) (BMaxPlus p ε) p * q) ^ n = 1 := by
    rw [IsLocalization.Away.mul_invSelf, one_pow]
  have hc := congrArg (algebraMap (AMax p ε) (BMaxPlus p ε)) hc₀
  refine ⟨algebraMap _ _ c₀ * q ^ n, ?_⟩
  simp only [map_mul, map_sub, map_pow, frobenius_algebraMap, q, frobenius_invSelf] at hc ⊢
  linear_combination q ^ n * hc - q ^ n * hw + w * hq

/-- Let every monic polynomial of positive degree over `S` have a root. For every `m`, every
`b ∈ B⁺_max` has a multiple `p ^ n b` of the form
`φ(c) - ξ ^ m c + μ ^ (m + 1) (d - φ(ξ) φ(d))` with `c ∈ W(S)` and `d ∈ B⁺_max`. -/
theorem BMaxPlus.exists_natCast_pow_mul_eq_frobenius_sub [IsAbsolutelyIntegrallyClosed S] (m : ℕ)
    (b : BMaxPlus p ε) :
    ∃ (n : ℕ) (c : WittVector p S) (d : BMaxPlus p ε), (p : BMaxPlus p ε) ^ n * b =
      algebraMap (WittVector p S) (BMaxPlus p ε) (WittVector.frobenius c - xi p ε ^ m * c) +
        algebraMap (WittVector p S) (BMaxPlus p ε) (mu p ε) ^ (m + 1) *
          (d - algebraMap (WittVector p S) (BMaxPlus p ε) (WittVector.frobenius (xi p ε)) *
            frobenius p ε d) := by
  obtain ⟨n, a, z, hz⟩ := exists_natCast_pow_mul_eq_algebraMap_add_mu_pow_mul p ε (m + 1) b
  obtain ⟨c, rfl⟩ := WittVector.surjective_frobenius_sub_mul (xi p ε ^ m) a
  obtain ⟨d, rfl⟩ := exists_sub_mul_frobenius_eq p ε
    (AMax.natCast_dvd_algebraMap_of_mem_span p ε (frobenius_xi_mem_span p ε)) z
  exact ⟨n, c, d, by rw [hz, ← IsScalarTower.algebraMap_apply]⟩

end TauCeti.Perfectoid
