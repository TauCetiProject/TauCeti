/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.PrimePair
import TauCeti.RingTheory.WittVector.Primitive.Torsion

/-!
# The pair `p, ξ` for a generator `ξ` of the kernel of Fontaine's map

Let `R` be a `p`-adically complete ring in which `p` is not a unit, and let `ξ` generate the kernel
of Fontaine's map `θ : W(R♭) → R`. This file compares the weak regularity of the pair `p, ξ` in
`W(R♭)` with the regularity of `p` in `R`.

## Main results

* `TauCeti.Perfectoid.isWeaklyRegular_natCast_of_ker_fontaineTheta_eq_span`: if `ξ` is a
  nonzerodivisor and `p` is a nonzerodivisor of `R`, then `p, ξ` is a weakly regular pair.
* `TauCeti.Perfectoid.isSMulRegular_natCast_of_ker_fontaineTheta_eq_span`: the converse for
  surjective `θ`.
* `TauCeti.Perfectoid.algebraMap_fontaineTheta_eq_zero_iff`: if `p, ξ` is weakly regular, the image
  of `θ` has no `p`-power torsion, even if `R` has some.

## Provenance

The first two results generalize lemmas for the element `E` of a chart, which are adapted from
`grh-lean`; see `TauCeti/RingTheory/Perfectoid/Chart.lean`.
-/

public section

open WittVector RingTheory.Sequence

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R] {ξ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = Ideal.span {ξ})

include hker

/-- Let `ξ` be a nonzerodivisor which generates the kernel of `θ : W(R♭) → R`. If `p` is a
nonzerodivisor of `R`, then `p, ξ` is a weakly regular pair in `W(R♭)`. -/
theorem isWeaklyRegular_natCast_of_ker_fontaineTheta_eq_span
    (hξ : ξ ∈ nonZeroDivisors (WittVector p (PreTilt R p))) (hp : IsSMulRegular R (p : R)) :
    IsWeaklyRegular (WittVector p (PreTilt R p)) [(p : WittVector p (PreTilt R p)), ξ] := by
  refine isWeaklyRegular_pair_of_dvd_mul_left
    WittVector.isRegular_natCast.left.isSMulRegular fun x ⟨y, hy⟩ ↦ ?_
  have hξ0 : fontaineTheta R p ξ = 0 :=
    RingHom.mem_ker.mp (hker ▸ Ideal.mem_span_singleton_self ξ)
  -- if `ξ x = p y`, then `p θ(y) = 0`, so `y = ξ t` and `ξ (x - p t) = 0`
  have hθ : fontaineTheta R p y = 0 := hp (by
    simpa [hξ0] using (congrArg (fontaineTheta R p) hy).symm)
  rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton] at hθ
  obtain ⟨t, rfl⟩ := hθ
  exact ⟨t, (mul_cancel_left_mem_nonZeroDivisors hξ).mp (by rw [hy]; ring)⟩

/-- Let `ξ` generate the kernel of `θ : W(R♭) → R`. If `θ` is surjective and `ξ` is regular modulo
`p` in `W(R♭)`, then `p` is a nonzerodivisor of `R`. This is a converse of
`isWeaklyRegular_natCast_of_ker_fontaineTheta_eq_span`. -/
theorem isSMulRegular_natCast_of_ker_fontaineTheta_eq_span
    (hθ : Function.Surjective (fontaineTheta R p))
    (hξ : IsSMulRegular (WittVector p (PreTilt R p) ⧸
      Ideal.span {(p : WittVector p (PreTilt R p))}) ξ) : IsSMulRegular R (p : R) := by
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun a ha ↦ ?_
  obtain ⟨y, rfl⟩ := hθ a
  rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton]
  refine dvd_of_dvd_mul_of_isSMulRegular_quotient WittVector.isRegular_natCast.left hξ ?_
  rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]
  simpa using ha

/-- Let `ξ` generate the kernel of `θ : W(R♭) → R`, with `p, ξ` weakly regular. Then `θ w` vanishes
in `R[1/p]` only if it vanishes in `R`. The ring `R` itself may have `p`-torsion. -/
theorem algebraMap_fontaineTheta_eq_zero_iff
    (hreg : IsWeaklyRegular (WittVector p (PreTilt R p)) [(p : WittVector p (PreTilt R p)), ξ])
    {w : WittVector p (PreTilt R p)} :
    algebraMap R (Localization.Away (p : R)) (fontaineTheta R p w) = 0 ↔
      fontaineTheta R p w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : R)) _ _).mp h
  have hreg' := (hreg.isSMulRegular_mk_quotient_span_pow 1).pow n
  have hw : (p : WittVector p (PreTilt R p)) ^ n * w ∈ Ideal.span {ξ} := by
    rw [← hker, RingHom.mem_ker, map_mul, map_pow, map_natCast]
    exact hn
  rw [pow_one] at hreg'
  rw [← RingHom.mem_ker, hker, ← Ideal.Quotient.eq_zero_iff_mem]
  refine hreg'.right_eq_zero_of_smul ?_
  rw [smul_eq_mul, ← map_pow, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hw

end TauCeti.Perfectoid
