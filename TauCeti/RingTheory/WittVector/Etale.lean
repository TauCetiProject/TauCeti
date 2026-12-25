/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.WittVector.FiniteField
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# The Witt vectors of a finite perfect ring are étale over `ℤ_p`

Let `k` be a perfect ring of characteristic `p`. The Witt-vector Frobenius `φ` is bijective on `𝕎 k`
and `φ y = y ^ p + p * z` for some `z`, so every differential `d (φ y)` is divisible by `p`:
`Ω[𝕎 k⁄R] = p • Ω[𝕎 k⁄R]` for every ring `R` over which `𝕎 k` is an algebra. As `p` lies in the
Jacobson radical of `𝕎 k`, Nakayama's lemma shows that `𝕎 k` is formally unramified over `R` as soon
as `Ω[𝕎 k⁄R]` is finitely generated.

For `k` finite, for instance a finite field `𝔽_q`, the ring `𝕎 k` is finite and free over `ℤ_p`
(`TauCeti.WittVector.instFinitePadicInt`), so it is finite étale over `ℤ_p`. This is the unramified
extension of `ℤ_p` with residue ring `k`.

## Main results

* `TauCeti.WittVector.span_natCast_smul_top_kaehlerDifferential_eq_top`:
  `p • Ω[𝕎 k⁄R] = Ω[𝕎 k⁄R]` for `k` perfect.
* `TauCeti.WittVector.formallyUnramified_of_finite_kaehlerDifferential`: `𝕎 k` is formally
  unramified over `R` if `Ω[𝕎 k⁄R]` is finitely generated.
* `TauCeti.WittVector.etale_padicInt`: `𝕎 k` is étale over `ℤ_p` for `k` finite and perfect.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter II, §§5–6,
  and Chapter III, §5, for the Witt vectors of a finite field as an unramified extension of `ℤ_p`.
-/

public section

open scoped KaehlerDifferential Pointwise

namespace TauCeti.WittVector

open _root_.WittVector

variable (p : ℕ) [Fact p.Prime]

local notation "𝕎" => WittVector p

section Unramified

variable (R k : Type*) [CommRing R] [CommRing k] [CharP k p] [PerfectRing k p]
  [Algebra R (WittVector p k)]

/-- The differentials of the Witt vectors of a perfect ring of characteristic `p` are divisible by
`p`, over any base ring. -/
theorem span_natCast_smul_top_kaehlerDifferential_eq_top :
    Ideal.span {(p : 𝕎 k)} • (⊤ : Submodule (𝕎 k) Ω[𝕎 k⁄R]) = ⊤ := by
  refine top_le_iff.mp <|
    (KaehlerDifferential.span_range_derivation R (𝕎 k)).ge.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, rfl⟩
  -- `x = φ y = y ^ p + p * z`, so `d x = p • (y ^ (p - 1) • d y + d z)`
  obtain ⟨y, rfl⟩ := (frobeniusEquiv p k).surjective x
  obtain ⟨z, hz⟩ := (TauCeti.DeltaRing.isFrobeniusLift_iff_exists _).mp
    (isFrobeniusLift_frobenius p k) y
  rw [WittVector.frobeniusEquiv_apply, hz, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.map_natCast, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul (𝕎 k), ← smul_add]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial

/-- If the differentials of `𝕎 k` over `R` are finitely generated, for instance if `𝕎 k` is
essentially of finite type over `R`, then `𝕎 k` is formally unramified over `R`, for `k` a perfect
ring of characteristic `p`. -/
theorem formallyUnramified_of_finite_kaehlerDifferential [Module.Finite (𝕎 k) Ω[𝕎 k⁄R]] :
    Algebra.FormallyUnramified R (𝕎 k) := by
  refine ⟨(Submodule.subsingleton_iff (𝕎 k)).mp (subsingleton_of_bot_eq_top ?_)⟩
  exact (Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {(p : 𝕎 k)}) ⊤
    Module.Finite.fg_top (span_natCast_smul_top_kaehlerDifferential_eq_top p R k).ge
    (IsAdicComplete.le_jacobson _)).symm

end Unramified

/-- **The Witt vectors of a finite perfect ring of characteristic `p` are étale over `ℤ_p`**, for
instance those of a finite field. They are also a finite `ℤ_p`-module
(`TauCeti.WittVector.instFinitePadicInt`). -/
instance etale_padicInt (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p] [Finite k]
    [Algebra ℤ_[p] (WittVector p k)] : Algebra.Etale ℤ_[p] (𝕎 k) := by
  -- `k` is reduced, so `𝕎 k` is torsion-free, hence flat, over `ℤ_p`
  have := TauCeti.isReduced_of_perfectRing k p
  have := formallyUnramified_of_finite_kaehlerDifferential p ℤ_[p] k
  exact TauCeti.Algebra.Etale.of_formallyUnramified_of_flat_of_isNoetherianRing

end TauCeti.WittVector
