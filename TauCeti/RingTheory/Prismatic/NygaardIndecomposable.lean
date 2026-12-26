/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardCompletion

/-!
# Detecting powers of Nygaard ideals before completion

Completion at a finitely generated Frobenius-stable ideal `J` reflects membership in
ordinary powers of each Nygaard step. In particular, a witness that the Nygaard
filtration differs from the powers of its first step survives passage to the completion.
This applies to the crystalline specialization of the divided power model in Bhatt
and Scholze, *Prisms and prismatic cohomology*, §12.
-/

public section

namespace TauCeti.Prismatic.Nygaard

variable {B : Type*} [CommRing B] {φ : B →+* B} {J : Ideal B}
  {ψ : AdicCompletion J B →+* AdicCompletion J B} {K : Ideal (AdicCompletion J B)}

local notation "ι" => algebraMap B (AdicCompletion J B)

variable (hfg : J.FG) (hφ : J ≤ J.comap φ)
  (hψ : ψ.comp (algebraMap B (AdicCompletion J B)) = (algebraMap B (AdicCompletion J B)).comp φ)
  (hK : J.map (algebraMap B (AdicCompletion J B)) = K)

include hfg hφ hψ hK

/-- Membership in a power of a Nygaard ideal can be tested after completion.
The `n`-th power of the `i`-th step contains `J ^ (i * n)`. -/
theorem algebraMap_mem_pow_fil_adicCompletion_iff {i n : ℕ} {x : B} :
    ι x ∈ fil ψ K i ^ n ↔ x ∈ fil φ J i ^ n := by
  have hle : J ^ (i * n) ≤ fil φ J i ^ n := by
    rw [pow_mul]
    exact Ideal.pow_right_mono (pow_le_fil hφ i) _
  rw [← map_fil_adicCompletion hfg hφ hψ hK, ← Ideal.map_pow,
    ← AdicCompletion.ker_toQuotient J ⟨i * n, hle⟩ hfg, RingHom.mem_ker,
    AdicCompletion.toQuotient_algebraMap, Ideal.Quotient.eq_zero_iff_mem]

/-- Whether a Nygaard step is an ordinary power of another step is unchanged
by completion. The choice `i = 1`, `j = n` tests generation in degree one. -/
theorem fil_eq_pow_fil_adicCompletion_iff {i j n : ℕ} :
    fil ψ K j = fil ψ K i ^ n ↔ fil φ J j = fil φ J i ^ n := by
  constructor
  · intro h
    ext x
    rw [← algebraMap_mem_fil_adicCompletion_iff hψ hK,
      ← algebraMap_mem_pow_fil_adicCompletion_iff hfg hφ hψ hK, h]
  · intro h
    rw [← map_fil_adicCompletion hfg hφ hψ hK, h, Ideal.map_pow,
      map_fil_adicCompletion hfg hφ hψ hK]

end TauCeti.Prismatic.Nygaard
