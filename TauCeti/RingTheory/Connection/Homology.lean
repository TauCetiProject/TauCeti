/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Quotient
public import TauCeti.RingTheory.Connection.Submodule

/-!
# Connections on the homology of horizontal maps

Given consecutive horizontal maps `L → M → N` with zero composite, the connection on
cycles descends uniquely to cycles modulo boundaries. This construction applies to the
passage between consecutive pages of a spectral sequence with horizontal differentials.
-/

public section

namespace TauCeti.ModuleConnection

variable {R A Ω L M N : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [AddCommMonoid L] [Module A L]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {d : Derivation R A Ω} {cL : ModuleConnection d L} {cM : ModuleConnection d M}
  {cN : ModuleConnection d N} {f : L →ₗ[A] M} {g : M →ₗ[A] N}

/-- The connection on the homology of two horizontal maps is characterized by
horizontality of the projection from cycles. The two tensor injections required for
the kernel connection hold in particular for flat coefficients `Ω`. -/
theorem IsHorizontal.existsUnique_homologyConnection (hg : cM.IsHorizontal cN g)
    (hf : cL.IsHorizontal cM f) (hfg : ∀ l, f l ∈ LinearMap.ker g)
    (hr : Function.Injective ((LinearMap.range g).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker g).subtype.rTensor Ω)) :
    ∃! cH : ModuleConnection d
        (LinearMap.ker g ⧸ LinearMap.range (f.codRestrict (LinearMap.ker g) hfg)),
      (hg.kerConnection hr hk).IsHorizontal cH
        (LinearMap.range (f.codRestrict (LinearMap.ker g) hfg)).mkQ := by
  let B := LinearMap.range (f.codRestrict (LinearMap.ker g) hfg)
  have hB : ∀ z ∈ B, B.mkQ.rTensor Ω (hg.kerConnection hr hk z) = 0 :=
    fun _ hz ↦ (hg.codRestrict_kerConnection hr hk hf hfg).rTensor_mkQ_range_apply_eq_zero hz
  exact ⟨_, isHorizontal_mkQ _ B hB, fun cH h ↦ (eq_quotient_iff _ B hB cH).mpr h⟩

end TauCeti.ModuleConnection
