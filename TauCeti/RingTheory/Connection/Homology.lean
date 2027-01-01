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
cycles descends uniquely to cycles modulo boundaries (`IsHorizontal.homologyConnection`).
This construction applies to the passage between consecutive pages of a spectral sequence with
horizontal differentials.

## Main definitions

* `TauCeti.ModuleConnection.IsHorizontal.homologyConnection`: the induced connection on
  `ker g ⧸ range (f.codRestrict (ker g) hfg)`.

## Main results

* `TauCeti.ModuleConnection.IsHorizontal.homologyConnection_mk`: action on quotient classes.
* `TauCeti.ModuleConnection.IsHorizontal.isHorizontal_mkQ_homologyConnection`: the projection from
  cycles to homology is horizontal.
* `TauCeti.ModuleConnection.IsHorizontal.eq_homologyConnection_iff`: uniqueness via horizontality
  of the projection from cycles.
* `TauCeti.ModuleConnection.IsHorizontal.existsUnique_homologyConnection`: existence and uniqueness
  of the homology connection.
-/

public section

namespace TauCeti.ModuleConnection

variable {R A Ω L M N : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [AddCommMonoid L] [Module A L]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {d : Derivation R A Ω} {cL : ModuleConnection d L} {cM : ModuleConnection d M}
  {cN : ModuleConnection d N} {f : L →ₗ[A] M} {g : M →ₗ[A] N}

/-- The induced connection on the homology `ker g ⧸ range (f.codRestrict (ker g) hfg)` of two
consecutive horizontal maps `f : L →ₗ[A] M` and `g : M →ₗ[A] N` with `g ∘ f = 0`. -/
noncomputable def IsHorizontal.homologyConnection (hg : cM.IsHorizontal cN g)
    (hf : cL.IsHorizontal cM f) (hfg : ∀ l, f l ∈ LinearMap.ker g)
    (hr : Function.Injective ((LinearMap.range g).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker g).subtype.rTensor Ω)) :
    ModuleConnection d
      (LinearMap.ker g ⧸ LinearMap.range (f.codRestrict (LinearMap.ker g) hfg)) :=
  (hg.kerConnection hr hk).quotient (LinearMap.range (f.codRestrict (LinearMap.ker g) hfg))
    fun _ hz ↦ (hg.codRestrict_kerConnection hr hk hf hfg).rTensor_mkQ_range_apply_eq_zero hz

/-- Action of `hg.homologyConnection hf hfg hr hk` on a cycle class. -/
@[simp]
theorem IsHorizontal.homologyConnection_mk (hg : cM.IsHorizontal cN g)
    (hf : cL.IsHorizontal cM f) (hfg : ∀ l, f l ∈ LinearMap.ker g)
    (hr : Function.Injective ((LinearMap.range g).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker g).subtype.rTensor Ω)) (z : LinearMap.ker g) :
    hg.homologyConnection hf hfg hr hk (Submodule.Quotient.mk z) =
      (LinearMap.range (f.codRestrict (LinearMap.ker g) hfg)).mkQ.rTensor Ω
        (hg.kerConnection hr hk z) :=
  quotient_mk _ _ _ z

/-- The projection from cycles `ker g` to homology is horizontal for `homologyConnection`. -/
theorem IsHorizontal.isHorizontal_mkQ_homologyConnection (hg : cM.IsHorizontal cN g)
    (hf : cL.IsHorizontal cM f) (hfg : ∀ l, f l ∈ LinearMap.ker g)
    (hr : Function.Injective ((LinearMap.range g).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker g).subtype.rTensor Ω)) :
    (hg.kerConnection hr hk).IsHorizontal (hg.homologyConnection hf hfg hr hk)
      (LinearMap.range (f.codRestrict (LinearMap.ker g) hfg)).mkQ :=
  isHorizontal_mkQ _ _ _

/-- Uniqueness of `homologyConnection` via horizontality of the projection from cycles. -/
theorem IsHorizontal.eq_homologyConnection_iff (hg : cM.IsHorizontal cN g)
    (hf : cL.IsHorizontal cM f) (hfg : ∀ l, f l ∈ LinearMap.ker g)
    (hr : Function.Injective ((LinearMap.range g).subtype.rTensor Ω))
    (hk : Function.Injective ((LinearMap.ker g).subtype.rTensor Ω))
    (cH : ModuleConnection d
      (LinearMap.ker g ⧸ LinearMap.range (f.codRestrict (LinearMap.ker g) hfg))) :
    cH = hg.homologyConnection hf hfg hr hk ↔
      (hg.kerConnection hr hk).IsHorizontal cH
        (LinearMap.range (f.codRestrict (LinearMap.ker g) hfg)).mkQ :=
  eq_quotient_iff _ _ _ cH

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
        (LinearMap.range (f.codRestrict (LinearMap.ker g) hfg)).mkQ :=
  ⟨hg.homologyConnection hf hfg hr hk, hg.isHorizontal_mkQ_homologyConnection hf hfg hr hk,
    fun cH h ↦ (hg.eq_homologyConnection_iff hf hfg hr hk cH).mpr h⟩

end TauCeti.ModuleConnection
