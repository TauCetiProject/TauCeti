/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.Perfectoid.FiniteFontaineTheta.Shifted
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt

import TauCeti.RingTheory.Perfection

/-!
# Surjectivity of the finite Fontaine maps

We lift a truncated Witt vector one coordinate at a time, starting with a lift under
Fontaine's scalar map `θ`. The error is a Verschiebung. To lift such errors we use a
distinguished element `ξ` of `ker θ`: when `r ≥ 1`, the first two coordinates of
`θ_{r+1}(ξ)` are zero and a unit, respectively. Inductively this makes `θ_{r+1}(ξ)` the
Verschiebung of a unit, which suffices by the projection formula.

This works even in the presence of `p`-torsion. The first coordinate after the initial zero
is computed using the cofree δ-ring map `TauCeti.DeltaRing.toWittVector` on the source,
where the ghost components determine the Dwork lift.

## References

* Bhatt, Morrow and Scholze, *Integral p-adic Hodge theory*, Lemmas 3.9 and 3.12.
-/

public section

open Ideal _root_.WittVector

namespace TauCeti.WittVector

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

local notation "R♭" => PreTilt R p
local notation "𝕎" => _root_.WittVector p

/-- Coordinate one of `θ_{r+2}(x)` is `θ(δ x)`, including when the base has `p`-torsion. -/
@[simp]
theorem coeff_one_finiteFontaineTheta (r : ℕ) (x : 𝕎 R♭) :
    (finiteFontaineTheta R p (r + 2) x).coeff 1 = fontaineTheta R p (DeltaRing.delta p x) := by
  have h := dworkLift_unique p_mem_nonZeroDivisors frobenius
    (isFrobeniusLift_frobenius p R♭).dvd_sub_pow (DeltaRing.toWittVector p (𝕎 R♭))
    (fun a n ↦ by rw [DeltaRing.ghostComponent_toWittVector, frobenius_wittVector])
  rw [finiteFontaineTheta_apply, coeff_truncate, Fin.val_one, map_coeff, ← h,
    DeltaRing.coeff_one_toWittVector]

/-- A distinguished element in the kernel of the scalar map yields a Verschiebung of
a unit at the next level, provided the current level is surjective. -/
theorem exists_isUnit_verschiebung_eq_finiteFontaineTheta {r : ℕ}
    (hs : Function.Surjective (finiteFontaineTheta R p r))
    {ξ : 𝕎 R♭} (hξ : ξ.IsDistinguished) (hθ : fontaineTheta R p ξ = 0) :
    ∃ u : TruncatedWittVector p r R, IsUnit u ∧
      TruncatedWittVector.verschiebung r u = finiteFontaineTheta R p (r + 1) ξ := by
  obtain ⟨u, hu⟩ := TruncatedWittVector.exists_verschiebung_iff.mpr
    ((coeff_zero_finiteFontaineTheta r ξ).trans hθ)
  refine ⟨u, ?_, hu⟩
  cases r with
  | zero =>
    have : u = 1 := TruncatedWittVector.ext fun i ↦ Fin.elim0 i
    exact this.symm ▸ isUnit_one
  | succ n =>
    have hd := DeltaRing.isDistinguished_iff.mp ((deltaRing_isDistinguished_iff ξ).mpr hξ)
    have hu₀ : IsUnit (u.coeff 0) := by
      rw [← TruncatedWittVector.verschiebung_coeff_one, hu, coeff_one_finiteFontaineTheta]
      exact hd.map _
    -- A lift of u is a unit: its initial tilt coordinate is a unit modulo p.
    obtain ⟨x, rfl⟩ := hs u
    apply IsUnit.map
    rw [isUnit_iff_isUnit_coeff_zero]
    apply isUnit_of_map_unit (PreTilt.coeff 0)
    rw [← mk_fontaineTheta, ← coeff_zero_finiteFontaineTheta n]
    exact hu₀.map _

/-- Surjectivity of `θ` propagates to all finite levels if its kernel contains a
distinguished element. -/
theorem surjective_finiteFontaineTheta_of_isDistinguished
    (hs : Function.Surjective (fontaineTheta R p))
    {ξ : 𝕎 R♭} (hξ : ξ.IsDistinguished) (hθ : fontaineTheta R p ξ = 0) (r : ℕ) :
    Function.Surjective (finiteFontaineTheta R p r) := by
  induction r with
  | zero => exact fun _ ↦ ⟨0, TruncatedWittVector.ext fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    intro w
    obtain ⟨x, hx⟩ := hs (w.coeff 0)
    have hw : (w - finiteFontaineTheta R p (r + 1) x).coeff 0 = 0 := by
      rw [← TruncatedWittVector.constantCoeff_apply, map_sub]
      simp only [TruncatedWittVector.constantCoeff_apply, coeff_zero_finiteFontaineTheta, hx,
        sub_self]
    obtain ⟨v, hv⟩ := TruncatedWittVector.exists_verschiebung_iff.mpr hw
    obtain ⟨u, hu, he⟩ := exists_isUnit_verschiebung_eq_finiteFontaineTheta ih hξ hθ
    obtain ⟨b, rfl⟩ := (hu.dvd : u ∣ v)
    obtain ⟨y, rfl⟩ := ih b
    refine ⟨ξ * (frobeniusEquiv p R♭).symm y + x, ?_⟩
    rw [map_add, map_mul, ← he, ← TruncatedWittVector.verschiebung_mul_frobenius]
    simp only [frobenius_finiteFontaineTheta, frobenius_frobeniusEquiv_symm, hv, sub_add_cancel]

end TauCeti.WittVector

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

open TauCeti.WittVector

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsIntegralPerfectoid p R]

/-- Over an integral perfectoid ring the finite Fontaine map is onto at every length. -/
theorem surjective_finiteFontaineTheta (r : ℕ) :
    Function.Surjective (finiteFontaineTheta R p r) := by
  obtain ⟨ξ, hξ, hker⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := R)
  exact surjective_finiteFontaineTheta_of_isDistinguished surjective_fontaineTheta hξ
    (RingHom.mem_ker.mp (hker ▸ mem_span_singleton_self ξ)) r

/-- The Frobenius-compatible projections are onto at every length. -/
theorem surjective_finiteFontaineThetaShifted (r : ℕ) :
    Function.Surjective (finiteFontaineThetaShifted R p r) :=
  (surjective_finiteFontaineThetaShifted_iff r).mpr (surjective_finiteFontaineTheta r)

end TauCeti.Perfectoid.IsIntegralPerfectoid
