/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.FiniteFontaineTheta.Shifted
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt

import TauCeti.RingTheory.Perfection

/-!
# Surjectivity of the finite Fontaine maps

Over an integral perfectoid ring, both `θ_r` and `θ'_r` are surjective at every length.
More generally, over a `p`-adically complete ring, `θ_r` is surjective whenever Fontaine's
scalar map `θ` is surjective and its kernel contains a distinguished element `ξ`, or whenever
`θ` is surjective and `V(1)` lifts along `θ_(s+1)` for every `s < r`. The lifts cannot be
omitted: for `R = ℤ_p` the map `θ` is the identity, but `V(1)` is not in the image of `θ_2`.

After lifting the zeroth coordinate, the error is a Verschiebung. The fact that
`θ_(r+1)(ξ)` is the Verschiebung of a unit lets us lift this error from length `r`,
even in the presence of `p`-torsion.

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

/-- A distinguished element in the kernel of the scalar map yields a Verschiebung of
a unit at the next level, provided the current level is surjective. -/
theorem exists_isUnit_verschiebung_eq_finiteFontaineTheta {r : ℕ}
    (hs : Function.Surjective (finiteFontaineTheta R p r))
    {ξ : 𝕎 R♭} (hξ : ξ.IsDistinguished) (hθ : fontaineTheta R p ξ = 0) :
    ∃ u : TruncatedWittVector p r R, IsUnit u ∧
      TruncatedWittVector.verschiebung r u = finiteFontaineTheta R p (r + 1) ξ := by
  obtain ⟨u, hu⟩ := TruncatedWittVector.coeff_zero_eq_zero_iff_exists_verschiebung.mp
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
    obtain ⟨v, hv⟩ :=
      TruncatedWittVector.coeff_zero_eq_zero_iff_exists_verschiebung.mp hw
    obtain ⟨u, hu, he⟩ := exists_isUnit_verschiebung_eq_finiteFontaineTheta ih hξ hθ
    obtain ⟨b, rfl⟩ := (hu.dvd : u ∣ v)
    obtain ⟨y, rfl⟩ := ih b
    refine ⟨ξ * (frobeniusEquiv p R♭).symm y + x, ?_⟩
    rw [map_add, ← verschiebung_mul_finiteFontaineTheta he.symm, hv, sub_add_cancel]

/-- If `θ` is surjective and, for every `s < r`, the element `V(1) ∈ W_(s+1)(R)` lies in the
image of `θ_(s+1)`, then `θ_r` is surjective. -/
theorem surjective_finiteFontaineTheta_of_exists_verschiebung_one
    (hs : Function.Surjective (fontaineTheta R p)) {r : ℕ}
    (hV : ∀ s < r, ∃ l, finiteFontaineTheta R p (s + 1) l = TruncatedWittVector.verschiebung s 1) :
    Function.Surjective (finiteFontaineTheta R p r) := by
  induction r with
  | zero => exact fun _ ↦ ⟨0, TruncatedWittVector.ext fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    -- Match the zeroth coordinate using `θ`, then write the difference as a Verschiebung.
    intro w
    obtain ⟨x, hx⟩ := hs (w.coeff 0)
    have hw : (w - finiteFontaineTheta R p (r + 1) x).coeff 0 = 0 := by
      rw [← TruncatedWittVector.constantCoeff_apply, map_sub]
      simp only [TruncatedWittVector.constantCoeff_apply, coeff_zero_finiteFontaineTheta, hx,
        sub_self]
    obtain ⟨v, hv⟩ :=
      TruncatedWittVector.coeff_zero_eq_zero_iff_exists_verschiebung.mp hw
    obtain ⟨y, rfl⟩ := ih (fun s hsr ↦ hV s (hsr.trans r.lt_succ_self)) v
    obtain ⟨l, hl⟩ := hV r r.lt_succ_self
    refine ⟨l * (frobeniusEquiv p R♭).symm y + x, ?_⟩
    rw [map_add, ← verschiebung_finiteFontaineTheta hl, hv, sub_add_cancel]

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
