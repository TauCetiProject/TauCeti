/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.FiniteFontaineTheta.Basic
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta

/-!
# Frobenius-shifted finite Fontaine maps

The projections from the Witt vectors of the tilt to the Frobenius tower of truncated
Witt vectors are normalized by `θ'_r = θ_r ∘ φ⁻ʳ`. It is now Frobenius that preserves the
input, while restriction shifts it by `φ⁻¹`. The zeroth coordinate recovers the scalar
map `fontaineThetaShifted` with the same shift.

The `i`-th ghost component is the scalar map shifted by `r - i`. For Verschiebung,
we translate a lift of `V(u)` under the unshifted map by `φ^(r+1)`.

## References

* Bhatt, Morrow and Scholze, *Integral p-adic Hodge theory*, §3, Lemmas 3.2–3.4.
-/

public section

open Ideal _root_.WittVector

namespace TauCeti.WittVector

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

local notation "R♭" => PreTilt R p
local notation "𝕎" => _root_.WittVector p
local notation "φ" => frobeniusEquiv p R♭

/-- The Frobenius-compatible normalization `θ'_r = θ_r ∘ φ⁻ʳ` of the finite Fontaine map. -/
noncomputable def finiteFontaineThetaShifted (r : ℕ) : 𝕎 R♭ →+* TruncatedWittVector p r R :=
  (finiteFontaineTheta R p r).comp (φ ^ r).symm.toRingHom

variable {R p}

/-- Evaluation of the shifted map in terms of the unshifted map. -/
theorem finiteFontaineThetaShifted_apply (r : ℕ) (x : 𝕎 R♭) :
    finiteFontaineThetaShifted R p r x = finiteFontaineTheta R p r ((φ ^ r).symm x) :=
  (rfl)

/-- Shifting the input forward by the length recovers the unshifted map. -/
@[simp]
theorem finiteFontaineThetaShifted_iterate_frobenius (r : ℕ) (x : 𝕎 R♭) :
    finiteFontaineThetaShifted R p r (frobenius^[r] x) = finiteFontaineTheta R p r x := by
  rw [finiteFontaineThetaShifted_apply, ← WittVector.frobeniusEquiv_apply,
    ← RingAut.coe_pow, RingEquiv.symm_apply_apply]

/-- The zeroth coordinate is Fontaine's scalar map shifted by the length.
In particular at length one this is `θ ∘ φ⁻¹`. -/
@[simp]
theorem coeff_zero_finiteFontaineThetaShifted (r : ℕ) (x : 𝕎 R♭) :
    (finiteFontaineThetaShifted R p (r + 1) x).coeff 0 = fontaineThetaShifted R p (r + 1) x := by
  rw [finiteFontaineThetaShifted_apply, coeff_zero_finiteFontaineTheta, fontaineThetaShifted_apply]

/-- The `i`-th ghost component of `θ'_r` is `θ ∘ φ^(-(r-i))`. -/
@[simp]
theorem ghostComponent_finiteFontaineThetaShifted {r : ℕ} (i : Fin r) (x : 𝕎 R♭) :
    TruncatedWittVector.ghostComponent i (finiteFontaineThetaShifted R p r x) =
      fontaineThetaShifted R p (r - i) x := by
  obtain ⟨y, rfl⟩ := (φ ^ r).surjective x
  rw [finiteFontaineThetaShifted_apply, ghostComponent_finiteFontaineTheta,
    RingEquiv.symm_apply_apply, ← WittVector.frobeniusEquiv_apply, ← RingAut.coe_pow,
    fontaineThetaShifted_apply]
  congr 1
  apply (φ ^ (r - i)).injective
  rw [RingEquiv.apply_symm_apply, ← RingAut.mul_apply, ← pow_add, Nat.sub_add_cancel i.isLt.le]

/-- The Teichmüller formula takes the `p^r`-th root in the tilt before applying sharp. -/
@[simp]
theorem finiteFontaineThetaShifted_teichmuller (r : ℕ) (a : R♭) :
    finiteFontaineThetaShifted R p r (teichmuller p a) =
      TruncatedWittVector.teichmuller p r (((_root_.frobeniusEquiv R♭ p).symm ^ r) a).untilt := by
  have h : Function.Semiconj (teichmuller p) (_root_.frobeniusEquiv R♭ p).symm ⇑(φ⁻¹) :=
    fun b ↦ (frobeniusEquiv_symm_teichmuller b).symm
  simp only [finiteFontaineThetaShifted_apply, ← RingAut.inv_apply, ← inv_pow, RingAut.coe_pow]
  rw [← h.iterate_right r a, finiteFontaineTheta_teichmuller]

/-- Witt Frobenius is the transition map of the shifted system. -/
@[simp]
theorem frobenius_finiteFontaineThetaShifted (r : ℕ) (x : 𝕎 R♭) :
    TruncatedWittVector.frobenius r (finiteFontaineThetaShifted R p (r + 1) x) =
      finiteFontaineThetaShifted R p r x := by
  obtain ⟨y, rfl⟩ := (φ ^ (r + 1)).surjective x
  rw [RingAut.coe_pow, WittVector.frobeniusEquiv_apply,
    finiteFontaineThetaShifted_iterate_frobenius, frobenius_finiteFontaineTheta]
  rw [Function.iterate_succ_apply, finiteFontaineThetaShifted_iterate_frobenius]

/-- Frobenius compatibility of the shifted maps as ring homomorphisms. -/
theorem frobenius_comp_finiteFontaineThetaShifted (r : ℕ) :
    (TruncatedWittVector.frobenius r).comp (finiteFontaineThetaShifted R p (r + 1)) =
      finiteFontaineThetaShifted R p r :=
  RingHom.ext (frobenius_finiteFontaineThetaShifted r)

/-- Restriction from length `s` to `r` shifts the input back by `s - r` powers of Frobenius. -/
@[simp]
theorem truncate_finiteFontaineThetaShifted {r s : ℕ} (h : r ≤ s) (x : 𝕎 R♭) :
    TruncatedWittVector.truncate h (finiteFontaineThetaShifted R p s x) =
      finiteFontaineThetaShifted R p r ((φ ^ (s - r)).symm x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  simp [finiteFontaineThetaShifted_apply, ← RingAut.inv_apply, ← inv_pow, add_comm r k, pow_add]

/-- Restriction compatibility of the shifted maps as ring homomorphisms. -/
theorem truncate_comp_finiteFontaineThetaShifted {r s : ℕ} (h : r ≤ s) :
    (TruncatedWittVector.truncate h).comp (finiteFontaineThetaShifted R p s) =
      (finiteFontaineThetaShifted R p r).comp (φ ^ (s - r)).symm.toRingHom :=
  RingHom.ext (truncate_finiteFontaineThetaShifted h)

/-- The shifted maps commute with base ring homomorphisms. -/
@[simp]
theorem map_finiteFontaineThetaShifted {S : Type*} [CommRing S] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (span {(p : S)}) S] (f : R →+* S) (r : ℕ) (x : 𝕎 R♭) :
    TruncatedWittVector.map r f (finiteFontaineThetaShifted R p r x) =
      finiteFontaineThetaShifted S p r (map (PreTilt.map p f) x) := by
  simp only [finiteFontaineThetaShifted_apply, map_finiteFontaineTheta, ← RingAut.inv_apply,
    ← inv_pow, RingAut.coe_pow]
  exact congrArg _ ((semiconj_map_frobeniusEquiv_symm (PreTilt.map p f)).iterate_right r x)

/-- Shifting by Frobenius preserves surjectivity. -/
theorem surjective_finiteFontaineThetaShifted_iff (r : ℕ) :
    Function.Surjective (finiteFontaineThetaShifted R p r) ↔
      Function.Surjective (finiteFontaineTheta R p r) :=
  EquivLike.surjective_comp (φ ^ r).symm (finiteFontaineTheta R p r)

/-- The shifted kernel is the forward Frobenius translate of the unshifted kernel. -/
theorem ker_finiteFontaineThetaShifted (r : ℕ) :
    RingHom.ker (finiteFontaineThetaShifted R p r) =
      (RingHom.ker (finiteFontaineTheta R p r)).map (φ ^ r).toRingHom := by
  rw [finiteFontaineThetaShifted, ← RingHom.comap_ker]
  exact Ideal.comap_symm (φ ^ r)

/-- If `θ_(r+1)(a) = V(u)`, then Verschiebung satisfies
`V(u * θ'_r(x)) = θ'_(r+1)(φ^(r+1)(a) * x)`. -/
theorem verschiebung_mul_finiteFontaineThetaShifted {r : ℕ} {a : 𝕎 R♭}
    {u : TruncatedWittVector p r R}
    (ha : finiteFontaineTheta R p (r + 1) a = TruncatedWittVector.verschiebung r u)
    (x : 𝕎 R♭) :
    TruncatedWittVector.verschiebung r (u * finiteFontaineThetaShifted R p r x) =
      finiteFontaineThetaShifted R p (r + 1) (frobenius^[r + 1] a * x) := by
  rw [map_mul (finiteFontaineThetaShifted R p (r + 1)),
    finiteFontaineThetaShifted_iterate_frobenius, ha,
    ← TruncatedWittVector.verschiebung_mul_frobenius,
    frobenius_finiteFontaineThetaShifted]

/-- If `θ_(r+1)(a) = V(1)`, then Verschiebung satisfies
`V(θ'_r(x)) = θ'_(r+1)(φ^(r+1)(a) * x)`. -/
theorem verschiebung_finiteFontaineThetaShifted {r : ℕ} {a : 𝕎 R♭}
    (ha : finiteFontaineTheta R p (r + 1) a = TruncatedWittVector.verschiebung r 1)
    (x : 𝕎 R♭) :
    TruncatedWittVector.verschiebung r (finiteFontaineThetaShifted R p r x) =
      finiteFontaineThetaShifted R p (r + 1) (frobenius^[r + 1] a * x) := by
  simpa only [one_mul] using verschiebung_mul_finiteFontaineThetaShifted ha x

end TauCeti.WittVector
