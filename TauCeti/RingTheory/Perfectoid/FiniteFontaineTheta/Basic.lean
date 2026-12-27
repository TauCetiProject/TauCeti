/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.Dwork
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

/-!
# The finite Fontaine maps `θ_r : W(R♭) → W_r(R)`

Let `R` be a `p`-adically complete ring in which `p` is not a unit, with tilt `R♭ = PreTilt R p`,
sharp map `x ↦ x♯` and Fontaine's map `θ : W(R♭) → R` (Mathlib's `WittVector.fontaineTheta`).
For every length `r` there is a ring homomorphism

  `θ_r : W(R♭) → W_r(R)`

(`TauCeti.WittVector.finiteFontaineTheta R p r`) into the Witt vectors of length `r` of `R`, with

* `θ_r([a]) = [a♯]` on Teichmüller representatives (`finiteFontaineTheta_teichmuller`);
* `res ∘ θ_s = θ_r` for the restriction `res : W_s(R) → W_r(R)`, `r ≤ s`
  (`truncate_finiteFontaineTheta`);
* `F ∘ θ_(r+1) = θ_r ∘ φ` for the length-reducing Witt Frobenius `F : W_(r+1)(R) → W_r(R)` and the
  Witt vector Frobenius `φ` of `W(R♭)` (`frobenius_finiteFontaineTheta`);
* the zeroth coordinate of `θ_(r+1)` is `θ` (`coeff_zero_finiteFontaineTheta`), so that `θ_1` is
  Fontaine's map;
* coordinate one of `θ_(r+2)` is `θ ∘ δ` (`coeff_one_finiteFontaineTheta`);
* a lift of `V(u)` gives the Verschiebung formula (`verschiebung_mul_finiteFontaineTheta`).
  The element `p` cannot lift `V(1)` if `p ≠ 0` in `R`; and
* the `i`-th ghost component of `θ_r` is `θ ∘ φ^i` (`ghostComponent_finiteFontaineTheta`).

At length zero the target is the zero ring. The maps are natural in `R`
(`map_finiteFontaineTheta`). These are the maps `θ_r` of Bhatt–Morrow–Scholze, normalised by
`θ_r([a]) = [a♯]`; their Frobenius-shifted companion maps `θ_r ∘ φ^(-r)`, with kernels
`φ^r(ker θ_r)`, instead send `[a]` to the Teichmüller representative of the sharp of
`a ^ (1 / p ^ r)`.

## Construction

`W(R♭)` has no `p`-torsion and its Witt vector Frobenius `φ` lifts the `p`-th power map modulo `p`,
so Dwork's criterion gives the coefficient diagonal `s : W(R♭) → W(W(R♭))`, the ring homomorphism
whose `i`-th ghost component is `φ^i` (`TauCeti.WittVector.dworkLift`). Then `θ_r` is the
truncation to length `r` of `W(θ) ∘ s : W(R♭) → W(R)` (`finiteFontaineTheta_def`). As ghost
components commute with `W(θ)`, the `i`-th ghost component of `θ_r` is `θ ∘ φ^i`. The Teichmüller
formula holds because `s([a]) = [[a]]`, both having ghost components `[a] ^ p ^ i`; the Frobenius
formula because `F ∘ s = s ∘ φ`, both having ghost components `φ^(i + 1)`.

## Main definitions

* `TauCeti.WittVector.finiteFontaineTheta`: the finite Fontaine map `θ_r : W(R♭) → W_r(R)`.

## Main results

* `TauCeti.WittVector.finiteFontaineTheta_def`, `TauCeti.WittVector.finiteFontaineTheta_apply`:
  `θ_r` is the truncation of `W(θ) ∘ s`.
* `TauCeti.WittVector.finiteFontaineTheta_teichmuller`: `θ_r([a]) = [a♯]`.
* `TauCeti.WittVector.truncate_finiteFontaineTheta`: restriction of `θ_s` to length `r` is `θ_r`.
* `TauCeti.WittVector.frobenius_finiteFontaineTheta`: `F (θ_(r+1) x) = θ_r (φ x)`.
* `TauCeti.WittVector.coeff_zero_finiteFontaineTheta`: the zeroth coordinate of `θ_(r+1)` is `θ`.
* `TauCeti.WittVector.ghostComponent_finiteFontaineTheta`: the ghost components of `θ_r` are the
  maps `θ ∘ φ^i`.
* `TauCeti.WittVector.map_finiteFontaineTheta`: naturality of `θ_r` in `R`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Lemmas 3.2–3.4.
* L. Fargues, J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  §1.2.1, Lemma 1.2.3, for the coefficient diagonal built from a Frobenius lift.
-/

public section

open Ideal _root_.WittVector

namespace TauCeti.WittVector

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

local notation "R♭" => PreTilt R p
local notation "𝕎" => _root_.WittVector p

/-- **The finite Fontaine map** `θ_r : W(R♭) → W_r(R)` into the Witt vectors of length `r`. It
sends a Teichmüller representative `[a]` to `[a♯]`, its zeroth coordinate is Fontaine's map `θ`,
and its `i`-th ghost component is `θ ∘ φ^i`; the maps for varying `r` are compatible with
restriction, and the length-reducing Witt Frobenius intertwines `θ_(r+1)` with `θ_r ∘ φ`. It is the
truncation of `W(θ) ∘ s`, where `s : W(R♭) → W(W(R♭))` is the Dwork lift of the Witt vector
Frobenius `φ` of `W(R♭)`. -/
noncomputable def finiteFontaineTheta (r : ℕ) : 𝕎 R♭ →+* TruncatedWittVector p r R :=
  ((truncate r).comp (map (fontaineTheta R p))).comp
    (dworkLift p_mem_nonZeroDivisors frobenius (isFrobeniusLift_frobenius p R♭).dvd_sub_pow)

variable {R p}

/-- The defining formula of `θ_r`: the truncation of `W(θ) ∘ s`, where `s` is the Dwork lift of
the Witt vector Frobenius of `W(R♭)`. -/
theorem finiteFontaineTheta_def (r : ℕ) :
    finiteFontaineTheta R p r = ((truncate r).comp (map (fontaineTheta R p))).comp
      (dworkLift p_mem_nonZeroDivisors frobenius (isFrobeniusLift_frobenius p R♭).dvd_sub_pow) :=
  (rfl)

/-- The defining formula of `θ_r`, elementwise: `θ_r x` is the truncation of `W(θ) (s x)`. -/
theorem finiteFontaineTheta_apply (r : ℕ) (x : 𝕎 R♭) :
    finiteFontaineTheta R p r x = truncate r (map (fontaineTheta R p)
      (dworkLift p_mem_nonZeroDivisors frobenius (isFrobeniusLift_frobenius p R♭).dvd_sub_pow
        x)) :=
  (rfl)

/-- **The ghost components of `θ_r`**: the `i`-th ghost component of `θ_r x` is `θ (φ^i x)`. -/
@[simp]
theorem ghostComponent_finiteFontaineTheta {r : ℕ} (i : Fin r) (x : 𝕎 R♭) :
    TruncatedWittVector.ghostComponent i (finiteFontaineTheta R p r x) =
      fontaineTheta R p (frobenius^[i] x) := by
  rw [finiteFontaineTheta_apply, TruncatedWittVector.ghostComponent_wittVector_truncate,
    ghostComponent_map, ghostComponent_dworkLift]

/-- **`θ_r` on Teichmüller representatives**: `θ_r([a]) = [a♯]`. -/
@[simp]
theorem finiteFontaineTheta_teichmuller (r : ℕ) (a : R♭) :
    finiteFontaineTheta R p r (teichmuller p a) = TruncatedWittVector.teichmuller p r a.untilt := by
  rw [finiteFontaineTheta_apply, dworkLift_eq_teichmuller _ _ _ (frobenius_teichmuller a),
    map_teichmuller, fontaineTheta_teichmuller,
    TruncatedWittVector.wittVector_truncate_teichmuller]

/-- **`θ_r` is compatible with restriction**: for `r ≤ s`, restricting `θ_s x` to length `r`
gives `θ_r x`. -/
@[simp]
theorem truncate_finiteFontaineTheta {r s : ℕ} (h : r ≤ s) (x : 𝕎 R♭) :
    TruncatedWittVector.truncate h (finiteFontaineTheta R p s x) = finiteFontaineTheta R p r x := by
  rw [finiteFontaineTheta_apply, finiteFontaineTheta_apply,
    TruncatedWittVector.truncate_wittVector_truncate]

/-- **`θ_r` is compatible with restriction**, as ring homomorphisms. -/
theorem truncate_comp_finiteFontaineTheta {r s : ℕ} (h : r ≤ s) :
    (TruncatedWittVector.truncate h).comp (finiteFontaineTheta R p s) =
      finiteFontaineTheta R p r :=
  RingHom.ext (truncate_finiteFontaineTheta h)

/-- **`θ_r` intertwines the Frobenius maps**: the length-reducing Witt Frobenius
`F : W_(r+1)(R) → W_r(R)` satisfies `F (θ_(r+1) x) = θ_r (φ x)`. -/
@[simp]
theorem frobenius_finiteFontaineTheta (r : ℕ) (x : 𝕎 R♭) :
    TruncatedWittVector.frobenius r (finiteFontaineTheta R p (r + 1) x) =
      finiteFontaineTheta R p r (frobenius x) := by
  rw [finiteFontaineTheta_apply, finiteFontaineTheta_apply,
    TruncatedWittVector.frobenius_wittVector_truncate, ← WittVector.map_frobenius,
    frobenius_dworkLift]

/-- **`θ_r` intertwines the Frobenius maps**, as ring homomorphisms: `F ∘ θ_(r+1) = θ_r ∘ φ`. -/
theorem frobenius_comp_finiteFontaineTheta (r : ℕ) :
    (TruncatedWittVector.frobenius r).comp (finiteFontaineTheta R p (r + 1)) =
      (finiteFontaineTheta R p r).comp frobenius :=
  RingHom.ext (frobenius_finiteFontaineTheta r)

/-- If `θ_(r+1)(a) = V(u)`, then Verschiebung satisfies
`V(u * θ_r(x)) = θ_(r+1)(a * φ⁻¹(x))`. -/
theorem verschiebung_mul_finiteFontaineTheta {r : ℕ} {a : 𝕎 R♭}
    {u : TruncatedWittVector p r R}
    (ha : finiteFontaineTheta R p (r + 1) a = TruncatedWittVector.verschiebung r u)
    (x : 𝕎 R♭) :
    TruncatedWittVector.verschiebung r (u * finiteFontaineTheta R p r x) =
      finiteFontaineTheta R p (r + 1) (a * (frobeniusEquiv p R♭).symm x) := by
  rw [map_mul (finiteFontaineTheta R p (r + 1)), ha,
    ← TruncatedWittVector.verschiebung_mul_frobenius,
    frobenius_finiteFontaineTheta, frobenius_frobeniusEquiv_symm]

/-- If `θ_(r+1)(a) = V(1)`, then Verschiebung satisfies
`V(θ_r(x)) = θ_(r+1)(a * φ⁻¹(x))`. -/
theorem verschiebung_finiteFontaineTheta {r : ℕ} {a : 𝕎 R♭}
    (ha : finiteFontaineTheta R p (r + 1) a = TruncatedWittVector.verschiebung r 1)
    (x : 𝕎 R♭) :
    TruncatedWittVector.verschiebung r (finiteFontaineTheta R p r x) =
      finiteFontaineTheta R p (r + 1) (a * (frobeniusEquiv p R♭).symm x) := by
  simpa only [one_mul] using verschiebung_mul_finiteFontaineTheta ha x

/-- **The zeroth coordinate of `θ_(r+1)` is Fontaine's map**; in particular `θ_1` is `θ`. -/
@[simp]
theorem coeff_zero_finiteFontaineTheta (r : ℕ) (x : 𝕎 R♭) :
    (finiteFontaineTheta R p (r + 1) x).coeff 0 = fontaineTheta R p x := by
  rw [finiteFontaineTheta_apply, coeff_truncate, Fin.val_zero, map_coeff, coeff_zero_dworkLift]

/-- Coordinate one of `θ_{r+2}(x)` is `θ(δ x)`, including when the base has `p`-torsion. -/
@[simp]
theorem coeff_one_finiteFontaineTheta (r : ℕ) (x : 𝕎 R♭) :
    (finiteFontaineTheta R p (r + 2) x).coeff 1 = fontaineTheta R p (DeltaRing.delta p x) := by
  have h := dworkLift_unique p_mem_nonZeroDivisors frobenius
    (isFrobeniusLift_frobenius p R♭).dvd_sub_pow (DeltaRing.toWittVector p (𝕎 R♭))
    (fun a n ↦ by rw [DeltaRing.ghostComponent_toWittVector, frobenius_wittVector])
  rw [finiteFontaineTheta_apply, coeff_truncate, Fin.val_one, map_coeff, ← h,
    DeltaRing.coeff_one_toWittVector]

/-- In mixed characteristic `p` cannot serve as the lift of `V(1)` at any positive length. -/
theorem finiteFontaineTheta_natCast_ne_verschiebung_one (hp : (p : R) ≠ 0) (r : ℕ) :
    finiteFontaineTheta R p (r + 1) p ≠ TruncatedWittVector.verschiebung r 1 := by
  intro h
  apply hp
  have h₀ := congrArg (TruncatedWittVector.coeff 0) h
  rwa [coeff_zero_finiteFontaineTheta, map_natCast,
    TruncatedWittVector.verschiebung_coeff_zero] at h₀

/-- **Naturality of `θ_r`**: for a ring homomorphism `f : R →+* S` of `p`-adically complete rings,
`W_r(f) (θ_r x) = θ_r (W(f♭) x)`, where `f♭ = PreTilt.map p f`. -/
theorem map_finiteFontaineTheta {S : Type*} [CommRing S] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (span {(p : S)}) S] (f : R →+* S) (r : ℕ) (x : 𝕎 R♭) :
    TruncatedWittVector.map r f (finiteFontaineTheta R p r x) =
      finiteFontaineTheta S p r (map (PreTilt.map p f) x) := by
  rw [finiteFontaineTheta_apply, finiteFontaineTheta_apply,
    TruncatedWittVector.map_wittVector_truncate,
    ← map_dworkLift p_mem_nonZeroDivisors _ (isFrobeniusLift_frobenius p R♭).dvd_sub_pow _ _ _ _
      fun y ↦ WittVector.map_frobenius _ y]
  congr 1
  ext n
  simp only [map_coeff, theta_natural]

end TauCeti.WittVector
