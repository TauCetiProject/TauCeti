/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta
public import TauCeti.RingTheory.WittVector.Dwork
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Frobenius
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
  Fontaine's map; and
* the `i`-th ghost component of `θ_r` is `θ ∘ φ^i` (`ghostComponent_finiteFontaineTheta`).

At length zero the target is the zero ring. The maps are natural in `R`
(`map_finiteFontaineTheta`). These are the maps `θ_r` of Bhatt–Morrow–Scholze, normalised by
`θ_r([a]) = [a♯]`.

The length-increasing Verschiebung `V : W_r(R) → W_(r+1)(R)` is described through a lift of
`V(1)`: if `l ∈ W(R♭)` satisfies `θ_(r+1)(l) = V(1)`, then `V(θ_r x) = θ_(r+1)(l · φ⁻¹(x))`
(`verschiebung_finiteFontaineTheta`), because `V(F y) = V(1) · y`. Matching the zeroth coordinate
by `θ` and the rest by this formula, surjectivity of `θ` together with such lifts at every length
makes every `θ_r` surjective (`surjective_finiteFontaineTheta`).

The Frobenius-shifted companion maps `θ'_r = θ_r ∘ φ⁻ʳ`
(`TauCeti.WittVector.finiteFontaineThetaShifted R p r`) send `[a]` to the Teichmüller
representative of the sharp of `a ^ (1 / p ^ r)`. For `r ≥ 1` the zeroth coordinate of `θ'_r` is
the shifted Fontaine map `θ ∘ φ⁻ʳ`, the length-reducing Frobenius sends `θ'_(r+1)` to `θ'_r`
without a twist, restriction sends it to `θ'_r ∘ φ⁻¹`, and
`V(θ'_r x) = θ'_(r+1)(φ^(r+1)(l) · x)`.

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
* `TauCeti.WittVector.finiteFontaineThetaShifted`: the Frobenius-shifted finite Fontaine map
  `θ'_r = θ_r ∘ φ⁻ʳ`.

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
* `TauCeti.WittVector.verschiebung_finiteFontaineTheta`: `V(θ_r x) = θ_(r+1)(l · φ⁻¹(x))` for a lift
  `l` of `V(1)`.
* `TauCeti.WittVector.surjective_finiteFontaineTheta`: surjectivity of every `θ_r` from that of `θ`
  and lifts of `V(1)`.
* `TauCeti.WittVector.finiteFontaineThetaShifted_frobeniusEquiv_pow`,
  `TauCeti.WittVector.finiteFontaineThetaShifted_iterate_frobenius`: `θ'_r ∘ φʳ = θ_r`.
* `TauCeti.WittVector.finiteFontaineThetaShifted_teichmuller`,
  `TauCeti.WittVector.ghostComponent_finiteFontaineThetaShifted`,
  `TauCeti.WittVector.coeff_zero_finiteFontaineThetaShifted`,
  `TauCeti.WittVector.truncate_finiteFontaineThetaShifted`,
  `TauCeti.WittVector.frobenius_finiteFontaineThetaShifted`,
  `TauCeti.WittVector.verschiebung_finiteFontaineThetaShifted`: Teichmüller values, ghost
  components, zeroth coordinate, restriction, Frobenius and Verschiebung compatibility of `θ'_r`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Lemma 3.2 and the discussion following it, and Lemmas 3.3, 3.4 and 3.12.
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

/-- **The zeroth coordinate of `θ_(r+1)` is Fontaine's map**; in particular `θ_1` is `θ`. -/
@[simp]
theorem coeff_zero_finiteFontaineTheta (r : ℕ) (x : 𝕎 R♭) :
    (finiteFontaineTheta R p (r + 1) x).coeff 0 = fontaineTheta R p x := by
  rw [finiteFontaineTheta_apply, coeff_truncate, Fin.val_zero, map_coeff, coeff_zero_dworkLift]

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

/-! ### Verschiebung and surjectivity -/

/-- **`θ_r` intertwines the Verschiebung**: if `l` lifts `V(1)` along `θ_(r+1)`, then the
length-increasing Witt Verschiebung `V : W_r(R) → W_(r+1)(R)` satisfies
`V (θ_r x) = θ_(r+1) (l * φ⁻¹ x)`. Over a ring with `p ≠ 0` the element `p` is not such a lift:
`θ_(r+1)(p) = p` has zeroth Witt coordinate `p`, while that of `V(1)` vanishes. -/
theorem verschiebung_finiteFontaineTheta {r : ℕ} {l : 𝕎 R♭}
    (hl : finiteFontaineTheta R p (r + 1) l = TruncatedWittVector.verschiebung r 1) (x : 𝕎 R♭) :
    TruncatedWittVector.verschiebung r (finiteFontaineTheta R p r x) =
      finiteFontaineTheta R p (r + 1) (l * (frobeniusEquiv p R♭).symm x) := by
  conv_lhs => rw [← (frobeniusEquiv p R♭).apply_symm_apply x,
    _root_.WittVector.frobeniusEquiv_apply, ← frobenius_finiteFontaineTheta]
  rw [TruncatedWittVector.verschiebung_frobenius_eq_verschiebung_one_mul, map_mul, hl]

/-- **Surjectivity of `θ_r` from lifts of `V(1)`**: if Fontaine's map `θ` is surjective and, for
every `s < r`, the element `V(1) ∈ W_(s+1)(R)` lies in the image of `θ_(s+1)`, then the finite
Fontaine map `θ_r` is surjective. -/
theorem surjective_finiteFontaineTheta (hθ : Function.Surjective (fontaineTheta R p)) {r : ℕ}
    (hV : ∀ s < r, ∃ l, finiteFontaineTheta R p (s + 1) l = TruncatedWittVector.verschiebung s 1) :
    Function.Surjective (finiteFontaineTheta R p r) := by
  induction r with
  | zero => exact fun w ↦ ⟨0, Subsingleton.elim _ _⟩
  | succ r ih =>
    -- Match the zeroth coordinate using `θ`, then write the difference as a Verschiebung.
    intro w
    obtain ⟨x, hx⟩ := hθ (w.coeff 0)
    have h0 : (w - finiteFontaineTheta R p (r + 1) x).coeff 0 = 0 := by
      rw [← TruncatedWittVector.ghostComponent_zero, map_sub,
        TruncatedWittVector.ghostComponent_zero, TruncatedWittVector.ghostComponent_zero,
        coeff_zero_finiteFontaineTheta, hx, sub_self]
    obtain ⟨u, hu⟩ := TruncatedWittVector.coeff_zero_eq_zero_iff_exists_verschiebung.mp h0
    obtain ⟨y, rfl⟩ := ih (fun s hs ↦ hV s (hs.trans r.lt_succ_self)) u
    obtain ⟨l, hl⟩ := hV r r.lt_succ_self
    refine ⟨x + l * (frobeniusEquiv p R♭).symm y, ?_⟩
    rw [map_add, ← verschiebung_finiteFontaineTheta hl, hu, add_sub_cancel]

/-! ### The Frobenius-shifted finite Fontaine maps -/

variable (R p) in
/-- **The Frobenius-shifted finite Fontaine map** `θ'_r = θ_r ∘ φ⁻ʳ : W(R♭) → W_r(R)`. It sends a
Teichmüller representative `[a]` to `[(a ^ (1 / p ^ r))♯]`, for `r ≥ 1` its zeroth coordinate is
the `r`-fold shifted Fontaine map `θ ∘ φ⁻ʳ`, and the length-reducing Witt Frobenius intertwines
`θ'_(r+1)` with `θ'_r`. At length one it is the shifted Fontaine map `θ ∘ φ⁻¹`. -/
noncomputable def finiteFontaineThetaShifted (r : ℕ) : 𝕎 R♭ →+* TruncatedWittVector p r R :=
  (finiteFontaineTheta R p r).comp (frobeniusEquiv p R♭ ^ r).symm.toRingHom

/-- The defining formula `θ'_r x = θ_r ((φʳ)⁻¹ x)`. -/
theorem finiteFontaineThetaShifted_apply (r : ℕ) (x : 𝕎 R♭) :
    finiteFontaineThetaShifted R p r x =
      finiteFontaineTheta R p r ((frobeniusEquiv p R♭ ^ r).symm x) :=
  (rfl)

/-- Composing `θ'_r` with `φʳ` recovers `θ_r`. -/
theorem finiteFontaineThetaShifted_frobeniusEquiv_pow (r : ℕ) (x : 𝕎 R♭) :
    finiteFontaineThetaShifted R p r ((frobeniusEquiv p R♭ ^ r) x) =
      finiteFontaineTheta R p r x := by
  rw [finiteFontaineThetaShifted_apply, RingEquiv.symm_apply_apply]

/-- Composing `θ'_r` with the `r`-th iterate of the Witt vector Frobenius recovers `θ_r`. -/
@[simp]
theorem finiteFontaineThetaShifted_iterate_frobenius (r : ℕ) (x : 𝕎 R♭) :
    finiteFontaineThetaShifted R p r (frobenius^[r] x) = finiteFontaineTheta R p r x := by
  rw [← _root_.WittVector.frobeniusEquiv_apply, ← RingAut.coe_pow,
    finiteFontaineThetaShifted_frobeniusEquiv_pow]

/-- `θ'_r` is surjective if and only if `θ_r` is surjective. -/
theorem surjective_finiteFontaineThetaShifted_iff (r : ℕ) :
    Function.Surjective (finiteFontaineThetaShifted R p r) ↔
      Function.Surjective (finiteFontaineTheta R p r) :=
  EquivLike.surjective_comp (frobeniusEquiv p R♭ ^ r).symm (finiteFontaineTheta R p r)

/-- **`θ'_r` on Teichmüller representatives**: `θ'_r([a]) = [(φ⁻ʳ a)♯]`, where `φ⁻ʳ a` is the
`p ^ r`-th root of `a` in the perfect ring `R♭`. -/
@[simp]
theorem finiteFontaineThetaShifted_teichmuller (r : ℕ) (a : R♭) :
    finiteFontaineThetaShifted R p r (teichmuller p a) =
      TruncatedWittVector.teichmuller p r (((_root_.frobeniusEquiv R♭ p).symm ^ r) a).untilt := by
  obtain ⟨b, rfl⟩ := ((_root_.frobeniusEquiv R♭ p) ^ r).surjective a
  have h : teichmuller p (((_root_.frobeniusEquiv R♭ p) ^ r) b) =
      (frobeniusEquiv p R♭ ^ r) (teichmuller p b) := by
    simp only [RingAut.coe_pow, _root_.WittVector.frobeniusEquiv_apply,
      iterate_frobenius_teichmuller, ← map_pow, coe_frobeniusEquiv, _root_.iterate_frobenius]
  rw [h, finiteFontaineThetaShifted_frobeniusEquiv_pow, finiteFontaineTheta_teichmuller,
    RingAut.coe_pow, RingAut.coe_pow,
    (Function.LeftInverse.iterate (RingEquiv.symm_apply_apply _) r) b]

/-- **The ghost components of `θ'_r`**: for `i < r`, the `i`-th ghost component of `θ'_r x` is the
`(r - i)`-fold shifted Fontaine map `θ ∘ φ^(i - r)` applied to `x`. -/
@[simp]
theorem ghostComponent_finiteFontaineThetaShifted {r : ℕ} (i : Fin r) (x : 𝕎 R♭) :
    TruncatedWittVector.ghostComponent i (finiteFontaineThetaShifted R p r x) =
      fontaineThetaShifted R p (r - i) x := by
  obtain ⟨y, rfl⟩ := (frobeniusEquiv p R♭ ^ r).surjective x
  have hr : frobeniusEquiv p R♭ ^ r =
      frobeniusEquiv p R♭ ^ (r - i) * frobeniusEquiv p R♭ ^ (i : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
  rw [finiteFontaineThetaShifted_frobeniusEquiv_pow, ghostComponent_finiteFontaineTheta, hr,
    RingAut.mul_apply, fontaineThetaShifted_frobeniusEquiv_pow, RingAut.coe_pow,
    _root_.WittVector.frobeniusEquiv_apply]

/-- **The zeroth coordinate of `θ'_(r+1)`** is the `(r + 1)`-fold shifted Fontaine map
`θ ∘ φ^(-(r+1))`; in particular `θ'_1` is `θ ∘ φ⁻¹`. -/
@[simp]
theorem coeff_zero_finiteFontaineThetaShifted (r : ℕ) (x : 𝕎 R♭) :
    (finiteFontaineThetaShifted R p (r + 1) x).coeff 0 = fontaineThetaShifted R p (r + 1) x := by
  rw [finiteFontaineThetaShifted_apply, coeff_zero_finiteFontaineTheta, fontaineThetaShifted_apply]

/-- **`θ'_r` is compatible with restriction up to Frobenius**: for `r ≤ s`, restricting
`θ'_s x` to length `r` gives `θ'_r (φ^(-(s - r)) x)`. -/
theorem truncate_finiteFontaineThetaShifted {r s : ℕ} (h : r ≤ s) (x : 𝕎 R♭) :
    TruncatedWittVector.truncate h (finiteFontaineThetaShifted R p s x) =
      finiteFontaineThetaShifted R p r ((frobeniusEquiv p R♭ ^ (s - r)).symm x) := by
  obtain ⟨y, rfl⟩ := (frobeniusEquiv p R♭ ^ s).surjective x
  have hs : frobeniusEquiv p R♭ ^ s = frobeniusEquiv p R♭ ^ (s - r) * frobeniusEquiv p R♭ ^ r := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hs, RingAut.mul_apply, RingEquiv.symm_apply_apply,
    finiteFontaineThetaShifted_frobeniusEquiv_pow, ← RingAut.mul_apply, ← hs,
    finiteFontaineThetaShifted_frobeniusEquiv_pow, truncate_finiteFontaineTheta]

/-- **`θ'_r` intertwines the Frobenius maps**: the length-reducing Witt Frobenius
`F : W_(r+1)(R) → W_r(R)` satisfies `F (θ'_(r+1) x) = θ'_r x`. -/
@[simp]
theorem frobenius_finiteFontaineThetaShifted (r : ℕ) (x : 𝕎 R♭) :
    TruncatedWittVector.frobenius r (finiteFontaineThetaShifted R p (r + 1) x) =
      finiteFontaineThetaShifted R p r x := by
  obtain ⟨y, rfl⟩ := (frobeniusEquiv p R♭ ^ (r + 1)).surjective x
  rw [finiteFontaineThetaShifted_frobeniusEquiv_pow, frobenius_finiteFontaineTheta, pow_succ,
    RingAut.mul_apply, finiteFontaineThetaShifted_frobeniusEquiv_pow,
    _root_.WittVector.frobeniusEquiv_apply]

/-- **`θ'_r` intertwines the Verschiebung**: if `l` lifts `V(1)` along `θ_(r+1)`, then
`V (θ'_r x) = θ'_(r+1) (φ^(r+1)(l) * x)`. -/
theorem verschiebung_finiteFontaineThetaShifted {r : ℕ} {l : 𝕎 R♭}
    (hl : finiteFontaineTheta R p (r + 1) l = TruncatedWittVector.verschiebung r 1) (x : 𝕎 R♭) :
    TruncatedWittVector.verschiebung r (finiteFontaineThetaShifted R p r x) =
      finiteFontaineThetaShifted R p (r + 1) ((frobeniusEquiv p R♭ ^ (r + 1)) l * x) := by
  obtain ⟨y, rfl⟩ := (frobeniusEquiv p R♭ ^ (r + 1)).surjective x
  rw [← map_mul, finiteFontaineThetaShifted_frobeniusEquiv_pow, pow_succ, RingAut.mul_apply,
    finiteFontaineThetaShifted_frobeniusEquiv_pow, verschiebung_finiteFontaineTheta hl,
    RingEquiv.symm_apply_apply]

end TauCeti.WittVector
