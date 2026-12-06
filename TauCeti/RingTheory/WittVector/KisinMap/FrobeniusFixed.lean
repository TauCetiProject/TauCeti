/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import TauCeti.RingTheory.WittVector.KisinMap
public import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Factoring the Kisin map through the Frobenius-fixed constant ring `Λ = W(𝔽_{p^f})`

When `k` is a finite field of cardinality `p ^ f` and `R` is a `ϖ`-adically complete perfect
domain of characteristic `p` (such as `R = O_C♭`), any ring homomorphism `σ : k →+* R` induces a
ring isomorphism `e : k ≃+* frobeniusFixedSubring R p f` (`TauCeti.ringEquivFrobeniusFixedSubring`),
hence a ring isomorphism `WittVector.mapEquiv e : W(k) ≃+* Λ = W(frobeniusFixedSubring R p f)`.
Consequently, the Kisin map `W(k)⟦X⟧ →+* W(R)` restricts on `W(k)` to `WittVector.mapEquiv e`
followed by the inclusion `Λ → W(R)`, factors through `Λ⟦X⟧ →+* W(R)` with `X ↦ [ϖ]`
(`TauCeti.WittVector.kisinMap_eq_comp_frobeniusFixedSubring`), and has the same image as the
`Λ`-algebra Kisin map (`TauCeti.WittVector.range_kisinMap_eq_frobeniusFixedSubring`).

## Main results

* `TauCeti.WittVector.kisinMap_eq_comp_frobeniusFixedSubring`: for a finite field `k` of
  cardinality `p ^ f` and a domain `R`, `kisinMap p σ ϖ` factors through
  `kisinMap p (frobeniusFixedSubring R p f).subtype ϖ` via
  `PowerSeries.map (WittVector.mapEquiv (ringEquivFrobeniusFixedSubring R p f σ hcard))`.
* `TauCeti.WittVector.kisinMap_comp_symm_frobeniusFixedSubring`: transporting `kisinMap p σ ϖ`
  along the inverse isomorphism recovers `kisinMap p (frobeniusFixedSubring R p f).subtype ϖ`.
* `TauCeti.WittVector.range_kisinMap_eq_frobeniusFixedSubring`: `kisinMap p σ ϖ` and
  `kisinMap p (frobeniusFixedSubring R p f).subtype ϖ` have the same range in `W(R)`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §1.1.1 and §2.1.1.
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §4.4.
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R] [CharP R p]
  [PerfectRing R p]

/-- For a finite field `k` of cardinality `p ^ f` and a domain `R`, the Kisin map
`kisinMap p σ ϖ : W(k)⟦X⟧ →+* W(R)` factors through `Λ⟦X⟧ →+* W(R)` (with `Λ = W(𝔽_{p^f})`) via
the isomorphism `WittVector.mapEquiv (ringEquivFrobeniusFixedSubring R p σ hcard)`. -/
theorem kisinMap_eq_comp_frobeniusFixedSubring {k : Type*} [Field k] [Finite k] (f : ℕ)
    (σ : k →+* R) (hcard : Nat.card k = p ^ f) (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    kisinMap p σ ϖ =
      (kisinMap p (frobeniusFixedSubring R p f).subtype ϖ).comp
        (PowerSeries.map
          (_root_.WittVector.mapEquiv
            (ringEquivFrobeniusFixedSubring R p σ hcard)).toRingHom) := by
  have hσ := subtype_comp_ringEquivFrobeniusFixedSubring R p σ hcard
  have heq : (_root_.WittVector.mapEquiv (p := p)
      (ringEquivFrobeniusFixedSubring R p σ hcard)).toRingHom =
      _root_.WittVector.map (ringEquivFrobeniusFixedSubring R p σ hcard).toRingHom :=
    RingHom.ext fun _ ↦ _root_.WittVector.mapEquiv_apply _ _
  rw [heq]
  have h := kisinMap_comp (p := p)
    (ringEquivFrobeniusFixedSubring R p σ hcard).toRingHom
    (frobeniusFixedSubring R p f).subtype ϖ
  simpa only [hσ] using h

/-- Transporting `kisinMap p σ ϖ : W(k)⟦X⟧ →+* W(R)` along the inverse isomorphism
`Λ⟦X⟧ ≃+* W(k)⟦X⟧` recovers `kisinMap p (frobeniusFixedSubring R p f).subtype ϖ`. -/
theorem kisinMap_comp_symm_frobeniusFixedSubring {k : Type*} [Field k] [Finite k] (f : ℕ)
    (σ : k →+* R) (hcard : Nat.card k = p ^ f) (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    (kisinMap p σ ϖ).comp
        (PowerSeries.map
          (_root_.WittVector.mapEquiv
            (ringEquivFrobeniusFixedSubring R p σ hcard)).symm.toRingHom) =
      kisinMap p (frobeniusFixedSubring R p f).subtype ϖ := by
  have hσ : σ.comp (ringEquivFrobeniusFixedSubring R p σ hcard).symm.toRingHom =
      (frobeniusFixedSubring R p f).subtype :=
    RingHom.ext fun y ↦ ringEquivFrobeniusFixedSubring_symm_apply R p σ hcard y
  have heq : (_root_.WittVector.mapEquiv (p := p)
      (ringEquivFrobeniusFixedSubring R p σ hcard)).symm.toRingHom =
      _root_.WittVector.map (ringEquivFrobeniusFixedSubring R p σ hcard).symm.toRingHom :=
    RingHom.ext fun _ ↦ by simp [_root_.WittVector.mapEquiv_symm]
  rw [heq, ← kisinMap_comp, hσ]

/-- For a finite field `k` of cardinality `p ^ f` and a domain `R`, the Kisin map `W(k)⟦X⟧ →+* W(R)`
and the `Λ`-algebra Kisin map `Λ⟦X⟧ →+* W(R)` have the same image in `W(R)`. -/
theorem range_kisinMap_eq_frobeniusFixedSubring {k : Type*} [Field k] [Finite k] (f : ℕ)
    (σ : k →+* R) (hcard : Nat.card k = p ^ f) (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    Set.range (kisinMap p σ ϖ) =
      Set.range (kisinMap p (frobeniusFixedSubring R p f).subtype ϖ) := by
  have hσ := subtype_comp_ringEquivFrobeniusFixedSubring R p σ hcard
  have h := range_kisinMap_comp_equiv (p := p)
    (ringEquivFrobeniusFixedSubring R p σ hcard) (frobeniusFixedSubring R p f).subtype ϖ
  simpa only [hσ] using h

end TauCeti.WittVector
