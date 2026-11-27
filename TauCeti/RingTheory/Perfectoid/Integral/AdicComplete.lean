/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.WittVector.Primitive.Quotient

/-!
# Adic completeness of an integral perfectoid ring and its tilt

For an element of the tilt whose sharp divides `p`, completeness for that element on the tilt
is equivalent to completeness for its sharp on the untilt.

## References

* K. Česnavičius and P. Scholze, *Purity for flat cohomology*, Proposition 2.1.9.
-/

public section

open Ideal WittVector

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- For `t` in the tilt of an integral perfectoid ring with `t♯ ∣ p`, the tilt is `t`-adically
complete if and only if the ring is `t♯`-adically complete. -/
theorem isAdicComplete_preTilt_iff {t : PreTilt A p} (ht : t.untilt ∣ (p : A)) :
    IsAdicComplete (span {t}) (PreTilt A p) ↔ IsAdicComplete (span {t.untilt}) A := by
  refine ⟨fun h ↦ ?_, fun h ↦ PreTilt.isAdicComplete_span_singleton ht⟩
  have : IsAdicComplete (span {t}) (PreTilt A p) := h
  obtain ⟨ξ, hdist, hker⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  let x := Ideal.Quotient.mk (span {ξ}) (teichmuller p t)
  have hx : IsAdicComplete (span {x}) (WittVector p (PreTilt A p) ⧸ span {ξ}) :=
    hdist.isAdicComplete_quotient
      (Ideal.le_radical (Ideal.mem_span_singleton.mpr
        (dvd_coeff_zero_of_ker_fontaineTheta_eq_span hker ht)))
  let e : (WittVector p (PreTilt A p) ⧸ span {ξ}) ≃+* A :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta (p := p) (A := A)))
  have he : e x = t.untilt := by
    simp [e, x, fontaineTheta_teichmuller]
  have hmap : (span {x}).map (e : _ →+* A) = span {t.untilt} := by
    rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, he]
  exact hmap ▸ (IsAdicComplete.congr_ringEquiv (span {x}) e).mpr hx

end TauCeti.Perfectoid.IsIntegralPerfectoid
