/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.RingTheory.Perfectoid.FiniteFontaineTheta.Kernel
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt

import TauCeti.RingTheory.Coherent.SquareZero

/-!
# Coherence of the special fibre of truncated Witt vectors

The finite Fontaine map is surjective with principal kernel by
`TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_finiteFontaineTheta` and
`TauCeti.Perfectoid.IsIntegralPerfectoid.ker_finiteFontaineTheta_eq_span_prod`. Reducing this
presentation modulo `p` expresses `W_r(A) ⧸ p` as a quotient of the tilt by a principal ideal.
In particular, coherence of the tilt implies coherence of this special fibre.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), Lemmas 3.9 and 3.12.
-/

public section

open Ideal WittVector TauCeti.WittVector

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

variable (p A) in
/-- If the tilt `A♭` of an integral perfectoid ring `A` is a coherent ring, then so is
`W_r(A) ⧸ p` for every `r`, being the quotient of `A♭ = W(A♭) ⧸ p` by the principal ideal generated
by the image of a generator of `ker θ_r`. -/
theorem isCoherentRing_truncatedWittVector_quotient_natCast [IsCoherentRing (PreTilt A p)]
    (r : ℕ) : IsCoherentRing
      (TruncatedWittVector p r A ⧸ span {(p : TruncatedWittVector p r A)}) := by
  have : IsCoherentRing
      (WittVector p (PreTilt A p) ⧸ span {(p : WittVector p (PreTilt A p))}) :=
    (RingEquiv.isCoherentRing_iff quotientPEquiv).mpr ‹_›
  obtain ⟨ξ, -, hξ⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  have hsurj := surjective_finiteFontaineTheta (p := p) (R := A) r
  let f := Ideal.quotientMap (span {(p : TruncatedWittVector p r A)}) (finiteFontaineTheta A p r)
    (I := span {(p : WittVector p (PreTilt A p))}) (by
      rw [span_singleton_le_iff_mem, mem_comap, map_natCast]
      exact mem_span_singleton_self _)
  have hf : Function.Surjective f := Ideal.quotientMap_surjective hsurj
  have hker : (RingHom.ker f).FG := by
    set η := ∏ j ∈ Finset.range r, (frobeniusEquiv p (PreTilt A p)).symm^[j] ξ
    have hη : RingHom.ker (finiteFontaineTheta A p r) = span {η} :=
      ker_finiteFontaineTheta_eq_span_prod hξ r
    refine ⟨{Ideal.Quotient.mk _ η}, le_antisymm ?_ fun x hx ↦ ?_⟩
    · rw [Finset.coe_singleton, span_singleton_le_iff_mem, RingHom.mem_ker,
        Ideal.quotientMap_mk, RingHom.mem_ker.mp (hη.ge (mem_span_singleton_self η)), map_zero]
    · -- If `θ_r(z) = p θ_r(z')`, then `z - p z'` is a multiple of the generator `η` of `ker θ_r`.
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingHom.mem_ker, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_dvd] at hx
      obtain ⟨y, hy⟩ := hx
      obtain ⟨z', rfl⟩ := hsurj y
      obtain ⟨c, hc⟩ : η ∣ z - p * z' := by
        rw [← mem_span_singleton, ← hη, RingHom.mem_ker, map_sub, hy, map_mul, map_natCast,
          sub_self]
      rw [Finset.coe_singleton, mem_span_singleton]
      refine ⟨Ideal.Quotient.mk _ c, ?_⟩
      rw [← map_mul, ← hc, Ideal.Quotient.eq, sub_sub_cancel]
      exact mul_mem_right _ _ (mem_span_singleton_self _)
  let := f.toAlgebra
  exact ((isCoherentRing_iff_of_surjective hf hker).mp ‹_›).1

end TauCeti.Perfectoid.IsIntegralPerfectoid
