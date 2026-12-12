/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.UntiltFlat
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.Perfectoid.Integral.Untilt
import TauCeti.RingTheory.WittVector.RootCover

/-!
# Adjoining compatible roots over an integral perfectoid ring

For every integral perfectoid ring `R`, we construct an integral perfectoid `R`-algebra
`D` which is faithfully flat modulo `p` and in which every element of `R` has compatible
`p`-power roots. This is the form of André's lemma needed to descend surjectivity of
perfectoidization.

Write `R = W(R♭) ⧸ (ξ)`. After extending the tilt, each Witt vector becomes a
Teichmüller representative modulo `ξ`. The new coefficient ring is perfect, so the
Teichmüller representatives have compatible roots. Faithful flatness modulo `p` follows
from faithful flatness modulo the zeroth coordinate of `ξ`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, §7.
-/

public section

open Ideal WittVector

namespace TauCeti.Perfectoid

universe u

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsIntegralPerfectoid p R]

open IsIntegralPerfectoid in
private theorem exists_tilt_root_cover [Fact ¬IsUnit (p : R)] :
    ∃ (ξ : WittVector p (PreTilt R p)) (S : Type u) (_ : CommRing S) (f : PreTilt R p →+* S),
      RingHom.ker (fontaineTheta R p) = span {ξ} ∧ CharP S p ∧ PerfectRing S p ∧
      IsAdicComplete (span {f (ξ.coeff 0)}) S ∧
      (Ideal.quotientMap ((span {ξ.coeff 0}).map f) f le_comap_map).FaithfullyFlat ∧
      ∀ w, ∃ y : S, WittVector.map f ξ ∣ teichmuller p y - WittVector.map f w := by
  obtain ⟨g, -, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := R)
  have hn : ¬IsUnit (g.coeff 0) := fun hu ↦ (Fact.out : ¬IsUnit (p : R))
    ((associated_untilt_coeff_zero hg).isUnit_iff.mp (hu.map PreTilt.untilt))
  obtain ⟨v, hξ⟩ :=
    exists_ker_fontaineTheta_eq_span_p_add_teichmuller_mul (associated_untilt_coeff_zero hg).dvd
  let ξ := (p : WittVector p (PreTilt R p)) + teichmuller p (g.coeff 0) * v
  obtain ⟨S, _, f, hc, hp, ha, hf, he⟩ :=
    WittVector.exists_teichmuller_root_cover p (g.coeff 0) hn v
  have hspan : span {ξ.coeff 0} = span {g.coeff 0} := by
    simpa only [Ideal.map_span, Set.image_singleton, constantCoeff_apply] using
      congrArg (Ideal.map constantCoeff) (hξ.symm.trans hg)
  refine ⟨ξ, S, _, f, hξ, hc, hp, ?_, ?_, he⟩
  · rw [← Set.image_singleton, ← Ideal.map_span, hspan, Ideal.map_span, Set.image_singleton]
    exact ha
  · rw [hspan]
    exact hf

/-- **Adjoining compatible roots.** Every integral perfectoid ring admits a map to an
integral perfectoid ring which is faithfully flat modulo `p` and supplies compatible
`p`-power roots of every element of the source. -/
theorem exists_isIntegralPerfectoid_root_cover :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsIntegralPerfectoid p D) (a : R →+* D),
      (ModP.map p a).FaithfullyFlat ∧
      ∀ x : R, ∃ r : ℕ → D, r 0 = a x ∧ ∀ n, r (n + 1) ^ p = r n := by
  rcases subsingleton_or_nontrivial R with h | h
  · refine ⟨R, _, inferInstance, RingHom.id R, ?_, fun x ↦ ⟨fun _ ↦ x, rfl, fun _ ↦
      Subsingleton.elim _ _⟩⟩
    rw [ModP.map_id]
    exact RingHom.FaithfullyFlat.of_bijective Function.bijective_id
  have : Fact ¬IsUnit (p : R) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  obtain ⟨ξ, S, _, f, hξ, hc, hp, ha, hf, he⟩ := exists_tilt_root_cover p R
  let J := span {WittVector.map f ξ}
  have : IsAdicComplete (span {(WittVector.map f ξ).coeff 0}) S := by
    rw [WittVector.map_coeff]
    exact ha
  have hd := (IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ).map f
  let θ := fontaineTheta R p
  let ψ := (Ideal.Quotient.mk J).comp (WittVector.map f)
  have hψ : RingHom.ker θ ≤ RingHom.ker ψ := by
    rw [show θ = fontaineTheta R p from rfl, hξ, span_singleton_le_iff_mem,
      RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  have hs : Function.Surjective θ := IsIntegralPerfectoid.surjective_fontaineTheta
  let a := θ.liftOfSurjective hs ⟨ψ, hψ⟩
  have hq : a.comp θ = ψ := θ.liftOfSurjective_comp hs ⟨ψ, hψ⟩
  refine ⟨_, _, hd.isIntegralPerfectoid_quotient, a, ?_, fun x ↦ ?_⟩
  · refine WittVector.faithfullyFlat_modP_map θ (Ideal.Quotient.mk _) hs
      Ideal.Quotient.mk_surjective ?_ ?_ f a hq hf
    · rw [show θ = fontaineTheta R p from rfl, hξ, Ideal.map_span, Set.image_singleton,
        constantCoeff_apply]
    · simp only [J, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, constantCoeff_apply,
        WittVector.map_coeff]
  · obtain ⟨w, rfl⟩ := hs x
    obtain ⟨y, hy⟩ := he w
    refine ⟨fun n ↦ Ideal.Quotient.mk J (teichmuller p ((iterateFrobeniusEquiv S p n).symm y)),
      ?_, fun n ↦ ?_⟩
    · rw [← RingHom.comp_apply, hq, RingHom.comp_apply, Ideal.Quotient.eq]
      simpa using mem_span_singleton.mpr hy
    · rw [← map_pow, ← map_pow, iterateFrobeniusEquiv_symm_succ_pow]

end TauCeti.Perfectoid
