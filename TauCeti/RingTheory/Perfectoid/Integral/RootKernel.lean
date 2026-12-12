/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfectoid.Integral.Map
import TauCeti.RingTheory.Perfectoid.Integral.Untilt
import TauCeti.RingTheory.Perfectoid.PreTilt.Range
import TauCeti.RingTheory.Perfectoid.PreTilt.Roots

/-!
# Killing compatible roots in a perfectoid quotient

Given a map `f : A → B` from an integral perfectoid ring to a `p`-adically complete ring,
we produce an integral perfectoid quotient of `A` through which `f` factors and which kills
every compatible sequence of `p`-power roots in the kernel of `f`.

For nonzero `B`, let `S` be the image of the tilted map. The ring `S` is perfect and
complete for the image of the zeroth coordinate of a generator `ξ` of the Fontaine kernel.
The desired quotient is `W(S) ⧸ (ξ)`. Naturality of Fontaine's map gives the factorisation,
and the Teichmüller representatives of elements killed by the tilt vanish in this quotient.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, proof of Theorem 7.4.
-/

public section

open Ideal WittVector

namespace TauCeti.Perfectoid

variable {A B : Type*} [CommRing A] [CommRing B] (p : ℕ) [Fact p.Prime]
  [IsIntegralPerfectoid p A] [IsAdicComplete (span {(p : B)}) B]

private theorem exists_quotient_of_tilt_range [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)]
    (f : A →+* B) :
    ∃ I : Ideal A, IsIntegralPerfectoid p (A ⧸ I) ∧ I ≤ RingHom.ker f ∧
      ∀ x : PreTilt A p, PreTilt.map p f x = 0 → x.untilt ∈ I := by
  obtain ⟨ξ, hd, hξ⟩ :=
    IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  have hξ₀ : ξ ∈ RingHom.ker (fontaineTheta A p) := hξ ▸ mem_span_singleton_self ξ
  let i := (PreTilt.map p f).rangeRestrict
  have := (PreTilt.map p f).range.subtype.charP Subtype.val_injective p
  have : PerfectRing (PreTilt.map p f).range p :=
    AlgHom.perfectRing_range (PreTilt.map p f).toIntAlgHom
  have : IsAdicComplete (span {(WittVector.map i ξ).coeff 0}) (PreTilt.map p f).range := by
    rw [WittVector.map_coeff]
    exact PreTilt.isAdicComplete_range_map f hξ₀
  let J := span {WittVector.map i ξ}
  have := (hd.map i).isIntegralPerfectoid_quotient
  let ψ := (Ideal.Quotient.mk J).comp (WittVector.map i)
  have hψ : RingHom.ker (fontaineTheta A p) ≤ RingHom.ker ψ := by
    rw [hξ, span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    exact mem_span_singleton_self _
  let θ := fontaineTheta A p
  have hθ : Function.Surjective θ := IsIntegralPerfectoid.surjective_fontaineTheta
  let g := θ.liftOfSurjective hθ ⟨ψ, hψ⟩
  have hg (w) : g (θ w) = ψ w := θ.liftOfSurjective_comp_apply hθ ⟨ψ, hψ⟩ w
  have hgs : Function.Surjective g := by
    intro b
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective.comp
      (WittVector.map_surjective i (PreTilt.map p f).rangeRestrict_surjective) b
    exact ⟨θ w, (hg w).trans hw⟩
  refine ⟨RingHom.ker g, .of_ringEquiv (RingHom.quotientKerEquivOfSurjective hgs).symm, ?_, ?_⟩
  · intro a ha
    obtain ⟨w, rfl⟩ := hθ a
    rw [RingHom.mem_ker, hg, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at ha
    obtain ⟨y, hy⟩ := mem_span_singleton.mp ha
    obtain ⟨v, rfl⟩ := WittVector.map_surjective i (PreTilt.map p f).rangeRestrict_surjective y
    have he : WittVector.map (PreTilt.map p f) w = WittVector.map (PreTilt.map p f) (ξ * v) :=
      congrArg (WittVector.map (PreTilt.map p f).range.subtype) (hy.trans (map_mul _ _ _).symm)
    rw [RingHom.mem_ker, show θ = fontaineTheta A p from rfl, ← theta_natural, he,
      theta_natural, map_mul,
      RingHom.mem_ker.mp hξ₀, zero_mul, map_zero]
  · intro x hx
    have hi : i x = 0 := Subtype.ext hx
    rw [RingHom.mem_ker, ← fontaineTheta_teichmuller, hg, RingHom.comp_apply,
      map_teichmuller, hi, teichmuller_zero, map_zero]

/-- A map from an integral perfectoid ring to a `p`-adically complete ring factors through
an integral perfectoid quotient killing all compatible root sequences in the kernel. -/
theorem exists_isIntegralPerfectoid_quotient_of_roots (f : A →+* B) :
    ∃ I : Ideal A, IsIntegralPerfectoid p (A ⧸ I) ∧ I ≤ RingHom.ker f ∧
      ∀ r : ℕ → A, (∀ n, r (n + 1) ^ p = r n) → (∀ n, f (r n) = 0) → r 0 ∈ I := by
  rcases subsingleton_or_nontrivial B with h | h
  · have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact ⟨⊤, .of_subsingleton _ _, fun _ _ ↦ RingHom.mem_ker.mpr (Subsingleton.elim _ _),
      fun _ _ _ ↦ Submodule.mem_top⟩
  have := f.domain_nontrivial
  have : Fact ¬IsUnit (p : A) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  have : Fact ¬IsUnit (p : B) := ⟨IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self _)⟩
  obtain ⟨I, hI, hker, hroot⟩ := exists_quotient_of_tilt_range p f
  refine ⟨I, hI, hker, fun r hr h ↦ ?_⟩
  obtain ⟨x, hx, hx'⟩ := (PreTilt.exists_untilt_eq_and_map_eq_zero_iff p f _).mpr ⟨r, rfl, hr, h⟩
  exact hx ▸ hroot x hx'

end TauCeti.Perfectoid
