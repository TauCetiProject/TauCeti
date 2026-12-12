/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfectoid.Integral.RelativeUntilt
import TauCeti.RingTheory.Perfectoid.Integral.Map

/-!
# Factoring a pair of maps through a common integral perfectoid ring

Suppose two integral perfectoid algebras over an integral perfectoid base map compatibly
to a `p`-adically complete ring `T`. Both maps factor compatibly through the same integral
perfectoid ring. For nonzero `T` we use `W(T♭) ⧸ (ξ)`, where `ξ` is the image of a generator
of the Fontaine kernel of the base. This allows the use of the universal property of
perfectoidization even when testing an equality in a tensor product modulo `p`.
-/

public section

open Ideal WittVector

namespace TauCeti.Perfectoid

universe u

variable {p : ℕ} [Fact p.Prime] {R C D : Type*} {T : Type u}
  [CommRing R] [CommRing C] [CommRing D] [CommRing T] [IsIntegralPerfectoid p R]
  [IsIntegralPerfectoid p C] [IsIntegralPerfectoid p D] [IsAdicComplete (span {(p : T)}) T]

private theorem exists_lift_untiltQuotientMap [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : C)]
    [Fact ¬IsUnit (p : T)] (i : R →+* C) (k : C →+* T) {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) {η : WittVector p (PreTilt T p)}
    (hη : η ∈ RingHom.ker (fontaineTheta T p))
    (he : WittVector.map (PreTilt.map p (k.comp i)) ξ = η) :
    ∃ g : C →+* WittVector p (PreTilt T p) ⧸ span {η}, (PreTilt.untiltQuotientMap hη).comp g = k ∧
      ∀ w, g (i (fontaineTheta R p w)) =
        Ideal.Quotient.mk _ (WittVector.map (PreTilt.map p (k.comp i)) w) := by
  let ψ := (Ideal.Quotient.mk (span {η})).comp (WittVector.map (PreTilt.map p k))
  have hψ : RingHom.ker (fontaineTheta C p) ≤ RingHom.ker ψ := by
    rw [ker_fontaineTheta_eq_span_map i hξ, span_singleton_le_iff_mem, RingHom.mem_ker,
      RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rw [PreTilt.map_comp] at he
    exact mem_span_singleton.mpr (he ▸ dvd_refl _)
  have hs := IsIntegralPerfectoid.surjective_fontaineTheta (p := p) (A := C)
  let g := (fontaineTheta C p).liftOfSurjective hs ⟨ψ, hψ⟩
  have hg (w) : g (fontaineTheta C p w) = ψ w :=
    RingHom.liftOfSurjective_comp_apply _ hs ⟨ψ, hψ⟩ w
  refine ⟨g, RingHom.ext fun c ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hs c
    rw [RingHom.comp_apply, hg, RingHom.comp_apply, PreTilt.untiltQuotientMap_mk, theta_natural]
  · rw [← theta_natural, hg, PreTilt.map_comp]
    rfl

variable (p) in
/-- Compatible maps into a complete ring lift to compatible maps into an integral
perfectoid ring over the same base. -/
theorem exists_isIntegralPerfectoid_common_target (i : R →+* C) (a : R →+* D)
    (k : C →+* T) (l : D →+* T) (h : k.comp i = l.comp a) :
    ∃ (U : Type u) (_ : CommRing U) (_ : IsIntegralPerfectoid p U)
      (g : C →+* U) (j : D →+* U) (q : U →+* T),
      g.comp i = j.comp a ∧ q.comp g = k ∧ q.comp j = l := by
  rcases subsingleton_or_nontrivial T with hT | hT
  · exact ⟨T, _, .of_subsingleton _ _, k, l, RingHom.id _, h, rfl, rfl⟩
  have := k.domain_nontrivial
  have := l.domain_nontrivial
  have := i.domain_nontrivial
  have : Fact ¬IsUnit (p : R) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  have : Fact ¬IsUnit (p : C) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  have : Fact ¬IsUnit (p : D) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  have : Fact ¬IsUnit (p : T) := ⟨IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self _)⟩
  obtain ⟨ξ, hd, hξ⟩ :=
    IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := R)
  have hξ₀ : ξ ∈ RingHom.ker (fontaineTheta R p) := hξ ▸ mem_span_singleton_self ξ
  let η := WittVector.map (PreTilt.map p (k.comp i)) ξ
  have hη : η ∈ RingHom.ker (fontaineTheta T p) := by
    rw [RingHom.mem_ker, theta_natural, RingHom.mem_ker.mp hξ₀, map_zero]
  obtain ⟨g, hg, hg'⟩ := exists_lift_untiltQuotientMap i k hξ hη rfl
  obtain ⟨j, hj, hj'⟩ := exists_lift_untiltQuotientMap a l hξ hη (by rw [← h])
  refine ⟨_, _, PreTilt.isIntegralPerfectoid_untiltQuotient hη (hd.map _), g, j,
    PreTilt.untiltQuotientMap hη, ?_, hg, hj⟩
  ext x
  obtain ⟨w, rfl⟩ := IsIntegralPerfectoid.surjective_fontaineTheta (p := p) x
  rw [RingHom.comp_apply, RingHom.comp_apply, hg', hj', h]

end TauCeti.Perfectoid
