/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic

import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Perfectoid.Integral.Map
import TauCeti.RingTheory.Perfectoid.Integral.Untilt
import TauCeti.RingTheory.Perfectoid.PreTilt.Lift
import TauCeti.RingTheory.WittVector.Defs

/-!
# Perfectoidization by division in Witt vectors

Let `q : R → B` be a quotient of an integral perfectoid ring, and let `ξ` generate the kernel
of Fontaine's map `θ_R`. Consider perfect `R♭`-algebras `S` complete for `ξ₀` such that `ξ`
is regular in `W(S)` and divides the image of every element of `ker (q ∘ θ_R)`.

Given an initial such `S`, the ring `W(S) ⧸ (ξ)` is a perfectoidization of `B`. Indeed, a map
from `B` to a nonzero integral perfectoid ring `T` gives a solution of all the divisibility
conditions in `W(T♭)` because `ξ` maps to a generator of `ker θ_T`. The unique map `S → T♭`
then gives the unique extension `W(S) ⧸ (ξ) → T`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Proposition 7.2 and Corollary 7.3.
-/

public section

open Ideal WittVector

namespace TauCeti.Perfectoid

private theorem existsUnique_comp_quotient {A B D T : Type*}
    [Semiring A] [Semiring B] [CommRing D] [Semiring T] (π : A →+* B)
    (hπ : Function.Surjective π) {a : A} (ha : π a = 0) (φ : A →+* D)
    (i : B →+* D ⧸ span {φ a}) (hi : i.comp π = (Ideal.Quotient.mk _).comp φ)
    (b : B →+* T) (hu : ∃! g : D →+* T, g.comp φ = b.comp π) :
    ∃! g : D ⧸ span {φ a} →+* T, g.comp i = b := by
  obtain ⟨g, hg, hgu⟩ := hu
  have hker : span {φ a} ≤ RingHom.ker g := by
    rw [span_singleton_le_iff_mem, RingHom.mem_ker, ← RingHom.comp_apply, hg, RingHom.comp_apply,
      ha, map_zero]
  let γ := Ideal.Quotient.lift (span {φ a}) g fun _ hx ↦ RingHom.mem_ker.mp (hker hx)
  have hγ : γ.comp (Ideal.Quotient.mk _) = g := Ideal.Quotient.lift_comp_mk _ _ _
  refine ⟨γ, (RingHom.cancel_right hπ).mp ?_, fun δ hδ ↦ Ideal.Quotient.ringHom_ext ?_⟩
  · rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc, hγ, hg]
  · rw [hγ]
    apply hgu
    rw [RingHom.comp_assoc, ← hi, ← RingHom.comp_assoc, hδ]

variable {p : ℕ} [hp : Fact p.Prime]

private theorem existsUnique_comp_wittVector_map {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : T)]
    [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : T)}) T] [PerfectRing S p]
    (j : PreTilt R p →+* S) (b : R →+* T)
    (hu : ∃! g : S →+* PreTilt T p, g.comp j = PreTilt.map p b) :
    ∃! g : WittVector p S →+* T, g.comp (WittVector.map j) = b.comp (fontaineTheta R p) := by
  have : Nontrivial (PreTilt T p) := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  have := hu.choose.domain_nontrivial
  have : CharP S p := TauCeti.charP_of_ringHom_of_prime j p
  refine ((PreTilt.wittVectorHomEquiv p S T).existsUnique_congr
    (p := fun g ↦ g.comp j = PreTilt.map p b) fun g ↦ ?_).mp hu
  rw [← (PreTilt.wittVectorHomEquiv p (PreTilt R p) T).injective.eq_iff,
    PreTilt.wittVectorHomEquiv_apply, PreTilt.wittVectorHomEquiv_apply, theta_natural_comp,
    WittVector.map_comp, ← RingHom.comp_assoc, PreTilt.wittVectorHomEquiv_apply]

universe u

variable {R B S : Type u} [CommRing R] [CommRing B] [CommRing S]
  [IsIntegralPerfectoid p R] [Fact ¬IsUnit (p : R)] [PerfectRing S p]

/-- An initial perfect coefficient ring solving the Witt vector divisibility conditions
for a quotient of an integral perfectoid ring gives a perfectoidization of the quotient. -/
theorem exists_perfectoidization_of_wittVector_dvd (q : R →+* B) (hq : Function.Surjective q)
    {ξ : WittVector p (PreTilt R p)} (hξ : RingHom.ker (fontaineTheta R p) = span {ξ})
    (j : PreTilt R p →+* S) [IsAdicComplete (span {j (ξ.coeff 0)}) S]
    (hdiv : ∀ w ∈ RingHom.ker (q.comp (fontaineTheta R p)),
      WittVector.map j ξ ∣ WittVector.map j w)
    (hU : ∀ (T : Type u) [CommRing T] [CharP T p] [PerfectRing T p] (f : PreTilt R p →+* T),
      IsAdicComplete (span {f (ξ.coeff 0)}) T → IsRegular (WittVector.map f ξ) →
      (∀ w ∈ RingHom.ker (q.comp (fontaineTheta R p)), WittVector.map f ξ ∣ WittVector.map f w) →
      ∃! g : S →+* T, g.comp j = f) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsIntegralPerfectoid p C) (i : B →+* C),
      ∀ (T : Type u) [CommRing T] [IsIntegralPerfectoid p T],
        Function.Bijective fun g : C →+* T ↦ g.comp i := by
  let π := q.comp (fontaineTheta R p)
  have hπ : Function.Surjective π := hq.comp IsIntegralPerfectoid.surjective_fontaineTheta
  have hξ₀ : ξ ∈ RingHom.ker (fontaineTheta R p) := hξ ▸ mem_span_singleton_self ξ
  have ha : π ξ = 0 := by rw [RingHom.comp_apply, RingHom.mem_ker.mp hξ₀, map_zero]
  let C := WittVector p S ⧸ span {WittVector.map j ξ}
  let ψ := (Ideal.Quotient.mk (span {WittVector.map j ξ})).comp (WittVector.map j)
  have hker : RingHom.ker π ≤ RingHom.ker ψ := by
    intro w hw
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
    exact hdiv w hw
  let i : B →+* C := π.liftOfSurjective hπ ⟨ψ, hker⟩
  have hi : i.comp π = ψ := π.liftOfSurjective_comp hπ ⟨ψ, hker⟩
  have hC : IsIntegralPerfectoid p C := by
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact .of_subsingleton _ _
    have : CharP S p := TauCeti.charP_of_ringHom_of_prime j p
    have : IsAdicComplete (span {(WittVector.map j ξ).coeff 0}) S := by
      rw [map_coeff]
      infer_instance
    have hd := (IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ).map j
    exact hd.isIntegralPerfectoid_quotient
  refine ⟨C, _, hC, i, fun T _ _ ↦ ?_⟩
  rw [Function.bijective_iff_existsUnique]
  intro b
  rcases subsingleton_or_nontrivial T with hT | hT
  · let z : C →+* T :=
      { (0 : C →+ T) with
        map_one' := Subsingleton.elim _ _
        map_mul' _ _ := Subsingleton.elim _ _ }
    exact ⟨z, RingHom.ext fun _ ↦ Subsingleton.elim _ _,
      fun _ _ ↦ RingHom.ext fun _ ↦ Subsingleton.elim _ _⟩
  have : Fact ¬IsUnit (p : T) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
  apply existsUnique_comp_quotient π hπ ha (WittVector.map j) i hi b
  apply existsUnique_comp_wittVector_map j (b.comp q)
  have hξT := ker_fontaineTheta_eq_span_map (b.comp q) hξ
  have hc := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero hξT
  rw [map_coeff] at hc
  refine hU _ _ hc (isRegular_iff_mem_nonZeroDivisors.mpr
    (IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hξT)) ?_
  intro w hw
  rw [← mem_span_singleton, ← hξT, RingHom.mem_ker, theta_natural, RingHom.comp_apply,
    ← RingHom.comp_apply q, RingHom.mem_ker.mp hw, map_zero]

end TauCeti.Perfectoid
