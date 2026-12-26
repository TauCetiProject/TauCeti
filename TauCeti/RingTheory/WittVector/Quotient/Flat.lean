/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.WittVector.Quotient.Basic

/-!
# Faithful flatness modulo `p` for maps of untilts

Let `R` and `T` be quotients of the Witt vectors of semiperfect rings `k` and `S` of characteristic
`p`. A map `q : R → T` induced by `f : k → S` is faithfully flat modulo `p` if `f` is faithfully
flat modulo the zeroth coordinates of the defining ideals. In particular, for an untilt defined
by a distinguished vector `ξ` and its image under `W(f)`, it suffices to check faithful flatness
of `k ⧸ (ξ₀) → S ⧸ (f(ξ₀))`.
-/

public section

open Ideal

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {k R : Type*} [CommRing k] [CharP k p]
  [CommRing R]

variable {S T : Type*} [CommRing S] [CharP S p] [CommRing T]

/-- A map of Witt vector quotients is faithfully flat modulo `p` if the induced map of
coefficient rings modulo the zeroth coordinates of the two kernels is faithfully flat. -/
theorem faithfullyFlat_modP_map (hk : Function.Surjective (_root_.frobenius k p))
    (hS : Function.Surjective (_root_.frobenius S p))
    (θ : WittVector p k →+* R) (φ : WittVector p S →+* T)
    (hθ : Function.Surjective θ) (hφ : Function.Surjective φ) {I : Ideal k} {J : Ideal S}
    (hI : (RingHom.ker θ).map constantCoeff = I) (hJ : (RingHom.ker φ).map constantCoeff = J)
    (f : k →+* S) (q : R →+* T) (hq : q.comp θ = φ.comp (WittVector.map f))
    {hf : I ≤ J.comap f} (hflat : (Ideal.quotientMap J f hf).FaithfullyFlat) :
    (ModP.map p q).FaithfullyFlat := by
  let e : ModP R p ≃+* k ⧸ I := quotientPEquivOfSurjective hk θ hθ hI
  let d : ModP T p ≃+* S ⧸ J := quotientPEquivOfSurjective hS φ hφ hJ
  have h : ModP.map p q = d.symm.toRingHom.comp
      ((Ideal.quotientMap J f hf).comp e.toRingHom) := by
    refine Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ ?_
    obtain ⟨w, rfl⟩ := hθ x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [RingEquiv.eq_symm_apply, ModP.map_mk, ← RingHom.comp_apply q θ, hq, RingHom.comp_apply,
      quotientPEquivOfSurjective_mk, map_coeff, quotientPEquivOfSurjective_mk,
      Ideal.quotientMap_mk]
  rw [h]
  exact .comp (.comp (.of_bijective e.bijective) hflat) (.of_bijective d.symm.bijective)

end WittVector
