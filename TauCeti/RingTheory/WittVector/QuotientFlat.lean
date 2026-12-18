/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.WittVector.Quotient

/-!
# Faithful flatness modulo `p` for maps of untilts

Let `R` and `T` be quotients of the Witt vectors of perfect rings `k` and `S` of characteristic
`p`. A map `q : R → T` induced by `f : k → S` is faithfully flat modulo `p` if `f` is faithfully
flat modulo the zeroth coordinates of the defining ideals. In particular, for an untilt defined
by a distinguished vector `ξ` and its image under `W(f)`, it suffices to check faithful flatness
of `k ⧸ (ξ₀) → S ⧸ (f(ξ₀))`.
-/

public section

open Ideal

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {k R : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  [CommRing R]

private theorem exists_modPEquiv (θ : WittVector p k →+* R) (hθ : Function.Surjective θ)
    {I : Ideal k} (hI : (RingHom.ker θ).map constantCoeff = I) :
    ∃ e : ModP R p ≃+* k ⧸ I, ∀ w : WittVector p k,
      e (Ideal.Quotient.mk _ (θ w)) = Ideal.Quotient.mk I (w.coeff 0) := by
  subst I
  let e : ModP R p ≃+* ModP (WittVector p k ⧸ RingHom.ker θ) p :=
    Ideal.quotientEquiv _ _ (RingHom.quotientKerEquivOfSurjective hθ).symm
      (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  refine ⟨e.trans (RingHom.ker θ).wittVectorQuotientPEquiv, fun w ↦ ?_⟩
  rw [RingEquiv.trans_apply, Ideal.quotientEquiv_mk,
    RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.wittVectorQuotientPEquiv_mk_mk]

variable {S T : Type*} [CommRing S] [CharP S p] [PerfectRing S p] [CommRing T]

/-- A map of Witt vector quotients is faithfully flat modulo `p` if the induced map of
coefficient rings modulo the zeroth coordinates of the two kernels is faithfully flat. -/
theorem faithfullyFlat_modP_map (θ : WittVector p k →+* R) (φ : WittVector p S →+* T)
    (hθ : Function.Surjective θ) (hφ : Function.Surjective φ) {I : Ideal k} {J : Ideal S}
    (hI : (RingHom.ker θ).map constantCoeff = I) (hJ : (RingHom.ker φ).map constantCoeff = J)
    (f : k →+* S) (q : R →+* T) (hq : q.comp θ = φ.comp (WittVector.map f))
    {hf : I ≤ J.comap f} (hflat : (Ideal.quotientMap J f hf).FaithfullyFlat) :
    (ModP.map p q).FaithfullyFlat := by
  obtain ⟨e, he⟩ := exists_modPEquiv θ hθ hI
  obtain ⟨d, hd⟩ := exists_modPEquiv φ hφ hJ
  have h : ModP.map p q = d.symm.toRingHom.comp
      ((Ideal.quotientMap J f hf).comp e.toRingHom) := by
    refine Ideal.Quotient.ringHom_ext <| RingHom.ext fun x ↦ ?_
    obtain ⟨w, rfl⟩ := hθ x
    change ModP.map p q (Ideal.Quotient.mk _ (θ w)) =
      d.symm (Ideal.quotientMap J f hf (e (Ideal.Quotient.mk _ (θ w))))
    rw [RingEquiv.eq_symm_apply, ModP.map_mk, ← RingHom.comp_apply q θ, hq, RingHom.comp_apply,
      hd, map_coeff, he, Ideal.quotientMap_mk]
  rw [h]
  exact .comp (.comp (.of_bijective e.bijective) hflat) (.of_bijective d.symm.bijective)

end WittVector
