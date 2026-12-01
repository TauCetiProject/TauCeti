/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.Perfection.MapEquiv
import TauCeti.RingTheory.Perfectoid.PreTilt.Lift
import TauCeti.RingTheory.WittVector.Quotient

/-!
# Integral untilts from distinguished Witt vectors

Let `S` be a perfect ring of characteristic `p` and `ξ` a distinguished element of `W(S)`. If
`S` is complete for the zeroth coordinate of `ξ`, then `W(S) ⧸ (ξ)` is integral perfectoid. Its
tilt is canonically `S`, with sharp induced by the Teichmüller map and Fontaine's map induced by
the quotient. This realizes complete perfect algebras as tilts and permits the construction of
integral perfectoid rings by lifting the coefficients of a Fontaine kernel generator.

The tilt equivalence is natural for ring homomorphisms carrying one defining Witt vector to
another, and its coordinates are computed by successive inverse Frobenius iterates.

## References

* K. Česnavičius and P. Scholze, *Purity for flat cohomology*, Proposition 2.1.9 and (2.1.2.1).
* B. Bhatt, M. Morrow, and P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.2(i).
-/

public section

open Ideal
open scoped Function

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {ξ : WittVector p S}

-- `WQ[ξ]` denotes the Witt-vector quotient `W(S) ⧸ (ξ)`.
local notation "WQ[" x "]" => _ ⧸ Ideal.span (Singleton.singleton x)

section Tilt

variable (ξ) [IsAdicComplete (span {ξ.coeff 0}) S] [Fact ¬IsUnit (p : WQ[ξ])]

/-- A `ξ₀`-adically complete perfect ring is canonically the tilt of its Witt-vector quotient
when `p` is a nonunit there. The zeroth coordinate is reduction modulo `ξ₀`. -/
noncomputable def preTiltEquivQuotient : S ≃+* PreTilt WQ[ξ] p := by
  let e : ModP WQ[ξ] p ≃+* S ⧸ span {ξ.coeff 0} := ξ.quotientNatCastEquiv
  letI : CharP (S ⧸ span {ξ.coeff 0}) p := e.symm.toRingHom.charP e.symm.injective p
  let f := (PerfectionMap.of_isAdicComplete p (span {ξ.coeff 0})).equiv
  exact (f.trans (Perfection.mapEquiv p e.symm)).trans PreTilt.equivPerfection.symm

/-- The zeroth coordinate of `preTiltEquivQuotient` is the class of the Teichmüller lift modulo
`ξ` and `p`. -/
private theorem coeff_zero_preTiltEquivQuotient (x : S) :
    PreTilt.coeff 0 (ξ.preTiltEquivQuotient x) =
      Ideal.Quotient.mk (span {(p : WQ[ξ])}) (Ideal.Quotient.mk (span {ξ}) (teichmuller p x)) := by
  apply ξ.quotientNatCastEquiv.injective
  calc
    _ = Ideal.Quotient.mk (span {ξ.coeff 0}) x := by
      simp [preTiltEquivQuotient, PerfectionMap.comp_equiv]
    _ = _ := by
      simpa only [teichmuller_coeff_zero] using
        (ξ.quotientNatCastEquiv_mk_mk (teichmuller p x)).symm

/-- Coordinate `n` of the quotient tilt equivalence is the class modulo `ξ` and `p` of the
Teichmüller lift of the `n`th inverse Frobenius iterate. -/
@[simp]
theorem coeff_preTiltEquivQuotient (n : ℕ) (x : S) :
    PreTilt.coeff n (ξ.preTiltEquivQuotient x) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _
        (teichmuller p (((_root_.frobeniusEquiv S p).symm^[n]) x))) := by
  have he : ξ.preTiltEquivQuotient (((_root_.frobeniusEquiv S p).symm^[n]) x) =
      ((_root_.frobeniusEquiv (PreTilt WQ[ξ] p) p).symm^[n]) (ξ.preTiltEquivQuotient x) :=
    RingHom.map_iterate_frobeniusEquiv_symm p ξ.preTiltEquivQuotient.toRingHom n x
  simpa only [he, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add] using
    coeff_zero_preTiltEquivQuotient (ξ := ξ) (((_root_.frobeniusEquiv S p).symm^[n]) x)

/-- The quotient tilt equivalence is natural for maps carrying the defining Witt vector to the
defining Witt vector of the target. -/
theorem map_preTiltEquivQuotient {T : Type*} [CommRing T] [CharP T p] [PerfectRing T p]
    {η : WittVector p T} [IsAdicComplete (span {η.coeff 0}) T] [Fact ¬IsUnit (p : WQ[η])]
    (f : S →+* T)
    (hf : WittVector.map f ξ = η) (x : S) :
    PreTilt.map p (Ideal.quotientMap (span {η}) (WittVector.map f) (by
      rw [span_singleton_le_iff_mem, mem_comap, hf]
      exact mem_span_singleton_self _)) (ξ.preTiltEquivQuotient x) =
      η.preTiltEquivQuotient (f x) := by
  apply PreTilt.ext
  intro n
  simp only [PreTilt.coeff_map, coeff_preTiltEquivQuotient, ModP.map_mk, Ideal.quotientMap_mk,
    map_teichmuller, RingHom.map_iterate_frobeniusEquiv_symm]

variable [IsAdicComplete (span {(p : WQ[ξ])}) WQ[ξ]]

/-- Under `preTiltEquivQuotient`, Fontaine's map is the quotient map `W(S) → W(S) ⧸ (ξ)`. -/
theorem fontaineTheta_comp_map_preTiltEquivQuotient :
    (fontaineTheta WQ[ξ] p).comp (WittVector.map ξ.preTiltEquivQuotient.toRingHom) =
      Ideal.Quotient.mk (span {ξ}) := by
  rw [← PreTilt.wittVectorHomEquiv_apply, ← Equiv.eq_symm_apply]
  let e : PreTilt WQ[ξ] p ≃+* Perfection (ModP WQ[ξ] p) p := PreTilt.equivPerfection
  have he : Function.Injective e.toRingHom := e.injective
  apply (RingHom.cancel_left he).mp
  apply Perfection.hom_ext p
  simp [e]

/-- Fontaine's map sends a Witt vector transported along the quotient tilt equivalence to its
class modulo `ξ`. -/
@[simp]
theorem fontaineTheta_map_preTiltEquivQuotient (w : WittVector p S) :
    fontaineTheta WQ[ξ] p (WittVector.map (ξ.preTiltEquivQuotient : S →+* _) w) =
      Ideal.Quotient.mk (span {ξ}) w :=
  RingHom.congr_fun ξ.fontaineTheta_comp_map_preTiltEquivQuotient w

/-- The sharp of a coefficient under `preTiltEquivQuotient` is its Teichmüller class. -/
@[simp]
theorem untilt_preTiltEquivQuotient (x : S) :
    (ξ.preTiltEquivQuotient x).untilt = Ideal.Quotient.mk (span {ξ}) (teichmuller p x) := by
  simpa only [map_teichmuller, fontaineTheta_teichmuller, RingEquiv.coe_toRingHom] using
    ξ.fontaineTheta_map_preTiltEquivQuotient (teichmuller p x)

end Tilt

namespace IsDistinguished

section Tilt

variable [IsAdicComplete (span {ξ.coeff 0}) S] [Fact ¬IsUnit (p : WQ[ξ])]

/-- Fontaine's kernel for a distinguished Witt-vector quotient is generated by the image of
the defining element under the Witt-vector map of `preTiltEquivQuotient`. -/
theorem ker_fontaineTheta_eq_span_quotient (hξ : ξ.IsDistinguished) :
    let := hξ.isAdicComplete_quotient_natCast (ϖ := ξ.coeff 0)
      (Ideal.le_radical (mem_span_singleton_self _))
    RingHom.ker (fontaineTheta WQ[ξ] p) =
      span {WittVector.map ξ.preTiltEquivQuotient.toRingHom ξ} := by
  intro
  let e := WittVector.mapEquiv (p := p) ξ.preTiltEquivQuotient
  have he : e.toRingHom = WittVector.map ξ.preTiltEquivQuotient.toRingHom :=
    RingHom.ext (mapEquiv_apply _)
  have h := congrArg RingHom.ker ξ.fontaineTheta_comp_map_preTiltEquivQuotient
  rw [← RingHom.comap_ker, ← he, Ideal.mk_ker] at h
  calc
    _ = (comap e.toRingHom (RingHom.ker (fontaineTheta WQ[ξ] p))).map e.toRingHom :=
      (Ideal.map_comap_of_surjective e.toRingHom e.surjective _).symm
    _ = (span {ξ}).map e.toRingHom := congrArg (Ideal.map e.toRingHom) h
    _ = _ := by rw [Ideal.map_span, Set.image_singleton, he]

end Tilt

/-- The quotient of `W(S)` by a distinguished element `ξ` is integral perfectoid when the
perfect coefficient ring `S` is complete for `ξ₀`. -/
theorem isIntegralPerfectoid_quotient (hξ : ξ.IsDistinguished)
    [IsAdicComplete (span {ξ.coeff 0}) S] : TauCeti.Perfectoid.IsIntegralPerfectoid p WQ[ξ] := by
  let t := (_root_.frobeniusEquiv S p).symm (ξ.coeff 0)
  have ht : t ^ p = ξ.coeff 0 := frobeniusEquiv_symm_pow_p S p _
  have htp : t ^ p ∣ ξ.coeff 0 := by rw [ht]
  have : IsAdicComplete (span {t}) S :=
    .of_pow_le_of_pow_le (I := span {ξ.coeff 0}) (k := p) (l := 1)
      (by rw [span_singleton_pow, ht]) (by
        rw [pow_one, span_singleton_le_span_singleton, ← ht]
        exact dvd_pow_self t hp.out.ne_zero)
  have ht₀ : ξ.coeff 0 ∈ (span {t}).radical :=
    le_radical (mem_span_singleton.mpr ((dvd_pow_self t hp.out.ne_zero).trans htp))
  have hAc := hξ.isAdicComplete_quotient ht₀
  refine
    { exists_adic_element := ⟨_, hξ.mk_teichmuller_pow_dvd_natCast htp, hAc⟩
      frobenius_surjective := TauCeti.surjective_pow_modP_of_frobeniusModPow_surjective
        (hξ.bijective_frobeniusModPow_quotient htp).2
      theta_kernel_principal := fun hpu _ ↦ ?_ }
  let : Fact ¬IsUnit (p : WQ[ξ]) := ⟨hpu⟩
  exact ⟨⟨_, hξ.ker_fontaineTheta_eq_span_quotient⟩⟩

end IsDistinguished

end WittVector
