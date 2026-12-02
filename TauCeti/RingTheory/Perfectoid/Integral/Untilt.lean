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

More generally, for an ideal `I` of `W(S)` such that `S` is complete for the image of `I`
under the zeroth-coordinate map and `p` is a nonunit in `W(S) ⧸ I`, the tilt of `W(S) ⧸ I`
is canonically `S`. The equivalence is natural for ring homomorphisms inducing maps of the
Witt-vector quotients, and its coordinates are computed by successive inverse Frobenius iterates.
If the quotient is `p`-adically complete, Fontaine's map corresponds to the quotient map,
and the sharp of each inverse Frobenius iterate is the corresponding Teichmüller class.

## References

* K. Česnavičius and P. Scholze, *Purity for flat cohomology*, Proposition 2.1.9 and (2.1.2.1).
* B. Bhatt, M. Morrow, and P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.2(i).
-/

public section

open Ideal WittVector
open scoped Function

namespace Ideal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

variable (I : Ideal (WittVector p S)) [IsAdicComplete (I.map constantCoeff) S]
  [Fact ¬IsUnit (p : WittVector p S ⧸ I)]

/-- A perfect ring complete for the image of `I` under the zeroth Witt coordinate is canonically
the tilt of `W(S) ⧸ I` when `p` is a nonunit there. -/
noncomputable def preTiltEquivQuotient : S ≃+* PreTilt (WittVector p S ⧸ I) p := by
  let e : ModP (WittVector p S ⧸ I) p ≃+* S ⧸ I.map constantCoeff := I.wittVectorQuotientPEquiv
  letI : CharP (S ⧸ I.map constantCoeff) p := e.symm.toRingHom.charP e.symm.injective p
  let f := (PerfectionMap.of_isAdicComplete p (I.map constantCoeff)).equiv
  exact (f.trans (Perfection.mapEquiv p e.symm)).trans PreTilt.equivPerfection.symm

/-- The zeroth coordinate of `preTiltEquivQuotient` is the class of the Teichmüller lift modulo
`I` and `p`. -/
private theorem coeff_zero_preTiltEquivQuotient (x : S) :
    PreTilt.coeff 0 (I.preTiltEquivQuotient x) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk I (teichmuller p x)) := by
  apply I.wittVectorQuotientPEquiv.injective
  calc
    _ = Ideal.Quotient.mk (I.map constantCoeff) x := by
      simp [preTiltEquivQuotient, PerfectionMap.comp_equiv]
    _ = _ := by
      simpa only [teichmuller_coeff_zero] using
        (I.wittVectorQuotientPEquiv_mk_mk (teichmuller p x)).symm

/-- Coordinate `n` of the quotient tilt equivalence is the class modulo `I` and `p` of the
Teichmüller lift of the `n`th inverse Frobenius iterate. -/
@[simp]
theorem coeff_preTiltEquivQuotient (n : ℕ) (x : S) :
    PreTilt.coeff n (I.preTiltEquivQuotient x) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _
        (teichmuller p (((_root_.frobeniusEquiv S p).symm^[n]) x))) := by
  have he : I.preTiltEquivQuotient (((_root_.frobeniusEquiv S p).symm^[n]) x) =
      ((_root_.frobeniusEquiv (PreTilt (WittVector p S ⧸ I) p) p).symm^[n])
        (I.preTiltEquivQuotient x) :=
    RingHom.map_iterate_frobeniusEquiv_symm p I.preTiltEquivQuotient.toRingHom n x
  simpa only [he, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add] using
    coeff_zero_preTiltEquivQuotient I (((_root_.frobeniusEquiv S p).symm^[n]) x)

/-- The quotient tilt equivalence is natural for maps descending to the Witt-vector quotients. -/
theorem map_preTiltEquivQuotient {T : Type*} [CommRing T] [CharP T p] [PerfectRing T p]
    {J : Ideal (WittVector p T)} [IsAdicComplete (J.map constantCoeff) T]
    [Fact ¬IsUnit (p : WittVector p T ⧸ J)]
    (f : S →+* T) (hf : I ≤ J.comap (WittVector.map f)) (x : S) :
    PreTilt.map p (Ideal.quotientMap J (WittVector.map f) hf) (I.preTiltEquivQuotient x) =
      J.preTiltEquivQuotient (f x) := by
  apply PreTilt.ext
  intro n
  simp only [PreTilt.coeff_map, coeff_preTiltEquivQuotient, ModP.map_mk, Ideal.quotientMap_mk,
    map_teichmuller, RingHom.map_iterate_frobeniusEquiv_symm]

variable [IsAdicComplete (span {(p : WittVector p S ⧸ I)}) (WittVector p S ⧸ I)]

/-- Under `preTiltEquivQuotient`, Fontaine's map is the quotient map `W(S) → W(S) ⧸ I`. -/
theorem fontaineTheta_comp_map_preTiltEquivQuotient :
    (fontaineTheta (WittVector p S ⧸ I) p).comp
      (WittVector.map (I.preTiltEquivQuotient : S →+* _)) = Ideal.Quotient.mk I := by
  rw [← PreTilt.wittVectorHomEquiv_apply, ← Equiv.eq_symm_apply]
  let e : PreTilt (WittVector p S ⧸ I) p ≃+* Perfection (ModP (WittVector p S ⧸ I) p) p :=
    PreTilt.equivPerfection
  have he : Function.Injective e.toRingHom := e.injective
  apply (RingHom.cancel_left he).mp
  apply Perfection.hom_ext p
  simp [e]

/-- Fontaine's map sends a Witt vector transported along the quotient tilt equivalence to its
class modulo `I`. -/
@[simp]
theorem fontaineTheta_map_preTiltEquivQuotient (w : WittVector p S) :
    fontaineTheta (WittVector p S ⧸ I) p (WittVector.map (I.preTiltEquivQuotient : S →+* _) w) =
      Ideal.Quotient.mk I w :=
  RingHom.congr_fun I.fontaineTheta_comp_map_preTiltEquivQuotient w

/-- The sharp of a coefficient under `preTiltEquivQuotient` is its Teichmüller class. -/
@[simp]
theorem untilt_preTiltEquivQuotient (x : S) :
    (I.preTiltEquivQuotient x).untilt = Ideal.Quotient.mk I (teichmuller p x) := by
  simpa only [map_teichmuller, fontaineTheta_teichmuller, RingEquiv.coe_toRingHom] using
    I.fontaineTheta_map_preTiltEquivQuotient (teichmuller p x)

/-- The sharp of the `n`th inverse Frobenius iterate in the quotient tilt is the Teichmüller
class of the corresponding iterate in the coefficient ring. -/
@[simp]
theorem untilt_iterate_frobeniusEquiv_symm_preTiltEquivQuotient (n : ℕ) (x : S) :
    (((_root_.frobeniusEquiv (PreTilt (WittVector p S ⧸ I) p) p).symm^[n])
      (I.preTiltEquivQuotient x)).untilt =
      Ideal.Quotient.mk I (teichmuller p (((_root_.frobeniusEquiv S p).symm^[n]) x)) := by
  exact (congrArg (fun y : PreTilt (WittVector p S ⧸ I) p ↦ y.untilt)
    (RingHom.map_iterate_frobeniusEquiv_symm p I.preTiltEquivQuotient.toRingHom n x).symm).trans
      (I.untilt_preTiltEquivQuotient _)

/-- Under the Witt-vector map induced by `preTiltEquivQuotient`, the defining ideal `I`
maps onto the kernel of Fontaine's map for `W(S) ⧸ I`. -/
theorem ker_fontaineTheta_quotient_eq_map :
    RingHom.ker (fontaineTheta (WittVector p S ⧸ I) p) =
      I.map (WittVector.map (I.preTiltEquivQuotient : S →+* _)) := by
  let e := WittVector.mapEquiv (p := p) I.preTiltEquivQuotient
  have he : e.toRingHom = WittVector.map ↑I.preTiltEquivQuotient :=
    RingHom.ext (mapEquiv_apply I.preTiltEquivQuotient)
  have h := congrArg RingHom.ker I.fontaineTheta_comp_map_preTiltEquivQuotient
  rw [← RingHom.comap_ker, ← he, Ideal.mk_ker] at h
  rw [← he]
  calc
    _ = (comap e.toRingHom (RingHom.ker (fontaineTheta (WittVector p S ⧸ I) p))).map e.toRingHom :=
      (Ideal.map_comap_of_surjective e.toRingHom e.surjective _).symm
    _ = _ := congrArg (Ideal.map e.toRingHom) h

end Ideal

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {ξ : WittVector p S}

-- `WQ[ξ]` denotes the Witt-vector quotient `W(S) ⧸ (ξ)`.
local notation "WQ[" x "]" => _ ⧸ Ideal.span (Singleton.singleton x)

namespace IsDistinguished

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
      frobenius_surjective := (span {ξ}).surjective_pow_wittVector_quotient_span_natCast
      theta_kernel_principal := fun hpu hc ↦ ?_ }
  let : Fact ¬IsUnit (p : WQ[ξ]) := ⟨hpu⟩
  let := hc
  have : IsAdicComplete ((span {ξ}).map constantCoeff) S := by
    simpa only [Ideal.map_span, Set.image_singleton, constantCoeff_apply] using
      (inferInstance : IsAdicComplete (span {ξ.coeff 0}) S)
  refine ⟨⟨WittVector.map ((span {ξ}).preTiltEquivQuotient : S →+* _) ξ, ?_⟩⟩
  simpa only [Ideal.map_span, Set.image_singleton] using
    (span {ξ}).ker_fontaineTheta_quotient_eq_map

end IsDistinguished

end WittVector
