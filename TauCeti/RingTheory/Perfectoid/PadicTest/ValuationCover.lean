/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PadicTest.Basic

import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.Perfectoid.PreTilt.Lift
import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
import TauCeti.RingTheory.Valuation.Extension
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.RegularSequence

/-!
# A perfect valuation domain maps faithfully flatly to the tilt of a `p`-adic test

Let `R` be a nonzero integral perfectoid ring (the motivating case is `R = O_C`, with tilt
`R♭ = O♭`), and let `t ∈ R♭` be a choice of `p♭`: an element whose sharp `t♯` is a unit multiple
of `p` (for instance the zeroth Witt coordinate of a generator of `ker θ_R`, by
`TauCeti.Perfectoid.IsIntegralPerfectoid.associated_untilt_coeff_zero`). Let `V` be a perfect
`R♭`-algebra that is a valuation domain, in which `t` is neither zero nor a unit. Then there are a
`p`-adic test `S` over `R` and an `R♭`-algebra map `φ : V → S♭` such that `V ⧸ ker φ → S♭` is
faithfully flat and `t` divides every element of `ker φ`
(`TauCeti.PadicTest.exists_faithfullyFlat_kerLift_tiltRing`).

The test has a single cell, constructed as follows. Let `ξ` generate `ker θ_R` and let `ξ_V` be
its image in `W(V)`. The zeroth coordinate of `ξ_V` is a nonzero nonunit of `V`, so `p` is a
non-zero-divisor on `B = W(V) ⧸ (ξ_V)` (`WittVector.mk_natCast_mem_nonZeroDivisors`), and the
kernel `q` of the map `B → V → κ(V)` to the residue field is a proper ideal containing `p`.
`TauCeti.exists_isAdicComplete_valuationRing_of_isRegular` gives a cell `W` and a ring map
`B → W` sending `q` to nonunits. The corresponding map `f : V → W♭`
(`PreTilt.wittVectorHomEquiv`) is local, since `f(m)♯` is the image of `[m] ∈ q` for `m` in the
maximal ideal, and it is compatible with the tilt of a ring map `R → W`
(`PreTilt.exists_map_eq_iff`), because `W(V) → W` kills `ξ_V`. As `f(t)♯` is a unit multiple of
`p ≠ 0`, `f(t) ≠ 0`, so the kernel of `f` lies in `(t)`, the ideals of `V` being totally ordered.
Finally `W♭` is a valuation domain (`PreTilt.instValuationRing`), so `f` is faithfully flat
modulo its kernel (`RingHom.FaithfullyFlat.kerLift_of_isLocalHom`).

This route, through the cells over primes of
`TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime`, differs from the one in the
literature cited below.

## Main results

* `TauCeti.PadicTest.exists_faithfullyFlat_kerLift_tiltRing`: for a perfect valuation domain
  `V` over `R♭` in which `p♭` is neither zero nor a unit, there are a `p`-adic test `S` and an
  `R♭`-algebra map `φ : V → S♭` with `V ⧸ ker φ → S♭` faithfully flat and `ker φ ⊆ (p♭)`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Theorem 4.1.
* O. Gabber, S. Kelly, *Points in algebraic geometry*, J. Pure Appl. Algebra 219 (2015),
  Theorem 2.3.
* Compare `New.Variety.exists_faithfullyFlat_padicTest`
  (`Lib/PadicComparison/Descent/AlmostDescent`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

universe u

open Ideal IsLocalRing _root_.WittVector

namespace TauCeti.PadicTest

/-- The `p`-adic test with the single cell `W` and structure map `s : R → W`. -/
private def oneCellTest {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (W : Type u)
    [CommRing W] [IsCell p W] (s : R →+* W) : PadicTest p R where
  Index := PUnit
  Cell _ := W
  structureMap := ((RingEquiv.piUnique fun _ : PUnit.{u + 1} ↦ W).symm : W →+* _).comp s
variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]
  [Perfectoid.IsIntegralPerfectoid p R] [Fact ¬IsUnit (p : R)]
  {V : Type u} [CommRing V] [CharP V p] [PerfectRing V p] [Algebra (PreTilt R p) V]

omit [Perfectoid.IsIntegralPerfectoid p R] in
/-- For `ξ ∈ W(R♭)` whose zeroth coordinate maps to a nonzero nonunit of the local domain `V`,
there are a cell `W` and a ring map `g : W(V) → W` killing the image of `ξ` and sending the
Teichmüller lift of every element of the maximal ideal of `V` to a nonunit. -/
private theorem exists_isCell_ringHom [IsDomain V] [IsLocalRing V]
    {ξ : WittVector p (PreTilt R p)}
    (h0 : algebraMap (PreTilt R p) V (ξ.coeff 0) ≠ 0)
    (hu : ¬IsUnit (algebraMap (PreTilt R p) V (ξ.coeff 0))) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsCell p W) (g : WittVector p V →+* W),
      g (WittVector.map (algebraMap (PreTilt R p) V) ξ) = 0 ∧
        ∀ m ∈ maximalIdeal V, ¬IsUnit (g (teichmuller p m)) := by
  set ξV := WittVector.map (algebraMap (PreTilt R p) V) ξ
  have hξV : ξV.coeff 0 = algebraMap (PreTilt R p) V (ξ.coeff 0) := map_coeff _ _ _
  -- the residue map `W(V) ⧸ (ξ_V) → κ(V)`, through the zeroth coordinate
  let ψ : WittVector p V ⧸ span {ξV} →+* ResidueField V :=
    Ideal.Quotient.lift _ ((residue V).comp constantCoeff) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := mem_span_singleton'.mp ha
      rw [RingHom.comp_apply, map_mul, map_mul, constantCoeff_apply ξV, hξV,
        (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hu), mul_zero]
  have hreg : IsRegular (Ideal.Quotient.mk (span {ξV}) (p : WittVector p V)) :=
    isRegular_iff_mem_nonZeroDivisors.mpr
      (mk_natCast_mem_nonZeroDivisors ξV (hξV ▸ mem_nonZeroDivisors_of_ne_zero h0))
  have hpq : Ideal.Quotient.mk (span {ξV}) (p : WittVector p V) ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker, map_natCast, map_natCast, ← map_natCast (residue V), CharP.cast_eq_zero,
      map_zero]
  obtain ⟨W, _, _, _, _, y, hc, hne, hnu⟩ :=
    exists_isAdicComplete_valuationRing_of_isRegular (RingHom.ker_ne_top ψ) hreg hpq
  simp only [map_natCast] at hc hne
  refine ⟨W, _, { toIsAdicComplete := hc, p_ne_zero := hne }, y.comp (Ideal.Quotient.mk _), ?_,
    fun m hm ↦ hnu _ ?_⟩
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self ξV),
      map_zero]
  · rw [RingHom.mem_ker, Ideal.Quotient.lift_mk, RingHom.comp_apply, constantCoeff_apply,
      teichmuller_coeff_zero, residue_eq_zero_iff]
    exact hm

/-- For a cell `W` and a ring map `g : W(V) → W` killing the image of a generator `ξ` of `ker θ_R`
and sending Teichmüller lifts of the maximal ideal of `V` to nonunits, the corresponding map
`f : V → W♭` is local and is compatible with the tilt of a ring map `R → W`. -/
private theorem exists_ringHom_tilt [IsLocalRing V] {ξ : WittVector p (PreTilt R p)}
    (hξ : RingHom.ker (fontaineTheta R p) = span {ξ}) {W : Type u} [CommRing W] [IsCell p W]
    (g : WittVector p V →+* W) (hgξ : g (WittVector.map (algebraMap (PreTilt R p) V) ξ) = 0)
    (hgm : ∀ m ∈ maximalIdeal V, ¬IsUnit (g (teichmuller p m))) :
    ∃ (f : V →+* PreTilt W p) (s : R →+* W),
      IsLocalHom f ∧ f.comp (algebraMap (PreTilt R p) V) = PreTilt.map p s := by
  have := IsCell.toIsAdicComplete (p := p) (V := W)
  let f := (PreTilt.wittVectorHomEquiv p V W).symm g
  have hf : (fontaineTheta W p).comp (WittVector.map f) = g := by
    rw [← PreTilt.wittVectorHomEquiv_apply]
    exact (PreTilt.wittVectorHomEquiv p V W).apply_symm_apply g
  obtain ⟨s, hs⟩ := (PreTilt.exists_map_eq_iff
    Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta hξ
      (f.comp (algebraMap (PreTilt R p) V))).mpr <| by
    rw [WittVector.map_comp, RingHom.comp_apply, ← RingHom.comp_apply (fontaineTheta W p), hf,
      hgξ]
  refine ⟨f, s, ⟨fun x hx ↦ by_contra fun hxu ↦ hgm x ((mem_maximalIdeal x).mpr hxu) ?_⟩, hs.symm⟩
  rw [← PreTilt.untilt_wittVectorHomEquiv_symm_apply]
  exact hx.map PreTilt.untilt

/-- **A perfect valuation domain maps faithfully flatly to the tilt of a `p`-adic test.** Let `R`
be a nonzero integral perfectoid ring and `t ∈ R♭` a choice of `p♭`, that is `t♯` is a unit
multiple of `p`. Let `V` be a perfect `R♭`-algebra that is a valuation domain, in which `t` is
neither zero nor a unit. Then there are a `p`-adic test `c` over `R` and an `R♭`-algebra map
`φ : V → c.TiltRing` to its tilt `S♭` such that the induced map `V ⧸ ker φ → S♭` is faithfully
flat and `t` divides every element of `ker φ`. -/
theorem exists_faithfullyFlat_kerLift_tiltRing [IsDomain V] [ValuationRing V] {t : PreTilt R p}
    (ht : Associated t.untilt (p : R)) (h0 : algebraMap (PreTilt R p) V t ≠ 0)
    (hu : ¬IsUnit (algebraMap (PreTilt R p) V t)) :
    ∃ (c : PadicTest p R) (φ : V →ₐ[PreTilt R p] c.TiltRing),
      (φ : V →+* c.TiltRing).kerLift.FaithfullyFlat ∧
        ∀ x ∈ RingHom.ker (φ : V →+* c.TiltRing), algebraMap (PreTilt R p) V t ∣ x := by
  obtain ⟨ξ, -, hξ⟩ :=
    Perfectoid.IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span (p := p)
      (A := R)
  -- `ξ₀` and `t` divide each other: both sharps are unit multiples of `p`.
  have hξa := Perfectoid.IsIntegralPerfectoid.associated_untilt_coeff_zero hξ
  have hξt : ξ.coeff 0 ∣ t := (Perfectoid.IsIntegralPerfectoid.dvd_iff_untilt_dvd
    hξa.dvd).mpr (hξa.trans ht.symm).dvd
  have htξ : t ∣ ξ.coeff 0 := (Perfectoid.IsIntegralPerfectoid.dvd_iff_untilt_dvd
    ht.dvd).mpr (ht.trans hξa.symm).dvd
  obtain ⟨W, _, _, g, hgξ, hgm⟩ := exists_isCell_ringHom (R := R) (V := V)
    (ne_zero_of_dvd_ne_zero h0 (map_dvd _ hξt)) fun h ↦ hu (isUnit_of_dvd_unit (map_dvd _ htξ) h)
  obtain ⟨f, s, hf, hfs⟩ := exists_ringHom_tilt hξ g hgξ hgm
  have := IsCell.toIsDomain (p := p) (V := W)
  have := IsCell.toValuationRing (p := p) (V := W)
  have := IsCell.toIsAdicComplete (p := p) (V := W)
  -- `f t ≠ 0`, since `(f t)♯ = s t♯` is a unit multiple of `p ≠ 0` in `W`.
  have hft : f (algebraMap (PreTilt R p) V t) ≠ 0 := fun h ↦ by
    have h' := congrArg PreTilt.untilt h
    rw [← RingHom.comp_apply f, hfs, PreTilt.untilt_natural, PreTilt.untilt_zero] at h'
    obtain ⟨u, hu⟩ := ht
    exact IsCell.p_ne_zero (p := p) (V := W) (by rw [← map_natCast s, ← hu, map_mul, h', zero_mul])
  -- The test with the single cell `W`, and `φ = f` followed by `W♭ ≃ S♭`.
  let c : PadicTest p R := oneCellTest W s
  let e : W ≃+* c.ProdRing := (RingEquiv.piUnique fun _ : PUnit.{u + 1} ↦ W).symm
  let E : PreTilt W p ≃+* c.TiltRing := PreTilt.mapEquiv p e
  let φ : V →ₐ[PreTilt R p] c.TiltRing :=
    { toRingHom := (E : PreTilt W p →+* c.TiltRing).comp f
      commutes' r := by
        rw [algebraMap_tiltRing, RingHom.toFun_eq_coe, RingHom.comp_apply, ← RingHom.comp_apply f,
          hfs]
        -- `E` is the tilt of `e`, and the structure map of `c` is by definition `e ∘ s`
        exact (PreTilt.mapEquiv_apply (p := p) e _).trans
          (RingHom.congr_fun (PreTilt.map_comp p (e : W →+* c.ProdRing) s) r).symm }
  have : IsDomain c.TiltRing := MulEquiv.isDomain (PreTilt W p) E.symm.toMulEquiv
  have : IsLocalRing c.TiltRing := IsLocalRing.of_surjective' (E : PreTilt W p →+* _) E.surjective
  have : IsLocalHom (φ : V →+* c.TiltRing) :=
    RingHom.isLocalHom_comp (E : PreTilt W p →+* c.TiltRing) f
  refine ⟨c, φ, RingHom.FaithfullyFlat.kerLift_of_isLocalHom _, fun x hx ↦ ?_⟩
  have hx : f x = 0 := E.map_eq_zero_iff.mp (RingHom.mem_ker.mp hx)
  refine (ValuationRing.dvd_total _ x).resolve_right fun ⟨y, hy⟩ ↦ hft ?_
  rw [hy, map_mul, hx, zero_mul]

end TauCeti.PadicTest
