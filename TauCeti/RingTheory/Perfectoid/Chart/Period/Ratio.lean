/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.AlgebraicClosure
public import TauCeti.RingTheory.Perfectoid.BDeRham.PadicComplex
public import TauCeti.RingTheory.Perfectoid.Chart.BMaxPlus
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BDeRham.Basic

import TauCeti.RingTheory.DiscreteValuationRing.ResidueRatio
import TauCeti.RingTheory.Perfectoid.Chart.Divisibility
import TauCeti.RingTheory.WittVector.AlgebraicRatio

/-!
# Algebraic ratios of elements of `B_max` over a chart

Let `c` be a chart in `A_inf = W(𝓞♭)`, `𝓞` the ring of integers of `ℂ_p`, with ring `S = c.S` and
constants `Λ = W(𝔽_{p^f})`. Let `α` be algebraic over `ℚ_p` and suppose that `p ^ n α` is a value
of Fontaine's map `θ` on `S`, for some `n`; for the chart of a uniformizer of a finite extension `K`
of `ℚ_p` with residue degree `f`, these are the elements of `K`. If `a, b ∈ B_max` and `a = α b` in
`B_dR`, then `p ^ r a = w b` in `B_max` for some `r` and some `w ∈ Λ`. In particular `b` divides `a`
in `B_max`, as `p` is a unit there.

By the theorem on the invariants of `B_dR`
(`TauCeti.PadicComplexInt.exists_bMax_toBDeRham_eq_mul_of_eventually_mul_smul_eq`), a ratio of
elements of `B_max` that is fixed by an open subgroup of the Galois group is an algebraic number
`α`. The result here shows that, for `b ≠ 0`, such an `α` lies in the image of `Λ[1/p]` and hence in
an unramified extension of `ℚ_p`. Together, for a chart adapted to `α`, they are the analogue for
`B_max` of Fontaine's identity `Frac(B_cris)^{G_K} = K₀`, the main part of the regularity of the
period ring.

The hypothesis on `α` says that `α` is congruent modulo `E = c.E` to an element of `S_B ⊆ B⁺_max`.
As `α` is separable over `ℚ_p`, Newton approximation gives such an element modulo every power of
`E`, so after clearing a common period denominator from `a, b ∈ B_max` to get a relation `x = α y`
in `B⁺_max`, the extended coordinates of the chart (which are defined on `B⁺_max` and `S_B`-linear)
preserve it. The coordinates lie in `S_B`, where reduction modulo `z` has values in `Λ[1/p]`.

## Main result

* `exists_natCast_pow_mul_eq_mul_of_toBDeRham_eq_mul`: if `a = α b` in
  `B_dR`, then `p ^ r a = w b` for some `r` and some constant `w` of the chart.

## Provenance

Adapted from `src/Lib/PadicHodge/Crystalline/FixedRatios.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean:
`New.Lift.Chart.IsChartOf.extendedCoord_eq_mul_of_eq_mul`,
`New.Lift.Chart.exists_wittFq_mul_eq_of_eq_mul` and
`New.Period.exists_pow_mul_eq_wittFq_mul_of_isChartOf`. There the ratio is assumed
to be fixed by a group containing every Galois element that fixes the chart; here the hypothesis is
on the ratio `α` itself.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).
-/

public section

open RingTheory.Sequence (IsWeaklyRegular)
open _root_.WittVector Ideal

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {f : ℕ}

section PadicComplex

open TauCeti.PadicComplexInt

variable (c : Chart p 𝓞_ℂ_[p] f)

/-- The map `B⁺_max → B_dR⁺` for `ℂ_p`. -/
local notation "ι" => BMaxPlus.toBDeRhamPlus p (exists_ker_fontaineTheta_eq_span p)

/-- The extended coordinates preserve ratios by an algebraic number `α` which, up to a power of
`p`, is a value of `θ` on the ring `S` of the chart. -/
private theorem extendedCoord_ratio
    (hpE : IsWeaklyRegular (WittVector p (PreTilt 𝓞_ℂ_[p] p))
      [(p : WittVector p (PreTilt 𝓞_ℂ_[p] p)), c.E])
    (hϖ : c.uniformizer ≠ 0) (i : c.adicBasisIndex hϖ)
    {α : PadicAlgCl p} {n : ℕ} {s : WittVector p (PreTilt 𝓞_ℂ_[p] p)} (hs : s ∈ c.S)
    (hα : (fontaineTheta 𝓞_ℂ_[p] p s : ℂ_[p]) = p ^ n * α) {x y : BMaxPlus p 𝓞_ℂ_[p]}
    (h : ι x = PadicAlgCl.toBDeRhamPlus p α * ι y) :
    ι (c.extendedCoord hpE hϖ i x) =
      PadicAlgCl.toBDeRhamPlus p α * ι (c.extendedCoord hpE hϖ i y) := by
  have hkerB := ker_fontaineThetaBDeRhamPlus_eq_span 𝓞_ℂ_[p] p c.ker_fontaineTheta_eq_span_E
  have hirr : Irreducible (toBDeRhamPlus 𝓞_ℂ_[p] p c.E) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      maximalIdeal_bDeRhamPlus_of_isAlgClosed p ℂ_[p] 𝓞_ℂ_[p], hkerB]
  let T : Subalgebra ℚ_[p] (BMaxPlus p 𝓞_ℂ_[p]) :=
    { c.SB.toSubsemiring with algebraMap_mem' := c.algebraMap_padic_mem_SB }
  refine AlgHom.map_eq_mul_of_residue_mem_subalgebra ι hirr T
    (c.extendedCoord hpE hϖ i).toAddMonoidHom
    (fun t ht x ↦ c.extendedCoord_mul_of_mem_SB hpE hϖ i ht x) (fun m x hx ↦ ?_)
    (α := PadicAlgCl.toBDeRhamPlus p α) ?_
    ⟨algebraMap ℚ_[p] _ ((p : ℚ_[p]) ^ n)⁻¹ * algebraMap _ _ s,
      mul_mem (c.algebraMap_padic_mem_SB _) (c.algebraMap_mem_SB hs), ?_⟩ h
  · -- `E ^ m ∣ x` in `B_dR⁺` means `E ^ m ∣ x` in `B⁺_max`, and `E ∈ S_B`
    rw [BMaxPlus.toBDeRhamPlus_pow_dvd_toBDeRhamPlus_iff p _ c.ker_fontaineTheta_eq_span_E] at hx ⊢
    obtain ⟨z, rfl⟩ := hx
    exact ⟨_, c.extendedCoord_mul_of_mem_SB hpE hϖ i (pow_mem c.algebraMap_E_mem_SB m) z⟩
  · exact (minpoly.irreducible (PadicAlgCl.isIntegral_toBDeRhamPlus α)).separable
  · rw [← Ideal.mem_span_singleton, ← hkerB, ← ker_bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p],
      RingHom.mem_ker, map_sub, PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus, sub_eq_zero]
    have hpn : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
    have hc := RingHom.congr_fun (bDeRhamPlusResidue_comp_algebraMap_padic 𝓞_ℂ_[p] p
      (c := algebraMap ℚ_[p] ℂ_[p]) (c₀ := PadicComplex.integralCoefficientMap p)
      (RingHom.ext (PadicComplex.integralCoefficientMap_coe p))) ((p : ℚ_[p]) ^ n)⁻¹
    rw [RingHom.comp_apply] at hc
    have hι_mul : ι (algebraMap ℚ_[p] _ ((p : ℚ_[p]) ^ n)⁻¹ * algebraMap _ _ s) =
        algebraMap ℚ_[p] (BDeRhamPlus 𝓞_ℂ_[p] p) ((p : ℚ_[p]) ^ n)⁻¹ *
          toBDeRhamPlus 𝓞_ℂ_[p] p s := by
      rw [map_mul, AlgHom.commutes, BMaxPlus.toBDeRhamPlus_algebraMap_wittVector]
    simp only [hι_mul, map_mul, bDeRhamPlusResidue_toBDeRhamPlus, hc, map_inv₀, map_pow,
      map_natCast]
    exact (congrArg _ hα).trans (inv_mul_cancel_left₀ hpn _)

/-- **Algebraic ratios of elements of `B_max`.** Let `α` be algebraic over `ℚ_p` and suppose that
`p ^ n α = θ s` for some `s` in the ring `S` of a chart with constants `Λ = W(𝔽_{p^f})`. If
`a, b ∈ B_max` satisfy `a = α b` in `B_dR`, then `p ^ r a = w b` for some `r` and some `w ∈ Λ`. -/
theorem exists_natCast_pow_mul_eq_mul_of_toBDeRham_eq_mul {α : PadicAlgCl p} {n : ℕ}
    {s : WittVector p (PreTilt 𝓞_ℂ_[p] p)} (hs : s ∈ c.S)
    (hα : (fontaineTheta 𝓞_ℂ_[p] p s : ℂ_[p]) = p ^ n * α) {a b : BMax p 𝓞_ℂ_[p]}
    (hab : BMax.toBDeRham p (exists_ker_fontaineTheta_eq_span p) a =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) (PadicAlgCl.toBDeRhamPlus p α) *
        BMax.toBDeRham p (exists_ker_fontaineTheta_eq_span p) b) :
    ∃ (r : ℕ) (w : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f)),
      (p : BMax p 𝓞_ℂ_[p]) ^ r * a = algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) _
        (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype w) * b := by
  have hpE := c.isWeaklyRegular_natCast_E (IsRegular.of_ne_zero (NeZero.ne _)).left.isSMulRegular
  have hϖ := c.uniformizer_ne_zero_of_isWeaklyRegular hpE
  have : IsDomain (BDeRham 𝓞_ℂ_[p] p) := (bDeRham_isField p ℂ_[p] 𝓞_ℂ_[p]).isDomain
  have hinj := algebraMap_bDeRhamPlus_injective 𝓞_ℂ_[p] p c.ker_fontaineTheta_eq_span_E
    (maximalIdeal_bDeRhamPlus_of_isAlgClosed p ℂ_[p] 𝓞_ℂ_[p])
  exact TauCeti.WittVector.exists_natCast_pow_mul_eq_mul_of_coordinates c.f_ne_zero
    (BMaxPlus.periodLine p 𝓞_ℂ_[p]).nonzeroClosure
    (i := (IsScalarTower.toAlgHom ℚ_[p] (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)).comp ι)
    (hinj.comp (BMaxPlus.toBDeRhamPlus_injective p _))
    (g := (BMax.toBDeRham p (exists_ker_fontaineTheta_eq_span p)).toRingHom)
    (BMax.toBDeRham_algebraMap p _) (fun _ ↦ c.eq_zero_of_forall_z_pow_dvd hpE) (S := c.SB)
    (fun n _ ↦ c.mem_SB_of_isLeftRegular_mul (pow_mem (c.algebraMap_mem_SB c.z_mem_S) n))
    (fun _ ↦ c.eventually_exists_natCast_pow_mul_eq_add_z_mul hpE)
    (PadicAlgCl.isIntegral_toBDeRhamPlus α).algebraMap
    (fun l ↦ c.extendedCoord hpE hϖ l) (c.extendedCoord_mem_SB hpE hϖ)
    (fun _ ↦ c.eq_zero_of_forall_extendedCoord_eq_zero hpE hϖ)
    (fun l x y h ↦ (congrArg (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p))
      (c.extendedCoord_ratio hpE hϖ l hs hα
        (hinj (h.trans (map_mul _ _ _).symm)))).trans (map_mul _ _ _)) hab

end PadicComplex

end TauCeti.Perfectoid.Chart
