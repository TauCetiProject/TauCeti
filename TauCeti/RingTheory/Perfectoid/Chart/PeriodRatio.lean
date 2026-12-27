/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Galois
public import TauCeti.RingTheory.Perfectoid.Chart.BMaxPlus

import TauCeti.RingTheory.DiscreteValuationRing.AlgebraicRatio
import TauCeti.RingTheory.DiscreteValuationRing.ResidueRatio
import TauCeti.RingTheory.Perfectoid.Chart.Divisibility
import TauCeti.RingTheory.WittVector.FiniteField

/-!
# Algebraic ratios of elements of `B_max` over a chart

Let `c` be a chart in `A_inf = W(𝓞♭)`, `𝓞` the ring of integers of `ℂ_p`, with ring `S = c.S` and
constants `Λ = W(𝔽_{p^f})`. Let `α` be algebraic over `ℚ_p` and suppose that `p ^ n α` is a value
of Fontaine's map `θ` on `S`, for some `n`; for the chart of a uniformizer of a finite extension `K`
of `ℚ_p` with residue degree `f`, these are the elements of `K`. If `a, b ∈ B_max` and `a = α b` in
`B_dR`, then `p ^ r a = w b` in `B_max` for some `r` and some `w ∈ Λ`. In particular `b` divides `a`
in `B_max`, as `p` is a unit there.

By the theorem on the invariants of `B_dR`
(`TauCeti.PadicComplexInt.exists_toBDeRham_eq_mul_of_eventually_mul_mapMonoidHom_eq`), a ratio of
elements of `B_max` that is fixed by an open subgroup of the Galois group is an algebraic number
`α`. The result here shows that, for `b ≠ 0`, such an `α` lies in the image of `Λ[1/p]` and hence in
an unramified extension of `ℚ_p`. Together, for a chart adapted to `α`, they are the analogue for
`B_max` of Fontaine's identity `Frac(B_cris)^{G_K} = K₀`, the main part of the regularity of the
period ring.

The hypothesis on `α` says that `α` is congruent modulo `ξ` to an element of `S_B ⊆ B⁺_max`. As `α`
is separable over `ℚ_p`, Newton approximation gives such an element modulo every power of `ξ`, so
the extended coordinates of the chart, which are `S_B`-linear, preserve the relation `a = α b`. The
coordinates lie in `S_B`, where reduction modulo `z` has values in `Λ[1/p]`.

## Main result

* `TauCeti.Perfectoid.Chart.exists_natCast_pow_mul_eq_mul_of_toBDeRham_eq_mul`: if `a = α b` in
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

open _root_.WittVector Ideal

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {f : ℕ}

section General

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] (c : Chart p A f) {ε : PreTilt A p}

/-- Descent of an algebraic ratio `β`, in a domain `L` containing `B⁺_max`, to the constants of the
chart, when the extended coordinates preserve ratios by `β`. -/
private theorem exists_natCast_pow_mul_eq_mul_of_extendedCoord [IsDomain (PreTilt A p)]
    [Algebra ℤ_[p] (WittVector p (PreTilt A p))]
    (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸
      Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
    (hE : Associated c.E (xi p ε)) (hϖ : c.uniformizer ≠ 0)
    {L : Type*} [CommRing L] [IsDomain L] [Algebra ℚ_[p] L] [Algebra (BMaxPlus p ε) L]
    [Algebra (BMaxAwayPeriod p ε) L] [IsScalarTower ℚ_[p] (BMaxPlus p ε) L]
    [IsScalarTower (BMaxPlus p ε) (BMaxAwayPeriod p ε) L] [FaithfulSMul (BMaxPlus p ε) L]
    {β : L} (hβ : IsIntegral ℚ_[p] β)
    (hratio : ∀ i {x y : BMaxPlus p ε}, algebraMap _ L x = β * algebraMap _ L y →
      algebraMap _ L (c.extendedCoord hξ hE hϖ i x) =
        β * algebraMap _ L (c.extendedCoord hξ hE hϖ i y))
    {a b : BMaxAwayPeriod p ε} (hab : algebraMap _ L a = β * algebraMap _ L b) :
    ∃ (r : ℕ) (w : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)),
      (p : BMaxAwayPeriod p ε) ^ r * a = algebraMap (WittVector p (PreTilt A p)) _
        (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w) * b := by
  have := (FaithfulSMul.algebraMap_injective (BMaxPlus p ε) L).isDomain
  -- the generic descent along separating coordinates, for `Λ → B⁺_max → B_max → L`
  set k := frobeniusFixedSubring (PreTilt A p) p f
  let : Field k := (isField_frobeniusFixedSubring (PreTilt A p) p c.f_ne_zero).toField
  have : Finite k := finite_frobeniusFixedSubring (PreTilt A p) p f c.f_ne_zero
  let : Algebra (WittVector p k) (BMaxPlus p ε) :=
    ((algebraMap (WittVector p (PreTilt A p)) _).comp (WittVector.map k.subtype)).toAlgebra
  let : Algebra (WittVector p k) L :=
    ((algebraMap (BMaxPlus p ε) L).comp (algebraMap (WittVector p k) _)).toAlgebra
  have : IsScalarTower (WittVector p k) (BMaxPlus p ε) L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (WittVector p k) (BMaxAwayPeriod p ε) L :=
    .of_algebraMap_eq (R := WittVector p k) (S := BMaxAwayPeriod p ε) fun y ↦ by
      rw [IsScalarTower.algebraMap_apply (WittVector p k) (BMaxPlus p ε) (BMaxAwayPeriod p ε),
        ← IsScalarTower.algebraMap_apply (BMaxPlus p ε) (BMaxAwayPeriod p ε) L,
        ← IsScalarTower.algebraMap_apply (WittVector p k) (BMaxPlus p ε) L]
  have hcop : IsCoprime (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z)
      (algebraMap (WittVector p k) (BMaxPlus p ε) p) := by
    rw [map_natCast]
    obtain ⟨u, hu⟩ := BMaxPlus.isUnit_natCast p ε
    exact ⟨0, ↑u⁻¹, by rw [← hu, zero_mul, zero_add, u.inv_mul]⟩
  obtain ⟨r, w, h⟩ :=
    (WittVector.irreducible p (k := k)).exists_pow_smul_eq_smul_of_localization_ratio
      (M := Submonoid.powers (toBMaxPlus p ε (bCrisPlusPeriod p ε)))
      (fun w ↦ (((TauCeti.WittVector.isIntegral_map_frobeniusFixedSubring c.f_ne_zero w).algebraMap
        (B := BMaxPlus p ε)).tower_top (A := ℚ_[p])).algebraMap) hcop
      (fun y ↦ c.eq_zero_of_forall_z_pow_dvd hξ hE)
      (fun n _ h0 ↦ c.mem_SB_of_isLeftRegular_mul (pow_mem (c.algebraMap_mem_SB ε c.z_mem_S) n)
        (IsRegular.of_ne_zero h0).left)
      (fun y hy ↦ (c.eventually_exists_natCast_pow_mul_eq_add_z_mul hξ hE hy).mono
        fun m ⟨w, u, _, h⟩ ↦ ⟨w, u, by rwa [Algebra.smul_def, map_pow, map_natCast]⟩)
      hβ (fun i ↦ c.extendedCoord hξ hE hϖ i) (c.extendedCoord_mem_SB hξ hE hϖ)
      (fun y ↦ c.eq_zero_of_forall_extendedCoord_eq_zero hξ hE hϖ) hratio hab
  refine ⟨r, w, ?_⟩
  -- `algebraMap (W k) B⁺_max` is by construction the composite through `A_inf`
  simp only [Algebra.smul_def, map_pow, map_natCast] at h
  rw [h, IsScalarTower.algebraMap_apply (WittVector p k) (BMaxPlus p ε) (BMaxAwayPeriod p ε),
    IsScalarTower.algebraMap_apply (WittVector p (PreTilt A p)) (BMaxPlus p ε) (BMaxAwayPeriod p ε)]
  rfl

end General

section PadicComplex

open TauCeti.PadicComplexInt

variable (c : Chart p 𝓞_ℂ_[p] f) {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)

variable [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]

/-- `ξ` is regular modulo `p`. -/
local notation "hξ[" h "]" =>
  PreTilt.isSMulRegular_xi_of_ker (NeZero.ne (p : 𝓞_ℂ_[p])) (ker_fontaineTheta_eq_span_xi h)

/-- The map `B⁺_max → B_dR⁺` for `ℂ_p`. -/
local notation "ι[" h "]" => BMaxPlus.toBDeRhamPlus p hξ[h] (ker_fontaineTheta_eq_span_xi h)

/-- The map `B_max → B_dR` for `ℂ_p`. -/
local notation "δ[" h "]" => BMaxAwayPeriod.toBDeRham (NeZero.ne (p : 𝓞_ℂ_[p]))
  (ker_fontaineTheta_eq_span_xi h) (maximalIdeal_bDeRhamPlus_of_isAlgClosed p ℂ_[p] 𝓞_ℂ_[p])

/-- The extended coordinates preserve ratios by an algebraic number `α` which, up to a power of
`p`, is a value of `θ` on the ring `S` of the chart. -/
private theorem extendedCoord_ratio
    (hE : Associated c.E (xi p ε)) (hϖ : c.uniformizer ≠ 0) (i : c.adicBasisIndex hϖ)
    {α : PadicAlgCl p} {n : ℕ} {s : WittVector p (PreTilt 𝓞_ℂ_[p] p)} (hs : s ∈ c.S)
    (hα : (fontaineTheta 𝓞_ℂ_[p] p s : ℂ_[p]) = p ^ n * α) {x y : BMaxPlus p ε}
    (h : ι[hε] x = PadicAlgCl.toBDeRhamPlus p α * ι[hε] y) :
    ι[hε] (c.extendedCoord hξ[hε] hE hϖ i x) =
      PadicAlgCl.toBDeRhamPlus p α * ι[hε] (c.extendedCoord hξ[hε] hE hϖ i y) := by
  have hmax := maximalIdeal_bDeRhamPlus_of_isAlgClosed p ℂ_[p] 𝓞_ℂ_[p]
  have hker := ker_fontaineTheta_eq_span_xi hε
  have hkerB := ker_fontaineThetaBDeRhamPlus_eq_span 𝓞_ℂ_[p] p hker
  have hirr : Irreducible (toBDeRhamPlus 𝓞_ℂ_[p] p (xi p ε)) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, hmax, hkerB]
  let T : Subalgebra ℚ_[p] (BMaxPlus p ε) :=
    { (c.SB ε).toSubsemiring with algebraMap_mem' := c.algebraMap_padic_mem_SB ε }
  let i₀ : BMaxPlus p ε →ₐ[ℚ_[p]] BDeRhamPlus 𝓞_ℂ_[p] p :=
    { __ := ι[hε], commutes' := BMaxPlus.toBDeRhamPlus_algebraMap_padic p _ _ }
  have hi₀ (y : BMaxPlus p ε) : i₀ y = ι[hε] y := rfl
  refine AlgHom.map_eq_mul_of_residue_mem_subalgebra i₀ hirr T
    (c.extendedCoord hξ[hε] hE hϖ i).toAddMonoidHom
    (fun t ht x ↦ c.extendedCoord_mul_of_mem_SB hξ[hε] hE hϖ i ht x) (fun m x hx ↦ ?_)
    (α := PadicAlgCl.toBDeRhamPlus p α) ?_
    ⟨algebraMap ℚ_[p] _ ((p : ℚ_[p]) ^ n)⁻¹ * algebraMap _ _ s,
      mul_mem (c.algebraMap_padic_mem_SB ε _) (c.algebraMap_mem_SB ε hs), ?_⟩ h
  · -- `ξ ^ m ∣ x` in `B_dR⁺` means `E ^ m ∣ x` in `B⁺_max`, and `E ∈ S_B`
    rw [hi₀, BMaxPlus.toBDeRhamPlus_xi_pow_dvd_iff] at hx ⊢
    rw [← ((hE.map (algebraMap _ (BMaxPlus p ε))).pow_pow).dvd_iff_dvd_left] at hx ⊢
    obtain ⟨z, rfl⟩ := hx
    exact ⟨_, c.extendedCoord_mul_of_mem_SB hξ[hε] hE hϖ i
      (pow_mem (c.algebraMap_E_mem_SB ε) m) z⟩
  · exact (minpoly.irreducible (PadicAlgCl.isIntegral_toBDeRhamPlus α)).separable
  · rw [← Ideal.mem_span_singleton, ← hkerB, ← ker_bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p],
      RingHom.mem_ker, map_sub, PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus, sub_eq_zero]
    have hp : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
    have hc := RingHom.congr_fun (bDeRhamPlusResidue_comp_algebraMap_padic 𝓞_ℂ_[p] p
      (c := algebraMap ℚ_[p] ℂ_[p]) (c₀ := PadicComplex.integralCoefficientMap p)
      (RingHom.ext (PadicComplex.integralCoefficientMap_coe p))) ((p : ℚ_[p]) ^ n)⁻¹
    rw [RingHom.comp_apply] at hc
    have hi₀_mul : i₀ (algebraMap ℚ_[p] _ ((p : ℚ_[p]) ^ n)⁻¹ * algebraMap _ _ s) =
        algebraMap ℚ_[p] (BDeRhamPlus 𝓞_ℂ_[p] p) ((p : ℚ_[p]) ^ n)⁻¹ *
          toBDeRhamPlus 𝓞_ℂ_[p] p s := by
      simp [hi₀]
    simp only [hi₀_mul, map_mul, bDeRhamPlusResidue_toBDeRhamPlus, hc, map_inv₀, map_pow,
      map_natCast]
    exact (congrArg _ hα).trans (inv_mul_cancel_left₀ hp _)

/-- **Algebraic ratios of elements of `B_max`.** Let `α` be algebraic over `ℚ_p` and suppose that
`p ^ n α = θ s` for some `s` in the ring `S` of a chart with constants `Λ = W(𝔽_{p^f})`. If
`a, b ∈ B_max` satisfy `a = α b` in `B_dR`, then `p ^ r a = w b` for some `r` and some `w ∈ Λ`. -/
theorem exists_natCast_pow_mul_eq_mul_of_toBDeRham_eq_mul {α : PadicAlgCl p} {n : ℕ}
    {s : WittVector p (PreTilt 𝓞_ℂ_[p] p)} (hs : s ∈ c.S)
    (hα : (fontaineTheta 𝓞_ℂ_[p] p s : ℂ_[p]) = p ^ n * α)
    {a b : BMaxAwayPeriod p ε} (hab : δ[hε] a =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) (PadicAlgCl.toBDeRhamPlus p α) *
        δ[hε] b) :
    ∃ (r : ℕ) (w : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f)),
      (p : BMaxAwayPeriod p ε) ^ r * a = algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p)) _
        (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype w) * b := by
  have hE : Associated c.E (xi p ε) := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← c.ker_fontaineTheta_eq_span_E,
      ker_fontaineTheta_eq_span_xi hε]
  have hϖ := c.uniformizer_ne_zero_of_associated hξ[hε] hE
  have hker := ker_fontaineTheta_eq_span_xi hε
  have : IsDomain (BDeRham 𝓞_ℂ_[p] p) := (bDeRham_isField p ℂ_[p] 𝓞_ℂ_[p]).isDomain
  have hinj := algebraMap_bDeRhamPlus_injective 𝓞_ℂ_[p] p hker
    (maximalIdeal_bDeRhamPlus_of_isAlgClosed p ℂ_[p] 𝓞_ℂ_[p])
  let : Algebra (BMaxAwayPeriod p ε) (BDeRham 𝓞_ℂ_[p] p) := δ[hε].toAlgebra
  let : Algebra (BMaxPlus p ε) (BDeRham 𝓞_ℂ_[p] p) :=
    ((algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) _).comp ι[hε]).toAlgebra
  have : IsScalarTower ℚ_[p] (BMaxPlus p ε) (BDeRham 𝓞_ℂ_[p] p) := .of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply ℚ_[p] (BDeRhamPlus 𝓞_ℂ_[p] p) _ x).trans
      (congrArg _ (BMaxPlus.toBDeRhamPlus_algebraMap_padic p _ _ x).symm)
  have : IsScalarTower (BMaxPlus p ε) (BMaxAwayPeriod p ε) (BDeRham 𝓞_ℂ_[p] p) :=
    .of_algebraMap_eq (R := BMaxPlus p ε) (S := BMaxAwayPeriod p ε) fun y ↦
      (BMaxAwayPeriod.toBDeRham_algebraMap _ _ _ y).symm
  have : FaithfulSMul (BMaxPlus p ε) (BDeRham 𝓞_ℂ_[p] p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (hinj.comp (BMaxPlus.toBDeRhamPlus_injective p hξ[hε] hker))
  exact c.exists_natCast_pow_mul_eq_mul_of_extendedCoord hξ[hε] hE hϖ
    (PadicAlgCl.isIntegral_toBDeRhamPlus α).algebraMap
    (fun i x y h ↦ (congrArg (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) _)
      (c.extendedCoord_ratio hε hE hϖ i hs hα
        (hinj (h.trans (map_mul _ _ _).symm)))).trans (map_mul _ _ _)) hab

end PadicComplex

end TauCeti.Perfectoid.Chart
