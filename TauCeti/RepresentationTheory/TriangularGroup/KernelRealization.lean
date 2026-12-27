/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.TriangularGroup.Kernel
public import TauCeti.RepresentationTheory.TriangularGroup.SignedMellin
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.MellinTransform.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.MellinTransform.AEInversion
import TauCeti.Analysis.MellinTransform.Decay

/-!
# The kernel realization of the triangular group

The representation `(T_χ(g) f)(x) = e^{ωτ + σ(dx + b)} f(e^τ x + a)`, `χ = (σ, ω)`, of the
triangular group (`TauCeti.triangularAction`) acts on the pair of signed Mellin transforms
`F_η(μ) = ∫_0^∞ x^{μ - 1} f(ηx) dx`, `η = ±1` (`TauCeti.signedMellin`), by the `2 × 2` matrix
of kernels `K_{εη}(λ, μ; g)` (`TauCeti.triangularKernel`) along a vertical line `Re μ = c`:

`F'_ε(λ) = Σ_η ∫_{c - i∞}^{c + i∞} K_{εη}(λ, μ; g) F_η(μ) dμ`, where `F'_ε` is the signed Mellin
transform of `T_χ(g) f`

(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1, §5.1.3 (4)–(5),
p. 210). Written on the line `μ = c + is` the right side is
`Σ_η i ∫ K_{εη}(λ, c + is; g) F_η(c + is) ds`.

The formula holds for `Re σ = 0`, `a ≠ 0` and `0 < Re λ < c < 1`, which is the common domain of
convergence of the four kernel integrals (`TauCeti.integrableOn_triangularKernel_integrand`); the
source derives (4)–(5) for every `χ` by a formal exchange of integrals and then observes that
only for `Re σ = 0` do the kernels converge together. At `a = 0` the diagonal kernel integrals
diverge (for `g = 1` see `TauCeti.triangularKernel_one`), and the dilations and central elements
act diagonally instead (`TauCeti.signedMellin_dilation_centre`).

The proof splits the half-line `x > 0` according to the sign `η` of `e^τ εx + a`. On each piece
`f(e^τ εx + a) = f(η |e^τ εx + a|)` is recovered by Mellin inversion of `F_η` on the line
`Re μ = c`, and Fubini's theorem exchanges the Mellin integral in `x` with the line integral in
`s`; the inner integral in `x` is then the kernel. The integrand is absolutely integrable on the
product, since on the line the modulus of `|e^τ εx + a|^{-μ}` is `|e^τ εx + a|^{-c}`.

## Main results

* `TauCeti.hasMellin_triangularAction`: the kernel realization, for every `f` whose signed Mellin
  transforms converge absolutely on the line `Re μ = c` and are integrable along it; the Mellin
  transform of `x ↦ T_χ(g) f (εx)` then converges at `λ`.
* `TauCeti.signedMellin_triangularAction`: the kernel realization for `C²` functions `f` with
  compact support not containing `0`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §5.1.3.

The name and statement of `TauCeti.signedMellin_triangularAction` follow B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), commit `2a512fe`,
`SFVK/AffineHeisenberg/Triangular.lean` (`signedMellin_triangularAction`). The proof here was
written independently from Vilenkin–Klimyk, on Tau Ceti's Mellin inversion API; no code was adapted.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

variable {σ lam : ℂ} {c : ℝ} {g : TriangularGroup} {f : ℝ → ℂ}

/-- The domain `{x > 0 | η(e^τ εx + a) > 0}` of the kernel `K_{εη}(g)` is measurable. -/
private theorem measurableSet_triangularKernel_domain (ε η : ℤˣ) (g : TriangularGroup) :
    MeasurableSet {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)} :=
  (measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt measurable_const
    (by fun_prop : Measurable fun x : ℝ ↦ ((η : ℤ) : ℝ) * (Real.exp g.τ * (ε * x) + g.a)))

/-- On the domain of `K_{εη}(g)`, where `e^τ εx + a` has the sign `η`, the value
`f(e^τ εx + a) = f(η |e^τ εx + a|)` is recovered almost everywhere by Mellin inversion of `F_η` on
the line `Re μ = c`. -/
private theorem ae_eq_mellinInv_signedMellin (ε η : ℤˣ)
    (hf : MellinConvergent (fun x ↦ f (η * x)) c) (hF : VerticalIntegrable (signedMellin f η) c) :
    ∀ᵐ x ∂volume.restrict {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)},
      f (Real.exp g.τ * (ε * x) + g.a) =
        mellinInv c (signedMellin f η) |Real.exp g.τ * (ε * x) + g.a| := by
  have hη : ((η : ℤ) : ℝ) * η = 1 := Int.cast_units_mul_self η
  have hm : ((η : ℤ) : ℝ) * Real.exp g.τ * ε ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Int.cast_units_ne_zero η) (Real.exp_pos _).ne')
      (Int.cast_units_ne_zero ε)
  -- the affine map `x ↦ η(e^τ εx + a)` carries null sets to null sets
  have hq : QuasiMeasurePreserving (fun x ↦ η * (Real.exp g.τ * (ε * x) + g.a)) volume volume := by
    convert (measurePreserving_add_right volume ((η : ℝ) * g.a)).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hm) using 1
    funext x
    simp only [Function.comp_apply, smul_eq_mul]
    ring
  have hinv := hf.mellinInv_mellin_ae_eq (by simpa only [← funext (signedMellin_def f η)] using hF)
  filter_upwards [(hq.restrict (s := {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)})
      (t := Ioi 0) fun x hx ↦ hx.2).ae hinv,
    ae_restrict_mem (measurableSet_triangularKernel_domain ε η g)] with x hx hxS
  have habs : η * (Real.exp g.τ * (ε * x) + g.a) = |Real.exp g.τ * (ε * x) + g.a| := by
    rw [← abs_of_pos hxS.2, abs_mul, show |((η : ℤ) : ℝ)| = 1 by
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp, one_mul]
  rw [← mul_assoc ((η : ℤ) : ℝ) ((η : ℤ) : ℝ), hη, one_mul, habs] at hx
  rw [← hx, funext (signedMellin_def f η)]

/-- For `Re σ = 0`, `a ≠ 0` and `0 < Re λ < c < 1`, the integrand of the kernel realization is
absolutely integrable on the product of the domain of `K_{εη}(g)` with the line `Re μ = c`: on the
line, `|e^τ εx + a|^{-μ}` has modulus `|e^τ εx + a|^{-c}`. -/
private theorem integrable_uncurry_triangularKernel_integrand (hσ : σ.re = 0) (ω : ℂ)
    (ε η : ℤˣ) (ha : g.a ≠ 0) (hlam : 0 < lam.re) (hlc : lam.re < c) (hc : c < 1)
    (hF : VerticalIntegrable (signedMellin f η) c) :
    Integrable (Function.uncurry fun (x s : ℝ) ↦ (2 * π : ℂ)⁻¹ * ((x : ℂ) ^ (lam - 1) *
      triangularCocycle σ ω g (ε * x)) * (((|Real.exp g.τ * (ε * x) + g.a| : ℝ) : ℂ) ^
        (-((c : ℂ) + s * I)) * signedMellin f η (c + s * I)))
      ((volume.restrict {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)}).prod
        volume) := by
  set S := {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)}
  have hSm : MeasurableSet S := measurableSet_triangularKernel_domain ε η g
  have hK := ((integrableOn_triangularKernel_integrand hσ ω ε (z := c) hlam (by simpa using hlc)
    (by simpa using hc) ha).mono_set fun x (hx : x ∈ S) ↦ hx.1).norm
  refine ((hK.mul_prod hF.norm).const_mul (2 * π)⁻¹).mono' ?_ ?_
  · have hm : Measurable fun p : ℝ × ℝ ↦ (2 * π : ℂ)⁻¹ * ((p.1 : ℂ) ^ (lam - 1) *
        triangularCocycle σ ω g (ε * p.1)) *
          ((|Real.exp g.τ * (ε * p.1) + g.a| : ℝ) : ℂ) ^ (-((c : ℂ) + p.2 * I)) := by
      simp only [triangularCocycle_def]
      fun_prop
    refine (hm.aestronglyMeasurable.mul hF.aestronglyMeasurable.comp_snd).congr
      (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, Pi.mul_apply]
    ring
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hSm)] with p hp
    -- on the domain of `K_{εη}`, `e^τ εx + a ≠ 0`
    have hp' : 0 < |Real.exp g.τ * (ε * p.1) + g.a| :=
      abs_pos.2 (right_ne_zero_of_mul hp.2.ne')
    simp only [Function.uncurry, norm_mul, norm_inv, norm_cpow_eq_rpow_re_of_pos hp']
    simp [mul_assoc]

/-- The part of the kernel realization coming from the domain of `K_{εη}(g)`, the `x > 0` with
`η(e^τ εx + a) > 0`: there Mellin inversion of `F_η` on the line `Re μ = c` and Fubini's theorem
turn the Mellin integral of `T_χ(g) f (εx)` into `i ∫ K_{εη}(λ, c + is; g) F_η(c + is) ds`. -/
private theorem integrableOn_and_setIntegral_triangularAction (hσ : σ.re = 0) (ω : ℂ)
    (ε η : ℤˣ) (ha : g.a ≠ 0) (hlam : 0 < lam.re) (hlc : lam.re < c) (hc : c < 1)
    (hf : MellinConvergent (fun x ↦ f (η * x)) c) (hF : VerticalIntegrable (signedMellin f η) c) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (lam - 1) * triangularAction σ ω g f (ε * x))
      {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)} ∧
    ∫ x in {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)},
        (x : ℂ) ^ (lam - 1) * triangularAction σ ω g f (ε * x) =
      I * ∫ s : ℝ, triangularKernel σ ω ε η lam (c + s * I) g * signedMellin f η (c + s * I) := by
  set S := {x : ℝ | 0 < x ∧ 0 < η * (Real.exp g.τ * (ε * x) + g.a)}
  set r : ℝ → ℝ := fun x ↦ Real.exp g.τ * (ε * x) + g.a
  set F : ℝ → ℂ := fun s ↦ signedMellin f η (c + s * I) with hFdef
  set G : ℝ → ℝ → ℂ := fun x s ↦ ((2 * π : ℂ)⁻¹ * ((x : ℂ) ^ (lam - 1) *
    triangularCocycle σ ω g (ε * x))) * (((|r x| : ℝ) : ℂ) ^ (-((c : ℂ) + s * I)) * F s) with hG
  have hprod : Integrable (Function.uncurry G) ((volume.restrict S).prod volume) :=
    integrable_uncurry_triangularKernel_integrand hσ ω ε η ha hlam hlc hc hF
  -- on `S`, the Mellin integrand is the line integral of `G`, by Mellin inversion of `F_η`
  have hpt : (fun x : ℝ ↦ (x : ℂ) ^ (lam - 1) * triangularAction σ ω g f (ε * x))
      =ᵐ[volume.restrict S] fun x ↦ ∫ s, G x s := by
    filter_upwards [ae_eq_mellinInv_signedMellin ε η hf hF] with x hx
    rw [triangularAction_apply, hx, mellinInv]
    simp only [hG, hFdef, integral_const_mul, smul_eq_mul, real_smul]
    push_cast
    ring
  -- the inner integral over `S` is the kernel
  have hker (s : ℝ) : ∫ x in S, G x s =
      I * (triangularKernel σ ω ε η lam (c + s * I) g * F s) := by
    have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hX : ∫ x in S, (x : ℂ) ^ (lam - 1) * triangularCocycle σ ω g (ε * x) *
        ((|r x| : ℝ) : ℂ) ^ (-((c : ℂ) + s * I)) =
          2 * π * I * triangularKernel σ ω ε η lam (c + s * I) g := by
      rw [triangularKernel_def, mul_comm (2 * π * I : ℂ), div_mul_cancel₀ _ h2πI]
    simp only [hG]
    rw [integral_congr_ae (g := fun x : ℝ ↦ ((2 * π : ℂ)⁻¹ * F s) * ((x : ℂ) ^ (lam - 1) *
      triangularCocycle σ ω g (ε * x) * ((|r x| : ℝ) : ℂ) ^ (-((c : ℂ) + s * I))))
      (ae_of_all _ fun x ↦ by ring), integral_const_mul, hX]
    field_simp
  refine ⟨(hprod.integral_prod_left.congr hpt.symm), ?_⟩
  rw [integral_congr_ae hpt, integral_integral_swap hprod, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hker)

/-- Up to the zero of `e^τ εx + a`, the domains of `K_{ε,1}(g)` and `K_{ε,-1}(g)` are a
partition of the half-line `x > 0`. -/
private theorem union_triangularKernel_domain_ae_eq (ε : ℤˣ) (g : TriangularGroup) :
    {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) * (Real.exp g.τ * (ε * x) + g.a)} ∪
      {x : ℝ | 0 < x ∧ 0 < ((-1 : ℤˣ) : ℝ) * (Real.exp g.τ * (ε * x) + g.a)} =ᵐ[volume]
        Ioi (0 : ℝ) := by
  have hset : {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) * (Real.exp g.τ * (ε * x) + g.a)} ∪
      {x : ℝ | 0 < x ∧ 0 < ((-1 : ℤˣ) : ℝ) * (Real.exp g.τ * (ε * x) + g.a)} =
        Ioi 0 \ {x | Real.exp g.τ * (ε * x) + g.a = 0} := by
    ext x
    simp only [mem_union, mem_ofPred_eq, Units.val_one, Units.val_neg, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul, neg_pos, mem_sdiff, mem_Ioi]
    constructor
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, by linarith⟩
    · rintro ⟨hx, h⟩
      rcases lt_or_gt_of_ne h with h | h
      exacts [.inr ⟨hx, h⟩, .inl ⟨hx, h⟩]
  -- the affine function `x ↦ e^τ εx + a` has at most one zero
  have hnull : volume {x : ℝ | Real.exp g.τ * (ε * x) + g.a = 0} = 0 := by
    have hα : Real.exp g.τ * ε ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' (Int.cast_units_ne_zero ε)
    refine Subsingleton.measure_zero (fun x hx y hy ↦ mul_left_cancel₀ hα ?_) _
    simp only [mem_ofPred_eq] at hx hy
    linarith
  rw [hset]
  exact sdiff_null_ae_eq_self hnull

/-- **Kernel realization.** For `Re σ = 0`, `a ≠ 0` and `0 < Re λ < c < 1`, if the signed Mellin
transforms `F_η` of `f` converge absolutely on the line `Re μ = c` and are integrable along it,
then the Mellin transform of `x ↦ T_χ(g) f (εx)` converges at `λ` and is
`Σ_η i ∫ K_{εη}(λ, c + is; g) F_η(c + is) ds`. -/
theorem hasMellin_triangularAction (hσ : σ.re = 0) (ω : ℂ) (ε : ℤˣ) (ha : g.a ≠ 0)
    (hlam : 0 < lam.re) (hlc : lam.re < c) (hc : c < 1)
    (hf : ∀ η : ℤˣ, MellinConvergent (fun x ↦ f (η * x)) c)
    (hF : ∀ η : ℤˣ, VerticalIntegrable (signedMellin f η) c) :
    HasMellin (fun x ↦ triangularAction σ ω g f (ε * x)) lam
      (∑ η : ℤˣ, I * ∫ s : ℝ, triangularKernel σ ω ε η lam (c + s * I) g *
        signedMellin f η (c + s * I)) := by
  obtain ⟨h₁, e₁⟩ := integrableOn_and_setIntegral_triangularAction hσ ω ε 1 ha hlam hlc hc
    (hf 1) (hF 1)
  obtain ⟨h₂, e₂⟩ := integrableOn_and_setIntegral_triangularAction hσ ω ε (-1) ha hlam hlc hc
    (hf (-1)) (hF (-1))
  have hae := union_triangularKernel_domain_ae_eq ε g
  have hdisj : Disjoint {x : ℝ | 0 < x ∧ 0 < ((1 : ℤˣ) : ℝ) * (Real.exp g.τ * (ε * x) + g.a)}
      {x : ℝ | 0 < x ∧ 0 < ((-1 : ℤˣ) : ℝ) * (Real.exp g.τ * (ε * x) + g.a)} := by
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    simp only [mem_ofPred_eq, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at hx hx'
    linarith [hx.2, hx'.2]
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]
  refine ⟨by simpa only [MellinConvergent, smul_eq_mul] using
    (h₁.union h₂).congr_set_ae hae.symm, ?_⟩
  rw [mellin, ← setIntegral_congr_set hae]
  simp only [smul_eq_mul]
  rw [setIntegral_union hdisj (measurableSet_triangularKernel_domain ε (-1) g) h₁ h₂]
  exact congrArg₂ (· + ·) e₁ e₂

/-- **Kernel realization** (Vilenkin–Klimyk, Vol. 1, §5.1.3 (4)–(5), p. 210). For `Re σ = 0`, a
`C²` function `f` with compact support not containing `0`, `a ≠ 0` and `0 < Re λ < c < 1`, the
signed Mellin transforms of `T_χ(g) f` are given by the kernels of `g` on the line `Re μ = c`:
`F'_ε(λ) = Σ_η i ∫ K_{εη}(λ, c + is; g) F_η(c + is) ds`. -/
theorem signedMellin_triangularAction (hσ : σ.re = 0) (ω : ℂ) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (hf0 : (0 : ℝ) ∉ tsupport f) (ε : ℤˣ) (ha : g.a ≠ 0)
    (hlam : 0 < lam.re) (hlc : lam.re < c) (hc : c < 1) :
    signedMellin (triangularAction σ ω g f) ε lam =
      ∑ η : ℤˣ, I * ∫ s : ℝ, triangularKernel σ ω ε η lam (c + s * I) g *
        signedMellin f η (c + s * I) := by
  -- each `x ↦ f(ηx)` is `C²` with compact positive closed support
  have key (η : ℤˣ) : ContDiffOn ℝ 2 (fun x ↦ f (η * x)) (Ioi 0) ∧
      IsCompact (tsupport (fun x ↦ f (η * x)) ∩ Ioi 0) := by
    have hη0 : ((η : ℤ) : ℝ) ≠ 0 := Int.cast_units_ne_zero η
    have hc' : HasCompactSupport fun x ↦ f (η * x) := by
      simpa only [smul_eq_mul] using hfc.comp_smul hη0
    have h0 : (0 : ℝ) ∉ tsupport fun x ↦ f (η * x) := fun h ↦ hf0 <| by
      simpa only [Set.mem_preimage, mul_zero] using
        tsupport_comp_subset_preimage (f := fun x : ℝ ↦ η * x) f (by fun_prop) h
    refine ⟨(hf.comp (contDiff_const.mul contDiff_id)).contDiffOn, ?_⟩
    have hset : tsupport (fun x ↦ f (η * x)) ∩ Ioi 0 = tsupport (fun x ↦ f (η * x)) ∩ Ici 0 := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      exact ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, h.2.lt_of_ne fun h' ↦ h0 (h' ▸ h.1)⟩⟩
    rw [hset]
    exact hc'.isCompact.inter_right isClosed_Ici
  rw [signedMellin_def]
  refine (hasMellin_triangularAction hσ ω ε ha hlam hlc hc (fun η ↦ ?_) fun η ↦ ?_).2
  · exact ((key η).1.continuousOn.locallyIntegrableOn measurableSet_Ioi
      ).mellinConvergent_of_isCompact_tsupport_inter_Ioi (key η).2 c
  · simpa only [← funext (signedMellin_def f η)] using
      (key η).1.verticalIntegrable_mellin (key η).2 c

end TauCeti
