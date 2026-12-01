/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Lp
public import TauCeti.Topology.Algebra.GroupExtension.FactorSet
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Strong continuity of the Schrödinger representation on `Lᵖ`

Let `B : X × Y → C` be a pairing and `ψ` a continuous unitary character of `C` such that each
`y ↦ B u y` is continuous. Give the Heisenberg group of the polarized form its product topology
(`TauCeti.FactorSet.Extension.instTopologicalSpace`). For a finite exponent `p`, a
translation-invariant measure `μ` on `X` that is locally finite and inner regular for sets of
finite measure (for instance a Haar measure), and a first-countable `Y`, the polarized Schrödinger
representation on `Lᵖ(X, μ; V)` is strongly continuous: for each `f`, the orbit
`h ↦ ρψ(h) f` is continuous (`LinearMap.continuous_polarizedSchroedingerLp_apply`).

The operator of `h = (t, (x, y))` is `ψ t` times the modulation by `u ↦ ψ (B u y)` of the
translate of `f` by `x`. Translation of a fixed `Lᵖ` class is continuous in the translation
(`MeasureTheory.Lp.continuous_compMeasurePreserving_add_right`), modulation of a fixed class is
continuous in `y` by dominated convergence
(`LinearMap.continuous_polarizedSchroedingerLp_modulation`), and the modulations are isometries,
so the composite is jointly continuous.

The same holds for the half-form Schrödinger representation when `B` is jointly continuous
(`LinearMap.continuous_schroedingerLp_apply`), since its coordinate change to the polarized form
`(t, w) ↦ (t + ½ B' (w, w), w)` is then continuous. For `p = 2` this is the strong continuity of
the Hilbert Schrödinger model of Weil and Kudla.

## Main results

* `LinearMap.continuous_polarizedSchroedingerLp_modulation`: modulation of a fixed `Lᵖ` class is
  continuous in `y`.
* `LinearMap.continuous_polarizedSchroedingerLp_apply`: strong continuity of the polarized
  Schrödinger representation on `Lᵖ`.
* `LinearMap.continuous_schroedingerLp_apply`: strong continuity of the Schrödinger
  representation on `Lᵖ`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I.§4.
-/

public section

noncomputable section

open Multiplicative TauCeti MeasureTheory Filter Topology
open scoped ENNReal

attribute [local instance] trivialMulDistribMulAction

/-- If `P t` is a family of norm-preserving linear maps with `t ↦ P t v` continuous for each `v`,
then `t ↦ P t (G t)` is continuous for every continuous `G`. -/
private theorem continuous_apply_apply_of_norm_eq {T k E : Type*} [TopologicalSpace T] [Ring k]
    [SeminormedAddCommGroup E] [Module k E] {P : T → E →ₗ[k] E} (hP : ∀ t v, ‖P t v‖ = ‖v‖)
    (hPc : ∀ v, Continuous fun t ↦ P t v) {G : T → E} (hG : Continuous G) :
    Continuous fun t ↦ P t (G t) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun t ↦ dist (G t) (G t₀) + dist (P t (G t₀)) (P t₀ (G t₀)))
    (fun _ ↦ dist_nonneg) (fun t ↦ (dist_triangle _ (P t (G t₀)) _).trans_eq ?_) ?_
  · exact congrArg (· + _) (by rw [dist_eq_norm, ← map_sub, hP, ← dist_eq_norm])
  · simpa using (tendsto_iff_dist_tendsto_zero.mp (hG.tendsto t₀)).add
      (tendsto_iff_dist_tendsto_zero.mp ((hPc (G t₀)).tendsto t₀))

namespace LinearMap

variable {R X Y C : Type*} [CommSemiring R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup C] [Module R C] {B : X →ₗ[R] Y →ₗ[R] C}
  [MeasurableSpace X] [MeasurableAdd X]
  {k : Type*} [NormedField k] {ψ : AddChar C k} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace k V] {μ : Measure X} [μ.IsAddRightInvariant] {p : ℝ≥0∞}

section Polarized

/-- The modulation `(0, (0, y))` acts on `Lᵖ` by multiplication by `u ↦ ψ (B u y)`. -/
private theorem coeFn_polarizedSchroedingerLp_modulation (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (y : Y) (g : Lp V p μ) :
    B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (0, y)⟩ g =ᵐ[μ]
      fun u ↦ ψ (B u y) • g u := by
  filter_upwards [coeFn_polarizedSchroedingerLp hψ hm ⟨1, ofAdd (0, y)⟩ g] with u hu
  simp [hu]

/-- The translation `(0, (x, 0))` acts on `Lᵖ` by translation by `x`. -/
private theorem polarizedSchroedingerLp_translation (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (x : X) (g : Lp V p μ) :
    B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (x, 0)⟩ g =
      Lp.compMeasurePreserving (· + x) (measurePreserving_add_right μ x) g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_polarizedSchroedingerLp hψ hm ⟨1, ofAdd (x, 0)⟩ g,
    Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right μ x)] with u h1 h2
  rw [h1, h2]
  simp

/-- The operator of `(t, (x, y))` is `ψ t` times the modulation by `y` of the translate by `x`. -/
private theorem polarizedSchroedingerLp_eq_smul (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (h : B.polarizedForm.bilinearFactorSet.Extension) (f : Lp V p μ) :
    B.polarizedSchroedingerLp ψ V μ p hψ hm h f =
      ψ h.left.toAdd • B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (0, h.right.toAdd.2)⟩
        (B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (h.right.toAdd.1, 0)⟩ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_polarizedSchroedingerLp hψ hm h f,
    Lp.coeFn_smul (ψ h.left.toAdd) (B.polarizedSchroedingerLp ψ V μ p hψ hm
      ⟨1, ofAdd (0, h.right.toAdd.2)⟩
      (B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (h.right.toAdd.1, 0)⟩ f)),
    coeFn_polarizedSchroedingerLp_modulation hψ hm h.right.toAdd.2
      (B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (h.right.toAdd.1, 0)⟩ f),
    coeFn_polarizedSchroedingerLp hψ hm ⟨1, ofAdd (h.right.toAdd.1, 0)⟩ f] with u h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4]
  simp [AddChar.map_add_eq_mul, smul_smul]

variable [Fact (1 ≤ p)] [TopologicalSpace Y] [FirstCountableTopology Y] [TopologicalSpace C]

/-- **Continuity of modulation.** For a continuous unitary `ψ` and continuous `y ↦ B u y`, the
modulation `(0, (0, y))` of a fixed `Lᵖ` class depends continuously on `y`, for `p < ∞`. -/
theorem continuous_polarizedSchroedingerLp_modulation (hp : p ≠ ∞) (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (hψc : Continuous ψ)
    (hB : ∀ u, Continuous (B u)) (g : Lp V p μ) :
    Continuous fun y : Y ↦ B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (0, y)⟩ g := by
  have hψe : ∀ c, ‖ψ c‖ₑ = 1 := fun c ↦ by
    rw [← ofReal_norm, hψ, ENNReal.ofReal_one]
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  rw [ContinuousAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have key : Tendsto (fun y ↦ eLpNorm ((fun u ↦ ψ (B u y) • g u) - fun u ↦ ψ (B u y₀) • g u) p μ)
      (𝓝 y₀) (𝓝 0) :=
    tendsto_eLpNorm_sub_of_ae_tendsto hp
      (Eventually.of_forall fun y ↦ (hm y).smul (Lp.aestronglyMeasurable g)) (Lp.memLp g)
      (C := 2) (Eventually.of_forall fun y ↦ Eventually.of_forall fun u ↦ by
        rw [← sub_smul, eNorm_smul]
        gcongr
        refine eNorm_sub_le.trans_eq ?_
        rw [hψe, hψe, one_add_one_eq_two]
        rfl)
      (Eventually.of_forall fun u ↦ ((hψc.comp (hB u)).tendsto y₀).smul_const (g u))
  refine key.congr' (Eventually.of_forall fun y ↦ (eLpNorm_congr_ae ?_).symm)
  filter_upwards [coeFn_polarizedSchroedingerLp_modulation hψ hm y g,
    coeFn_polarizedSchroedingerLp_modulation hψ hm y₀ g] with u h1 h2
  simp [h1, h2]

variable [TopologicalSpace X] [ContinuousAdd X] [BorelSpace X] [R1Space X]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- **Strong continuity of the polarized Schrödinger representation on `Lᵖ`.** For `p < ∞`, a
continuous unitary `ψ`, continuous `y ↦ B u y` and a locally finite, inner regular
translation-invariant measure, `h ↦ ρψ(h) f` is continuous for every `f ∈ Lᵖ`. -/
theorem continuous_polarizedSchroedingerLp_apply (hp : p ≠ ∞) (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (hψc : Continuous ψ)
    (hB : ∀ u, Continuous (B u)) (f : Lp V p μ) :
    Continuous fun h ↦ B.polarizedSchroedingerLp ψ V μ p hψ hm h f := by
  have hfun : (fun h ↦ B.polarizedSchroedingerLp ψ V μ p hψ hm h f) = fun h ↦
      ψ h.left.toAdd • B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (0, h.right.toAdd.2)⟩
        (Lp.compMeasurePreserving (· + h.right.toAdd.1)
          (measurePreserving_add_right μ h.right.toAdd.1) f) := funext fun h ↦ by
    rw [polarizedSchroedingerLp_eq_smul hψ hm h f, polarizedSchroedingerLp_translation hψ hm]
  rw [hfun]
  have hr : Continuous fun h : B.polarizedForm.bilinearFactorSet.Extension ↦ h.right.toAdd :=
    continuous_toAdd.comp FactorSet.Extension.continuous_right
  refine (hψc.comp (continuous_toAdd.comp FactorSet.Extension.continuous_left)).smul ?_
  exact continuous_apply_apply_of_norm_eq
    (P := fun h : B.polarizedForm.bilinearFactorSet.Extension ↦
      B.polarizedSchroedingerLp ψ V μ p hψ hm ⟨1, ofAdd (0, h.right.toAdd.2)⟩)
    (fun _ _ ↦ norm_polarizedSchroedingerLp_apply hψ hm _ _)
    (fun g ↦ (continuous_polarizedSchroedingerLp_modulation hp hψ hm hψc hB g).comp
      (continuous_snd.comp hr))
    ((Lp.continuous_compMeasurePreserving_add_right hp f).comp (continuous_fst.comp hr))

end Polarized

section HalfForm

variable [Fact (1 ≤ p)] [TopologicalSpace Y] [FirstCountableTopology Y] [TopologicalSpace C]
  [ContinuousAdd C] [ContinuousConstSMul R C] [Invertible (2 : R)]
  [TopologicalSpace X] [ContinuousAdd X] [BorelSpace X] [R1Space X]
  [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- **Strong continuity of the Schrödinger representation on `Lᵖ`.** For `p < ∞`, a continuous
unitary `ψ`, a jointly continuous pairing `B` and a locally finite, inner regular
translation-invariant measure, `h ↦ ρψ(h) f` is continuous for every `f ∈ Lᵖ`. -/
theorem continuous_schroedingerLp_apply (hp : p ≠ ∞) (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (hψc : Continuous ψ)
    (hB : Continuous fun w : X × Y ↦ B w.1 w.2) (f : Lp V p μ) :
    Continuous fun h ↦ B.schroedingerLp ψ V μ p hψ hm h f := by
  have hq : Continuous fun w : Multiplicative (X × Y) ↦
      ofAdd (⅟(2 : R) • B.polarizedForm w.toAdd w.toAdd) := by
    simp only [polarizedForm_apply]
    exact continuous_ofAdd.comp ((hB.comp continuous_toAdd).const_smul _)
  have hpol : Continuous fun h :
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension ↦
        B.polarizedForm.polarizationEquiv h := by
    refine FactorSet.Extension.isInducing_leftRight.continuous_iff.2 ?_
    simp only [Function.comp_def, BilinMap.polarizationEquiv_apply]
    exact (FactorSet.Extension.continuous_left.mul
      (hq.comp FactorSet.Extension.continuous_right)).prodMk FactorSet.Extension.continuous_right
  simp_rw [schroedingerLp_eq_polarizedSchroedingerLp]
  exact (continuous_polarizedSchroedingerLp_apply hp hψ hm hψc
    (fun u ↦ hB.comp (Continuous.prodMk_right u)) f).comp hpol

end HalfForm

end LinearMap
