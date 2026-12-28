/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import TauCeti.Analysis.Fourier.AddCircle.VectorValued
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Basic
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Seminorm

/-!
# Approximation of clutching functions by Laurent polynomials

Let `A` and `D` be complex bundle atlases over a compact space `X`. Every bundle map between their
pullbacks to `X × S¹` is a uniform limit of Laurent polynomials `∑ zᵏ aₖ`, whose coefficients are
bundle maps `aₖ : A ⟶ D`
(`TauCeti.FiniteRankAtlas.exists_laurentHom_seminorm_sub_le`). The approximations interpolate the
bundle map at finitely many points `z` of the circle, where it restricts to bundle maps `A ⟶ D`. The
weights are Laurent polynomials close to a partition of unity on the circle, chosen independently of
the point of `X`, so the approximations are defined globally and only the estimates are made in
charts. No separation axiom on `X` is needed.

The approximation is relative: where the given bundle map is a Laurent polynomial already, over any
subset of `X`, its coefficients are kept. Since bundle maps close to an isomorphism are isomorphisms
homotopic to it, every isomorphism over `X × S¹` is homotopic to a Laurent polynomial. A homotopy
between two Laurent polynomials can be replaced by one through Laurent polynomials of bounded degree
with the same ends. These are the first steps of the elementary proof of Bott periodicity: a bundle
over `X × S²` is clutched from such an isomorphism, and only its homotopy class matters.

## Main results

* `TauCeti.FiniteRankAtlas.exists_laurentHom_seminorm_sub_le`: uniform approximation of bundle maps
  over `X × S¹` by Laurent polynomials, relative to a subset of `X`.
* `TauCeti.FiniteRankAtlas.exists_laurentHom_finiteRankAtlasHomotopic`: isomorphisms over `X × S¹`
  are homotopic to Laurent polynomials.
* `TauCeti.FiniteRankAtlas.exists_isIso_laurentHom_of_finiteRankAtlasHomotopic`: homotopic Laurent
  polynomials are joined by a homotopy of Laurent polynomials.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math.
  112 (1964), 229–247.
* A. Hatcher, *Vector Bundles and K-Theory*, §2.1.
-/

public section

open Bundle CategoryTheory Filter Topology

namespace TauCeti.FiniteRankAtlas

universe u

variable {X : Type u} [TopologicalSpace X] {A D : FiniteRankAtlas ℂ X}

/-! ### Bundle maps in charts -/

/-- The matrix of a bundle map over `x`, in the charts at `x₀`. -/
private noncomputable def chartMatrix (f : A ⟶ D) (x₀ x : X) :
    (Fin (A.rank x₀) → ℂ) →L[ℂ] (Fin (D.rank x₀) → ℂ) :=
  (D.chartCLM x₀ x).comp ((f.fiberCLM x).comp (A.chartSymmCLM x₀ x))

private theorem chartMatrix_sub (f g : A ⟶ D) (x₀ x : X) :
    chartMatrix (f - g) x₀ x = chartMatrix f x₀ x - chartMatrix g x₀ x := by
  simp [chartMatrix]

private theorem chartMatrix_smul (c : C(X, ℂ)) (f : A ⟶ D) (x₀ x : X) :
    chartMatrix (c • f) x₀ x = c x • chartMatrix f x₀ x := by
  simp [chartMatrix]

private theorem chartMatrix_sum {J : Type*} (s : Finset J) (f : J → (A ⟶ D)) (x₀ x : X) :
    chartMatrix (∑ j ∈ s, f j) x₀ x = ∑ j ∈ s, chartMatrix (f j) x₀ x := by
  ext; simp [chartMatrix]

private theorem chartSymmCLM_chartMatrix {x₀ x : X} (hA : x ∈ A.chartBaseSet x₀)
    (hD : x ∈ D.chartBaseSet x₀) (f : A ⟶ D) (v : A.Fiber x) :
    D.chartSymmCLM x₀ x (chartMatrix f x₀ x (A.chartCLM x₀ x v)) = f.fiberMap x v :=
  (DFunLike.congr_fun (chartSymmCLM_comp_chartCLM hD) _).trans <|
    (congrArg (f.fiberCLM x) (DFunLike.congr_fun (chartSymmCLM_comp_chartCLM hA) v)).trans
      (Hom.fiberCLM_apply f x v)

private theorem bijective_fiberMap_iff {x₀ x : X} (hA : x ∈ A.chartBaseSet x₀)
    (hD : x ∈ D.chartBaseSet x₀) (f : A ⟶ D) :
    Function.Bijective (f.fiberMap x) ↔ Function.Bijective (chartMatrix f x₀ x) := by
  rw [chartMatrix, ContinuousLinearMap.coe_comp, (bijective_chartCLM hD).of_comp_iff',
    ContinuousLinearMap.coe_comp, (isInvertible_chartSymmCLM hA).bijective.of_comp_iff,
    ← f.coe_fiberCLM, ContinuousLinearMap.coe_coe]

private theorem eventually_mem_chartBaseSet (A D : FiniteRankAtlas ℂ X) (x₀ : X) :
    ∀ᶠ x in 𝓝 x₀, x ∈ A.chartBaseSet x₀ ∧ x ∈ D.chartBaseSet x₀ :=
  inter_mem ((A.isOpen_chartBaseSet x₀).mem_nhds (A.mem_chartBaseSet_self x₀))
    ((D.isOpen_chartBaseSet x₀).mem_nhds (D.mem_chartBaseSet_self x₀))

variable (φ : A.pullback (ContinuousMap.fst : C(X × Circle, X)) ⟶ D.pullback ContinuousMap.fst)

private theorem continuousAt_chartMatrix_sliceHom (x₀ : X) (z₀ : Circle) :
    ContinuousAt (fun w : X × Circle ↦ chartMatrix (sliceHom w.2 φ) x₀ w.1) (x₀, z₀) := by
  refine (continuousAt_chartCLM_comp_iff (b := Prod.fst) (y₀ := (x₀, z₀))
    continuousAt_fst).2 fun i ↦ ?_
  -- The basis sections over the chart domain, as sections of the pullback of `A`.
  have hs : ContinuousOn (fun w : X × Circle ↦ (⟨w, A.chartSymmCLM x₀ w.1 (Pi.single i 1)⟩ :
      TotalSpace Unit (A.pullback (ContinuousMap.fst : C(X × Circle, X))).Fiber))
      (Prod.fst ⁻¹' A.chartBaseSet x₀) :=
    continuousOn_iff_continuous_domRestrict.2 <|
      (A.continuous_mk_pullback_iff .fst continuous_subtypeVal _).2 <|
        (A.continuousOn_mk_chartSymmCLM_const x₀ _).comp_continuous
          (continuous_fst.comp continuous_subtypeVal) fun w ↦ w.property
  have hs' := ((D.continuous_pullbackLift _).comp φ.continuous_totalSpaceMap).continuousAt.comp <|
    hs.continuousAt <| (continuousAt_fst (p := (x₀, z₀))).preimage_mem_nhds <|
      (A.isOpen_chartBaseSet x₀).mem_nhds (A.mem_chartBaseSet_self x₀)
  exact hs'.congr <| .of_forall fun w ↦ (D.pullbackLift_mk .fst w _).trans <|
    congrArg (TotalSpace.mk w.1) ((Hom.fiberCLM_apply (sliceHom w.2 φ) w.1 _).trans
      (LinearMap.congr_fun (fiberMap_sliceHom w.2 φ w.1) _)).symm

private theorem continuous_chartMatrix_sliceHom (x₀ : X) :
    Continuous fun z ↦ chartMatrix (sliceHom z φ) x₀ x₀ :=
  continuous_iff_continuousAt.2 fun z ↦
    (continuousAt_chartMatrix_sliceHom φ x₀ z).comp (f := fun z ↦ (x₀, z)) (by fun_prop)

private theorem eventually_forall_norm_chartMatrix_sub_le (x₀ : X) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, ∀ z,
      ‖chartMatrix (sliceHom z φ) x₀ x - chartMatrix (sliceHom z φ) x₀ x₀‖ ≤ η := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x₀) (P := fun x z ↦
    ‖chartMatrix (sliceHom z φ) x₀ x - chartMatrix (sliceHom z φ) x₀ x₀‖ ≤ η) fun z _ ↦ by
      have hc := ((continuousAt_chartMatrix_sliceHom φ x₀ z).sub
        ((continuous_chartMatrix_sliceHom φ x₀).comp continuous_snd).continuousAt).norm
      exact (hc.eventually_lt continuousAt_const (by simpa using hη)).mono fun _ ↦ le_of_lt
  exact h.mono fun _ hx z ↦ hx z (Set.mem_univ z)

/-! ### Approximation -/

/-- Laurent polynomials that approximate a bundle map uniformly near each point of the base, in the
charts there. They interpolate its values at finitely many points of the circle, so that their
coefficients vanish where it does. -/
private theorem exists_seq_laurentHom :
    ∃ b : ℕ → ℤ →₀ (A ⟶ D),
      (∀ n k x, (∀ z, φ.fiberMap (x, z) = 0) → (b n k).fiberMap x = 0) ∧
        ∀ x₀ : X, ∀ η > 0, ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝 x₀, ∀ z,
          ‖chartMatrix (sliceHom z (φ - laurentHom (b p.1))) x₀ p.2‖ ≤ η := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he (k : ℤ) (θ) : AddCircle.fourier k θ = (e θ : ℂ) ^ k := by
    rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]
    exact congrArg (fun z : Circle ↦ (z : ℂ) ^ k) (AddCircle.homeomorphCircle_apply _ θ).symm
  choose s w hw using fun n : ℕ ↦ AddCircle.exists_finset_forall_norm_sub_sum_smul_le (T := 1)
    (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  let b (n : ℕ) : ℤ →₀ (A ⟶ D) := ∑ y ∈ s n,
    (w n y).mapRange (fun a ↦ algebraMap ℂ C(X, ℂ) a • sliceHom (e y) φ)
      ((congrArg (· • sliceHom (e y) φ) (map_zero _)).trans (zero_smul _ _))
  have hb (n : ℕ) (θ) : sliceHom (e θ) (laurentHom (b n)) =
      ∑ y ∈ s n, algebraMap ℂ C(X, ℂ) ((w n y).sum fun k a ↦ a * AddCircle.fourier k θ) •
        sliceHom (e y) φ := by
    simp only [b, map_sum, he]
    exact Finset.sum_congr rfl fun y _ ↦ hom_ext fun x ↦ (fiberMap_sliceHom _ _ x).trans <|
      (fiberMap_laurentHom_mapRange_smul (w n y) (sliceHom (e y) φ) x (e θ)).trans
        (fiberMap_smul (algebraMap ℂ C(X, ℂ) _) (sliceHom (e y) φ) x).symm
  refine ⟨b, fun n k x hx ↦ ?_, fun x₀ η hη ↦ ?_⟩
  · have h₀ (z : Circle) : (sliceHom z φ).fiberMap x = 0 := (fiberMap_sliceHom z φ x).trans (hx z)
    rw [sum_apply, fiberMap_sum]
    exact Finset.sum_eq_zero fun y _ ↦ by
      rw [Finsupp.mapRange_apply, fiberMap_smul, h₀, smul_zero]
  have hT := (continuous_chartMatrix_sliceHom φ x₀).comp e.continuous
  obtain ⟨M, hM⟩ := (isCompact_range hT).isBounded.exists_norm_le
  obtain ⟨δ, hδ, hTδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hT) (η / 6) (by positivity)
  have hn₁ : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ
  have hn₂ : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) * (η / 6 + M) < η / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _).eventually_lt_const (by simpa using hη)
  filter_upwards [(hn₁.and hn₂).prod_mk (eventually_forall_norm_chartMatrix_sub_le φ x₀
    (η := η / 6) (by positivity))] with ⟨n, x⟩ ⟨⟨hnδ, hnM⟩, hx⟩ z
  obtain ⟨θ, rfl⟩ := e.surjective z
  have h := hw n (fun θ ↦ chartMatrix (sliceHom (e θ) φ) x₀ x) (M := η / 6 + M) (κ := η / 2)
    (fun θ ↦ (norm_le_norm_sub_add _ _).trans (add_le_add (hx (e θ)) (hM _ ⟨θ, rfl⟩)))
    (fun θ θ' hθ ↦ by
      have h₁ := (dist_eq_norm _ _).trans_le (hx (e θ))
      have h₂ := (dist_eq_norm _ _).trans_le (hx (e θ'))
      have h₃ := (hTδ (hθ.trans hnδ)).le
      rw [dist_comm] at h₂
      exact (dist_eq_norm _ _).symm.trans_le <| (dist_triangle4 _ _ _ _).trans <|
        (add_le_add_three h₁ h₃ h₂).trans_eq (by ring)) θ
  simp only [map_sub, hb, chartMatrix_sub, chartMatrix_sum, chartMatrix_smul]
  exact h.trans (by linarith)

/-- The relative form of `exists_seq_laurentHom` over a compact base: if `G b x` holds for all
approximations that are good enough near each point, then some approximation has it everywhere. -/
private theorem exists_laurentHom_of_eventually [CompactSpace X] (a : ℤ →₀ (A ⟶ D)) {Y : Set X}
    (ha : ∀ y ∈ Y, ∀ z, φ.fiberMap (y, z) = (laurentHom a).fiberMap (y, z))
    {G : (ℤ →₀ (A ⟶ D)) → X → Prop}
    (hG : ∀ x₀ : X, ∃ η > 0, ∀ᶠ x in 𝓝 x₀, ∀ b : ℤ →₀ (A ⟶ D),
      (∀ z, ‖chartMatrix (sliceHom z (φ - laurentHom b)) x₀ x‖ ≤ η) → G b x) :
    ∃ b : ℤ →₀ (A ⟶ D), (∀ k, ∀ y ∈ Y, (b k).fiberMap y = (a k).fiberMap y) ∧ ∀ x, G b x := by
  obtain ⟨c, hcY, hc⟩ := exists_seq_laurentHom (φ - laurentHom a)
  have h (x₀ : X) : ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝 x₀, G (a + c p.1) p.2 := by
    obtain ⟨η, hη, h⟩ := hG x₀
    filter_upwards [hc x₀ η hη, tendsto_snd.eventually h] with p hp hG
    exact hG _ (by simpa only [map_add, sub_sub] using hp)
  have h' : ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝ˢ Set.univ, G (a + c p.1) p.2 :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun x _ ↦ h x
  obtain ⟨n, hn⟩ := h'.curry.exists
  refine ⟨a + c n, fun k y hy ↦ ?_, fun x ↦ hn.self_of_nhdsSet x (Set.mem_univ x)⟩
  rw [add_apply, fiberMap_add, hcY n k y fun z ↦ (fiberMap_sub φ _ _).trans
    (sub_eq_zero.2 (ha y hy z)), add_zero]

variable [CompactSpace X]

/-- **Uniform approximation by Laurent polynomials.** Let `A` and `D` be complex bundles over a
compact space `X`, with continuous families `p` of norms on the fibres of `A` and `q` of seminorms
on those of `D`. Every bundle map `φ` between the pullbacks of `A` and `D` to `X × S¹` is uniformly
close to a Laurent polynomial `∑ zᵏ bₖ` with coefficients `bₖ : A ⟶ D`. If `φ` agrees over a subset
`Y` of `X` with the Laurent polynomial of `a`, then `b` can be chosen to agree with `a` over
`Y`. -/
theorem exists_laurentHom_seminorm_sub_le (a : ℤ →₀ (A ⟶ D)) {Y : Set X}
    (ha : ∀ y ∈ Y, ∀ z, φ.fiberMap (y, z) = (laurentHom a).fiberMap (y, z))
    (p : ∀ x, Seminorm ℂ (A.Fiber x)) (q : ∀ x, Seminorm ℂ (D.Fiber x))
    (hp : Continuous fun e : TotalSpace Unit A.Fiber ↦ p e.proj e.snd)
    (hq : Continuous fun e : TotalSpace Unit D.Fiber ↦ q e.proj e.snd)
    (hp₀ : ∀ x v, p x v = 0 → v = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℤ →₀ (A ⟶ D), (∀ k, ∀ y ∈ Y, (b k).fiberMap y = (a k).fiberMap y) ∧
      ∀ x z (v : A.Fiber x),
        q x (φ.fiberMap (x, z) v - (laurentHom b).fiberMap (x, z) v) ≤ ε * p x v := by
  refine exists_laurentHom_of_eventually φ a ha fun x₀ ↦ ?_
  obtain ⟨C, hC, hCp⟩ := exists_eventually_norm_chartCLM_le hp x₀ (hp₀ x₀)
  obtain ⟨C', hC', hCq⟩ := exists_eventually_seminorm_chartSymmCLM_le hq x₀
  refine ⟨ε / (C' * C), by positivity, ?_⟩
  filter_upwards [hCp, hCq, eventually_mem_chartBaseSet A D x₀] with x hxp hxq hx b hb z v
  have hv : φ.fiberMap (x, z) v - (laurentHom b).fiberMap (x, z) v = D.chartSymmCLM x₀ x
      (chartMatrix (sliceHom z (φ - laurentHom b)) x₀ x (A.chartCLM x₀ x v)) :=
    (LinearMap.congr_fun ((fiberMap_sliceHom z _ x).trans
      (fiberMap_sub φ (laurentHom b) (x, z))) v).symm.trans
      (chartSymmCLM_chartMatrix hx.1 hx.2 (sliceHom z (φ - laurentHom b)) v).symm
  rw [hv]
  calc _ ≤ C' * ‖chartMatrix (sliceHom z (φ - laurentHom b)) x₀ x (A.chartCLM x₀ x v)‖ := hxq _
    _ ≤ C' * (ε / (C' * C) * (C * p x v)) := by
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hb z) (hxp v) (norm_nonneg _) (by positivity))
    _ = ε * p x v := by field_simp

omit [CompactSpace X] in
/-- The inverses of an isomorphism over `X × S¹` are bounded near each point of `X`, in the charts
there: every perturbation by at most some `η > 0` is invertible. -/
private theorem exists_eventually_isInvertible_chartMatrix_sub
    (φ : A.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ D.pullback ContinuousMap.fst)
    (x₀ : X) :
    ∃ η > 0, ∀ᶠ x in 𝓝 x₀, ∀ z, ∀ S : (Fin (A.rank x₀) → ℂ) →L[ℂ] (Fin (D.rank x₀) → ℂ), ‖S‖ ≤ η →
      (chartMatrix (sliceHom z φ.hom) x₀ x - S).IsInvertible := by
  have hO : IsOpen {T : (Fin (A.rank x₀) → ℂ) →L[ℂ] (Fin (D.rank x₀) → ℂ) | T.IsInvertible} :=
    isOpen_iff_eventually.2 fun T hT ↦ continuousAt_id.eventually_isInvertible_pi_clm hT.bijective
  obtain ⟨η, hη, hsub⟩ :=
    (isCompact_range <| continuous_chartMatrix_sliceHom φ.hom x₀).exists_cthickening_subset_open
      hO <| Set.range_subset_iff.2 fun z ↦ ContinuousLinearMap.isInvertible_of_bijective_pi <|
        (bijective_fiberMap_iff (A.mem_chartBaseSet_self x₀) (D.mem_chartBaseSet_self x₀)
          (sliceHom z φ.hom)).1 <| (fiberMap_sliceHom z φ.hom x₀).symm ▸
            (isIso_iff_bijective φ.hom).1 inferInstance (x₀, z)
  refine ⟨η / 2, by positivity, ?_⟩
  filter_upwards [eventually_forall_norm_chartMatrix_sub_le φ.hom x₀ (half_pos hη)] with x hx z S hS
  refine hsub (Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨z, rfl⟩ ?_)
  rw [dist_eq_norm, sub_right_comm]
  exact (norm_sub_le _ _).trans <| (add_le_add (hx z) hS).trans_eq (add_halves η)

/-- **Clutching functions are homotopic to Laurent polynomials.** Let `A` and `D` be complex bundles
over a compact space `X`. Every isomorphism `φ` between their pullbacks to `X × S¹` is homotopic
through isomorphisms to a Laurent polynomial. If `φ` is already given by a Laurent polynomial over a
subset `Y` of `X`, then its coefficients over `Y` can be kept. -/
theorem exists_laurentHom_finiteRankAtlasHomotopic
    (φ : A.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ D.pullback ContinuousMap.fst)
    (a : ℤ →₀ (A ⟶ D)) {Y : Set X}
    (ha : ∀ y ∈ Y, ∀ z, φ.hom.fiberMap (y, z) = (laurentHom a).fiberMap (y, z)) :
    ∃ b : ℤ →₀ (A ⟶ D), (∀ k, ∀ y ∈ Y, (b k).fiberMap y = (a k).fiberMap y) ∧
      ∃ σ : A.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ D.pullback ContinuousMap.fst,
        σ.hom = laurentHom b ∧ φ.FiniteRankAtlasHomotopic σ := by
  -- Near a good enough approximation, the whole segment from `φ` consists of isomorphisms.
  obtain ⟨b, hb, h⟩ := exists_laurentHom_of_eventually φ.hom a ha
    (G := fun b x ↦ ∀ (z : Circle) (t : unitInterval),
      Function.Bijective ((lineMapHom φ.hom (laurentHom b)).fiberMap ((x, z), t))) fun x₀ ↦ by
    obtain ⟨η, hη, h⟩ := exists_eventually_isInvertible_chartMatrix_sub φ x₀
    refine ⟨η, hη, ?_⟩
    filter_upwards [h, eventually_mem_chartBaseSet A D x₀] with x hx hxU b hb z t
    let f : A ⟶ D := sliceHom z φ.hom -
      algebraMap ℂ C(X, ℂ) (algebraMap ℝ ℂ t) • sliceHom z (φ.hom - laurentHom b)
    have hf : (lineMapHom φ.hom (laurentHom b)).fiberMap ((x, z), t) = f.fiberMap x := by
      have hline (P Q : A.Fiber x →ₗ[ℂ] D.Fiber x) (c : ℂ) :
          AffineMap.lineMap P Q c = P - c • (P - Q) := by
        rw [AffineMap.lineMap_apply_module']; module
      refine (fiberMap_lineMapHom _ _ (x, z) t).trans <| (hline _ _ _).trans ?_
      simp only [f, map_sub, fiberMap_sub, fiberMap_smul, fiberMap_sliceHom]
      -- The fibres of the pullbacks over `(x, z)` are literally those of `A` and `D` over `x`.
      rfl
    have ht : ‖algebraMap ℝ ℂ t‖ ≤ 1 := by
      simpa [abs_of_nonneg t.property.1] using t.property.2
    rw [hf]
    refine (bijective_fiberMap_iff hxU.1 hxU.2 f).2 ?_
    rw [chartMatrix_sub, chartMatrix_smul]
    exact (hx z _ <| (norm_smul_le _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hb z)).bijective
  have := (isIso_iff_bijective (lineMapHom φ.hom (laurentHom b))).2 fun w ↦ h w.1.1 w.1.2 w.2
  have := (isIso_iff_bijective (laurentHom b)).2 fun w ↦
    fiberMap_lineMapHom_one φ.hom (laurentHom b) w ▸ h w.1 w.2 1
  exact ⟨b, hb, asIso (laurentHom b), rfl, asIso (lineMapHom φ.hom (laurentHom b)), fun w ↦
    ⟨fiberMap_lineMapHom_zero φ.hom _ w, fiberMap_lineMapHom_one φ.hom _ w⟩⟩

/-- **Homotopies between Laurent polynomials can be made Laurent.** Let `A` and `D` be complex
bundles over a compact space `X`, and let two Laurent polynomials with coefficients `a₀` and `a₁`
be isomorphisms that are homotopic through isomorphisms. Then they are the two ends of a single
Laurent polynomial over `X × [0, 1]` that is an isomorphism. Its coefficients are bundle maps over
`X × [0, 1]` that restrict to `a₀` and `a₁`, and only finitely many are nonzero, so the degrees are
bounded along the homotopy. -/
theorem exists_isIso_laurentHom_of_finiteRankAtlasHomotopic {a₀ a₁ : ℤ →₀ (A ⟶ D)}
    {σ₀ σ₁ : A.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ D.pullback ContinuousMap.fst}
    (h₀ : σ₀.hom = laurentHom a₀) (h₁ : σ₁.hom = laurentHom a₁)
    (h : σ₀.FiniteRankAtlasHomotopic σ₁) :
    ∃ b : ℤ →₀ (A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ⟶ D.pullback .fst),
      IsIso (laurentHom b) ∧ ∀ k x, (b k).fiberMap (x, 0) = (a₀ k).fiberMap x ∧
        (b k).fiberMap (x, 1) = (a₁ k).fiberMap x := by
  obtain ⟨σ, hσ⟩ := h
  let s : C((X × unitInterval) × Circle, (X × Circle) × unitInterval) :=
    ⟨fun w ↦ ((w.1.1, w.2), w.1.2), by fun_prop⟩
  let φ : (A.pullback (ContinuousMap.fst : C(X × unitInterval, X))).pullback
      (ContinuousMap.fst : C((X × unitInterval) × Circle, X × unitInterval)) ≅
        (D.pullback ContinuousMap.fst).pullback ContinuousMap.fst :=
    (pullbackFunctor ℂ s).mapIso σ
  have hφ (x t z) : φ.hom.fiberMap ((x, t), z) = σ.hom.fiberMap ((x, z), t) :=
    fiberMap_pullbackMap s σ.hom ((x, t), z)
  let a : ℤ →₀ (A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ⟶ D.pullback .fst) :=
    a₀.zipWith lineMapHom
      ((lineMapHom_self _).trans ((pullbackFunctor ℂ _).map_zero _ _)) a₁
  have ha₀ (k x) : (a k).fiberMap (x, 0) = (a₀ k).fiberMap x := fiberMap_lineMapHom_zero _ _ x
  have ha₁ (k x) : (a k).fiberMap (x, 1) = (a₁ k).fiberMap x := fiberMap_lineMapHom_one _ _ x
  -- Over `(x, t)` the family `laurentHom a` is that of coefficients agreeing with `a` at `t`.
  have hL {t : unitInterval} {c : ℤ →₀ (A ⟶ D)}
      (hc : ∀ k x, (a k).fiberMap (x, t) = (c k).fiberMap x) (x z) :
      (laurentHom a).fiberMap ((x, t), z) = (laurentHom c).fiberMap (x, z) :=
    (fiberMap_laurentHom_eq_sum (Finset.subset_union_left (s₂ := c.support)) (x, t) z).trans <|
      (Finset.sum_congr rfl fun k _ ↦ congrArg ((z : ℂ) ^ k • ·) (hc k x)).trans
        (fiberMap_laurentHom_eq_sum Finset.subset_union_right x z).symm
  obtain ⟨b, hb, σ', hσ', -⟩ := exists_laurentHom_finiteRankAtlasHomotopic φ a
    (Y := {w | w.2 = 0 ∨ w.2 = 1}) <| by
      rintro ⟨x, t⟩ (rfl | rfl) z
      · exact (hφ x 0 z).trans <| (hσ (x, z)).1.trans <| h₀ ▸ (hL ha₀ x z).symm
      · exact (hφ x 1 z).trans <| (hσ (x, z)).2.trans <| h₁ ▸ (hL ha₁ x z).symm
  exact ⟨b, hσ' ▸ inferInstance, fun k x ↦
    ⟨(hb k (x, 0) (.inl rfl)).trans (ha₀ k x), (hb k (x, 1) (.inr rfl)).trans (ha₁ k x)⟩⟩

end TauCeti.FiniteRankAtlas
