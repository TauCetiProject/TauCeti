/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.AveragedConstantTerm
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.OpenSubgroup.Compact
import TauCeti.MeasureTheory.Group.OpenSubgroup.Product
import TauCeti.MeasureTheory.Group.OpenSubgroup.Quotient
import TauCeti.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant
import TauCeti.MeasureTheory.Measure.Haar.SemidirectGraph
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.FiniteDimensional
import TauCeti.RepresentationTheory.Smooth.Induction.Admissible
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed
import TauCeti.Topology.Maps.IsClosedEmbedding

/-!
# The trace distribution of a smoothly induced representation

Let `G` be a second countable locally profinite group, `H` a closed subgroup and `K` a compact open
subgroup with `G = H K`, and let `σ` be a finite-dimensional smooth representation of `H` over
`𝕜 = ℝ` or `ℂ`. This file computes the trace distribution of the smooth induction `Ind_H^G σ` in
terms of the character of `σ`: for a test function `f` and Haar measures `μ`, `ν` and `κ` on `G`,
`H` and `K`,

`tr (Ind_H^G σ)(f, μ) = μ(K) / (κ(K) ν(H ∩ K)) ∫_H tr σ(h) ∫_K f(k⁻¹ h k) dκ(k) dν(h)`

(`TauCeti.SmoothRep.traceDistribution_indFunctor_obj`). The measure `ν` is a left Haar measure and
`H` need not be unimodular; the induction is not normalized, so no modulus character appears.

If `H = M N` for subgroups `M` and `N` such that `M` normalizes `N`, multiplication is a
homeomorphism `M × N ≃ₜ H` and `σ` is trivial on `N`, then `dm dn` is a left Haar measure on `H` and
the formula becomes

`tr (Ind_H^G σ)(f, μ) = c ∫_M tr σ(m) ∫_K ∫_N f(k⁻¹ m n k) dn dk dm`

(`TauCeti.SmoothRep.traceDistribution_indFunctor_obj_of_homeomorph`), so the trace only depends on
the averaged constant term `m ↦ ∫_K ∫_N f(k⁻¹ m n k) dn dk` of `f`
(`MeasureTheory.Measure.averagedConstantTerm`).

## The proof

Choose a compact open subgroup `K₀` of `K` such that `f` is invariant under `K₀` on both sides. On
the `K₀`-invariants of the induced representation, integration in the coordinates `g = h k`
(`MeasureTheory.map_mul_prod_eq_smul_of_isOpen`) writes the operator of `f` as a multiple of
`∑ S_y ∘ ev_y`, where `y` runs over representatives of `K / K₀`, `ev_y` is evaluation at `y`, and
`S_y v` is the function `x ↦ ∫_H f(x⁻¹ h y) σ(h) v dν(h)`. The trace is cyclic, so that of
`S_y ∘ ev_y` is the trace of `ev_y ∘ S_y = ∫_H f(y⁻¹ h y) σ(h) dν(h)` on the space of `σ`, and the
sum over `y` is an integral over `K`.

## Main results

* `TauCeti.SmoothRep.hasFiniteProjectiveInvariants_indFunctor_obj`: over a field, the smooth
  induction of an admissible representation from a closed subgroup with compact quotient has a trace
  distribution.
* `TauCeti.SmoothRep.traceDistribution_indFunctor_obj`: the trace distribution of `Ind_H^G σ`.
* `TauCeti.SmoothRep.traceDistribution_indFunctor_obj_of_homeomorph`: the same for `H = M N` and `σ`
  trivial on `N`.

## References

* G. van Dijk, *Computation of certain induced characters of `𝔭`-adic groups*, Math. Ann. 199
  (1972), 229–240.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §2.4 and §4.2.
-/

public section

noncomputable section

open MeasureTheory Measure Set Representation LocallyConstant TauCeti.HaarMeasureWithValues

open scoped ENNReal Pointwise

namespace TauCeti.SmoothRep

universe u v w

/-- Over a field, the smooth induction of an admissible representation from a closed subgroup with
compact quotient has finite projective invariants, so its trace distribution is defined. -/
theorem hasFiniteProjectiveInvariants_indFunctor_obj {A : Type u} [Field A] {G : Type v} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {H : Subgroup G} [CompactSpace (G ⧸ H)]
    (X : SmoothRep.{max v w} A H) [IsAdmissible X.obj.ρ] (hH : IsClosed (H : Set G)) :
    ((indFunctor.{u, v, w} A H).obj X).obj.ρ.HasFiniteProjectiveInvariants :=
  have := isAdmissible_indFunctor_obj X hH
  .of_isAdmissible

/-! ### The kernel of the operator of a test function -/

section Kernel

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {H : Subgroup G} (hH : IsClosed (H : Set G))

/-- The test function `h ↦ f(x⁻¹ h y)` on `H`. -/
private def slice (x y : G) : compactlySupported A G A →ₗ[A] compactlySupported A H A :=
  compactlySupported.restrict A A hH ∘ₗ compactlySupportedRep A G G A x ∘ₗ
    compactlySupportedRightRep A G A y

private theorem slice_apply (x y : G) (f : compactlySupported A G A) (h : H) :
    (slice hH x y f : LocallyConstant H A) h = (f : LocallyConstant G A) (x⁻¹ * h * y) := by
  refine (compactlySupported.restrict_apply hH _ h).trans ?_
  simp [compactlySupportedRep_apply_coe]

private theorem slice_mul_left (h : H) (x y : G) (f : compactlySupported A G A) :
    slice hH (h * x) y f = compactlySupportedRep A H H A h (slice hH x y f) := by
  ext
  simp [slice_apply, compactlySupportedRep_apply_coe, mul_assoc]

private theorem slice_mul_of_mem {K : Subgroup G} {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRep A G G A).comp K.subtype)) (x y : G) {k : G}
    (hk : k ∈ K) : slice hH (x * k) y f = slice hH x y f := by
  have h : compactlySupportedRep A G G A k f = f := hf ⟨k, hk⟩
  conv_rhs => rw [← h]
  ext
  simp [slice_apply, compactlySupportedRep_apply_coe, mul_assoc]

private theorem slice_right_mul_of_mem {K : Subgroup G} {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRightRep A G A).comp K.subtype)) (x y : G) {k : G}
    (hk : k ∈ K) : slice hH x (y * k) f = slice hH x y f := by
  have h : compactlySupportedRightRep A G A k f = f := hf ⟨k, hk⟩
  conv_rhs => rw [← h]
  ext
  simp [slice_apply, mul_assoc]

/-- Evaluation at `y` (`TauCeti.SmoothRep.indEval`), on the `K`-invariants of the induced
representation. -/
private def evalInvariants (X : SmoothRep.{max v w} A H) (K : OpenSubgroup G) (y : G) :
    invariants (((indFunctor A H).obj X).obj.ρ.comp (K : Subgroup G).subtype) →ₗ[A] X.obj :=
  indEval H X y ∘ₗ Submodule.subtype _

private theorem evalInvariants_apply (X : SmoothRep.{max v w} A H) (K : OpenSubgroup G) (y : G)
    (w : invariants (((indFunctor A H).obj X).obj.ρ.comp (K : Subgroup G).subtype)) :
    evalInvariants X K y w = w.val.val.val y :=
  indEval_apply X y w.val

private theorem evalInvariants_mul_of_mem (X : SmoothRep.{max v w} A H) (K : OpenSubgroup G) (y : G)
    {k : G} (hk : k ∈ K) : evalInvariants X K (y * k) = evalInvariants X K y :=
  LinearMap.ext fun w ↦ by
    rw [evalInvariants_apply, evalInvariants_apply, ← indFunctor_obj_ρ_apply_val_val X k w.val y]
    exact congr(($(w.property ⟨k, hk⟩)).val.val y)

variable [T2Space G] (X : SmoothRep.{max v w} A H) (ν : HaarMeasureWithValues A H)

/-- For a test function `f` invariant under left translation by `K` and a point `y`, the map which
sends `v` to the function `x ↦ ∫ f(x⁻¹ h y) σ(h) v dν(h)`, a `K`-invariant vector of the induced
representation. -/
private def spread (K : OpenSubgroup G) {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype)) (y : G) :
    X.obj →ₗ[A] invariants (((indFunctor A H).obj X).obj.ρ.comp (K : Subgroup G).subtype) where
  toFun v :=
    let φ : X.obj.ρ.coindV H.subtype := ⟨fun x ↦ integratedAction ν X.obj.ρ (slice hH x y f) v,
      fun h x ↦ by simp [slice_mul_left, integratedAction_compactlySupportedRep]⟩
    have hφ (k : G) (hk : k ∈ K) : X.obj.ρ.coind H.subtype k φ = φ := by
      ext x
      simp [φ, slice_mul_of_mem hH hf x y hk]
    ⟨⟨φ, mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, hφ⟩⟩, fun k ↦
      Subtype.ext (hφ k k.property)⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Evaluation at `x` after `spread` at `y` is the operator of the test function `f(x⁻¹ h y)`. This
is the definition of `spread`. -/
private theorem evalInvariants_comp_spread (K : OpenSubgroup G) {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype))
    (x y : G) : evalInvariants X K x ∘ₗ spread hH X ν K hf y =
      integratedAction ν X.obj.ρ (slice hH x y f) :=
  LinearMap.ext fun v ↦ evalInvariants_apply X K x (spread hH X ν K hf y v)

/-- `evalInvariants_comp_spread` on a vector. -/
private theorem evalInvariants_spread (K : OpenSubgroup G) {f : compactlySupported A G A}
    (hf : f ∈ invariants ((compactlySupportedRep A G G A).comp (K : Subgroup G).subtype))
    (x y : G) (v : X.obj) : evalInvariants X K x (spread hH X ν K hf y v) =
      integratedAction ν X.obj.ρ (slice hH x y f) v :=
  LinearMap.congr_fun (evalInvariants_comp_spread hH X ν K hf x y) v

end Kernel

/-! ### The trace in the coordinates `G = H K` -/

section Trace

variable {𝕜 : Type u} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H K : Subgroup G} [CompactSpace K]

/-- The function `(k, h) ↦ f(k⁻¹ g h k) θ(h)` on `K × H` is integrable, since it is continuous with
compact support. -/
private theorem integrable_conj_mul (hH : IsClosed (H : Set G)) (g : G) (ν : Measure H)
    [IsFiniteMeasureOnCompacts ν] (κ : Measure K) [IsFiniteMeasureOnCompacts κ]
    (f : compactlySupported 𝕜 G 𝕜) {θ : H → 𝕜} (hθ : Continuous θ) :
    Integrable (fun p : K × H ↦ (f : LocallyConstant G 𝕜) ((p.1 : G)⁻¹ * (g * p.2) * p.1) * θ p.2)
      (κ.prod ν) := by
  have hf := (f : LocallyConstant G 𝕜).continuous
  have hS : IsCompact ((fun p : G × G ↦ g⁻¹ * (p.1 * p.2 * p.1⁻¹)) ''
      ((K : Set G) ×ˢ tsupport (f : LocallyConstant G 𝕜))) :=
    ((isCompact_iff_compactSpace.2 ‹_›).prod (mem_compactlySupported.1 f.property)).image
      (by fun_prop)
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) <|
    .intro (isCompact_univ.prod (hH.isClosedEmbedding_subtypeVal.isCompact_preimage hS)) ?_
  rintro ⟨k, h⟩ hkh
  have : (f : LocallyConstant G 𝕜) ((k : G)⁻¹ * (g * h) * k) = 0 := by
    by_contra hne
    exact hkh ⟨mem_univ _, ⟨k, (k : G)⁻¹ * (g * h) * k⟩, ⟨k.property, subset_tsupport _ hne⟩, by
      simp [mul_assoc]⟩
  simp [this]

variable [T2Space G] (X : SmoothRep.{max v w} 𝕜 H)

/-- The operator of `f` in the coordinates `g = h k`: up to a constant, the value at `x` of the
image of `w` is the integral over `k` of `∫ f(x⁻¹ h k) σ(h) w(k) dν(h)`. The identity is tested
against a linear form `L`. -/
private theorem smul_apply_integratedAction_eq_integral (hH : IsClosed (H : Set G))
    (hK : IsOpen (K : Set G)) (hHK : (H : Set G) * (K : Set G) = univ) (μ : Measure G)
    [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] (κ : Measure K) [κ.IsHaarMeasure]
    (f : compactlySupported 𝕜 G 𝕜) (w : ((indFunctor 𝕜 H).obj X).obj) (x : G) (L : X.obj →ₗ[𝕜] 𝕜) :
    (κ.real univ / μ.real K * ν.real (K.subgroupOf H)) •
      L ((integratedAction (ofMeasureRCLike 𝕜 μ) ((indFunctor 𝕜 H).obj X).obj.ρ f w).val.val x) =
    ∫ k : K, L (integratedAction (ofMeasureRCLike 𝕜 ν) X.obj.ρ (slice hH x k f)
      (w.val.val k)) ∂κ := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have : LocallyCompactSpace G :=
    hKc.locallyCompactSpace_of_mem_nhds_of_group (hK.mem_nhds K.one_mem)
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  let ρ := ((indFunctor 𝕜 H).obj X).obj.ρ
  let φ : ((indFunctor 𝕜 H).obj X).obj →ₗ[𝕜] 𝕜 := L ∘ₗ indEval H X x
  have hφ (g : G) : φ (ρ g w) = L (w.val.val (x * g)) := by
    rw [LinearMap.comp_apply, indEval_apply, indFunctor_obj_ρ_apply_val_val]
  -- The integrand after the translation `g ↦ x⁻¹ g`, a test function up to translation.
  let F (g : G) : 𝕜 := (f : LocallyConstant G 𝕜) (x⁻¹ * g) • L (w.val.val g)
  have hF : Integrable F μ := by
    have h : F = fun g ↦ ((compactlySupported.map φ (ρ.orbitIntegrand f w) :
        compactlySupported 𝕜 G 𝕜) : LocallyConstant G 𝕜) (x⁻¹ * g) := by
      ext g
      simp [F, hφ, -map_mul]
    rw [h]
    exact (compactlySupported.integrable μ _).comp_mul_left x⁻¹
  have hm := map_mul_prod_eq_smul_of_isOpen hK hHK μ ν κ
  set c := κ univ / μ K * ν (K.subgroupOf H) with hc
  have hc₁ : c ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.div_ne_top (measure_ne_top _ _) (hK.measure_pos μ ⟨1, K.one_mem⟩).ne')
    (hH.isClosedEmbedding_subtypeVal.isCompact_preimage hKc).measure_lt_top.ne
  have hmul : Measurable fun p : H × K ↦ (p.1 * p.2 : G) := by fun_prop
  have hFm : AEStronglyMeasurable F ((ν.prod κ).map fun p : H × K ↦ (p.1 * p.2 : G)) :=
    hm ▸ hF.1.smul_measure c
  have hFi : Integrable (fun p : H × K ↦ F (p.1 * p.2)) (ν.prod κ) :=
    (integrable_map_measure hFm hmul.aemeasurable).1 (hm ▸ hF.smul_measure hc₁)
  calc _ = c.toReal • ∫ g, F g ∂μ := by
        rw [hc, ENNReal.toReal_mul, ENNReal.toReal_div, ← integral_mul_left_eq_self F x]
        refine congrArg ((κ.real univ / μ.real K * ν.real (K.subgroupOf H)) • ·)
          ((congrArg L (indEval_apply X x _)).symm.trans
            ((map_integratedAction_ofMeasureRCLike μ ρ φ f w).trans ?_))
        simp [F, hφ]
    _ = ∫ p : H × K, F (p.1 * p.2) ∂(ν.prod κ) := by
        rw [← integral_smul_measure, ← hm, integral_map hmul.aemeasurable hFm]
    _ = ∫ k : K, ∫ h : H, F (h * k) ∂ν ∂κ := integral_prod_symm _ hFi
    _ = _ := by
        refine integral_congr_ae (.of_forall fun k ↦ .trans ?_
          (map_integratedAction_ofMeasureRCLike ν X.obj.ρ L _ _).symm)
        refine integral_congr_ae (.of_forall fun h ↦ ?_)
        have := mem_coindV.1 w.val.property h k
        rw [Subgroup.subtype_apply] at this
        simp [F, slice_apply, mul_assoc, this]

/-- The operator of a test function `f` right invariant under `K₀`, on a right `K₀`-invariant vector
`w` of the induced representation: up to a constant, the value at `x` is the sum over `y ∈ K / K₀`
of `∫ f(x⁻¹ h y) σ(h) w(y) dν(h)`. -/
private theorem smul_integratedAction_eq_sum (hH : IsClosed (H : Set G))
    (hK : IsOpen (K : Set G)) (hHK : (H : Set G) * (K : Set G) = univ) (μ : Measure G)
    [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] (κ : Measure K) [κ.IsHaarMeasure]
    {f : compactlySupported 𝕜 G 𝕜} {K₀ : OpenSubgroup G}
    (hf : f ∈ invariants ((compactlySupportedRightRep 𝕜 G 𝕜).comp (K₀ : Subgroup G).subtype))
    [Fintype (K ⧸ (K₀ : Subgroup G).subgroupOf K)] {w : ((indFunctor 𝕜 H).obj X).obj}
    (hw : ∀ y, ∀ k ∈ K₀, w.val.val (y * k) = w.val.val y) (x : G) :
    ((κ.real univ / μ.real K * ν.real (K.subgroupOf H) : ℝ) : 𝕜) •
      (integratedAction (ofMeasureRCLike 𝕜 μ) ((indFunctor 𝕜 H).obj X).obj.ρ f w).val.val x =
    (κ.real ((K₀ : Subgroup G).subgroupOf K) : 𝕜) • ∑ q : K ⧸ (K₀ : Subgroup G).subgroupOf K,
      integratedAction (ofMeasureRCLike 𝕜 ν) X.obj.ρ (slice hH x (q.out : K) f)
        (w.val.val (q.out : K)) := by
  -- Test both sides against the linear forms on the space of `σ`.
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff 𝕜]
  intro L
  rw [map_sub, sub_eq_zero, map_smul, map_smul, smul_eq_mul, ← RCLike.real_smul_eq_coe_mul,
    smul_apply_integratedAction_eq_integral X hH hK hHK μ ν κ f w x L, smul_eq_mul,
    _root_.map_sum]
  rw [integral_eq_measureReal_smul_tsum_quotientGroup_of_isOpen
    (J := (K₀ : Subgroup G).subgroupOf K) (K₀.isOpen.preimage continuous_subtypeVal)
    fun y k hk ↦ ?_, tsum_fintype, RCLike.real_smul_eq_coe_mul]
  have hk : (k : G) ∈ K₀ := Subgroup.mem_subgroupOf.1 hk
  rw [Subgroup.coe_mul, slice_right_mul_of_mem hH hf x (y : G) hk, hw _ _ hk]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [T2Space G] in
/-- The constant relating the Haar measures in the coordinates `G = H K` is not zero. -/
private theorem measureReal_div_mul_ne_zero (hH : IsClosed (H : Set G)) (hK : IsOpen (K : Set G))
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] (κ : Measure K)
    [κ.IsHaarMeasure] : κ.real univ / μ.real K * ν.real (K.subgroupOf H) ≠ 0 :=
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  mul_ne_zero (div_ne_zero (ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)).ne'
    (OpenSubgroup.measureReal_ne_zero ⟨K, hK⟩ hKc μ))
    (Subgroup.measureReal_subgroupOf_ne_zero hK hKc hH ν)

/-- The operator of a test function `f` invariant under `K₀` on both sides, on the `K₀`-invariants
of the induced representation: it is the sum over `y ∈ K / K₀` of a multiple of evaluation at `y`
followed by `spread` at `y`. The factor is on the side of `σ`, since instance search for the scalar
action on endomorphisms of these invariants is slow. -/
private theorem integratedActionInvariants_eq_sum (hH : IsClosed (H : Set G))
    (hK : IsOpen (K : Set G)) (hHK : (H : Set G) * (K : Set G) = univ) (μ : Measure G)
    [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] (κ : Measure K) [κ.IsHaarMeasure]
    {f : compactlySupported 𝕜 G 𝕜} {K₀ : OpenSubgroup G}
    (hf₁ : f ∈ invariants ((compactlySupportedRep 𝕜 G G 𝕜).comp (K₀ : Subgroup G).subtype))
    (hf₂ : f ∈ invariants ((compactlySupportedRightRep 𝕜 G 𝕜).comp (K₀ : Subgroup G).subtype))
    [Fintype (K ⧸ (K₀ : Subgroup G).subgroupOf K)] :
    ((indFunctor 𝕜 H).obj X).obj.ρ.integratedActionInvariants K₀ ⟨f, hf₁⟩ (ofMeasureRCLike 𝕜 μ) =
      ∑ q : K ⧸ (K₀ : Subgroup G).subgroupOf K,
        spread hH X (ofMeasureRCLike 𝕜 ν) K₀ hf₁ (q.out : K) ∘ₗ
          ((((κ.real univ / μ.real K * ν.real (K.subgroupOf H) : ℝ) : 𝕜)⁻¹ *
            (κ.real ((K₀ : Subgroup G).subgroupOf K) : 𝕜)) • evalInvariants X K₀ (q.out : K)) := by
  refine LinearMap.ext fun w ↦ Subtype.ext (indFunctor_obj_ext fun x ↦ ?_)
  have h := smul_integratedAction_eq_sum X hH hK hHK μ ν κ hf₂ (w := w.val) (fun y k hk ↦ by
    rw [← evalInvariants_apply, evalInvariants_mul_of_mem X K₀ y hk, evalInvariants_apply]) x
  rw [← eq_inv_smul_iff₀ (RCLike.ofReal_ne_zero.2 (measureReal_div_mul_ne_zero hH hK μ ν κ))] at h
  rw [← evalInvariants_apply, ← evalInvariants_apply, LinearMap.sum_apply, _root_.map_sum,
    evalInvariants_apply, coe_integratedActionInvariants_apply, h, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [LinearMap.comp_apply, evalInvariants_spread, LinearMap.smul_apply, map_smul,
    evalInvariants_apply]

variable [FiniteDimensional 𝕜 X.obj]
  [((indFunctor 𝕜 H).obj X).obj.ρ.HasFiniteProjectiveInvariants]

/-- The trace distribution of the induced representation as an integral over `K` of traces on the
space of `σ`. -/
private theorem mul_traceDistribution_indFunctor_obj (hG : HasCofinalUnitProOrder 𝕜 G)
    (hH : IsClosed (H : Set G)) (hK : IsOpen (K : Set G))
    (hHK : (H : Set G) * (K : Set G) = univ) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H)
    [ν.IsHaarMeasure] (κ : Measure K) [κ.IsHaarMeasure] (f : compactlySupported 𝕜 G 𝕜) :
    ((κ.real univ / μ.real K * ν.real (K.subgroupOf H) : ℝ) : 𝕜) *
      ((indFunctor 𝕜 H).obj X).obj.ρ.traceDistribution hG f (ofMeasureRCLike 𝕜 μ) =
    ∫ k : K, LinearMap.trace 𝕜 X.obj
      (integratedAction (ofMeasureRCLike 𝕜 ν) X.obj.ρ (slice hH k k f)) ∂κ := by
  -- A compact open subgroup `K₀ ≤ K` under which `f` is invariant on both sides.
  obtain ⟨K₁, -, -, -, hf₁⟩ :=
    (compactlySupportedRep 𝕜 G G 𝕜).exists_le_mem_invariants hG ⟨K, hK⟩ f
  obtain ⟨K₀, hK₀, hu₀, hK₀₁, hf₂⟩ :=
    (compactlySupportedRightRep 𝕜 G 𝕜).exists_le_mem_invariants hG K₁ f
  replace hf₁ : f ∈ invariants ((compactlySupportedRep 𝕜 G G 𝕜).comp (K₀ : Subgroup G).subtype) :=
    invariants_comp_subtype_antitone hK₀₁ hf₁
  have hJ : IsOpen ((K₀ : Subgroup G).subgroupOf K : Set K) :=
    K₀.isOpen.preimage continuous_subtypeVal
  have := Subgroup.quotient_finite_of_isOpen _ hJ
  have := Fintype.ofFinite (K ⧸ (K₀ : Subgroup G).subgroupOf K)
  obtain ⟨_, _, htr⟩ := ((indFunctor 𝕜 H).obj X).obj.ρ
    |>.traceDistribution_eq_projectiveTrace_of_isCompact hG hK₀ hu₀ hf₁ (ofMeasureRCLike 𝕜 μ)
  rw [htr, integral_eq_measureReal_smul_tsum_quotientGroup_of_isOpen hJ fun y k hk ↦ ?_,
    tsum_fintype, RCLike.real_smul_eq_coe_mul]
  · -- The trace is cyclic.
    have h := (congrArg (LinearMap.projectiveTrace 𝕜 _)
      (integratedActionInvariants_eq_sum X hH hK hHK μ ν κ hf₁ hf₂)).trans (_root_.map_sum _ _ _)
    refine (congrArg (_ * ·) h).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [LinearMap.projectiveTrace_cyclic, LinearMap.smul_comp, evalInvariants_comp_spread, map_smul,
      LinearMap.projectiveTrace_eq_trace, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel_left₀ <| RCLike.ofReal_ne_zero.2 <| measureReal_div_mul_ne_zero hH hK μ ν κ]
  · have hk : (k : G) ∈ K₀ := Subgroup.mem_subgroupOf.1 hk
    rw [Subgroup.coe_mul, slice_right_mul_of_mem hH hf₂ _ (y : G) hk,
      slice_mul_of_mem hH hf₁ (y : G) y hk]

/-- **The trace distribution of a smoothly induced representation.** Let `G` be second countable,
`H` a closed subgroup of `G` and `K` a compact open subgroup with `G = H K`, and let `σ` be a
finite-dimensional smooth representation of `H`. For a test function `f` and Haar measures `μ`, `ν`
and `κ` on `G`, `H` and `K`, the trace of `f` on `Ind_H^G σ` is

`μ(K) / (κ(K) ν(H ∩ K)) ∫_H tr σ(h) ∫_K f(k⁻¹ h k) dκ(k) dν(h)`.

Here `ν` is a left Haar measure and the induction is not normalized. -/
theorem traceDistribution_indFunctor_obj (hG : HasCofinalUnitProOrder 𝕜 G)
    (hH : IsClosed (H : Set G)) (hK : IsOpen (K : Set G))
    (hHK : (H : Set G) * (K : Set G) = univ) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H)
    [ν.IsHaarMeasure] (κ : Measure K) [κ.IsHaarMeasure] (f : compactlySupported 𝕜 G 𝕜) :
    ((indFunctor 𝕜 H).obj X).obj.ρ.traceDistribution hG f (ofMeasureRCLike 𝕜 μ) =
      ((μ.real K / (κ.real univ * ν.real (K.subgroupOf H)) : ℝ) : 𝕜) *
        ∫ h : H, X.obj.ρ.character h *
          ∫ k : K, (f : LocallyConstant G 𝕜) ((k : G)⁻¹ * h * k) ∂κ ∂ν := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have : LocallyCompactSpace H :=
    have := hKc.locallyCompactSpace_of_mem_nhds_of_group (hK.mem_nhds K.one_mem)
    hH.locallyCompactSpace
  -- The outer integral may be taken over `K`.
  have hswap : ∫ h : H, X.obj.ρ.character h *
        ∫ k : K, (f : LocallyConstant G 𝕜) ((k : G)⁻¹ * h * k) ∂κ ∂ν =
      ∫ k : K, ∫ h : H, (f : LocallyConstant G 𝕜) ((k : G)⁻¹ * h * k) * X.obj.ρ.character h
        ∂ν ∂κ := by
    have := integrable_conj_mul hH 1 ν κ f (θ := X.obj.ρ.character)
      X.obj.ρ.isLocallyConstant_character.continuous
    simp only [one_mul] at this
    rw [integral_integral_swap this]
    simp_rw [mul_comm _ (X.obj.ρ.character _), integral_const_mul]
  have h := mul_traceDistribution_indFunctor_obj X hG hH hK hHK μ ν κ f
  simp_rw [trace_integratedAction_ofMeasureRCLike, slice_apply] at h
  rw [hswap, ← h, ← mul_assoc, ← RCLike.ofReal_mul,
    ← inv_div, mul_div_right_comm, inv_mul_cancel₀ (measureReal_div_mul_ne_zero hH hK μ ν κ),
    RCLike.ofReal_one, one_mul]

/-- **The trace distribution of a parabolically induced representation.** In
`TauCeti.SmoothRep.traceDistribution_indFunctor_obj`, with `G` second countable, let `M` and `N` be
subgroups such that `M` normalizes `N` and multiplication is a homeomorphism `e : M × N ≃ₜ H`, let
`σ` be trivial on `N`, and suppose that `m n ∈ K` implies `m ∈ K`. For Haar measures on `M` and `N`,
the trace of `f` on `Ind_H^G σ` is

`μ(K) / (κ(K) μ_M(M ∩ K) μ_N(N ∩ K)) ∫_M tr σ(m) ∫_K ∫_N f(k⁻¹ m n k) dn dk dm`,

an integral of the averaged constant term `MeasureTheory.Measure.averagedConstantTerm` of `f`. -/
theorem traceDistribution_indFunctor_obj_of_homeomorph {M N : Subgroup G}
    (hG : HasCofinalUnitProOrder 𝕜 G) (hH : IsClosed (H : Set G))
    (hMN : M ≤ Subgroup.normalizer (N : Set G)) (e : M × N ≃ₜ H)
    (he : ∀ p, (e p : G) = p.1 * p.2) (hσ : ∀ n, X.obj.ρ (e (1, n)) = 1)
    (hK : IsOpen (K : Set G)) (hHK : (H : Set G) * (K : Set G) = univ)
    (hKM : ∀ (m : M) (n : N), (m * n : G) ∈ K → (m : G) ∈ K) (μ : Measure G) [μ.IsHaarMeasure]
    (μM : Measure M) [μM.IsHaarMeasure] (μN : Measure N) [μN.IsHaarMeasure] (κ : Measure K)
    [κ.IsHaarMeasure] (f : compactlySupported 𝕜 G 𝕜) :
    ((indFunctor 𝕜 H).obj X).obj.ρ.traceDistribution hG f (ofMeasureRCLike 𝕜 μ) =
      ((μ.real K / (κ.real univ * (μM.real (K.subgroupOf M) * μN.real (K.subgroupOf N))) : ℝ) : 𝕜) *
        ∫ m : M, X.obj.ρ.character (e (m, 1)) *
          μN.averagedConstantTerm κ (f : LocallyConstant G 𝕜) m ∂μM := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have := hKc.locallyCompactSpace_of_mem_nhds_of_group (hK.mem_nhds K.one_mem)
  have : LocallyCompactSpace (M × N) :=
    have := hH.locallyCompactSpace
    e.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace M := (isClosedEmbedding_prodMkLeft (1 : N)).locallyCompactSpace
  have hN := isClosedEmbedding_prodMkRight (Y := N) (1 : M)
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have hN : IsClosed (N : Set G) := by
    have h := (hH.isClosedEmbedding_subtypeVal.comp (e.isClosedEmbedding.comp hN)).isClosed_range
    convert h
    ext g
    simp [he]
  have := isHaarMeasure_map_of_coe_eq_mul hMN e he μM μN
  have hσ' (m : M) (n : N) : X.obj.ρ.character (e (m, n)) = X.obj.ρ.character (e (m, 1)) := by
    have : e (m, n) = e (m, 1) * e (1, n) := Subtype.ext (by simp [he])
    rw [this, character, map_mul, hσ, mul_one, character]
  rw [traceDistribution_indFunctor_obj X hG hH hK hHK μ ((μM.prod μN).map e) κ f,
    ← e.toMeasurableEquiv_coe, measureReal_def _ (K.subgroupOf H : Set H),
    map_prod_apply_subgroupOf e.toMeasurableEquiv he hKM μM μN, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, e.toMeasurableEquiv_coe,
    e.isClosedEmbedding.measurableEmbedding.integral_map]
  congr 1
  -- Fubini on `M × N`, and then on `K × N` for fixed `m`.
  have hint := (integrable_conj_mul hH 1 ((μM.prod μN).map e) κ f (θ := X.obj.ρ.character)
    X.obj.ρ.isLocallyConstant_character.continuous)
      |>.integral_prod_right
  simp only [one_mul, integral_mul_const] at hint
  rw [e.isClosedEmbedding.measurableEmbedding.integrable_map_iff, Function.comp_def] at hint
  simp_rw [mul_comm (X.obj.ρ.character _)]
  rw [integral_prod _ hint]
  refine integral_congr_ae (.of_forall fun m ↦ ?_)
  simp only [hσ', he, integral_mul_const, Measure.averagedConstantTerm_def]
  congr 1
  have := integrable_conj_mul hN m μN κ f (θ := 1) continuous_const
  simp only [Pi.one_apply, mul_one] at this
  exact integral_integral_swap (f := fun n k ↦ _) this.swap

end Trace

end TauCeti.SmoothRep
