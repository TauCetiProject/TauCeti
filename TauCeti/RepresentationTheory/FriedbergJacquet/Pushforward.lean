/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RepresentationTheory.FriedbergJacquet.LocalSection
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The orbital pushforward along the contraction

Let `F` be a complete nontrivially normed field and `K` a complete normed field, finite-dimensional
over `F`, with an involution `σ` fixing `F`; for instance `E/F` a quadratic extension of
nonarchimedean local fields. Let `(W₁, h₁)` and `(W₂, h₂)` be finite-dimensional signed hermitian
spaces over `K` carrying norms, and let `μ` be a measure on the unitary group `U(W₂)`, for instance
a Haar measure for the topology of `U(W₂)` as a subgroup of `GL(W₂)`. On the invertible maps, the
contraction `r₁(X) = -X X^τ` is a torsor under the right action `X ↦ X u` of `U(W₂)`
(`TauCeti.FriedbergJacquet.leftContractionFiberEquiv`), so a function `f` on `Hom(W₂, W₁)` can be
integrated over the fibres of `r₁`. This file defines that fibre integral, the **orbital
pushforward**

  `r_! f (y) = ∫_{U(W₂)} f (X u) du`  for `y = r₁(X)` with `X` invertible,

extended by zero at every `y` outside the image `Ω(W₁, W₂)` of the invertible maps
(`TauCeti.FriedbergJacquet.leftContractionPushforward`). It is the function through which relative
orbital integrals on `Hom(W₂, W₁)` are compared with ordinary orbital integrals on the self-adjoint
endomorphisms of `W₁`.

* **Independence of the lift.** For a left-invariant measure `μ`, the value at `r₁(X)` is
  `∫ f (X u) dμ(u)` for *every* invertible lift `X`
  (`TauCeti.FriedbergJacquet.leftContractionPushforward_continuousLeftContraction`): two lifts
  differ by right multiplication by an element of `U(W₂)`.
* **Linearity.** `r_!` commutes with scalar multiplication, and with sums of functions that are
  integrable on every fibre (`TauCeti.FriedbergJacquet.leftContractionPushforward_smul`,
  `TauCeti.FriedbergJacquet.leftContractionPushforward_add`).
* **Support.** The support of `r_! f` lies in the image under `r₁` of the invertible part of the
  support of `f` (`TauCeti.FriedbergJacquet.support_leftContractionPushforward_subset`). So if `f`
  has compact support, so does `r_! f`, with topological support inside `r₁(tsupport f)`
  (`TauCeti.FriedbergJacquet.tsupport_leftContractionPushforward_subset`); if moreover `f` is
  supported in the invertible maps, `r_! f` is supported in the invertible endomorphisms.
* **Local constancy.** Away from characteristic `2`, for a left-invariant `μ` and a compactly
  supported locally constant `f`, the restriction of `r_! f` to the invertible self-adjoint
  endomorphisms is locally constant
  (`TauCeti.FriedbergJacquet.isLocallyConstant_leftContractionPushforward`). Here `f` need not be
  supported in the invertible maps.

Local constancy at a point `r₁(X₀)` of `Ω(W₁, W₂)` comes from a local analytic section `s` of `r₁`
through `X₀` (`TauCeti.FriedbergJacquet.exists_analyticOnNhd_section_continuousLeftContraction`):
near `r₁(X₀)`, `r_! f (y) = ∫ f (s(y) u) du`, and `s(y) u = A (X₀ u)` with `A = s(y) X₀⁻¹` close to
the identity. A compactly supported locally constant function is invariant under composition with
every `A` close to the identity, uniformly in the point, so the integrand does not change. At an
invertible self-adjoint point outside `Ω(W₁, W₂)`, `r_! f` vanishes nearby, since
`Ω(W₁, W₂)` is open and closed among the invertible self-adjoint endomorphisms
(`TauCeti.FriedbergJacquet.isClopen_image_continuousLeftContraction`).

For general compactly supported `f`, the support of `r_! f` need not be compact inside the
invertible endomorphisms. For example, for the standard rank-one hermitian forms over an
unramified quadratic extension `E/F` of nonarchimedean local fields, with `U(1)` of volume one,
`r₁(z) = -N(z)` and the pushforward of `f = 1_{O_E}` is the indicator of the `t ∈ F^×` such that
`-t` has even nonnegative valuation, whose support accumulates at `0`; the pushforward of
`1_{O_E^×}` is `1_{O_F^×}`.

## Main definitions

* `TauCeti.FriedbergJacquet.leftContractionPushforward`: the orbital pushforward `r_! f`.

## References

* S. Leslie, *The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods*,
  Ann. of Math. 201 (2025), 551–645, arXiv:1911.07907, §2.1, equation (2.4) and the discussion
  after it.
* S. Leslie, *Endoscopy for unitary symmetric spaces*, arXiv:1910.09685, §3.2 and Appendix A
  (Proposition A.3).
-/

public section

open Module MeasureTheory Topology

namespace TauCeti.FriedbergJacquet

variable {F K V₁ V₂ E : Type*} [NontriviallyNormedField F] [CompleteSpace F]
  [NontriviallyNormedField K] [CompleteSpace K] [NormedAlgebra F K] [FiniteDimensional F K]
  [NormedAddCommGroup V₁] [NormedSpace K V₁] [NormedAddCommGroup V₂] [NormedSpace K V₂]
  [FiniteDimensional K V₁] [FiniteDimensional K V₂]
  {σ : K →+* K} {ε : ℤˣ} (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)

/-- The contraction is invariant under the right action of `U(W₂)`: `r₁(X u) = r₁(X)`. -/
@[simp]
theorem continuousLeftContraction_comp_isometryGroup (X : V₂ →L[K] V₁)
    (u : H₂.form.isometryGroup) :
    continuousLeftContraction H₁ H₂
        (X.comp ((u : V₂ ≃ₗ[K] V₂).toContinuousLinearEquiv : V₂ →L[K] V₂)) =
      continuousLeftContraction H₁ H₂ X :=
  ContinuousLinearMap.coe_injective <| by
    rw [coe_continuousLeftContraction, coe_continuousLeftContraction,
      ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, leftContraction_comp_isometryGroup]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace H₂.form.isometryGroup] (μ : Measure H₂.form.isometryGroup)

open Classical in
/-- The **orbital pushforward** `r_! f` of a function `f` on `Hom(W₂, W₁)` along the contraction
`r₁(X) = -X X^τ`, for a measure `μ` on the unitary group `U(W₂)`: at a point `y = r₁(X)` of the
image `Ω(W₁, W₂)` of the invertible maps, it is the integral `∫ f (X u) dμ(u)` over the fibre of
`r₁` through a chosen invertible lift `X`, and it is `0` outside `Ω(W₁, W₂)`. For a left-invariant
measure the value does not depend on the lift
(`TauCeti.FriedbergJacquet.leftContractionPushforward_continuousLeftContraction`). -/
noncomputable def leftContractionPushforward (f : (V₂ →L[K] V₁) → E) (y : V₁ →L[K] V₁) : E :=
  if h : ∃ X : V₂ →L[K] V₁, Function.Bijective X ∧ continuousLeftContraction H₁ H₂ X = y then
    ∫ u, f (h.choose.comp ((u : V₂ ≃ₗ[K] V₂).toContinuousLinearEquiv : V₂ →L[K] V₂)) ∂μ
  else 0

/-- The orbital pushforward vanishes outside the image `Ω(W₁, W₂)` of the invertible maps under
the contraction. -/
theorem leftContractionPushforward_of_notMem {f : (V₂ →L[K] V₁) → E} {y : V₁ →L[K] V₁}
    (hy : y ∉ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}) :
    leftContractionPushforward H₁ H₂ μ f y = 0 :=
  dite_eq_right fun ⟨X, hX, hXy⟩ ↦ hy ⟨X, hX, hXy⟩

/-- **Independence of the lift.** For a left-invariant measure `μ` on `U(W₂)`, the orbital
pushforward at the contraction `r₁(X)` of an invertible map `X` is the integral of `f` over the
fibre `X U(W₂)`, for every such lift `X`: `r_! f (r₁(X)) = ∫ f (X u) dμ(u)`. -/
theorem leftContractionPushforward_continuousLeftContraction [MeasurableMul H₂.form.isometryGroup]
    [μ.IsMulLeftInvariant] (f : (V₂ →L[K] V₁) → E) {X : V₂ →L[K] V₁}
    (hX : Function.Bijective X) :
    leftContractionPushforward H₁ H₂ μ f (continuousLeftContraction H₁ H₂ X) =
      ∫ u, f (X.comp ((u : V₂ ≃ₗ[K] V₂).toContinuousLinearEquiv : V₂ →L[K] V₂)) ∂μ := by
  have h : ∃ Y : V₂ →L[K] V₁, Function.Bijective Y ∧
      continuousLeftContraction H₁ H₂ Y = continuousLeftContraction H₁ H₂ X := ⟨X, hX, rfl⟩
  rw [leftContractionPushforward, dite_eq_left h]
  obtain ⟨hY, hYX⟩ := h.choose_spec
  set Y := h.choose
  set eX := LinearEquiv.ofBijective (X : V₂ →ₗ[K] V₁) hX
  set eY := LinearEquiv.ofBijective (Y : V₂ →ₗ[K] V₁) hY
  have hcoe (Z : V₂ →L[K] V₁) (hZ : Function.Bijective Z) :
      ((LinearEquiv.ofBijective (Z : V₂ →ₗ[K] V₁) hZ : V₂ ≃ₗ[K] V₁) : V₂ →ₗ[K] V₁) = Z := by
    ext
    simp
  -- the two lifts differ by the element `u₀ = X⁻¹ Y` of `U(W₂)`
  have hu₀ : eY.trans eX.symm ∈ H₂.form.isometryGroup :=
    (leftContraction_eq_leftContraction_iff H₁ H₂ eX eY).1 <| by
      rw [hcoe, hcoe, ← coe_continuousLeftContraction, ← coe_continuousLeftContraction, hYX]
  conv_rhs => rw [← integral_mul_left_eq_self _ ⟨_, hu₀⟩]
  congr 1 with u
  congr 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearEquiv.coe_toContinuousLinearEquiv', Subgroup.coe_mul, mul_apply_eq_comp,
    LinearEquiv.trans_apply]
  rw [← ContinuousLinearMap.coe_coe X, LinearEquiv.apply_ofBijective_symm_apply]
  simp only [eY, LinearEquiv.ofBijective_apply, ContinuousLinearMap.coe_coe]

@[simp]
theorem leftContractionPushforward_zero :
    leftContractionPushforward H₁ H₂ μ (0 : (V₂ →L[K] V₁) → E) = 0 := by
  ext y
  simp [leftContractionPushforward]

/-- The orbital pushforward commutes with scalar multiplication. -/
theorem leftContractionPushforward_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : (V₂ →L[K] V₁) → E) :
    leftContractionPushforward H₁ H₂ μ (c • f) = c • leftContractionPushforward H₁ H₂ μ f := by
  ext y
  simp only [leftContractionPushforward, Pi.smul_apply]
  split_ifs
  · exact integral_smul c _
  · exact (smul_zero c).symm

/-- The orbital pushforward commutes with negation. -/
theorem leftContractionPushforward_neg (f : (V₂ →L[K] V₁) → E) :
    leftContractionPushforward H₁ H₂ μ (-f) = -leftContractionPushforward H₁ H₂ μ f := by
  simpa using leftContractionPushforward_smul H₁ H₂ μ (-1 : ℝ) f

/-- The orbital pushforward is additive on functions that are integrable over every fibre of the
contraction through an invertible map. -/
theorem leftContractionPushforward_add {f g : (V₂ →L[K] V₁) → E}
    (hf : ∀ X : V₂ →L[K] V₁, Function.Bijective X →
      Integrable (fun u : H₂.form.isometryGroup ↦
        f (X.comp ((u : V₂ ≃ₗ[K] V₂).toContinuousLinearEquiv : V₂ →L[K] V₂))) μ)
    (hg : ∀ X : V₂ →L[K] V₁, Function.Bijective X →
      Integrable (fun u : H₂.form.isometryGroup ↦
        g (X.comp ((u : V₂ ≃ₗ[K] V₂).toContinuousLinearEquiv : V₂ →L[K] V₂))) μ) :
    leftContractionPushforward H₁ H₂ μ (f + g) =
      leftContractionPushforward H₁ H₂ μ f + leftContractionPushforward H₁ H₂ μ g := by
  ext y
  simp only [leftContractionPushforward, Pi.add_apply]
  split_ifs with h
  · exact integral_add (hf _ h.choose_spec.1) (hg _ h.choose_spec.1)
  · exact (add_zero 0).symm

/-- The orbital pushforward is subtractive on functions that are integrable over every fibre of
the contraction through an invertible map. -/
theorem leftContractionPushforward_sub {f g : (V₂ →L[K] V₁) → E}
    (hf : ∀ X : V₂ →L[K] V₁, Function.Bijective X →
      Integrable (fun u : H₂.form.isometryGroup ↦
        f (X.comp ((u : V₂ ≃ₗ[K] V₂).toContinuousLinearEquiv : V₂ →L[K] V₂))) μ)
    (hg : ∀ X : V₂ →L[K] V₁, Function.Bijective X →
      Integrable (fun u : H₂.form.isometryGroup ↦
        g (X.comp ((u : V₂ ≃ₗ[K] V₂).toContinuousLinearEquiv : V₂ →L[K] V₂))) μ) :
    leftContractionPushforward H₁ H₂ μ (f - g) =
      leftContractionPushforward H₁ H₂ μ f - leftContractionPushforward H₁ H₂ μ g := by
  rw [sub_eq_add_neg, leftContractionPushforward_add H₁ H₂ μ hf fun X hX ↦ (hg X hX).neg,
    leftContractionPushforward_neg, ← sub_eq_add_neg]

/-! ### Support -/

/-- The support of the orbital pushforward `r_! f` lies in the image under the contraction of the
invertible maps in the support of `f`. -/
theorem support_leftContractionPushforward_subset (f : (V₂ →L[K] V₁) → E) :
    Function.support (leftContractionPushforward H₁ H₂ μ f) ⊆
      continuousLeftContraction H₁ H₂ '' (Function.support f ∩ {X | Function.Bijective X}) := by
  intro y hy
  rw [Function.mem_support, leftContractionPushforward] at hy
  split_ifs at hy with h
  · obtain ⟨hY, hYy⟩ := h.choose_spec
    -- the integrand does not vanish identically, so `f` is nonzero somewhere on the fibre
    obtain ⟨u, hu⟩ : ∃ u : H₂.form.isometryGroup,
        f (h.choose.comp ((u : V₂ ≃ₗ[K] V₂).toContinuousLinearEquiv : V₂ →L[K] V₂)) ≠ 0 := by
      by_contra! h0
      exact hy (by simp [h0])
    exact ⟨_, ⟨hu, hY.comp (u : V₂ ≃ₗ[K] V₂).bijective⟩,
      (continuousLeftContraction_comp_isometryGroup H₁ H₂ _ u).trans hYy⟩
  · exact (hy rfl).elim

/-- The topological support of the orbital pushforward of a compactly supported function `f` lies
in the compact set `r₁(tsupport f)`. -/
theorem tsupport_leftContractionPushforward_subset
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) {f : (V₂ →L[K] V₁) → E}
    (hf : HasCompactSupport f) :
    tsupport (leftContractionPushforward H₁ H₂ μ f) ⊆
      continuousLeftContraction H₁ H₂ '' tsupport f :=
  closure_minimal ((support_leftContractionPushforward_subset H₁ H₂ μ f).trans
      (Set.image_mono (Set.inter_subset_left.trans (subset_tsupport f))))
    (hf.isCompact.image (continuous_continuousLeftContraction H₁ H₂ hσ)).isClosed

/-- The orbital pushforward of a compactly supported function has compact support. -/
theorem hasCompactSupport_leftContractionPushforward
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) {f : (V₂ →L[K] V₁) → E}
    (hf : HasCompactSupport f) : HasCompactSupport (leftContractionPushforward H₁ H₂ μ f) :=
  (hf.isCompact.image (continuous_continuousLeftContraction H₁ H₂ hσ)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_leftContractionPushforward_subset H₁ H₂ μ hσ hf)

/-- If `f` has compact support inside the invertible maps, then the orbital pushforward `r_! f` is
supported in the invertible endomorphisms. -/
theorem tsupport_leftContractionPushforward_subset_setOf_isUnit
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) {f : (V₂ →L[K] V₁) → E}
    (hf : HasCompactSupport f) (hfX : tsupport f ⊆ {X | Function.Bijective X}) :
    tsupport (leftContractionPushforward H₁ H₂ μ f) ⊆ {y | IsUnit y} := by
  rintro _ hy
  obtain ⟨X, hX, rfl⟩ := tsupport_leftContractionPushforward_subset H₁ H₂ μ hσ hf hy
  exact (isUnit_continuousLeftContraction_iff H₁ H₂
    (LinearEquiv.ofBijective (X : V₂ →ₗ[K] V₁) (hfX hX)).finrank_eq.symm).2 (hfX hX)

/-! ### Local constancy -/

/-- Near a point `r₁(X₀)` of the image `Ω(W₁, W₂)`, the orbital pushforward of a compactly
supported locally constant function is constant on the self-adjoint endomorphisms. -/
private theorem eventually_leftContractionPushforward_eq
    [NormedSpace F V₁] [IsScalarTower F K V₁] [NormedSpace F V₂] [IsScalarTower F K V₂]
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (h2 : (2 : K) ≠ 0)
    [MeasurableMul H₂.form.isometryGroup] [μ.IsMulLeftInvariant] {f : (V₂ →L[K] V₁) → E}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) {X₀ : V₂ →L[K] V₁}
    (hX₀ : Function.Bijective X₀) :
    ∀ᶠ y : V₁ →L[K] V₁ in 𝓝 (continuousLeftContraction H₁ H₂ X₀),
      signedHermitianAdjoint H₁ (y : Module.End K V₁) = y →
        leftContractionPushforward H₁ H₂ μ f y =
          leftContractionPushforward H₁ H₂ μ f (continuousLeftContraction H₁ H₂ X₀) := by
  -- `f` is invariant under composition with every `A` near the identity, uniformly in the point,
  -- since the units of `End(W₁)` act continuously on `Hom(W₂, W₁)` by composition on the left
  have := FiniteDimensional.completeSpace K V₁
  have hinv : ∀ᶠ A in 𝓝 (1 : V₁ →L[K] V₁), ∀ Z, f (A.comp Z) = f Z := by
    rw [← Units.val_one, ← Units.isOpenEmbedding_val.map_nhds_eq]
    exact eventually_forall_apply_act_eq_of_hasCompactSupport hf hfc
      (G := (V₁ →L[K] V₁)ˣ) (act := fun Z A ↦ (A : V₁ →L[K] V₁).comp Z)
      ((Units.continuous_val.comp continuous_snd).clm_comp continuous_fst)
      (fun Z ↦ by rw [Units.val_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp])
      (fun Z A ↦ by
        rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, Units.inv_mul,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp])
  obtain ⟨U, hU, hX₀U, s, hsa, hs₀, hs⟩ :=
    exists_analyticOnNhd_section_continuousLeftContraction H₁ H₂ hσ h2 X₀ hX₀
  set e := LinearEquiv.ofBijective (X₀ : V₂ →ₗ[K] V₁) hX₀
  -- `A(y) = s(y) X₀⁻¹` tends to the identity as `y` tends to `r₁(X₀)`
  set A : (V₁ →L[K] V₁) → (V₁ →L[K] V₁) := fun y ↦ (s y).comp
    (e.symm.toContinuousLinearEquiv : V₁ →L[K] V₂)
  have hAX₀ : ∀ y, (A y).comp X₀ = s y := fun y ↦ by
    ext v
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearEquiv.coe_toContinuousLinearEquiv']
    rw [← ContinuousLinearMap.coe_coe X₀, LinearEquiv.ofBijective_symm_apply_apply]
  have hA1 : A (continuousLeftContraction H₁ H₂ X₀) = 1 := by
    ext v
    simp only [A, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, hs₀,
      ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv']
    rw [← ContinuousLinearMap.coe_coe X₀, LinearEquiv.apply_ofBijective_symm_apply]
  have hA : Filter.Tendsto A (𝓝 (continuousLeftContraction H₁ H₂ X₀)) (𝓝 1) := by
    rw [← hA1]
    exact ((hsa _ hX₀U).continuousAt.clm_comp continuousAt_const).tendsto
  filter_upwards [hA.eventually hinv, hU.mem_nhds hX₀U]
    with y hy hyU hys
  obtain ⟨hsy, hry⟩ := hs y hyU hys
  conv_lhs => rw [← hry]
  rw [leftContractionPushforward_continuousLeftContraction H₁ H₂ μ f hsy,
    leftContractionPushforward_continuousLeftContraction H₁ H₂ μ f hX₀]
  congr with u
  rw [← hAX₀, ContinuousLinearMap.comp_assoc, hy]

/-- **Local constancy of the orbital pushforward.** Away from characteristic `2`, for a
left-invariant measure `μ` on `U(W₂)` and a compactly supported locally constant function `f` on
`Hom(W₂, W₁)`, the orbital pushforward `r_! f` is locally constant on the invertible self-adjoint
endomorphisms of `W₁`. -/
theorem isLocallyConstant_leftContractionPushforward
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (h2 : (2 : K) ≠ 0)
    [MeasurableMul H₂.form.isometryGroup] [μ.IsMulLeftInvariant] {f : (V₂ →L[K] V₁) → E}
    (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    IsLocallyConstant fun y : {y : V₁ →L[K] V₁ |
        signedHermitianAdjoint H₁ (y : Module.End K V₁) = y ∧ IsUnit y} ↦
      leftContractionPushforward H₁ H₂ μ f y := by
  -- the local sections of the contraction are analytic over `F`
  let _ : NormedSpace F V₁ := NormedSpace.restrictScalars F K V₁
  let _ : NormedSpace F V₂ := NormedSpace.restrictScalars F K V₂
  have : IsScalarTower F K V₁ := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower F K V₂ := .of_algebraMap_smul fun _ _ ↦ rfl
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ ↦ ?_
  by_cases hy₀ : (y₀ : V₁ →L[K] V₁) ∈ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}
  · obtain ⟨X₀, hX₀, hXy⟩ := hy₀
    have h := continuous_subtypeVal.continuousAt.eventually
      (hXy ▸ eventually_leftContractionPushforward_eq H₁ H₂ μ hσ h2 hf hfc hX₀)
    filter_upwards [h] with y hy
    exact hy y.property.1
  · -- `Ω(W₁, W₂)` is closed among the invertible self-adjoint endomorphisms
    have hO := (isClopen_image_continuousLeftContraction H₁ H₂ hσ h2).isClosed.isOpen_compl
    filter_upwards [hO.mem_nhds hy₀] with y hy
    rw [leftContractionPushforward_of_notMem H₁ H₂ μ hy,
      leftContractionPushforward_of_notMem H₁ H₂ μ hy₀]

end TauCeti.FriedbergJacquet
