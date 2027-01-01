/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FriedbergJacquet.OrbitalPushforward
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.Analysis.Matrix.Ultra.Mul

/-!
# Surjectivity of fibre integration along the contraction torsor

Let `F` be a locally compact nontrivially normed field, `K` a finite-dimensional field extension
of `F` with an ultrametric norm and an involution `σ` fixing `F` (for instance a quadratic extension
`E/F` of nonarchimedean local fields), and let `(W₁, h₁)` and `(W₂, h₂)` be finite-dimensional
signed hermitian spaces over `K` carrying norms. On the invertible maps `X : W₂ ≃ W₁`, the signed
contraction `r₁(X) = -X X^τ` is a right `U(W₂)`-torsor over its image `Ω(W₁, W₂)` inside the
invertible self-adjoint endomorphisms of `W₁`.

For a left-invariant measure `μ` on `U(W₂)` that is finite on compact sets and positive on
nonempty open sets (for example a Haar measure), the orbital pushforward `r_!` of
`TauCeti/RepresentationTheory/FriedbergJacquet/OrbitalPushforward.lean` integrates a function over
each right `U(W₂)`-fibre. This file proves that, away from characteristic `2`, fibre integration
maps locally constant functions with compact support inside the invertible maps onto the locally
constant functions on `Ω(W₁, W₂)` with compact support in `Ω(W₁, W₂)`
(`TauCeti.FriedbergJacquet.exists_orbitalPushforward_eq`).

The proof constructs a compact open subgroup `J` of `U(W₂)` using the ultrametric closed ball of
radius `1 / 2` around the identity in matrix coordinates (so `0 < μ J < ∞`), covers the compact
support of the target function `h` by finitely many compact open subsets of `End(W₁)` carrying
local analytic sections on which `h` is constant, disjointifies the cover, and lifts each constant
value `h(y_i)` on `C_i` by `(μ J)⁻¹ h(y_i) · 1_{s_i(C_i ∩ Herm) · J}`.

For example, in unramified standard rank one with `vol U(1) = 1`, `1_{O_F^×}` is lifted to
`1_{O_E^×}`.

## Main results

* `TauCeti.FriedbergJacquet.exists_isCompact_isOpen_subgroup_isometryGroup`: existence of a compact
  open subgroup of `U(W₂)` over a proper ultrametric field.
* `TauCeti.FriedbergJacquet.exists_orbitalPushforward_eq`: surjectivity of `r_!` from compactly
  supported locally constant functions on `Iso(W₂, W₁)` onto compactly supported locally constant
  functions on `Ω(W₁, W₂)`.

## References

* S. Leslie, *The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods*,
  Ann. of Math. 201 (2025), 551–645, arXiv:1911.07907, §2.1, equation (2.4) and discussion.
* S. Leslie, *Endoscopy for unitary symmetric spaces*, arXiv:1910.09685, §3.2 and Appendix A
  (Proposition A.3).
-/

public section

open Filter MeasureTheory Module Set Topology

namespace TauCeti.FriedbergJacquet

/-! ### Compact open subgroups of `U(W₂)` -/

section CompactOpenSubgroup

variable {F K V₂ : Type*} [NontriviallyNormedField F] [CompleteSpace F]
  [NontriviallyNormedField K] [CompleteSpace K] [NormedAlgebra F K] [FiniteDimensional F K]
  [ProperSpace K] [IsUltrametricDist K]
  [NormedAddCommGroup V₂] [NormedSpace K V₂] [FiniteDimensional K V₂]
  {σ : K →+* K} {ε : ℤˣ} (H₂ : SignedHermitianSpace K V₂ σ ε)

/-- In an ultrametric normed ring, a two-sided inverse `b` of `a` with `‖a - 1‖ ≤ 1 / 2` satisfies
`‖b - 1‖ ≤ 1 / 2`. -/
private theorem norm_inv_sub_one_le_half {R : Type*} [NormedRing R] [IsUltrametricDist R]
    {a b : R} (hmul_r : a * b = 1) (hmul_l : b * a = 1) (hnorm1 : ‖(1 : R)‖ ≤ 1)
    (ha : ‖a - 1‖ ≤ (1 / 2 : ℝ)) : ‖b - 1‖ ≤ (1 / 2 : ℝ) := by
  have hb_le : ‖b‖ ≤ 1 := by
    have heq : b = 1 + -((a - 1) * b) := by rw [sub_mul, hmul_r, one_mul]; abel
    by_contra hgt
    push Not at hgt
    have hle : ‖b‖ ≤ max (1 : ℝ) ((1 / 2 : ℝ) * ‖b‖) :=
      calc ‖b‖ = ‖1 + -((a - 1) * b)‖ := congrArg norm heq
        _ ≤ max ‖(1 : R)‖ ‖-((a - 1) * b)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ max (1 : ℝ) ((1 / 2 : ℝ) * ‖b‖) := max_le_max hnorm1 <| by
            rw [norm_neg]
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    rcases le_max_iff.1 hle with h1 | h2 <;> linarith
  have heq : b - 1 = b * (1 - a) := by rw [mul_sub, mul_one, hmul_l]
  rw [heq]
  calc ‖b * (1 - a)‖ ≤ ‖b‖ * ‖1 - a‖ := norm_mul_le _ _
    _ = ‖b‖ * ‖a - 1‖ := by rw [norm_sub_rev]
    _ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul hb_le ha (norm_nonneg _) zero_le_one
    _ = 1 / 2 := one_mul _

/-- Over a proper ultrametric field, the unitary group `U(W₂)` (with the induced topology from
`End(W₂)`) contains a compact open subgroup. -/
theorem exists_isCompact_isOpen_subgroup_isometryGroup
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    [TopologicalSpace H₂.form.isometryGroup]
    (ht : Topology.IsInducing
      (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap)) :
    ∃ J : Subgroup H₂.form.isometryGroup,
      IsCompact (J : Set H₂.form.isometryGroup) ∧ IsOpen (J : Set H₂.form.isometryGroup) := by
  let toCLM (u : H₂.form.isometryGroup) : V₂ →L[K] V₂ :=
    LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap
  open scoped Matrix.Norms.Elementwise in
  let _ : NormedRing (Matrix (Fin (finrank K V₂)) (Fin (finrank K V₂)) K) :=
    Matrix.elementwiseNormedRing
  let b := Module.finBasis K V₂
  let M : (V₂ →L[K] V₂) ≃L[K] Matrix (Fin (finrank K V₂)) (Fin (finrank K V₂)) K :=
    ((Module.End.toContinuousLinearMap V₂).symm.toLinearEquiv.trans (LinearMap.toMatrix b b))
      |>.toContinuousLinearEquiv
  have hM_one : M (ContinuousLinearMap.id K V₂) = 1 := LinearMap.toMatrix_one b
  have hM_mul (f g : V₂ →L[K] V₂) : M (f.comp g) = M f * M g :=
    LinearMap.toMatrix_mul b (f : V₂ →ₗ[K] V₂) (g : V₂ →ₗ[K] V₂)
  have hnorm1 : ‖(1 : Matrix (Fin (finrank K V₂)) (Fin (finrank K V₂)) K)‖ ≤ 1 :=
    (Matrix.norm_le_iff zero_le_one).2 fun i j ↦ by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let J : Subgroup H₂.form.isometryGroup :=
    { carrier := {u | ‖M (toCLM u) - 1‖ ≤ (1 / 2 : ℝ)}
      one_mem' := by
        change ‖M (ContinuousLinearMap.id K V₂) - 1‖ ≤ (1 / 2 : ℝ)
        rw [hM_one, sub_self, norm_zero]; norm_num
      mul_mem' := fun {u v} hu hv ↦ by
        have heq : M (toCLM (u * v)) - 1 =
            (M (toCLM u) - 1) * (M (toCLM v) - 1) + (M (toCLM u) - 1) + (M (toCLM v) - 1) := by
          have : toCLM (u * v) = (toCLM u).comp (toCLM v) := ContinuousLinearMap.ext fun _ ↦ rfl
          rw [this, hM_mul]; noncomm_ring
        rw [mem_ofPred_eq, heq]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hv)
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hu)
        exact (norm_mul_le _ _).trans
          ((mul_le_mul hu hv (norm_nonneg _) (by norm_num)).trans (by norm_num))
      inv_mem' := fun {u} hu ↦ norm_inv_sub_one_le_half
        (by rw [← hM_mul, show (toCLM u).comp (toCLM u⁻¹) = ContinuousLinearMap.id K V₂ from
              ContinuousLinearMap.ext fun x ↦ by simp [toCLM], hM_one])
        (by rw [← hM_mul, show (toCLM u⁻¹).comp (toCLM u) = ContinuousLinearMap.id K V₂ from
              ContinuousLinearMap.ext fun x ↦ by simp [toCLM], hM_one])
        hnorm1 hu }
  have hJeq : (J : Set H₂.form.isometryGroup) =
      toCLM ⁻¹' (M ⁻¹' Metric.closedBall 1 (1 / 2 : ℝ)) := by
    ext u; simp [J, Metric.mem_closedBall, dist_eq_norm]
  refine ⟨J, ?_, ?_⟩
  · rw [hJeq]
    exact (isClosedEmbedding_isometryGroup_toCLM H₂ hσ ht).isCompact_preimage
      (M.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
  · rw [hJeq]
    exact ((IsUltrametricDist.isOpen_closedBall (1 : Matrix _ _ K) (by norm_num)).preimage
      M.continuous).preimage ht.continuous

end CompactOpenSubgroup

/-! ### Surjectivity of fibre integration -/

section Surjectivity

variable {F K V₁ V₂ E : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
  [NontriviallyNormedField K] [CompleteSpace K] [NormedAlgebra F K] [FiniteDimensional F K]
  [IsUltrametricDist K]
  [NormedAddCommGroup V₁] [NormedSpace K V₁] [NormedSpace F V₁] [IsScalarTower F K V₁]
  [FiniteDimensional K V₁]
  [NormedAddCommGroup V₂] [NormedSpace K V₂] [NormedSpace F V₂] [IsScalarTower F K V₂]
  [FiniteDimensional K V₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ : K →+* K} {ε : ℤˣ} (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)

private abbrev isometryToCLM (u : H₂.form.isometryGroup) : V₂ →L[K] V₂ :=
  LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap

omit [LocallyCompactSpace F] [IsUltrametricDist K] [NormedSpace F V₁] [IsScalarTower F K V₁]
  [NormedSpace F V₂] [IsScalarTower F K V₂] [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem liftSet_eq_preimage
    [TopologicalSpace H₂.form.isometryGroup]
    {C : Set (V₁ →L[K] V₁)} {s : (V₁ →L[K] V₁) → (V₂ →L[K] V₁)}
    {J : Subgroup H₂.form.isometryGroup} {U' : Set (V₂ →L[K] V₂)}
    (hU'eq : isometryToCLM H₂ ⁻¹' U' = J)
    (hBu : ∀ y ∈ C, IsUnit y)
    (hbij : ∀ y ∈ C ∩ {y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y},
      Function.Bijective (s y))
    (hr : ∀ y ∈ C ∩ {y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y},
      continuousLeftContraction H₁ H₂ (s y) = y) :
    (fun p : (V₁ →L[K] V₁) × H₂.form.isometryGroup ↦ (s p.1).comp (isometryToCLM H₂ p.2)) ''
        ((C ∩ {y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y}) ×ˢ
          (J : Set H₂.form.isometryGroup)) =
      {X ∈ continuousLeftContraction H₁ H₂ ⁻¹' C |
        (invCLM (s (continuousLeftContraction H₁ H₂ X))).comp X ∈ U'} := by
  set CH := C ∩ {y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y}
  ext X
  constructor
  · rintro ⟨⟨y, u⟩, ⟨hy, huJ⟩, rfl⟩
    have hrx : continuousLeftContraction H₁ H₂ ((s y).comp (isometryToCLM H₂ u)) = y := by
      rw [continuousLeftContraction_comp_isometryGroup, hr y hy]
    refine ⟨by simp [hrx, hy.1], ?_⟩
    have hcomp_eq : (invCLM (s (continuousLeftContraction H₁ H₂
        ((s y).comp (isometryToCLM H₂ u))))).comp ((s y).comp (isometryToCLM H₂ u)) =
        isometryToCLM H₂ u := by
      ext v; rw [hrx]; exact invCLM_comp_self (hbij y hy) _
    rw [hcomp_eq]
    have : u ∈ isometryToCLM H₂ ⁻¹' U' := by rwa [hU'eq]
    exact this
  · rintro ⟨hXC, hXU'⟩
    set y := continuousLeftContraction H₁ H₂ X
    have hys : signedHermitianAdjoint H₁ (y : Module.End K V₁) = y := by
      rw [coe_continuousLeftContraction]
      exact signedHermitianAdjoint_leftContraction H₁ H₂ X
    have hyCH : y ∈ CH := ⟨hXC, hys⟩
    let eS : V₂ ≃ₗ[K] V₁ := .ofBijective (s y : V₂ →ₗ[K] V₁) (hbij y hyCH)
    let eX : V₂ ≃ₗ[K] V₁ := .ofBijective (X : V₂ →ₗ[K] V₁)
      ((isUnit_continuousLeftContraction_iff H₁ H₂ eS.finrank_eq.symm).1 (hBu y hXC))
    have hreq : leftContraction H₁ H₂ eS = leftContraction H₁ H₂ eX := by
      have h1 : leftContraction H₁ H₂ eS = (continuousLeftContraction H₁ H₂ (s y) :
          Module.End K V₁) := by
        rw [coe_continuousLeftContraction]
        exact congrArg (leftContraction H₁ H₂) (LinearMap.ext fun _ ↦ rfl)
      have h2 : leftContraction H₁ H₂ eX = (continuousLeftContraction H₁ H₂ X :
          Module.End K V₁) := by
        rw [coe_continuousLeftContraction]
        exact congrArg (leftContraction H₁ H₂) (LinearMap.ext fun _ ↦ rfl)
      rw [h1, h2, hr y hyCH]
    let u : H₂.form.isometryGroup := (leftContractionFiberEquiv H₁ H₂ eS).symm ⟨eX, hreq.symm⟩
    have hXu : (invCLM (s y)).comp X = isometryToCLM H₂ u :=
      ContinuousLinearMap.ext fun v ↦ (hbij y hyCH).1 (by
        rw [ContinuousLinearMap.comp_apply, self_comp_invCLM (hbij y hyCH)]
        simp only [isometryToCLM, u, coe_leftContractionFiberEquiv_symm_apply]
        change eX v = eS (eS.symm (eX v))
        exact (eS.apply_symm_apply (eX v)).symm)
    have huJ : u ∈ J := by
      have : u ∈ isometryToCLM H₂ ⁻¹' U' := by
        change isometryToCLM H₂ u ∈ U'
        rwa [← hXu]
      rwa [hU'eq] at this
    refine ⟨(y, u), ⟨hyCH, huJ⟩, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have := congrArg (fun f : V₂ →L[K] V₂ ↦ s y (f v)) hXu
    simpa [self_comp_invCLM (hbij y hyCH)] using this.symm

omit [LocallyCompactSpace F] [IsUltrametricDist K] [NormedSpace F V₁] [IsScalarTower F K V₁]
  [NormedSpace F V₂] [IsScalarTower F K V₂] [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem isOpen_liftSet [CompleteSpace F]
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    [TopologicalSpace H₂.form.isometryGroup]
    (ht : Topology.IsInducing (isometryToCLM H₂))
    {J : Subgroup H₂.form.isometryGroup} (hJo : IsOpen (J : Set H₂.form.isometryGroup))
    {C : Set (V₁ →L[K] V₁)} (hCo : IsOpen C) (hBu : ∀ y ∈ C, IsUnit y)
    {s : (V₁ →L[K] V₁) → (V₂ →L[K] V₁)} (hsc : ContinuousOn s C)
    (hbij : ∀ y ∈ C ∩ {y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y},
      Function.Bijective (s y))
    (hr : ∀ y ∈ C ∩ {y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y},
      continuousLeftContraction H₁ H₂ (s y) = y) :
    IsOpen ((fun p : (V₁ →L[K] V₁) × H₂.form.isometryGroup ↦
        (s p.1).comp (isometryToCLM H₂ p.2)) ''
      ((C ∩ {y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y}) ×ˢ
        (J : Set H₂.form.isometryGroup))) := by
  set CH := C ∩ {y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y}
  obtain ⟨U', hU'o, hU'eq⟩ := (by rw [ht.eq_induced] at hJo; exact isOpen_induced_iff.1 hJo)
  rw [liftSet_eq_preimage H₁ H₂ hU'eq hBu hbij hr]
  by_cases hne : CH.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hcont_r := continuous_continuousLeftContraction H₁ H₂ hσ
    refine ((continuousOn_invCLM_comp_of_bijective (hsc.mono inter_subset_left) hbij hy₀).comp
      (hcont_r.prodMk continuous_id).continuousOn fun X hX ↦ ⟨⟨hX, ?_⟩, mem_univ _⟩)
      |>.isOpen_inter_preimage (hCo.preimage hcont_r) hU'o
    change signedHermitianAdjoint H₁ (continuousLeftContraction H₁ H₂ X : Module.End K V₁) = _
    rw [coe_continuousLeftContraction]
    exact signedHermitianAdjoint_leftContraction H₁ H₂ X
  · have hCHe : CH = ∅ := not_nonempty_iff_eq_empty.1 hne
    have : {X ∈ continuousLeftContraction H₁ H₂ ⁻¹' C |
        (invCLM (s (continuousLeftContraction H₁ H₂ X))).comp X ∈ U'} = ∅ := by
      rw [← liftSet_eq_preimage H₁ H₂ hU'eq hBu hbij hr, show C ∩ _ = ∅ from hCHe]; simp
    rw [this]; exact isOpen_empty

omit [IsUltrametricDist K] [NormedSpace F V₁] [IsScalarTower F K V₁] [NormedSpace F V₂]
  [IsScalarTower F K V₂] in
private theorem exists_lift_piece_on_clopen [CompleteSpace E]
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    [TopologicalSpace H₂.form.isometryGroup] [MeasurableSpace H₂.form.isometryGroup]
    [BorelSpace H₂.form.isometryGroup]
    (ht : Topology.IsInducing (isometryToCLM H₂))
    [MeasurableMul H₂.form.isometryGroup]
    (μ : Measure H₂.form.isometryGroup) [μ.IsMulLeftInvariant]
    {J : Subgroup H₂.form.isometryGroup} (hJc : IsCompact (J : Set H₂.form.isometryGroup))
    (hJo : IsOpen (J : Set H₂.form.isometryGroup))
    {C : Set (V₁ →L[K] V₁)} (hCc : IsCompact C) (hCo : IsOpen C)
    (hBu : ∀ y ∈ C, IsUnit y)
    {s : (V₁ →L[K] V₁) → (V₂ →L[K] V₁)} (hsc : ContinuousOn s C)
    (hs : ∀ y ∈ C, signedHermitianAdjoint H₁ (y : Module.End K V₁) = y →
      Function.Bijective (s y) ∧ continuousLeftContraction H₁ H₂ (s y) = y)
    (val : E) (hJmul : (μ J).toReal * (μ J).toReal⁻¹ = 1) :
    ∃ f : (V₂ →L[K] V₁) → E,
      IsLocallyConstant f ∧ HasCompactSupport f ∧ tsupport f ⊆ {X | Function.Bijective X} ∧
      ∀ y : continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X},
        orbitalPushforward H₁ H₂ μ f y = C.indicator (fun _ ↦ val) y := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  set CH : Set (V₁ →L[K] V₁) := C ∩ {y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y}
  have hbij : ∀ y ∈ CH, Function.Bijective (s y) := fun y hy ↦ (hs y hy.1 hy.2).1
  have hr : ∀ y ∈ CH, continuousLeftContraction H₁ H₂ (s y) = y := fun y hy ↦ (hs y hy.1 hy.2).2
  set S : Set (V₂ →L[K] V₁) :=
    (fun p : (V₁ →L[K] V₁) × H₂.form.isometryGroup ↦ (s p.1).comp (isometryToCLM H₂ p.2)) ''
      (CH ×ˢ (J : Set H₂.form.isometryGroup))
  have hSc : IsCompact S := ((hCc.inter_right (isClosed_selfAdjoint H₁ hσ)).prod hJc)
    |>.image_of_continuousOn (((hsc.mono inter_subset_left).comp continuous_fst.continuousOn
      (fun _ (hp : _ ∈ CH ×ˢ (J : Set H₂.form.isometryGroup)) ↦ hp.1)).clm_comp
      (ht.continuous.comp continuous_snd).continuousOn)
  have hSo : IsOpen S := isOpen_liftSet H₁ H₂ hσ ht hJo hCo hBu hsc hbij hr
  have hSbij : S ⊆ {X | Function.Bijective X} := fun _ ⟨⟨y, u⟩, ⟨hy, _⟩, h⟩ ↦
    h ▸ (hbij y hy).comp (u : V₂ ≃ₗ[K] V₂).bijective
  refine ⟨S.indicator (fun _ ↦ (μ J).toReal⁻¹ • val),
    (LocallyConstant.indicator ⟨_, IsLocallyConstant.const _⟩
      ⟨hSc.isClosed, hSo⟩).isLocallyConstant,
    hSc.of_isClosed_subset isClosed_closure (closure_minimal support_indicator_subset hSc.isClosed),
    (closure_minimal support_indicator_subset hSc.isClosed).trans hSbij, fun y ↦ ?_⟩
  by_cases hyC : (y : V₁ →L[K] V₁) ∈ C
  · rw [indicator_of_mem hyC]
    have hyCH : (y : V₁ →L[K] V₁) ∈ CH := ⟨hyC, by
      obtain ⟨X, -, hXy⟩ := y.property
      change signedHermitianAdjoint H₁ (y.val : Module.End K V₁) = y.val
      rw [← hXy, coe_continuousLeftContraction]
      exact signedHermitianAdjoint_leftContraction H₁ H₂ X⟩
    rw [orbitalPushforward_apply_of_eq H₁ H₂ μ (hbij y hyCH) (hr y hyCH)]
    have hind (u : H₂.form.isometryGroup) :
        S.indicator (fun _ ↦ (μ J).toReal⁻¹ • val) ((s y).comp (isometryToCLM H₂ u)) =
          (J : Set H₂.form.isometryGroup).indicator (fun _ ↦ (μ J).toReal⁻¹ • val) u := by
      have hmem : (s y).comp (isometryToCLM H₂ u) ∈ S ↔ u ∈ J := by
        refine ⟨fun ⟨⟨y', u'⟩, ⟨hy', hu'J⟩, heq⟩ ↦ ?_, fun huJ ↦ ⟨(y, u), ⟨hyCH, huJ⟩, rfl⟩⟩
        have hy_eq : y' = (y : V₁ →L[K] V₁) := by
          have h1 := congrArg (continuousLeftContraction H₁ H₂) heq
          rwa [continuousLeftContraction_comp_isometryGroup,
            continuousLeftContraction_comp_isometryGroup, hr y' hy', hr y hyCH] at h1
        subst hy_eq
        have hu_eq : u' = u := Subtype.ext (LinearEquiv.ext fun v ↦
          (hbij y hyCH).1 (congrArg (fun f : V₂ →L[K] V₁ ↦ f v) heq))
        rwa [← hu_eq]
      by_cases hu : u ∈ J <;> simp [hmem, hu]
    simp_rw [hind]
    rw [integral_indicator hJo.measurableSet, setIntegral_const, Measure.real_def,
      smul_smul, hJmul, one_smul]
  · rw [indicator_of_notMem hyC]
    by_contra hne
    obtain ⟨X, ⟨hX, _⟩, hXy⟩ := support_orbitalPushforward_subset H₁ H₂ μ _ hne
    obtain ⟨⟨y', _⟩, ⟨hy', _⟩, rfl⟩ := by_contra fun hn ↦ hX (indicator_of_notMem hn _)
    rw [continuousLeftContraction_comp_isometryGroup, hr y' hy'] at hXy
    exact hyC (hXy ▸ hy'.1)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem exists_local_clopen_section
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (h2 : (2 : K) ≠ 0)
    {h : (continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}) → E}
    (hh : IsLocallyConstant h)
    (y₀ : continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}) :
    ∃ (B : Set (V₁ →L[K] V₁)) (s : (V₁ →L[K] V₁) → (V₂ →L[K] V₁)),
      IsCompact B ∧ IsOpen B ∧ (y₀ : V₁ →L[K] V₁) ∈ B ∧ (∀ y ∈ B, IsUnit y) ∧
      ContinuousOn s B ∧
      (∀ y ∈ B, signedHermitianAdjoint H₁ (y : Module.End K V₁) = y →
        Function.Bijective (s y) ∧ continuousLeftContraction H₁ H₂ (s y) = y) ∧
      ∀ y : continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X},
        (y : V₁ →L[K] V₁) ∈ B → h y = h y₀ := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : ProperSpace K := FiniteDimensional.proper F K
  have : ProperSpace (V₁ →L[K] V₁) :=
    have : FiniteDimensional F (V₁ →L[K] V₁) := Module.Finite.trans K _
    FiniteDimensional.proper F _
  obtain ⟨X₀, hX₀, hX₀y⟩ := y₀.property
  obtain ⟨U, hUo, hy₀U, s, hsa, -, hs⟩ :=
    exists_analyticOnNhd_section_continuousLeftContraction H₁ H₂ hσ h2 X₀ hX₀
  rw [hX₀y] at hy₀U
  obtain ⟨U', hU'o, hU'eq⟩ := isOpen_induced_iff.1 (hh.isOpen_fiber (h y₀))
  obtain ⟨B, hBc, hBo, hy₀B, hBsub⟩ :=
    exists_isCompact_isOpen_mem_subset (K := K) ((hUo.inter Units.isOpen).inter hU'o)
      ⟨⟨hy₀U, by rw [← hX₀y]; exact (isUnit_continuousLeftContraction_iff H₁ H₂
        ((LinearEquiv.ofBijective (X₀ : V₂ →ₗ[K] V₁) hX₀).finrank_eq.symm)).2 hX₀⟩,
        (Set.ext_iff.1 hU'eq y₀).2 rfl⟩
  exact ⟨B, s, hBc, hBo, hy₀B, fun _ hy ↦ (hBsub hy).1.2,
    hsa.continuousOn.mono fun _ hy ↦ (hBsub hy).1.1,
    fun y hy hys ↦ hs y (hBsub hy).1.1 hys, fun y hyB ↦ (Set.ext_iff.1 hU'eq y).1 (hBsub hyB).2⟩

omit [NormedSpace ℝ E] in
private theorem exists_disjoint_clopen_section_cover
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (h2 : (2 : K) ≠ 0)
    {h : (continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}) → E}
    (hh : IsLocallyConstant h) (hhc : HasCompactSupport h) :
    ∃ (n : ℕ) (C : Fin n → Set (V₁ →L[K] V₁))
      (s : Fin n → (V₁ →L[K] V₁) → (V₂ →L[K] V₁))
      (y₀ : Fin n → continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}),
      (∀ i, IsCompact (C i)) ∧ (∀ i, IsOpen (C i)) ∧
      (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧
      (∀ i, ∀ y ∈ C i, IsUnit y) ∧ (∀ i, ContinuousOn (s i) (C i)) ∧
      (∀ i, ∀ y ∈ C i, signedHermitianAdjoint H₁ (y : Module.End K V₁) = y →
        Function.Bijective (s i y) ∧ continuousLeftContraction H₁ H₂ (s i y) = y) ∧
      (∀ i, ∀ y : continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X},
        (y : V₁ →L[K] V₁) ∈ C i → h y = h (y₀ i)) ∧
      ∀ y ∈ tsupport h, ∃ i, (y : V₁ →L[K] V₁) ∈ C i := by
  choose B s hBc hBo hy₀B hBu hsc hs hhcst using
    exists_local_clopen_section H₁ H₂ hσ h2 hh
  obtain ⟨t, ht_cover⟩ := hhc.elim_finite_subcover (fun y₀ ↦ Subtype.val ⁻¹' B y₀)
    (fun y₀ ↦ (hBo y₀).preimage continuous_subtypeVal) (fun y _ ↦ mem_iUnion.2 ⟨y, hy₀B y⟩)
  classical
  let l := t.toList
  let C : Fin l.length → Set (V₁ →L[K] V₁) :=
    fun i ↦ B (l.get i) \ ⋃ j : {j : Fin l.length // j < i}, B (l.get j.val)
  refine ⟨l.length, C, fun i ↦ s (l.get i), fun i ↦ l.get i,
    fun i ↦ (hBc (l.get i)).diff (isOpen_iUnion fun j : {j : Fin l.length // j < i} ↦
      hBo (l.get j.val)),
    fun i ↦ (hBo (l.get i)).sdiff (isClosed_iUnion_of_finite fun j : {j : Fin l.length // j < i} ↦
      (hBc (l.get j.val)).isClosed),
    fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact disjoint_left.2 fun _ hyi hyj ↦ hyj.2 (mem_iUnion.2 ⟨⟨i, hlt⟩, hyi.1⟩)
      · exact disjoint_left.2 fun _ hyi hyj ↦ hyi.2 (mem_iUnion.2 ⟨⟨j, hgt⟩, hyj.1⟩),
    fun i y hy ↦ hBu (l.get i) y (sdiff_subset hy),
    fun i ↦ (hsc (l.get i)).mono sdiff_subset,
    fun i y hy hys ↦ hs (l.get i) y (sdiff_subset hy) hys,
    fun i y hy ↦ hhcst (l.get i) y (sdiff_subset hy), fun y hy ↦ ?_⟩
  obtain ⟨y₀, hy₀t, hyB⟩ := mem_iUnion₂.1 (ht_cover hy)
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.1 (Finset.mem_toList.2 hy₀t)
  let S_y := Finset.univ.filter fun i : Fin l.length ↦ (y : V₁ →L[K] V₁) ∈ B (l.get i)
  have hSy_ne : S_y.Nonempty := ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₁ ▸ hyB⟩⟩
  refine ⟨S_y.min' hSy_ne, (Finset.mem_filter.1 (Finset.min'_mem S_y hSy_ne)).2, ?_⟩
  simp only [mem_iUnion, not_exists]
  rintro ⟨j, hjlt⟩ hjB
  exact not_lt_of_ge (Finset.min'_le S_y j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjB⟩)) hjlt

/-- **Surjectivity of fibre integration.** Over a locally compact ultrametric field away from
characteristic `2`, for a left-invariant measure `μ` on `U(W₂)` that is finite on compact sets and
positive on nonempty open sets (for example a Haar measure), every compactly supported locally
constant function `h` on `Ω(W₁, W₂)` is the orbital pushforward `r_! f` of a locally constant
function `f` on `Hom(W₂, W₁)` with compact support inside the invertible maps. -/
theorem exists_orbitalPushforward_eq [CompleteSpace E]
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (h2 : (2 : K) ≠ 0)
    [TopologicalSpace H₂.form.isometryGroup] [MeasurableSpace H₂.form.isometryGroup]
    [BorelSpace H₂.form.isometryGroup]
    (ht : Topology.IsInducing
      (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap))
    [MeasurableMul H₂.form.isometryGroup]
    (μ : Measure H₂.form.isometryGroup) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure]
    {h : (continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}) → E}
    (hh : IsLocallyConstant h) (hhc : HasCompactSupport h) :
    ∃ f : (V₂ →L[K] V₁) → E, IsLocallyConstant f ∧ HasCompactSupport f ∧
      tsupport f ⊆ {X | Function.Bijective X} ∧
      ∀ y : continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X},
        orbitalPushforward H₁ H₂ μ f y = h y := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : ProperSpace K := FiniteDimensional.proper F K
  obtain ⟨J, hJc, hJo⟩ := exists_isCompact_isOpen_subgroup_isometryGroup H₂ hσ ht
  have hJmul : (μ J).toReal * (μ J).toReal⁻¹ = 1 :=
    mul_inv_cancel₀ (ENNReal.toReal_pos (hJo.measure_pos μ ⟨1, J.one_mem⟩).ne'
      hJc.measure_lt_top.ne).ne'
  obtain ⟨n, C, s, y₀, hCc, hCo, hCdisj, hBu, hsc, hs, hhcst, hCcov⟩ :=
    exists_disjoint_clopen_section_cover H₁ H₂ hσ h2 hh hhc
  have hpiece (i : Fin n) := exists_lift_piece_on_clopen H₁ H₂ hσ ht μ hJc hJo
    (hCc i) (hCo i) (hBu i) (hsc i) (hs i) (h (y₀ i)) hJmul
  choose f hf_lc hfc hf_inv hf_eq using hpiece
  refine ⟨∑ i, f i, ?_, HasCompactSupport.finset_sum fun i _ ↦ hfc i, ?_, fun y ↦ ?_⟩
  · suffices ∀ u : Finset (Fin n), IsLocallyConstant (∑ i ∈ u, f i) from this Finset.univ
    intro u
    induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact IsLocallyConstant.const (0 : E)
    | insert a u ha ih => rw [Finset.sum_insert ha]; exact (hf_lc a).add ih
  · have hcl : IsClosed (⋃ i ∈ (Finset.univ : Finset (Fin n)), tsupport (f i)) :=
      isClosed_biUnion_finset fun i _ ↦ isClosed_closure
    refine (closure_minimal (fun X hX ↦ ?_) hcl).trans fun X hX ↦ ?_
    · rw [Function.mem_support, Finset.sum_apply] at hX
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX
      exact mem_iUnion₂.2 ⟨i, Finset.mem_univ i, subset_closure (Function.mem_support.2 hi)⟩
    · obtain ⟨i, _, hi⟩ := mem_iUnion₂.1 hX
      exact hf_inv i hi
  · rw [orbitalPushforward_finsetSum H₁ H₂ μ hσ ht Finset.univ
      (fun i _ ↦ (hf_lc i).continuous) (fun i _ ↦ hfc i), Finset.sum_apply]
    simp_rw [hf_eq]
    by_cases hy : y ∈ tsupport h
    · obtain ⟨i₀, hi₀⟩ := hCcov y hy
      rw [Finset.sum_eq_single i₀, indicator_of_mem hi₀]
      · exact (hhcst i₀ y hi₀).symm
      · intro j _ hji; exact indicator_of_notMem (disjoint_left.1 (hCdisj hji.symm) hi₀) _
      · simp
    · have hy0 : h y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hy0]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : (y : V₁ →L[K] V₁) ∈ C i
      · rw [indicator_of_mem hi, ← hhcst i y hi, hy0]
      · exact indicator_of_notMem hi _

end Surjectivity

end TauCeti.FriedbergJacquet
