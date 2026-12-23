/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Topology.Algebra.QuadraticForm.Continuity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Negative definiteness of a quadratic form on a kernel

Let `Q` be a quadratic form on a finite-dimensional real vector space `V`, and let `L x : V →ₗ[ℝ] F`
be a family of linear maps into a Hausdorff real topological vector space `F`, depending
continuously on a parameter `x` for the topology of pointwise convergence. The parameters `x` for
which `Q` is negative definite on the kernel of `L x` form an open set
(`QuadraticMap.isOpen_setOf_negDef_on_ker`).

Negative definiteness on `ker (L x)` says that `L x` does not vanish on the compact set of unit
vectors `v` with `Q v ≥ 0`; nonvanishing on a fixed compact set is an open condition on `x`. For a
linear equivalence `e : V ≃ₗ[ℝ] W` onto a finite-dimensional normed space, the unit vectors `y` of
`W` with `Q (e.symm y) ≥ 0` form a compact set (`QuadraticMap.isCompact_sphere_inter`), and every
nonzero `v` with `Q v ≥ 0` rescales to one of them (`QuadraticMap.norm_inv_smul_mem_sphere_inter`).

This is the openness of the set of central charges with negative definite kernel in the theory of
Bridgeland stability conditions with the support property, where `V = ℝ ⊗[ℤ] Λ` for a lattice `Λ`
and `L` is the real-linear extension of a central charge `Λ →+ ℂ` (Bayer–Macrì–Stellari,
Appendix A; Bayer, §2).

For a fixed linear map `T : V →ₗ[ℝ] F` from a finite-dimensional real seminormed space, negative
definiteness on `ker T` gives a norm bound on the cone where `Q` is nonnegative: if `Q` is negative
definite on `ker T` and `F` is normed, then `‖x‖ ≤ C ‖T x‖` whenever `Q x ≥ 0`, for some `C > 0`
(`QuadraticMap.exists_norm_le_of_negDef_on_ker`). Conversely, if `V` is normed, every such bound
comes from a quadratic form: for every `C`, some quadratic form is negative definite on `ker T` and
nonnegative wherever `‖x‖ ≤ C ‖T x‖` (`LinearMap.exists_negDef_on_ker_nonneg_of_norm_le`). For
stability conditions these two lemmas give the equivalence of the quadratic-form and the norm forms
of the support property (Bayer–Macrì–Stellari, Definitions A.2 and A.3, Lemma A.4).

The same compactness makes bounds on that cone uniform. When `Q` is negative definite on the kernel
of `L x₀`, the maps `L x` for `x` near `x₀` are close to `L x₀` there relative to `‖L x₀ v‖`
(`QuadraticMap.eventually_norm_sub_le_mul_norm`), and a strict bound `‖S v‖ < r ‖T v‖` at every
nonzero vector of the cone holds with a smaller constant
(`QuadraticMap.exists_norm_le_mul_norm_of_norm_lt`).

Now let `T` map into a normed space, and let `S` be a set of vectors of a finite-dimensional real
vector space `V` without a chosen norm. The two lemmas combine: for a norm `x ↦ ‖L x‖`, given by an
injective linear map `L` into a normed space, some quadratic form is negative definite on `ker T`
and nonnegative on `S` exactly when `‖L x‖ ≤ K ‖T x‖` on `S` for some `K > 0`
(`LinearMap.exists_negDef_on_ker_and_nonneg_iff`). So this norm bound on `S` is an open condition on
`T` as well (`LinearMap.isOpen_setOf_exists_norm_le`): around `T`, it holds wherever one quadratic
form that is nonnegative on `S` stays negative definite on the kernel.

## References

* A. Bayer, E. Macrì, P. Stellari, *The space of stability conditions on abelian threefolds, and
  on some Calabi–Yau threefolds*, Invent. Math. 206 (2016), Appendix A.
* A. Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), §2.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `Basic.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/Support/Predicate/`
  (MIT licence). Its `isCompact_slice` and `norm_inv_smul_mem_slice` are followed by
  `QuadraticMap.isCompact_sphere_inter` and `QuadraticMap.norm_inv_smul_mem_sphere_inter`, and its
  `hasSupportProperty_of_isCompatible` and `exists_isCompatible_of_hasSupportProperty` by
  `QuadraticMap.exists_norm_le_of_negDef_on_ker` and
  `LinearMap.exists_negDef_on_ker_nonneg_of_norm_le`. Its `hasSupportProperty_iff` and
  `isOpen_hasSupportProperty` correspond to `LinearMap.exists_negDef_on_ker_and_nonneg_iff` and
  `LinearMap.isOpen_setOf_exists_norm_le` (openness is deduced from the quadratic forms here).
  There all but the last are stated for continuous functions homogeneous of degree two, and the
  last for the operator norm.
-/

public section

open Topology Filter

namespace QuadraticMap

/-- In coordinates `e : V ≃ₗ[ℝ] W`, a nonzero `x` with `Q x ≥ 0` rescales to the unit vector
`‖e x‖⁻¹ • e x`, at which `Q ∘ e.symm` is still nonnegative. -/
theorem norm_inv_smul_mem_sphere_inter {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (Q : QuadraticForm ℝ V) (e : V ≃ₗ[ℝ] W) {x : V}
    (hx : x ≠ 0) (hQ : 0 ≤ Q x) :
    ‖e x‖⁻¹ • e x ∈ Metric.sphere 0 1 ∩ {y | 0 ≤ Q (e.symm y)} := by
  have hx' : ‖e x‖ ≠ 0 := norm_ne_zero_iff.2 (e.map_ne_zero_iff.2 hx)
  refine ⟨by simp [norm_smul, hx'], ?_⟩
  simpa [QuadraticMap.map_smul] using mul_nonneg (mul_self_nonneg ‖e x‖⁻¹) hQ

/-- In coordinates `e : V ≃ₗ[ℝ] W` with `W` finite-dimensional, the unit vectors `y` with
`Q (e.symm y) ≥ 0` form a compact set. -/
theorem isCompact_sphere_inter {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ V)
    (e : V ≃ₗ[ℝ] W) : IsCompact (Metric.sphere 0 1 ∩ {y | 0 ≤ Q (e.symm y)}) := by
  have : IsModuleTopology ℝ W := isModuleTopologyOfFiniteDimensional
  exact (isCompact_sphere 0 1).inter_right (isClosed_le continuous_const
    ((Q.comp e.symm.toLinearMap).continuous.congr fun y ↦ Q.comp_apply _ y))

section Openness

variable {V F X : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
  [T1Space F] [TopologicalSpace X]

omit [FiniteDimensional ℝ V] [T1Space F] in
/-- In coordinates for a finite basis `b` of `V`, a family of linear maps `L x : V →ₗ[ℝ] F`
depending continuously on `x` at every point of `V` is jointly continuous. -/
private theorem continuous_uncurry_comp_equivFun_symm {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ V) {L : X → V →ₗ[ℝ] F} (hL : ∀ v, Continuous fun x ↦ L x v) :
    Continuous fun p : X × (ι → ℝ) ↦ L p.1 (b.equivFun.symm p.2) := by
  have := Fintype.ofFinite ι
  simp_rw [b.equivFun_symm_apply, map_sum, map_smul]
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_snd).smul ((hL (b i)).comp continuous_fst)

/-- **Negative definiteness on the kernel is an open condition.** For a quadratic form `Q` on a
finite-dimensional real vector space `V` and a family of linear maps `L x : V →ₗ[ℝ] F` into a
Hausdorff real topological vector space, depending continuously on `x` at every point of `V`, the
set of `x` such that `Q` is negative definite on the kernel of `L x` is open. -/
theorem isOpen_setOf_negDef_on_ker (Q : QuadraticForm ℝ V) {L : X → V →ₗ[ℝ] F}
    (hL : ∀ v, Continuous fun x ↦ L x v) :
    IsOpen {x | ∀ v, L x v = 0 → v ≠ 0 → Q v < 0} := by
  -- Work in coordinates `e : V ≃ₗ[ℝ] ℝⁿ`, where the unit sphere is compact.
  let b := Module.finBasis ℝ V
  let e := b.equivFun
  have hG := continuous_uncurry_comp_equivFun_symm b hL
  -- The unit vectors on which `Q` is nonnegative.
  let K := Metric.sphere 0 1 ∩ {c | 0 ≤ Q (e.symm c)}
  have hK : IsCompact K := isCompact_sphere_inter Q e
  have key : {x | ∀ v, L x v = 0 → v ≠ 0 → Q v < 0} = {x | ∀ c ∈ K, L x (e.symm c) ≠ 0} := by
    ext x
    refine ⟨fun h c ⟨hc₁, hc₂⟩ h₀ ↦ ?_, fun h v hv hv₀ ↦ ?_⟩
    · have hc : e.symm c ≠ 0 := by
        rintro hc
        simp [e.symm.map_eq_zero_iff.1 hc] at hc₁
      exact (h _ h₀ hc).not_ge hc₂
    · by_contra! hQ
      exact h _ (norm_inv_smul_mem_sphere_inter Q e hv₀ hQ) (by simp [hv])
  rw [key, isOpen_iff_mem_nhds]
  exact fun x hx ↦ hK.eventually_forall_of_forall_eventually fun c hc ↦
    hG.continuousAt.eventually_ne (hx c hc)

end Openness

/-- **Relative closeness on the cone where `Q ≥ 0`.** Let `Q` be a quadratic form on a
finite-dimensional real vector space `V` and `L x : V →ₗ[ℝ] F` a family of linear maps into a normed
space, depending continuously on `x` at every point of `V`. If `Q` is negative definite on the
kernel of `L x₀`, then for every `r > 0` and every `x` near `x₀`,
`‖L x v - L x₀ v‖ ≤ r ‖L x₀ v‖` for all `v` with `Q v ≥ 0`. -/
theorem eventually_norm_sub_le_mul_norm {V F X : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
    (Q : QuadraticForm ℝ V) {L : X → V →ₗ[ℝ] F} (hL : ∀ v, Continuous fun x ↦ L x v) {x₀ : X}
    (hQ : ∀ v, L x₀ v = 0 → v ≠ 0 → Q v < 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 x₀, ∀ v, 0 ≤ Q v → ‖L x v - L x₀ v‖ ≤ r * ‖L x₀ v‖ := by
  let b := Module.finBasis ℝ V
  let e := b.equivFun
  have hG := continuous_uncurry_comp_equivFun_symm b hL
  have hG₀ : Continuous fun p : X × (Fin (Module.finrank ℝ V) → ℝ) ↦ L x₀ (e.symm p.2) :=
    hG.comp (continuous_const.prodMk continuous_snd)
  -- The strict bound holds at `x₀` on the compact set of unit vectors on which `Q` is nonnegative.
  have key : ∀ᶠ x in 𝓝 x₀, ∀ c ∈ Metric.sphere 0 1 ∩ {c | 0 ≤ Q (e.symm c)},
      ‖L x (e.symm c) - L x₀ (e.symm c)‖ < r * ‖L x₀ (e.symm c)‖ :=
    (isCompact_sphere_inter Q e).eventually_forall_of_forall_eventually fun c ⟨hc₁, hc₂⟩ ↦
      (hG.sub hG₀).norm.continuousAt.eventually_lt (hG₀.norm.const_mul r).continuousAt <| by
        have hc : e.symm c ≠ 0 :=
          e.symm.map_ne_zero_iff.2 (ne_zero_of_mem_unit_sphere ⟨c, hc₁⟩)
        simpa only [Pi.sub_apply, e, sub_self, norm_zero] using
            mul_pos hr (norm_pos_iff.2 fun h ↦ (hQ _ h hc).not_ge hc₂)
  filter_upwards [key] with x hx v hv
  rcases eq_or_ne v 0 with rfl | hv₀
  · simp
  have hv' : 0 < ‖e v‖ := norm_pos_iff.2 (e.map_ne_zero_iff.2 hv₀)
  have := (hx _ (norm_inv_smul_mem_sphere_inter Q e hv₀ hv)).le
  simpa [← smul_sub, norm_smul, mul_left_comm r, hv'] using this

/-- **A strict bound on the cone where `Q ≥ 0` can be improved.** Let `Q` be a quadratic form on a
finite-dimensional real vector space `V`, and `S`, `T` linear maps from `V` to normed spaces. If
`‖S v‖ < r ‖T v‖` for every nonzero `v` with `Q v ≥ 0`, where `r > 0`, then `‖S v‖ ≤ r' ‖T v‖` for
these `v` with some `r'` in `[0, r)`. -/
theorem exists_norm_le_mul_norm_of_norm_lt {V F G : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (Q : QuadraticForm ℝ V) {S : V →ₗ[ℝ] F} {T : V →ₗ[ℝ] G} {r : ℝ} (hr : 0 < r)
    (h : ∀ v, v ≠ 0 → 0 ≤ Q v → ‖S v‖ < r * ‖T v‖) :
    ∃ r' ∈ Set.Ico 0 r, ∀ v, 0 ≤ Q v → ‖S v‖ ≤ r' * ‖T v‖ := by
  let e := (Module.finBasis ℝ V).equivFun
  let K := Metric.sphere 0 1 ∩ {c | 0 ≤ Q (e.symm c)}
  have hK (c) (hc : c ∈ K) : ‖S (e.symm c)‖ < r * ‖T (e.symm c)‖ :=
    h _ (e.symm.map_ne_zero_iff.2 (ne_zero_of_mem_unit_sphere ⟨c, hc.1⟩)) hc.2
  have hT (c) (hc : c ∈ K) : 0 < ‖T (e.symm c)‖ :=
    pos_of_mul_pos_right ((norm_nonneg _).trans_lt (hK c hc)) hr.le
  -- It is enough to bound the ratio on the compact set `K` of unit vectors with `Q ≥ 0`.
  suffices ∃ r' ∈ Set.Ico 0 r, ∀ c ∈ K, ‖S (e.symm c)‖ ≤ r' * ‖T (e.symm c)‖ by
    obtain ⟨r', hr', h'⟩ := this
    refine ⟨r', hr', fun v hv ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv₀
    · simp
    have hv' : 0 < ‖e v‖ := norm_pos_iff.2 (e.map_ne_zero_iff.2 hv₀)
    simpa [norm_smul, mul_left_comm r', hv'] using
      h' _ (norm_inv_smul_mem_sphere_inter Q e hv₀ hv)
  rcases K.eq_empty_or_nonempty with hK₀ | hK₀
  · exact ⟨0, ⟨le_rfl, hr⟩, by simp [hK₀]⟩
  obtain ⟨c, hc, hmax⟩ := (isCompact_sphere_inter Q e).exists_isMaxOn hK₀
    (f := fun c ↦ ‖S (e.symm c)‖ / ‖T (e.symm c)‖) <|
      ((S ∘ₗ e.symm.toLinearMap).continuous_of_finiteDimensional.norm.continuousOn).div
        ((T ∘ₗ e.symm.toLinearMap).continuous_of_finiteDimensional.norm.continuousOn)
        fun c hc ↦ (hT c hc).ne'
  exact ⟨_, ⟨by positivity, (div_lt_iff₀ (hT c hc)).2 (hK c hc)⟩,
    fun d hd ↦ (div_le_iff₀ (hT d hd)).1 (hmax hd)⟩

/-- **Negative definiteness on the kernel gives a norm bound** (Bayer–Macrì–Stellari, Lemma A.4).
If a quadratic form `Q` on a finite-dimensional real seminormed space `V` is negative definite on
the kernel of a linear map `T : V →ₗ[ℝ] F` into a normed space, then there is `C > 0` with
`‖x‖ ≤ C ‖T x‖` for every `x` with `Q x ≥ 0`. -/
theorem exists_norm_le_of_negDef_on_ker {V F : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : QuadraticForm ℝ V)
    {T : V →ₗ[ℝ] F} (hT : ∀ x, T x = 0 → x ≠ 0 → Q x < 0) :
    ∃ C, 0 < C ∧ ∀ x, 0 ≤ Q x → ‖x‖ ≤ C * ‖T x‖ := by
  -- Work in Euclidean coordinates `g`, where the unit sphere is compact.
  let g : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    .ofFinrankEq _ _ finrank_euclideanSpace_fin.symm
  -- `‖T ·‖` is positive on the compact set of unit vectors on which `Q` is nonnegative.
  obtain ⟨m, hm, hmK⟩ := (isCompact_sphere_inter Q g).exists_forall_le'
    (T ∘ₗ g.symm.toLinearMap).continuous_of_finiteDimensional.norm.continuousOn (a := 0)
    fun y ⟨hy₁, hy₂⟩ ↦ norm_pos_iff.2 fun h ↦ (hT (g.symm y) (by simpa using h)
      (by simpa using ne_zero_of_mem_unit_sphere ⟨y, hy₁⟩)).not_ge hy₂
  -- The inverse of `g` is continuous.
  let G := LinearMap.toContinuousLinearMap g.symm.toLinearMap
  refine ⟨(‖G‖ + 1) * m⁻¹, by positivity, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp
  have hx' : 0 < ‖g x‖ := norm_pos_iff.2 (g.map_ne_zero_iff.2 hx₀)
  have h : m ≤ ‖g x‖⁻¹ * ‖T x‖ := by
    simpa [norm_smul] using hmK _ (norm_inv_smul_mem_sphere_inter Q g hx₀ hx)
  rw [le_inv_mul_iff₀ hx', mul_comm, ← le_inv_mul_iff₀ hm] at h
  calc ‖x‖ = ‖G (g x)‖ := by
        simp only [G, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply]
    _ ≤ (‖G‖ + 1) * ‖g x‖ := (G.le_opNorm _).trans (by gcongr; linarith)
    _ ≤ (‖G‖ + 1) * m⁻¹ * ‖T x‖ := by rw [mul_assoc]; gcongr

end QuadraticMap

/-- **A norm bound gives a quadratic form negative definite on the kernel** (Bayer–Macrì–Stellari,
proof of Lemma A.4). For a linear map `T : V →ₗ[ℝ] F` from a finite-dimensional real normed space
into a seminormed space and any `C`, some quadratic form on `V` is negative definite on the kernel
of `T` and nonnegative at every `x` with `‖x‖ ≤ C ‖T x‖`. -/
theorem LinearMap.exists_negDef_on_ker_nonneg_of_norm_le {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (T : V →ₗ[ℝ] F) (C : ℝ) :
    ∃ Q : QuadraticForm ℝ V,
      (∀ x, T x = 0 → x ≠ 0 → Q x < 0) ∧ ∀ x, ‖x‖ ≤ C * ‖T x‖ → 0 ≤ Q x := by
  -- For `C < 0` only `x = 0` satisfies the bound, so the form for `C = 0` does.
  wlog hC : 0 ≤ C generalizing C
  · obtain ⟨Q, hQ, hQ'⟩ := this 0 le_rfl
    exact ⟨Q, hQ, fun x hx ↦ hQ' x (by nlinarith [norm_nonneg x, norm_nonneg (T x)])⟩
  -- Euclidean norms on `V` and on the range of `T`, comparable with the given ones.
  let g : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    .ofFinrankEq finrank_euclideanSpace_fin.symm
  let h : LinearMap.range T ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (LinearMap.range T))) :=
    .ofFinrankEq _ _ finrank_euclideanSpace_fin.symm
  let H := LinearMap.toContinuousLinearMap h.symm.toLinearMap
  have hT (x : V) : ‖T x‖ ≤ ‖H‖ * ‖h (T.rangeRestrict x)‖ := by
    simpa [H] using H.le_opNorm (h (T.rangeRestrict x))
  refine ⟨(‖g.toContinuousLinearMap‖ * C * ‖H‖) ^ 2 •
      (LinearMap.BilinMap.toQuadraticMap (innerₗ _)).comp (h.toLinearMap ∘ₗ T.rangeRestrict) -
    (LinearMap.BilinMap.toQuadraticMap (innerₗ _)).comp g.toLinearMap, fun x hx hx₀ ↦ ?_,
    fun x hx ↦ ?_⟩
  · have : T.rangeRestrict x = 0 := Subtype.ext (by simpa using hx)
    simp [this, hx₀]
  · have hg : ‖g x‖ ≤ ‖g.toContinuousLinearMap‖ * C * ‖T x‖ := by
      simpa [mul_assoc] using (g.toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left (hT x) (mul_nonneg (norm_nonneg g.toContinuousLinearMap) hC)
    simp only [_root_.sub_apply, _root_.smul_apply, QuadraticMap.comp_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply,
      real_inner_self_eq_norm_sq, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv, smul_eq_mul, sub_nonneg, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

namespace LinearMap

section NormBound

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A quadratic form nonnegative on a set, and the norm bound** (Bayer–Macrì–Stellari,
Definitions A.2 and A.3 and Lemma A.4). Let `E` be a finite-dimensional real vector space and let
`L` be an injective linear map from `E` into a normed space, so that `x ↦ ‖L x‖` is a norm on `E`.
For a linear map `T : E →ₗ[ℝ] F` into a normed space and a set `S` in `E`, some quadratic form is
negative definite on the kernel of `T` and nonnegative on `S` exactly when there is `K > 0` with
`‖L x‖ ≤ K ‖T x‖` for every `x ∈ S`. -/
theorem exists_negDef_on_ker_and_nonneg_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →ₗ[ℝ] F) {L : E →ₗ[ℝ] V} (hL : Function.Injective L) (S : Set E) :
    (∃ Q : QuadraticForm ℝ E, (∀ x, T x = 0 → x ≠ 0 → Q x < 0) ∧ ∀ x ∈ S, 0 ≤ Q x) ↔
      ∃ K, 0 < K ∧ ∀ x ∈ S, ‖L x‖ ≤ K * ‖T x‖ := by
  -- Transport to the range of `L`, a finite-dimensional normed space.
  let e := LinearEquiv.ofInjective L hL
  let T' := T ∘ₗ e.symm.toLinearMap
  have he (x : E) : ‖e x‖ = ‖L x‖ := by simp [e]
  have hT (x : E) : T' (e x) = T x := by simp [T']
  refine ⟨fun ⟨Q, hQ, hS⟩ ↦ ?_, fun ⟨K, _, hK⟩ ↦ ?_⟩
  · obtain ⟨K, hK, h⟩ := (Q.comp e.symm.toLinearMap).exists_norm_le_of_negDef_on_ker (T := T')
      fun y hy hy₀ ↦ by
        simpa using hQ (e.symm y) (by simpa [T'] using hy) (by simpa using hy₀)
    refine ⟨K, hK, fun x hx ↦ ?_⟩
    have := h (e x) (by simpa using hS x hx)
    rwa [he, hT] at this
  · obtain ⟨Q, hQ, hQ'⟩ := T'.exists_negDef_on_ker_nonneg_of_norm_le K
    refine ⟨Q.comp e.toLinearMap, fun x hx hx₀ ↦ ?_, fun x hx ↦ ?_⟩
    · simpa using hQ (e x) (by rwa [hT]) (by simpa using hx₀)
    · simpa using hQ' (e x) (by rw [he, hT]; exact hK x hx)

/-- **The norm bound on a set is an open condition.** Let `L` be an injective linear map from a
finite-dimensional real vector space `E` into a normed space, `S` a set in `E`, and
`T x : E →ₗ[ℝ] F` a family of linear maps into a seminormed space, depending continuously on `x` at
every point of `E`. The set of `x` for which some `K > 0` has `‖L v‖ ≤ K ‖T x v‖` for every `v ∈ S`
is open. -/
theorem isOpen_setOf_exists_norm_le {F X : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] {L : E →ₗ[ℝ] V} (hL : Function.Injective L) {T : X → E →ₗ[ℝ] F}
    (hT : ∀ v, Continuous fun x ↦ T x v) (S : Set E) :
    IsOpen {x | ∃ K, 0 < K ∧ ∀ v ∈ S, ‖L v‖ ≤ K * ‖T x v‖} := by
  -- Compose with the norm-preserving map from `F` onto its separation quotient, a normed space.
  let T' (x : X) := (SeparationQuotient.mkCLM ℝ F).toLinearMap ∘ₗ T x
  have hT' (v : E) : Continuous fun x ↦ T' x v :=
    (SeparationQuotient.mkCLM ℝ F).continuous.comp (hT v)
  have h (x : X) (v : E) : ‖T' x v‖ = ‖T x v‖ := by simp [T']
  simp_rw [← h]
  -- Around `x`, a quadratic form `Q ≥ 0` on `S` stays negative definite on the kernel of `T' y`.
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  obtain ⟨Q, hxQ, hQ⟩ := ((T' x).exists_negDef_on_ker_and_nonneg_iff hL S).2 hx
  -- Membership in each of these sets is the condition that defines the set.
  exact ⟨_, fun y hy ↦ ((T' y).exists_negDef_on_ker_and_nonneg_iff hL S).1 ⟨Q, hy, hQ⟩,
    Q.isOpen_setOf_negDef_on_ker hT', hxQ⟩

end NormBound

end LinearMap
