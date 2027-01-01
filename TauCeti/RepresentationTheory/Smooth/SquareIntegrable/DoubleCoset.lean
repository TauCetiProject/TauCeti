/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Basic
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Matrix coefficients on double cosets of compact subgroups

Let `ρ` be a smooth complex representation of a topological group `G`. This file collects the
estimates which relate the square-integrability of the matrix coefficients of `ρ` modulo a normal
subgroup `Z` to the operators `U_g = e_K ∘ ρ(g)` on the invariants `V^K` of compact open subgroups
`K` (`Representation.uOperator`).

If `l` is `K`-invariant, then `l (ρ(g) v) = l (U_g v)`. So an eigenvector `u ∈ V^K` of all the
operators `U_{g ^ n}`, with eigenvalues `c ^ n`, has a matrix coefficient of absolute value
`|c| ^ n` on `K g ^ n K`. If the volumes of these double cosets modulo `Z` grow like `q ^ n`, its
square-integrability gives `|c|² q < 1`. Conversely, on a double coset `K₀ t K₀` of a compact
subgroup `K₀` every matrix coefficient is bounded by finitely many of its translates at `t`.

## Main results

* `Representation.matrixCoefficient_eq_apply_uOperator`: coefficients of `K`-invariant linear forms.
* `Representation.norm_sq_mul_lt_one_of_memLp`: the bound `|c|² q < 1`.
* `Representation.exists_finset_norm_sq_matrixCoefficient_le`: the bound on `K₀ t K₀`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.4.
-/

public section

open DoubleCoset MeasureTheory Module QuotientGroup TauCeti
open scoped Pointwise

/-! ### Indices -/

/-- For a compact subgroup `K₀`, an open subgroup `K ≤ K₀` and any subgroup `Z`, the index
`[K₀ : K₀ ∩ t K₀ t⁻¹ Z]` is at most `[K : K ∩ t K t⁻¹] [K₀ : K]`. -/
theorem Subgroup.relIndex_conjAct_smul_sup_le {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {Z K K₀ : Subgroup G} (hKo : IsOpen (K : Set G)) (hle : K ≤ K₀)
    (hK₀ : IsCompact (K₀ : Set G)) (t : G) :
    (ConjAct.toConjAct t • K₀ ⊔ Z).relIndex K₀ ≤
      (ConjAct.toConjAct t • K).relIndex K * K.relIndex K₀ := by
  have hopen : IsOpen ((ConjAct.toConjAct t • K ⊓ K : Subgroup G) : Set G) := by
    rw [Subgroup.coe_inf, Subgroup.coe_pointwise_smul]
    exact (hKo.smul _).inter hKo
  rw [← Subgroup.inf_relIndex_right (ConjAct.toConjAct t • K),
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right hle]
  exact Subgroup.relIndex_le_of_le_left
    ((inf_le_left.trans (Subgroup.pointwise_smul_le_pointwise_smul_iff.2 hle)).trans le_sup_left)
    (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hopen hK₀)

namespace Representation

variable {G V : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-! ### Smooth vectors -/

section SmoothVectors

variable {A : Type*} [Semiring A] [AddCommMonoid V] [Module A V] {ρ : Representation A G V}

/-- The orbit of a smooth vector under a compact subgroup is finite. -/
theorem finite_image_apply_of_mem_smoothVectors {K₀ : Subgroup G} (hK₀ : IsCompact (K₀ : Set G))
    {v : V} (hv : v ∈ ρ.smoothVectors) : ((fun g ↦ ρ g v) '' (K₀ : Set G)).Finite := by
  have := isCompact_iff_compactSpace.1 hK₀
  have h : IsLocallyConstant fun g : K₀ ↦ (ρ.smoothVectors.toRepresentation g ⟨v, hv⟩ : V) :=
    ((isLocallyConstant_orbit ρ.smoothVectors.toRepresentation ⟨v, hv⟩).comp_continuous
      continuous_subtypeVal).comp Subtype.val
  rw [Set.image_eq_range]
  exact h.range_finite

/-- Finitely many smooth vectors are fixed by all elements of some neighbourhood of `1`. -/
theorem eventually_forall_apply_eq_of_mem_smoothVectors {W : Finset V}
    (hW : ∀ v ∈ W, v ∈ ρ.smoothVectors) : ∀ᶠ g in nhds (1 : G), ∀ v ∈ W, ρ g v = v :=
  (Filter.eventually_all_finset W).2 fun v hv ↦
    (mem_smoothVectors_iff.1 (hW v hv)).mem_nhds (one_mem (ρ.stabilizer v))

end SmoothVectors

/-! ### Bounds on double cosets of a compact subgroup -/

variable [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} [IsSmooth ρ]

/-- **Coefficients on a double coset of a compact subgroup.** For a compact subgroup `K₀`, a smooth
linear form `l` and a vector `v` there are finite sets `L` of smooth linear forms and `W` of vectors
with `|l (ρ(x) v)|² ≤ ∑ |l' (ρ(t) v')|²` for all `t` and all `x ∈ K₀ t K₀`, where the sum is over
`l' ∈ L` and `v' ∈ W`. -/
theorem exists_finset_norm_sq_matrixCoefficient_le {K₀ : Subgroup G} (hK₀ : IsCompact (K₀ : Set G))
    {l : Dual ℂ V} (hl : l ∈ ρ.dual.smoothVectors) (v : V) :
    ∃ (L : Finset (Dual ℂ V)) (W : Finset V), (∀ l' ∈ L, l' ∈ ρ.dual.smoothVectors) ∧
      ∀ t, ∀ x ∈ doubleCoset t (K₀ : Set G) K₀, ‖ρ.matrixCoefficient l v x‖ ^ 2 ≤
        ∑ p ∈ L ×ˢ W, ‖ρ.matrixCoefficient p.1 p.2 t‖ ^ 2 := by
  classical
  have hL := finite_image_apply_of_mem_smoothVectors hK₀ hl
  have hW := finite_image_apply_of_mem_smoothVectors (ρ := ρ) hK₀ (IsSmooth.mem_smoothVectors v)
  refine ⟨hL.toFinset, hW.toFinset, ?_, ?_⟩
  · intro l' hl'
    obtain ⟨g, -, rfl⟩ := hL.mem_toFinset.1 hl'
    exact apply_mem_smoothVectors hl g
  · intro t x hx
    obtain ⟨k, hk, k', hk', rfl⟩ := mem_doubleCoset.1 hx
    have h : ρ.matrixCoefficient l v (k * t * k') =
        ρ.matrixCoefficient (ρ.dual k⁻¹ l) (ρ k' v) t := by
      simp [matrixCoefficient_apply, dual_apply, Module.Dual.transpose_apply]
    rw [h]
    exact Finset.single_le_sum (f := fun p : Dual ℂ V × V ↦ ‖ρ.matrixCoefficient p.1 p.2 t‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mk_mem_product
        (hL.mem_toFinset.2 ⟨k⁻¹, inv_mem hk, rfl⟩) (hW.mem_toFinset.2 ⟨k', hk', rfl⟩))

/-- The coefficient of a `K`-invariant linear form `l` is that of the operator `e_K ∘ ρ(g)`. -/
theorem matrixCoefficient_eq_apply_uOperator {K : Subgroup G} [CompactSpace K]
    (hK : HasUnitProOrder ℂ K) {l : Dual ℂ V}
    (hl : ∀ k ∈ K, ρ.dual k l = l) (v : V) (g : G) :
    ρ.matrixCoefficient l v g = l (ρ.uOperator K hK g v) := by
  rw [matrixCoefficient_apply, uOperator_apply]
  refine (map_smoothAverage_of_forall_apply_eq (ρ.comp K.subtype) hK l fun c ↦ ?_).symm
  have h := LinearMap.congr_fun (hl (c⁻¹ : K) (c⁻¹ : K).property) (ρ g v)
  simpa [dual_apply, Module.Dual.transpose_apply] using h

/-! ### Eigenvectors and square-integrability -/

/-- For a nonzero vector `u` of `V^K`, with `K` compact and open, there is a smooth linear form `l`
such that the coefficient of `l` and `u` has the value `c` on `K g K` for every `g` for which `u` is
an eigenvector of `e_K ∘ ρ(g)` with eigenvalue `c`. -/
theorem exists_forall_mem_doubleCoset_matrixCoefficient_eq {K : Subgroup G} [CompactSpace K]
    (hKo : IsOpen (K : Set G)) (hK : HasUnitProOrder ℂ K)
    {u : invariants (ρ.comp K.subtype)} (hu : u ≠ 0) :
    ∃ l ∈ ρ.dual.smoothVectors, ∀ g, ∀ x ∈ doubleCoset g (K : Set G) K, ∀ c : ℂ,
      ρ.invariantsUOperator K hK g u = c • u → ρ.matrixCoefficient l u x = c := by
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Dual ℂ (invariants (ρ.comp K.subtype)), l₀ u = 1 := by
    obtain ⟨l₀, hl₀⟩ := not_forall.1 ((Module.forall_dual_apply_eq_zero_iff ℂ u).not.2 hu)
    exact ⟨(l₀ u)⁻¹ • l₀, by simp [hl₀]⟩
  let P : V →ₗ[ℂ] invariants (ρ.comp K.subtype) :=
    (smoothAverage (ρ.comp K.subtype) hK).codRestrict _ (smoothAverage_apply_mem_invariants _ hK)
  refine ⟨l₀ ∘ₗ P, ρ.dual.mem_smoothVectors_iff_exists_openSubgroup.2 ⟨⟨K, hKo⟩, fun k hk ↦ ?_⟩,
    fun g x hx c hc ↦ ?_⟩
  · refine LinearMap.ext fun v ↦ ?_
    exact congrArg l₀ (Subtype.ext (smoothAverage_apply_apply (ρ.comp K.subtype) hK
      ⟨k⁻¹, inv_mem hk⟩ v))
  · obtain ⟨k, hk, k', hk', rfl⟩ := mem_doubleCoset.1 hx
    have h : P (ρ (k * g * k') u) = ρ.invariantsUOperator K hK g u := Subtype.ext <| by
      rw [coe_invariantsUOperator_apply,
        ← uOperator_mul_mul_apply_of_mem ρ K hK hk hk' g u.property, uOperator_apply]
      rfl
    rw [matrixCoefficient_apply, LinearMap.comp_apply, h, hc, map_smul, hl₀, smul_eq_mul, mul_one]

variable {Z : Subgroup G} [Z.Normal] [MeasurableSpace G] {μ : Measure (G ⧸ Z)}

omit [TopologicalSpace G] [SeparatelyContinuousMul G] in
/-- The images in `G ⧸ Z` of two double cosets of `K` are disjoint if their measures differ. -/
private theorem disjoint_image_mk_doubleCoset {K : Subgroup G} {g g' : G}
    (h : μ (mk '' doubleCoset g K K) ≠ μ (mk '' doubleCoset g' K K)) :
    Disjoint (mk '' doubleCoset g K K : Set (G ⧸ Z)) (mk '' doubleCoset g' K K) := by
  by_contra hd
  rw [← coe_mk', image_doubleCoset, image_doubleCoset, ← Subgroup.coe_map] at h hd
  exact h (congrArg μ (eq_of_not_disjoint hd))

variable [BorelSpace (G ⧸ Z)]

/-- **Growth of eigenvalues from square-integrability.** Let the matrix coefficients of `ρ` be
square-integrable modulo `Z`, and let `u ≠ 0` be a vector of `V^K`, for a compact open subgroup `K`,
with `e_K (ρ(g ^ n) u) = c ^ n u` for all `n`. If the volume of `K g ^ n K` modulo `Z` is `q ^ n`
times that of `K`, with `q > 1`, then `|c|² q < 1`. -/
theorem norm_sq_mul_lt_one_of_memLp (h : HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ Z.subtype)
    (hL : ∀ l ∈ ρ.dual.smoothVectors, ∀ v, MemLp (h.normCoeffMod l v) 2 μ)
    {K : Subgroup G} [CompactSpace K] (hKo : IsOpen (K : Set G)) (hK : HasUnitProOrder ℂ K)
    {u : invariants (ρ.comp K.subtype)} (hu : u ≠ 0) {g : G} {c : ℂ}
    (hc : ∀ n : ℕ, ρ.invariantsUOperator K hK (g ^ n) u = c ^ n • u) {q : ℝ} (hq : 1 < q)
    (h0 : 0 < μ.real (mk '' (K : Set G)))
    (hμ : ∀ n : ℕ, μ.real (mk '' doubleCoset (g ^ n) K K) = q ^ n * μ.real (mk '' (K : Set G))) :
    ‖c‖ ^ 2 * q < 1 := by
  obtain ⟨l, hl, hlc⟩ := exists_forall_mem_doubleCoset_matrixCoefficient_eq hKo hK hu
  have hopen (n : ℕ) : IsOpen (mk '' doubleCoset (g ^ n) (K : Set G) K : Set (G ⧸ Z)) := by
    refine isOpenMap_coe _ ?_
    rw [doubleCoset]
    exact hKo.mul_left
  have hd : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      (mk '' doubleCoset (g ^ n) (K : Set G) K : Set (G ⧸ Z))) := fun n n' hn ↦ by
    refine disjoint_image_mk_doubleCoset (μ := μ) fun he ↦ hn ?_
    have h1 := congrArg ENNReal.toReal he
    rw [← measureReal_def, ← measureReal_def, hμ, hμ] at h1
    exact pow_right_injective₀ (zero_lt_one.trans hq) hq.ne' (mul_right_cancel₀ h0.ne' h1)
  have hs := (hasSum_integral_iUnion (fun n ↦ (hopen n).measurableSet) hd
    (hL l hl u).integrable_sq.integrableOn).summable
  have hint (n : ℕ) : ∫ x in mk '' doubleCoset (g ^ n) (K : Set G) K, h.normCoeffMod l u x ^ 2 ∂μ =
      μ.real (mk '' (K : Set G)) * (‖c‖ ^ 2 * q) ^ n := by
    rw [setIntegral_congr_fun (g := fun _ ↦ (‖c‖ ^ n) ^ 2) (hopen n).measurableSet,
      setIntegral_const, hμ, smul_eq_mul]
    · ring
    · rintro _ ⟨x, hx, rfl⟩
      simp [hlc _ x hx _ (hc n)]
  simp only [hint] at hs
  have h1 := summable_geometric_iff_norm_lt_one.1 ((summable_mul_left_iff h0.ne').1 hs)
  rwa [Real.norm_of_nonneg (by positivity)] at h1

end Representation
