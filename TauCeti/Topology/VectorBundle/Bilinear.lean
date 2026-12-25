/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Positivity and comparison in bilinear bundles

For a finite-rank real vector bundle, strict diagonal positivity is an open condition in the
total space of the bilinear bundle. No symmetry condition is included: symmetric positive forms
are open relative to the symmetric subbundle, rather than in the full bilinear bundle.

Consequently a continuous family of bilinear fields that is positive at one parameter on a
compact subset of the base remains positive there for nearby parameters. This applies to
families of symmetric fields when constructing and perturbing Riemannian metrics. The bundle
fibres need only carry their original topological vector space structures; no background metric
or choice of norms on the fibres is required.

The file also records that pulling back a fixed bilinear form on the model fibre along a
trivialization gives a bilinear field continuous on its base set
(`TauCeti.continuousOn_trivializationAt_pullbackForm`), the local building block for continuous
Riemannian metrics. Conversely, a field of bilinear forms is continuous as soon as its entries
read in every preferred trivialization are continuous on its base set
(`TauCeti.continuous_totalSpaceMk_bilinear_of_continuousOn`); the same holds for forms on the fibres
over the values of a continuous map into the base
(`TauCeti.continuous_totalSpaceMk_bilinear_comp_of_continuousOn`).

`IsCompact.exists_pos_eventually_mul_bilinear_apply_self_le_and_le_mul` gives quantitative openness:
two families positive at one parameter on a compact set have uniform positive two-sided
comparison constants for nearby parameters. Neither symmetry nor a background metric is needed.

The openness proof uses the matrix-cone openness theorem
`TauCeti.isOpen_setOfPred_re_dotProduct_pos`, transported through a basis and the native
iterated hom-bundle trivializations.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Set
open scoped Topology

namespace TauCeti

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- Reading a real bilinear form in a bundle chart preserves and reflects strict diagonal
positivity wherever the chart is defined. -/
@[simp]
theorem forall_inCoordinates_bilinear_apply_self_pos_iff {x₀ x : B}
    (hx : x ∈ (trivializationAt F V x₀).baseSet) (b : V x →L[ℝ] V x →L[ℝ] ℝ) :
    (∀ v : F, v ≠ 0 →
      0 < inCoordinates F V (F →L[ℝ] ℝ) (fun y ↦ V y →L[ℝ] ℝ) x₀ x x₀ x b v v) ↔
      ∀ v : V x, v ≠ 0 → 0 < b v v := by
  let e := (trivializationAt F V x₀).continuousLinearEquivAt ℝ x hx
  have heval (v w : F) :
      inCoordinates F V (F →L[ℝ] ℝ) (fun y ↦ V y →L[ℝ] ℝ) x₀ x x₀ x b v w =
        b (e.symm v) (e.symm w) := by
    rw [inCoordinates_apply_eq₂ hx hx (by simp)]
    simp [e]
  simp only [heval]
  constructor
  · intro h v hv
    simpa using h (e v) (by simpa using hv)
  · intro h v hv
    exact h (e.symm v) (by simpa using hv)

/-- The field of bilinear forms `b ↦ φ (e b ·) (e b ·)` obtained by pulling back a fixed bilinear
form `φ` on the model fibre along the preferred trivialization `e` at `x` is continuous on the base
set of `e`. -/
theorem continuousOn_trivializationAt_pullbackForm (φ : F →L[ℝ] F →L[ℝ] ℝ) (x : B) :
    ContinuousOn
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b
        ((ContinuousLinearMap.precomp ℝ ((trivializationAt F V x).continuousLinearMapAt ℝ b)).comp
          (φ.comp ((trivializationAt F V x).continuousLinearMapAt ℝ b))))
      (trivializationAt F V x).baseSet := by
  rw [Trivialization.continuousOn_section_iff (F := F →L[ℝ] F →L[ℝ] ℝ)
    (E := fun b ↦ V b →L[ℝ] V b →L[ℝ] ℝ) (trivializationAt _ _ x)
    (by simp [hom_trivializationAt_baseSet])]
  -- Read in the corresponding trivialization of the bundle of bilinear forms, the field is the
  -- constant `φ`.
  refine (continuousOn_const (c := φ)).congr fun b hb ↦ ?_
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hb]

variable [FiniteDimensional ℝ F]

/-- Bilinear forms `A x` on the fibres over `b x`, for a continuous map `b : X → B`, depend
continuously on `x` as elements of the bundle of bilinear forms, when for each preferred
trivialization `e` and all `v w` in the model fibre the entry `x ↦ A x (e⁻¹ v) (e⁻¹ w)` is
continuous on the preimage under `b` of the base set of `e`. -/
theorem continuous_totalSpaceMk_bilinear_comp_of_continuousOn {X : Type*} [TopologicalSpace X]
    {b : X → B} (hb : Continuous b) {A : ∀ x, V (b x) →L[ℝ] V (b x) →L[ℝ] ℝ}
    (hA : ∀ (y : B) (v w : F), ContinuousOn
      (fun x ↦ A x ((trivializationAt F V y).symm (b x) v) ((trivializationAt F V y).symm (b x) w))
      (b ⁻¹' (trivializationAt F V y).baseSet)) :
    Continuous fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) (b x) (A x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  set e := trivializationAt F V (b x₀)
  have hU : b ⁻¹' e.baseSet ∈ 𝓝 x₀ :=
    (e.open_baseSet.preimage hb).mem_nhds (mem_baseSet_trivializationAt F V (b x₀))
  rw [continuousAt_hom_bundle]
  refine ⟨hb.continuousAt, ContinuousOn.continuousAt ?_ hU⟩
  -- Read in the chart `e` at `b x₀`, the form at `x` is `(v, w) ↦ A x (e⁻¹ v) (e⁻¹ w)`.
  exact continuousOn_clm_apply.2 fun v ↦ continuousOn_clm_apply.2 fun w ↦
    (hA (b x₀) v w).congr fun x hx ↦ by
      have hx' : b x ∈ (trivializationAt F V (b x₀)).baseSet := hx
      simp [ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply, hx']

/-- A field `A` of bilinear forms on the fibres is continuous, as a section of the bundle of
bilinear forms, when for each preferred trivialization `e` and all `v w` in the model fibre the
entry `b ↦ A b (e⁻¹ v) (e⁻¹ w)` is continuous on the base set of `e`. -/
theorem continuous_totalSpaceMk_bilinear_of_continuousOn {A : ∀ b, V b →L[ℝ] V b →L[ℝ] ℝ}
    (hA : ∀ (x : B) (v w : F), ContinuousOn
      (fun b ↦ A b ((trivializationAt F V x).symm b v) ((trivializationAt F V x).symm b w))
      (trivializationAt F V x).baseSet) :
    Continuous fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun b ↦ V b →L[ℝ] V b →L[ℝ] ℝ) b (A b) :=
  continuous_totalSpaceMk_bilinear_comp_of_continuousOn continuous_id hA

/-- In a finite-rank real bilinear bundle, strict positivity on nonzero diagonal vectors
defines an open subset of the total space. The forms are not required to be symmetric. -/
theorem isOpen_setOf_forall_bilinear_bundle_apply_self_pos :
    IsOpen {z : TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) | ∀ v, v ≠ 0 → 0 < z.snd v v} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hcoord := (continuousAt_hom_bundle (RingHom.id ℝ) _).mp
    (continuousAt_id : ContinuousAt
      (id : TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
        (fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) → _) z)
  have hbase : ∀ᶠ w in 𝓝 z, w.proj ∈ (trivializationAt F V z.proj).baseSet :=
    hcoord.1 ((trivializationAt F V z.proj).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V z.proj))
  have hpos : ∀ᶠ w in 𝓝 z, ∀ v : F, v ≠ 0 →
      0 < inCoordinates F V (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] ℝ)
        z.proj w.proj z.proj w.proj w.snd v v :=
    hcoord.2 (isOpen_setOf_forall_bilinear_apply_self_pos.mem_nhds
      ((forall_inCoordinates_bilinear_apply_self_pos_iff
        (mem_baseSet_trivializationAt F V z.proj) z.snd).mpr hz))
  filter_upwards [hbase, hpos] with w hw hp
  exact (forall_inCoordinates_bilinear_apply_self_pos_iff hw w.snd).mp hp

/-- Positivity of a continuous family of bilinear fields on a compact subset of the base is
an open condition on the parameter. This applies in particular to symmetric metric fields. -/
theorem _root_.IsCompact.isOpen_setOf_forall_mem_forall_bilinear_apply_self_pos
    {P : Type*} [TopologicalSpace P] {K : Set B} (hK : IsCompact K)
    (b : P → ∀ x : B, V x →L[ℝ] V x →L[ℝ] ℝ)
    (hb : Continuous (fun z : P × B ↦
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) z.2 (b z.1 z.2))) :
    IsOpen {p | ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < b p x v v} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  exact hK.eventually_forall_of_forall_eventually fun x hx ↦
    (isOpen_setOf_forall_bilinear_bundle_apply_self_pos.preimage hb).mem_nhds (hp x hx)

end TauCeti

section Comparison

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [FiniteDimensional ℝ F]
  {P : Type*} [TopologicalSpace P] {p₀ : P} {K : Set B}
  {b b₀ : P → ∀ x : K, V x →L[ℝ] V x →L[ℝ] ℝ}

/-- In a finite-rank real vector bundle, if `b` is positive at `p₀` over the compact set `K`,
then a single positive multiple of `b₀` is bounded above by `b` on `K` for all parameters near
`p₀`. Both families need only be continuous at points over `p₀` in the product with `K`;
`b₀` need not be positive. -/
theorem IsCompact.exists_pos_eventually_mul_bilinear_apply_self_le (hK : IsCompact K)
    (hb : ∀ x : K, ContinuousAt (fun q : P × K ↦
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ)
        (q.2 : B) (b q.1 q.2)) (p₀, x))
    (hb₀ : ∀ x : K, ContinuousAt (fun q : P × K ↦
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ)
        (q.2 : B) (b₀ q.1 q.2)) (p₀, x))
    (hpos : ∀ (x : K) (v : V x), v ≠ 0 → 0 < b p₀ x v v) :
    ∃ c > 0, ∀ᶠ p in 𝓝 p₀, ∀ (x : K) (v : V x), c * b₀ p x v v ≤ b p x v v := by
  let d (q : (ℝ × P) × K) := TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
    (E := fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) (q.2 : B) (b q.1.2 q.2 + (-q.1.1) • b₀ q.1.2 q.2)
  have hlocal (x : K) : ContinuousAt d ((0, p₀), x) := by
    have hproj : Continuous (fun q : (ℝ × P) × K ↦ (q.1.2, q.2)) :=
      (continuous_snd.comp continuous_fst).prodMk continuous_snd
    have hscalar : Continuous (fun q : (ℝ × P) × K ↦ -q.1.1) :=
      (continuous_fst.comp continuous_fst).neg
    have hp := hproj.continuousAt (x := ((0, p₀), x))
    have hs := (TauCeti.VectorBundle.continuous_smul ℝ (F →L[ℝ] F →L[ℝ] ℝ)
      (fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ)).continuousAt.comp'
      (hscalar.continuousAt.prodMk ((hb₀ x).comp_of_eq hp rfl))
    exact ((hb x).comp_of_eq hp rfl).add_totalSpace ℝ hs
  -- Positivity of the difference persists jointly in the scalar and family parameters.
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hevent : ∀ᶠ q : ℝ × P in 𝓝 (0, p₀), ∀ (x : K) (v : V x), v ≠ 0 →
      0 < (b q.2 x + (-q.1) • b₀ q.2 x) v v := by
    simpa only [mem_univ, forall_const] using
      (isCompact_univ : IsCompact (univ : Set K)).eventually_forall_of_forall_eventually
        (P := fun q x ↦ ∀ (v : V x), v ≠ 0 → 0 < (b q.2 x + (-q.1) • b₀ q.2 x) v v)
        (x₀ := ((0 : ℝ), p₀)) (fun x _ ↦ (hlocal x).eventually <|
          TauCeti.isOpen_setOf_forall_bilinear_bundle_apply_self_pos.mem_nhds (x := d ((0, p₀), x))
            (by simpa [d] using hpos x))
  -- Choose one positive scalar that works throughout a neighbourhood of the family parameter.
  rw [nhds_prod_eq] at hevent
  obtain ⟨a, ha, u, hu, h⟩ := eventually_prod_iff.mp hevent
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ha
  have hc : a (ε / 2) := hball (by simpa [Real.dist_eq, abs_of_pos hε] using half_lt_self hε)
  refine ⟨ε / 2, half_pos hε, hu.mono fun p hp x v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hle := h hc hp x v hv
    simp only [add_apply, smul_apply, smul_eq_mul, neg_mul] at hle
    linarith

/-- In a finite-rank real vector bundle, two families of bilinear fields positive at `p₀` over
a compact set admit uniform positive two-sided comparison bounds for all parameters near `p₀`.
Continuity is only required at points over `p₀` in the product of the parameter space with the
compact subset. The bounds do not require symmetry or a background fibre norm. -/
theorem IsCompact.exists_pos_eventually_mul_bilinear_apply_self_le_and_le_mul (hK : IsCompact K)
    (hb : ∀ x : K, ContinuousAt (fun q : P × K ↦
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ)
        (q.2 : B) (b q.1 q.2)) (p₀, x))
    (hb₀ : ∀ x : K, ContinuousAt (fun q : P × K ↦
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ)
        (q.2 : B) (b₀ q.1 q.2)) (p₀, x))
    (hpos : ∀ (x : K) (v : V x), v ≠ 0 → 0 < b p₀ x v v)
    (hpos₀ : ∀ (x : K) (v : V x), v ≠ 0 → 0 < b₀ p₀ x v v) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ p in 𝓝 p₀, ∀ (x : K) (v : V x),
      c * b₀ p x v v ≤ b p x v v ∧ b p x v v ≤ C * b₀ p x v v := by
  obtain ⟨c, hc, hl⟩ := hK.exists_pos_eventually_mul_bilinear_apply_self_le hb hb₀ hpos
  obtain ⟨d, hd, hu⟩ := hK.exists_pos_eventually_mul_bilinear_apply_self_le hb₀ hb hpos₀
  refine ⟨c, hc, d⁻¹, inv_pos.mpr hd, (hl.and hu).mono fun p hp x v ↦ ⟨hp.1 x v, ?_⟩⟩
  rw [← div_eq_inv_mul, le_div_iff₀ hd]
  simpa only [mul_comm] using hp.2 x v

end Comparison
