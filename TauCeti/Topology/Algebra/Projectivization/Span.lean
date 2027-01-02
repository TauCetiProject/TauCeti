/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Topology.Algebra.Projectivization.PGL
public import TauCeti.Topology.Algebra.Projectivization.Ray

/-!
# Projective spans and dimensions

Following `HigherTeichmullerTheoryDictionary` §1.1, the projective span of a subset `A` of `ℙ(V)` is
`ℙ(W)`, where `W` is the linear span of the lifts of the points of `A`; the span of a subset of the
sphere of rays is `S(W)` defined the same way, and the dimension of `A` is `dim W - 1`.

The span is monotone and idempotent; the projection `π : S(V) → ℙ(V)` carries ray spans to
projective spans, and `GL(V)` and `PGL(V)` carry spans to spans. A projective point has span
itself, and the empty set has empty span.

## Main definitions

* `Projectivization.spanSubmodule`: the linear span in `V` of the lines in `A ⊆ ℙ(V)`.
* `Projectivization.projectiveSpan`: the projective span `ℙ(W)` of `A ⊆ ℙ(V)`.
* `Projectivization.projectiveDimension`: `dim W - 1` for `A ⊆ ℙ(V)`.
* `Module.Ray.raySpanSubmodule`, `Module.Ray.raySpan`: the same for `A ⊆ S(V)`.
* `Module.Ray.rayDimension`: `dim W - 1` for `A ⊆ S(V)`.

## Main results

* `Projectivization.subset_projectiveSpan`, `projectiveSpan_mono`, `projectiveSpan_idem`.
* `Projectivization.projectiveSpan_singleton`, `projectiveSpan_empty`.
* `Projectivization.smul_projectiveSpan`, `Projectivization.smul_projectiveSpan_pgl`.
* `Projectivization.raySpan_eq_preimage_projectiveSpan`: `S(W) = π⁻¹(ℙ(W))`.
* `Module.Ray.subset_raySpan`, `raySpan_mono`, `raySpan_idem`, `smul_raySpan`.
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization
open scoped Pointwise
open Projectivization

namespace Projectivization

section Span

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The linear span in `V` of the lines in a subset of `ℙ(V)`. -/
@[expose]
noncomputable def spanSubmodule (A : Set (ℙ ℝ V)) : Submodule ℝ V :=
  Submodule.span ℝ {v : V | ∃ x ∈ A, v ∈ (x.submodule : Set V)}

/-- **The projective span** of `A ⊆ ℙ(V)`: the points whose line lies in the linear span of the
lines in `A`. -/
@[expose]
noncomputable def projectiveSpan (A : Set (ℙ ℝ V)) : Set (ℙ ℝ V) :=
  {x | x.submodule ≤ spanSubmodule A}

/-- The dimensions of the projective span of `A ⊆ ℙ(V)`: `dim W - 1`. -/
@[expose]
noncomputable def projectiveDimension (A : Set (ℙ ℝ V)) : ℤ :=
  (Module.finrank ℝ (spanSubmodule A) : ℤ) - 1

/-- Every point of `A` lies in its projective span. -/
theorem subset_projectiveSpan (A : Set (ℙ ℝ V)) : A ⊆ projectiveSpan A := by
  intro x hx
  rw [projectiveSpan, mem_ofPred_eq, spanSubmodule, ← Submodule.span_eq (x.submodule)]
  exact Submodule.span_mono fun v hv => ⟨x, hx, hv⟩

/-- The span of the lines in `A` is monotone in `A`. -/
theorem spanSubmodule_mono {A B : Set (ℙ ℝ V)} (h : A ⊆ B) :
    spanSubmodule A ≤ spanSubmodule B := by
  apply Submodule.span_mono
  rintro v ⟨x, hx, hv⟩
  exact ⟨x, h hx, hv⟩

/-- The projective span is monotone. -/
theorem projectiveSpan_mono {A B : Set (ℙ ℝ V)} (h : A ⊆ B) :
    projectiveSpan A ⊆ projectiveSpan B := fun _ hx =>
  hx.trans (spanSubmodule_mono h)

/-- The linear span of the projective span is the linear span. -/
theorem spanSubmodule_projectiveSpan (A : Set (ℙ ℝ V)) :
    spanSubmodule (projectiveSpan A) = spanSubmodule A := by
  apply le_antisymm
  · rw [spanSubmodule, Submodule.span_le]
    rintro v ⟨x, hx, hv⟩
    rw [projectiveSpan, mem_ofPred_eq] at hx
    exact hx hv
  · exact spanSubmodule_mono (subset_projectiveSpan A)

/-- The projective span is idempotent. -/
theorem projectiveSpan_idem (A : Set (ℙ ℝ V)) :
    projectiveSpan (projectiveSpan A) = projectiveSpan A := by
  apply Subset.antisymm
  · intro x hx
    rw [projectiveSpan, mem_ofPred_eq] at hx ⊢
    rwa [spanSubmodule_projectiveSpan A] at hx
  · exact subset_projectiveSpan (projectiveSpan A)

/-- The empty set has empty projective span. -/
theorem projectiveSpan_empty : projectiveSpan (∅ : Set (ℙ ℝ V)) = ∅ := by
  have hspan : spanSubmodule (∅ : Set (ℙ ℝ V)) = ⊥ := by
    simp [spanSubmodule]
  ext x
  rw [projectiveSpan, mem_ofPred_eq, hspan, mem_empty_iff_false, iff_false]
  intro h
  have hx := x.finrank_submodule
  have hbot : x.submodule = ⊥ := le_bot_iff.mp h
  rw [hbot] at hx
  simp at hx

/-- A point spans itself. -/
theorem projectiveSpan_singleton (x : ℙ ℝ V) : projectiveSpan {x} = {x} := by
  apply Subset.antisymm
  · intro y hy
    rw [projectiveSpan, mem_ofPred_eq] at hy
    have hspan : spanSubmodule {x} = x.submodule := by
      simp [spanSubmodule]
    rw [hspan] at hy
    have heq : y.submodule = x.submodule :=
      Submodule.eq_of_le_of_finrank_eq hy (by rw [y.finrank_submodule, x.finrank_submodule])
    exact Projectivization.submodule_injective heq
  · exact subset_projectiveSpan {x}

/-- Moving a line by `g ∈ GL(V)` moves its line by the underlying endomorphism. -/
theorem submodule_smul_gl (g : LinearMap.GeneralLinearGroup ℝ V) (x : ℙ ℝ V) :
    (g • x).submodule = x.submodule.map (g : Module.End ℝ V) := by
  induction x using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.smul_mk, submodule_mk, submodule_mk]
    rw [Submodule.map_span]
    congr 1
    ext w
    simp only [Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro rfl
      exact ⟨v, rfl, rfl⟩
    · rintro ⟨y, rfl, rfl⟩
      rfl

/-- The linear span of a projectively moved set is the image of its linear span. -/
theorem spanSubmodule_smul_gl (g : LinearMap.GeneralLinearGroup ℝ V) (A : Set (ℙ ℝ V)) :
    spanSubmodule (g • A) = (spanSubmodule A).map (g : Module.End ℝ V) := by
  have hUnion : {v : V | ∃ x ∈ g • A, v ∈ (x.submodule : Set V)} =
      (fun v : V => (g : Module.End ℝ V) v) ''
        {w : V | ∃ y ∈ A, w ∈ (y.submodule : Set V)} := by
    ext v
    constructor
    · rintro ⟨x, hx, hv⟩
      rw [Set.mem_smul_set] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [submodule_smul_gl] at hv
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      exact ⟨w, ⟨y, hy, hw⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rcases hw with ⟨y, hy, hw⟩
      refine ⟨g • y, ?_, ?_⟩
      · exact Set.mem_smul_set.mpr ⟨y, hy, rfl⟩
      · rw [submodule_smul_gl]
        exact Submodule.mem_map.mpr ⟨w, hw, rfl⟩
  rw [spanSubmodule, spanSubmodule, hUnion, Submodule.map_span]

end Span

section PGL

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- **`GL(V)` carries projective spans to projective spans.** -/
theorem smul_projectiveSpan_gl (g : LinearMap.GeneralLinearGroup ℝ V)
    (A : Set (ℙ ℝ V)) :
    g • projectiveSpan A = projectiveSpan (g • A) := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    rw [projectiveSpan, mem_ofPred_eq] at hy ⊢
    rw [submodule_smul_gl, spanSubmodule_smul_gl]
    exact Submodule.map_mono hy
  · intro x hx
    refine ⟨g⁻¹ • x, ?_, by simp⟩
    rw [projectiveSpan, mem_ofPred_eq]
    rw [projectiveSpan, mem_ofPred_eq, spanSubmodule_smul_gl] at hx
    have hmap : x.submodule ≤ (spanSubmodule A).map (g : Module.End ℝ V) := hx
    rw [submodule_smul_gl]
    calc x.submodule.map ((g⁻¹ : LinearMap.GeneralLinearGroup ℝ V) : Module.End ℝ V)
        ≤ ((spanSubmodule A).map (g : Module.End ℝ V)).map
            ((g⁻¹ : LinearMap.GeneralLinearGroup ℝ V) : Module.End ℝ V) :=
          Submodule.map_mono hmap
      _ = spanSubmodule A := by
        rw [← Submodule.map_comp]
        have hcomp : ((g⁻¹ : LinearMap.GeneralLinearGroup ℝ V) : Module.End ℝ V).comp
            (g : Module.End ℝ V) = LinearMap.id := by
          ext v
          change g⁻¹ • (g • v) = v
          simp
        rw [hcomp, Submodule.map_id]

omit [FiniteDimensional ℝ V] in
/-- The projection `π` is equivariant for the action of `GL(V)`. -/
theorem rayProjection_smul_gl (g : LinearMap.GeneralLinearGroup ℝ V) (x : Module.Ray ℝ V) :
    rayProjection (g • x) = g • rayProjection x := by
  induction x using Module.Ray.ind with
  | h v hv =>
    rw [smul_rayOfNeZero, rayProjection_rayOfNeZero, rayProjection_rayOfNeZero,
      Projectivization.smul_mk]

omit [FiniteDimensional ℝ V] in
/-- **`PGL(V)` carries projective spans to projective spans.** -/
theorem smul_projectiveSpan_pgl (g : TauCeti.PGL V) (A : Set (ℙ ℝ V)) :
    g • projectiveSpan A = projectiveSpan (g • A) := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    have h1 : (QuotientGroup.mk g : TauCeti.PGL V) • projectiveSpan A =
        g • projectiveSpan A := by
      ext x
      simp only [Set.mem_smul_set_iff_inv_smul_mem]
      rw [← QuotientGroup.mk_inv (Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)) g]
      rfl
    have h2 : (QuotientGroup.mk g : TauCeti.PGL V) • A = g • A := by
      ext x
      simp only [Set.mem_smul_set_iff_inv_smul_mem]
      rw [← QuotientGroup.mk_inv (Subgroup.center (LinearMap.GeneralLinearGroup ℝ V)) g]
      rfl
    rw [h1, h2, smul_projectiveSpan_gl]

end PGL

end Projectivization

namespace Module.Ray

section RaySpan

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The linear span of all nonzero vectors whose rays lie in `A ⊆ S(V)`. -/
@[expose]
noncomputable def raySpanSubmodule (A : Set (Module.Ray ℝ V)) : Submodule ℝ V :=
  Submodule.span ℝ {v : V | ∃ hv : v ≠ 0, rayOfNeZero ℝ v hv ∈ A}

/-- **The span of a subset of the sphere of rays**: the rays lying in the linear span of the
lifts of `A`. -/
@[expose]
noncomputable def raySpan (A : Set (Module.Ray ℝ V)) : Set (Module.Ray ℝ V) :=
  {x | x.someVector ∈ raySpanSubmodule A}

/-- The dimension of the span of `A ⊆ S(V)`: `dim W - 1`. -/
@[expose]
noncomputable def rayDimension (A : Set (Module.Ray ℝ V)) : ℤ :=
  (Module.finrank ℝ (raySpanSubmodule A) : ℤ) - 1

omit [FiniteDimensional ℝ V] in
/-- The ray `[v]₊` lies in the span of `A` exactly when `v` lies in the linear span of the lifts
of `A`. -/
theorem mem_raySpan_iff {A : Set (Module.Ray ℝ V)} {v : V} (hv : v ≠ 0) :
    rayOfNeZero ℝ v hv ∈ raySpan A ↔ v ∈ raySpanSubmodule A := by
  obtain ⟨r, hr, hrv⟩ := Module.Ray.exists_pos_someVector_eq_smul
    (x := rayOfNeZero ℝ v hv) hv rfl
  change (rayOfNeZero ℝ v hv).someVector ∈ raySpanSubmodule A ↔ v ∈ raySpanSubmodule A
  rw [hrv]
  constructor
  · intro h
    have := (raySpanSubmodule A).smul_mem r⁻¹ h
    simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using this
  · intro h
    exact (raySpanSubmodule A).smul_mem r h

omit [FiniteDimensional ℝ V] in
/-- The linear span of the ray span is the span of the projective image. -/
theorem raySpanSubmodule_eq_spanSubmodule_image (A : Set (Module.Ray ℝ V)) :
    raySpanSubmodule A = Projectivization.spanSubmodule (rayProjection '' A) := by
  apply le_antisymm
  · rw [raySpanSubmodule, Submodule.span_le]
    rintro v ⟨hv, hA⟩
    apply Submodule.subset_span
    refine ⟨rayProjection (rayOfNeZero ℝ v hv), Set.mem_image_of_mem _ hA, ?_⟩
    rw [rayProjection_rayOfNeZero, Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self v
  · rw [Projectivization.spanSubmodule, Submodule.span_le]
    rintro v ⟨x, hx, hv⟩
    obtain ⟨y, hyA, rfl⟩ := hx
    rw [rayProjection_someVector, Projectivization.submodule_mk] at hv
    change v ∈ (ℝ ∙ y.someVector : Submodule ℝ V) at hv
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨a, rfl⟩ := hv
    exact (raySpanSubmodule A).smul_mem a (Submodule.subset_span ⟨y.someVector_ne_zero, by
      rw [Module.Ray.someVector_ray]; exact hyA⟩)

omit [FiniteDimensional ℝ V] in
/-- The preimage under `π` of a projective span is the ray span of the preimage. -/
theorem rayProjection_preimage_projectiveSpan (A : Set (ℙ ℝ V)) :
    rayProjection ⁻¹' projectiveSpan A = raySpan (rayProjection ⁻¹' A) := by
  ext x
  rw [mem_preimage, Projectivization.projectiveSpan, mem_ofPred_eq, raySpan, mem_ofPred_eq,
    raySpanSubmodule_eq_spanSubmodule_image (rayProjection ⁻¹' A),
    Set.image_preimage_eq _ rayProjection_surjective]
  rw [rayProjection_someVector, Projectivization.submodule_mk,
    Submodule.span_singleton_le_iff_mem]

omit [FiniteDimensional ℝ V] in
/-- A `GL(V)`-equivariant positive scalar multiple of the chosen representative of `g • x`. -/
theorem exists_pos_someVector_smul_eq (g : LinearMap.GeneralLinearGroup ℝ V)
    (x : Module.Ray ℝ V) :
    ∃ r : ℝ, 0 < r ∧ (g • x).someVector = r • (g • x.someVector) := by
  have hx : g • x.someVector ≠ 0 := (smul_ne_zero_iff_ne g).2 x.someVector_ne_zero
  have h : rayOfNeZero ℝ (g • x.someVector) hx = g • x := by
    conv_rhs => rw [← Module.Ray.someVector_ray x]
    exact (smul_rayOfNeZero g x.someVector x.someVector_ne_zero).symm
  obtain ⟨r, hr, hrv⟩ := Module.Ray.exists_pos_someVector_eq_smul (x := g • x) hx h
  exact ⟨r, hr, hrv⟩

omit [FiniteDimensional ℝ V] in
/-- The linear span of a `GL(V)`-moved set of rays is the image of its linear span. -/
theorem raySpanSubmodule_smul_gl (g : LinearMap.GeneralLinearGroup ℝ V)
    (A : Set (Module.Ray ℝ V)) :
    raySpanSubmodule (g • A) = (raySpanSubmodule A).map (g : Module.End ℝ V) := by
  rw [raySpanSubmodule_eq_spanSubmodule_image, raySpanSubmodule_eq_spanSubmodule_image]
  have himg : rayProjection '' (g • A) = g • (rayProjection '' A) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨z, hz, rfl⟩
      exact ⟨rayProjection z, ⟨z, hz, rfl⟩, (rayProjection_smul_gl g z).symm⟩
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨g • y, ⟨y, hy, rfl⟩, rayProjection_smul_gl g y⟩
  rw [himg, Projectivization.spanSubmodule_smul_gl]

omit [FiniteDimensional ℝ V] in
/-- **`GL(V)` carries ray spans to ray spans.** -/
theorem smul_raySpan_gl (g : LinearMap.GeneralLinearGroup ℝ V)
    (A : Set (Module.Ray ℝ V)) :
    g • raySpan A = raySpan (g • A) := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    rw [raySpan, mem_ofPred_eq] at hy
    rw [raySpan, mem_ofPred_eq, raySpanSubmodule_smul_gl]
    obtain ⟨r, _, hrv⟩ := exists_pos_someVector_smul_eq g y
    rw [hrv]
    exact (raySpanSubmodule A).map (g : Module.End ℝ V) |>.smul_mem r
      (Submodule.mem_map.mpr ⟨y.someVector, hy, rfl⟩)
  · intro x hx
    refine ⟨g⁻¹ • x, ?_, by simp⟩
    rw [raySpan, mem_ofPred_eq, raySpanSubmodule_smul_gl] at hx
    obtain ⟨r, _, hrv⟩ := exists_pos_someVector_smul_eq g⁻¹ x
    rw [raySpan, mem_ofPred_eq]
    have hmem : g⁻¹ • x.someVector ∈ raySpanSubmodule A := by
      have hx' : x.someVector ∈ (raySpanSubmodule A).map (g : Module.End ℝ V) := hx
      have := Submodule.mem_map.mp hx'
      obtain ⟨w, hw, hwv⟩ := this
      have hcancel : g⁻¹ • x.someVector = w := by
        rw [← hwv]
        change g⁻¹ • (g • w) = w
        simp
      rwa [hcancel]
    rw [hrv]
    exact (raySpanSubmodule A).smul_mem r hmem

omit [FiniteDimensional ℝ V] in
/-- Every ray in `A` lies in its span. -/
theorem subset_raySpan (A : Set (Module.Ray ℝ V)) : A ⊆ raySpan A := by
  intro x hx
  rw [raySpan, mem_ofPred_eq]
  exact Submodule.subset_span ⟨x.someVector_ne_zero, by
    simpa [Module.Ray.someVector_ray x] using hx⟩

omit [FiniteDimensional ℝ V] in
/-- Monotonicity of the linear span associated with a set of rays. -/
theorem raySpanSubmodule_mono {A B : Set (Module.Ray ℝ V)} (h : A ⊆ B) :
    raySpanSubmodule A ≤ raySpanSubmodule B :=
  Submodule.span_mono fun _ ⟨hv, hray⟩ => ⟨hv, h hray⟩

omit [FiniteDimensional ℝ V] in
/-- The ray span is monotone. -/
theorem raySpan_mono {A B : Set (Module.Ray ℝ V)} (h : A ⊆ B) :
    raySpan A ⊆ raySpan B := fun _ hx => raySpanSubmodule_mono h hx

omit [FiniteDimensional ℝ V] in
/-- The linear span of the ray span is the original linear span. -/
theorem raySpanSubmodule_raySpan (A : Set (Module.Ray ℝ V)) :
    raySpanSubmodule (raySpan A) = raySpanSubmodule A := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨hv, hray⟩
    rw [mem_raySpan_iff] at hray
    exact hray
  · apply Submodule.span_le.mpr
    rintro v ⟨hv, hmem⟩
    rw [raySpanSubmodule]
    refine Submodule.subset_span ⟨hv, ?_⟩
    rw [mem_raySpan_iff]
    exact Submodule.subset_span ⟨hv, hmem⟩

omit [FiniteDimensional ℝ V] in
/-- The ray span is idempotent. -/
theorem raySpan_idem (A : Set (Module.Ray ℝ V)) : raySpan (raySpan A) = raySpan A := by
  apply Subset.antisymm
  · intro x hx
    rw [raySpan, mem_ofPred_eq] at hx ⊢
    rwa [raySpanSubmodule_raySpan A] at hx
  · exact subset_raySpan (raySpan A)

omit [FiniteDimensional ℝ V] in
/-- The empty set spans no ray. -/
theorem raySpan_empty : raySpan (∅ : Set (Module.Ray ℝ V)) = ∅ := by
  ext x
  rw [raySpan, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hx
  have h0 : raySpanSubmodule (∅ : Set (Module.Ray ℝ V)) = ⊥ := by
    simp [raySpanSubmodule]
  rw [h0] at hx
  have hzero : x.someVector = 0 := by simp_all
  exact x.someVector_ne_zero hzero

omit [FiniteDimensional ℝ V] in
/-- The linear span of the lifts of a single ray is the line of that ray. -/
theorem raySpanSubmodule_singleton (x : Module.Ray ℝ V) :
    raySpanSubmodule {x} = Submodule.span ℝ {x.someVector} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨hv, hx⟩
    rw [mem_singleton_iff] at hx
    have hsame : SameRay ℝ v x.someVector := by
      rw [← Module.Ray.someVector_ray x] at hx
      exact (ray_eq_iff hv x.someVector_ne_zero).mp hx
    obtain ⟨r, _, hrv⟩ := hsame.exists_pos_right hv x.someVector_ne_zero
    rw [hrv]
    exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  · apply Submodule.span_le.mpr
    rintro v hv
    rw [mem_singleton_iff] at hv
    rw [hv]
    exact Submodule.subset_span ⟨x.someVector_ne_zero, by
      rw [Module.Ray.someVector_ray]; exact mem_singleton x⟩

omit [FiniteDimensional ℝ V] in
/-- The span of a single ray is the antipodal pair of rays on its line. -/
theorem raySpan_singleton (x : Module.Ray ℝ V) : raySpan {x} = {x, -x} := by
  apply Subset.antisymm
  · intro y hy
    rw [raySpan, mem_ofPred_eq, raySpanSubmodule_singleton,
      Submodule.mem_span_singleton] at hy
    obtain ⟨a, ha⟩ := hy
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact y.someVector_ne_zero (by simpa using ha.symm)
    have hra : rayOfNeZero ℝ y.someVector y.someVector_ne_zero =
        rayOfNeZero ℝ (a • x.someVector) (smul_ne_zero ha0 x.someVector_ne_zero) := by
      rw [ray_eq_iff, ha]
    rw [← Module.Ray.someVector_ray y, hra, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · right
      have hb : 0 < -a := by linarith
      have hspin : a • x.someVector = (-a) • (-x.someVector) := by
        simp [smul_neg, neg_smul]
      conv_rhs => rw [← Module.Ray.someVector_ray x, neg_rayOfNeZero]
      rw [ray_eq_iff, hspin]
      exact SameRay.sameRay_pos_smul_left (R := ℝ) (-x.someVector) hb
    · left
      conv_rhs => rw [← Module.Ray.someVector_ray x]
      rw [ray_eq_iff]
      exact SameRay.sameRay_pos_smul_left (R := ℝ) x.someVector hpos
  · intro y hy
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hxy | hxy
    · rw [hxy]
      exact subset_raySpan {x} (mem_singleton x)
    · rw [hxy]
      have h : (-x : Module.Ray ℝ V) =
          rayOfNeZero ℝ (-x.someVector) (neg_ne_zero.2 x.someVector_ne_zero) := by
        conv_lhs => rw [← Module.Ray.someVector_ray x, neg_rayOfNeZero]
      rw [h, mem_raySpan_iff, raySpanSubmodule_singleton]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self x.someVector)

end RaySpan

end Module.Ray

end
