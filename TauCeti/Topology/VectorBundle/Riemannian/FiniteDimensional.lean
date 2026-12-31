/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.MapSubmodule
import TauCeti.Analysis.InnerProductSpace.Spectral.Relative
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Riemannian metrics on finite-dimensional fibres

A `Bundle.RiemannianMetric` on a family of topological vector spaces `E b` is a family of inner
products on the fibres which defines their given topology: besides symmetry and positivity, its
quadratic forms must be continuous at `0` and have von Neumann bounded unit balls. When every
fibre is a finite-dimensional Hausdorff topological vector space, these two topological conditions
are automatic: a positive definite symmetric bilinear form on such a space is, in suitable linear
coordinates, the Euclidean inner product, and linear maps between finite-dimensional Hausdorff
spaces are continuous
(`LinearMap.BilinForm.exists_continuousLinearEquiv_euclideanSpace_apply_self`). So any family
of positive definite symmetric bilinear forms is a Riemannian metric
(`Bundle.RiemannianMetric.ofFiniteDimensional`), and conditions on the inner products of
Riemannian metrics reduce to conditions on positive definite symmetric forms, fibre by fibre
(`Bundle.RiemannianMetric.exists_forall_toBilinForm_inner_iff`) or at a single fibre
(`Bundle.RiemannianMetric.exists_toBilinForm_inner_iff`).

This applies for instance to fibres that carry a topology but no norm, such as the normal spaces
of an embedding and their subspaces, where it gives fibre norms compatible with the existing
topology. For submodule fibres, which already carry their own topology instance, these norms must
be installed directly through `InnerProductSpace.Core.toNormedAddCommGroupOfTopology`;
`Bundle.RiemannianBundle` serves only fibres where its scoped norm instance applies.

The closed balls of a Riemannian metric in a finite-dimensional subspace of a fibre are compact
(`Bundle.RiemannianMetric.isCompact_setOf_sqrt_inner_le`); here the fibre itself may have infinite
dimension.

A finite-dimensional fibre, with the inner product of a Riemannian metric, is isometric to every
inner product space of the same dimension, by a map which carries two given orthogonal complementary
subspaces to a given subspace and its orthogonal complement
(`Bundle.RiemannianMetric.exists_continuousLinearEquiv_mem_iff`).
-/

public section

noncomputable section

namespace Bundle.RiemannianMetric

/-- The closed balls of a Riemannian metric in a finite-dimensional subspace of a fibre are
compact. -/
theorem isCompact_setOf_sqrt_inner_le {B : Type*} {E : B → Type*}
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
    (g : RiemannianMetric E) {b : B} (p : Submodule ℝ (E b)) [FiniteDimensional ℝ p] (r : ℝ) :
    IsCompact {v : p | √(g.inner b v v) ≤ r} := by
  let _ : RiemannianBundle E := ⟨g⟩
  have : ProperSpace p := FiniteDimensional.proper_real p
  convert isCompact_closedBall (0 : p) r using 1
  ext v
  rw [mem_closedBall_zero_iff, ← Submodule.norm_coe, norm_eq_sqrt_inner g,
    Set.mem_ofPred_eq]

/-- Let `P` and `Q` be complementary subspaces of a finite-dimensional fibre, orthogonal for a
Riemannian metric `g`, and let `U` be a subspace of an inner product space `V` with
`dim V = dim E b` and `dim U = dim P`. Some linear isometry from the fibre, with the inner product
of `g`, to `V` carries `P` to `U` and `Q` to the orthogonal complement of `U`. -/
theorem exists_continuousLinearEquiv_mem_iff {B : Type*} {E : B → Type*}
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
    (g : RiemannianMetric E) {b : B} [FiniteDimensional ℝ (E b)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ (E b) = Module.finrank ℝ V) {P Q : Submodule ℝ (E b)}
    (hPQ : IsCompl P Q) (horth : ∀ v ∈ P, ∀ w ∈ Q, g.inner b v w = 0) {U : Submodule ℝ V}
    (hU : Module.finrank ℝ P = Module.finrank ℝ U) :
    ∃ L : E b ≃L[ℝ] V, (∀ v, ‖L v‖ = √(g.inner b v v)) ∧
      (∀ v, L v ∈ U ↔ v ∈ P) ∧ ∀ v, L v ∈ Uᗮ ↔ v ∈ Q := by
  let _ : RiemannianBundle E := ⟨g⟩
  obtain ⟨L, hL, hL'⟩ := P.exists_linearIsometryEquiv_map_eq (𝕜 := ℝ) hV hU
  have hQ : Q = Pᗮ := by
    refine eq_of_le_of_inf_le_of_sup_le (z := P) (fun w hw ↦ ?_) ?_ ?_
    · exact (Submodule.mem_orthogonal _ _).2 fun v hv ↦ horth v hv w hw
    · rw [inf_comm, P.inf_orthogonal_eq_bot]
      exact bot_le
    · rw [sup_comm Q, hPQ.sup_eq_top]
      exact le_top
  have hmem {S : Submodule ℝ (E b)} {T : Submodule ℝ V}
      (h : S.map (L.toLinearEquiv : E b →ₗ[ℝ] V) = T) (v : E b) : L v ∈ T ↔ v ∈ S := by
    rw [← h]
    exact ⟨fun ⟨w, hw, h⟩ ↦ L.injective h ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
  exact ⟨L.toContinuousLinearEquiv, fun v ↦ (L.norm_map v).trans (norm_eq_sqrt_inner g b v),
    hmem hL, hmem (by rw [hQ, hL'])⟩

variable {B : Type*} {E : B → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousSMul ℝ (E b)]
  [∀ b, FiniteDimensional ℝ (E b)] [∀ b, T2Space (E b)]

/-- **A Riemannian metric on finite-dimensional fibres** from a family of positive definite
symmetric bilinear forms `φ b` on the fibres. Since the fibres are finite-dimensional Hausdorff
topological vector spaces, the inner products `φ b` define their topology. -/
def ofFiniteDimensional (φ : ∀ b, LinearMap.BilinForm ℝ (E b))
    (hsymm : ∀ b, LinearMap.BilinForm.IsSymm (φ b)) (hpos : ∀ b (v : E b), v ≠ 0 → 0 < φ b v v) :
    RiemannianMetric E where
  inner b := (φ b).toContinuousBilinearMap
  symm b v w := by simpa using (hsymm b).eq v w
  pos b v hv := by simpa using hpos b v hv
  continuousAt b := by
    obtain ⟨e, he⟩ :=
      LinearMap.BilinForm.exists_continuousLinearEquiv_euclideanSpace_apply_self (hsymm b)
        (hpos b)
    simp only [LinearMap.toContinuousBilinearMap_apply, he]
    exact ((continuous_norm.comp e.symm.continuous).pow 2).continuousAt
  isVonNBounded b := by
    obtain ⟨e, he⟩ :=
      LinearMap.BilinForm.exists_continuousLinearEquiv_euclideanSpace_apply_self (hsymm b)
        (hpos b)
    -- The unit ball of `φ b` is the image of the Euclidean unit ball.
    have : {v : E b | (φ b).toContinuousBilinearMap v v < 1} =
        (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ (E b))) →L[ℝ] E b) '' Metric.ball 0 1 := by
      ext v
      simp only [Set.mem_ofPred_eq, LinearMap.toContinuousBilinearMap_apply, he,
        sq_lt_one_iff₀ (norm_nonneg _), ContinuousLinearEquiv.coe_coe, Set.mem_image,
        Metric.mem_ball, dist_zero_right]
      exact ⟨fun h ↦ ⟨_, h, e.apply_symm_apply v⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rw [this]
    exact (NormedSpace.isVonNBounded_ball ℝ _ 1).image _

/-- The inner products of `Bundle.RiemannianMetric.ofFiniteDimensional φ` are the forms `φ b`. -/
@[simp]
theorem ofFiniteDimensional_inner (φ : ∀ b, LinearMap.BilinForm ℝ (E b))
    (hsymm : ∀ b, LinearMap.BilinForm.IsSymm (φ b)) (hpos : ∀ b (v : E b), v ≠ 0 → 0 < φ b v v)
    (b : B) (v w : E b) : (ofFiniteDimensional φ hsymm hpos).inner b v w = φ b v w :=
  (rfl)

/-- The bilinear forms of `Bundle.RiemannianMetric.ofFiniteDimensional φ` are the forms `φ b`. -/
@[simp]
theorem toBilinForm_inner_ofFiniteDimensional (φ : ∀ b, LinearMap.BilinForm ℝ (E b))
    (hsymm : ∀ b, LinearMap.BilinForm.IsSymm (φ b)) (hpos : ∀ b (v : E b), v ≠ 0 → 0 < φ b v v)
    (b : B) : ((ofFiniteDimensional φ hsymm hpos).inner b).toBilinForm = φ b :=
  LinearMap.ext₂ fun _ _ ↦ rfl

/-- **Riemannian metrics on finite-dimensional fibres are families of positive definite forms.**
A family of conditions `P b` on bilinear forms of the fibres is met by the inner products of some
Riemannian metric exactly when each `P b` is met by some positive definite symmetric form. -/
theorem exists_forall_toBilinForm_inner_iff (P : ∀ b, LinearMap.BilinForm ℝ (E b) → Prop) :
    (∃ g : RiemannianMetric E, ∀ b, P b (g.inner b).toBilinForm) ↔
      ∀ b, ∃ φ : LinearMap.BilinForm ℝ (E b), φ.IsSymm ∧ (∀ v, v ≠ 0 → 0 < φ v v) ∧ P b φ := by
  constructor
  · rintro ⟨g, hg⟩ b
    exact ⟨_, LinearMap.BilinForm.isSymm_def.mpr (g.symm b), g.pos b, hg b⟩
  · intro h
    choose φ hsymm hpos hP using h
    exact ⟨ofFiniteDimensional φ hsymm hpos, fun b ↦ by simpa using hP b⟩

/-- **The inner products of Riemannian metrics on one finite-dimensional fibre** are exactly the
positive definite symmetric forms on it, as soon as some Riemannian metric exists: a condition `P`
on bilinear forms of `E b` is met by the inner product at `b` of some Riemannian metric exactly
when it is met by some positive definite symmetric form. -/
theorem exists_toBilinForm_inner_iff [Nonempty (RiemannianMetric E)] (b : B)
    (P : LinearMap.BilinForm ℝ (E b) → Prop) :
    (∃ g : RiemannianMetric E, P (g.inner b).toBilinForm) ↔
      ∃ φ : LinearMap.BilinForm ℝ (E b), φ.IsSymm ∧ (∀ v, v ≠ 0 → 0 < φ v v) ∧ P φ := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨_, LinearMap.BilinForm.isSymm_def.mpr (g.symm b), g.pos b, hg⟩, ?_⟩
  rintro ⟨φ, hsymm, hpos, hP⟩
  classical
  obtain ⟨g⟩ := ‹Nonempty (RiemannianMetric E)›
  -- Replace the inner product of `g` at `b` by `φ`.
  obtain ⟨g', hg'⟩ := (exists_forall_toBilinForm_inner_iff fun c ψ ↦
    ψ = Function.update (fun c ↦ (g.inner c).toBilinForm) b φ c).mpr fun c ↦ by
    rcases eq_or_ne c b with rfl | hc
    · exact ⟨φ, hsymm, hpos, by simp⟩
    · exact ⟨(g.inner c).toBilinForm, LinearMap.BilinForm.isSymm_def.mpr (g.symm c), g.pos c,
        by simp [hc]⟩
  exact ⟨g', by simpa [hg' b] using hP⟩

end Bundle.RiemannianMetric
