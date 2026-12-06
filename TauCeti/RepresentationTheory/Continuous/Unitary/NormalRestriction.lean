/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Irreducible

/-!
# Unitarity from a unitary irreducible restriction to a normal subgroup

On a finite-dimensional inner product space over `ℝ` or `ℂ`, an irreducible unitary
representation determines its invariant inner product up to a scalar: if the form
`(x, y) ↦ ⟪B x, B y⟫` is invariant as well, then it is `c * ⟪x, y⟫` for some real `c ≥ 0`. The
operator `B† B` is symmetric and commutes with the representation, so it is the scalar given by any
of its eigenvalues (`Representation.IsIrreducible.forall_apply_eq_smul_of_hasEigenvalue`), and that
eigenvalue is nonnegative because `B† B` is positive.

Consequently, let `π` restrict to a normal subgroup `N` irreducibly and unitarily. For `g ∈ G` the
form `⟪π g⁻¹ x, π g⁻¹ y⟫` is `N`-invariant, since `N` is normal, so it is `c * ⟪x, y⟫`; comparing
determinants gives `c ^ dim V = ‖det (π g⁻¹)‖ ^ 2`. Hence `π` is unitary exactly when every
`det (π g)` has norm one, for instance when the determinant has finite image
(`IsOfFinOrder.norm_eq_one`). Neither `G` nor `G ⧸ N` need be finite or compact.

The determinant condition is needed: for `G = N × ℤ` and `π (n, m) = 2 ^ m • σ n` with `σ`
irreducible and unitary, `π` is not unitary. So is normality: the quaternion group in `SU(2)` acts
irreducibly and unitarily on `ℂ²`, but `SL₂(ℂ)` does not act unitarily.

This is the unitarity half of the normal restriction lemma of Landesman and Litt, which passes
unitarity of the monodromy of a family of curves restricted to a fibre to the whole family.

## Main results

* `ContRepresentation.IsUnitary.exists_adjoint_comp_eq_smul`: for an invariant form `⟪B x, B y⟫`
  on an irreducible unitary representation, `B† B` is a nonnegative scalar.
* `ContRepresentation.IsUnitary.exists_inner_map_map_eq_mul_inner`: an invariant form
  `⟪B x, B y⟫` on an irreducible unitary representation is a nonnegative multiple of the inner
  product.
* `ContRepresentation.isUnitary_iff_forall_norm_det_eq_one`: if `π` restricts irreducibly and
  unitarily to a normal subgroup, then `π` is unitary exactly when every `det (π g)` has norm one.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Lemma 2.4.1.
-/

public section

open scoped InnerProductSpace
open Module

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- **An invariant form on an irreducible unitary representation has scalar Gram operator.** If `π`
is unitary and irreducible on a finite-dimensional inner product space and the form
`(x, y) ↦ ⟪B x, B y⟫` is `π`-invariant, then `B† B = c • id` for some real `c ≥ 0`. -/
theorem IsUnitary.exists_adjoint_comp_eq_smul {π : ContRepresentation 𝕜 G V}
    (hπ : IsUnitary π) (hirr : π.toRepresentation.IsIrreducible) (B : V →ₗ[𝕜] V)
    (hB : ∀ g x y, ⟪B (π g x), B (π g y)⟫_𝕜 = ⟪B x, B y⟫_𝕜) :
    ∃ c : ℝ, 0 ≤ c ∧ LinearMap.adjoint B ∘ₗ B = (c : 𝕜) • LinearMap.id := by
  set T := LinearMap.adjoint B ∘ₗ B
  have hT (x y : V) : ⟪T x, y⟫_𝕜 = ⟪B x, B y⟫_𝕜 := LinearMap.adjoint_inner_left B y (B x)
  -- `T = B† B` commutes with `π`, because `π` preserves both forms.
  have hcomm (g : G) (v : V) : T (π g v) = π g (T v) := by
    refine ext_inner_right 𝕜 fun w ↦ ?_
    have hw : w = π g (π g⁻¹ w) := by simp
    rw [hT, hw, hB, ← hT, ← hπ.inner_map_map g (T v), ← hw]
  have := hirr.nontrivial
  have hTpos := B.isPositive_adjoint_comp_self
  let i : Fin (finrank 𝕜 V) := ⟨0, finrank_pos⟩
  exact ⟨_, hTpos.nonneg_eigenvalues rfl i, LinearMap.ext
    (hirr.forall_apply_eq_smul_of_hasEigenvalue T hcomm
      (hTpos.isSymmetric.hasEigenvalue_eigenvalues rfl i))⟩

/-- **The invariant inner product of an irreducible unitary representation is unique up to a
scalar.** If `π` is unitary and irreducible on a finite-dimensional inner product space and the form
`(x, y) ↦ ⟪B x, B y⟫` is `π`-invariant, then it is `c` times the inner product for some real
`c ≥ 0`. -/
theorem IsUnitary.exists_inner_map_map_eq_mul_inner {π : ContRepresentation 𝕜 G V}
    (hπ : IsUnitary π) (hirr : π.toRepresentation.IsIrreducible) (B : V →ₗ[𝕜] V)
    (hB : ∀ g x y, ⟪B (π g x), B (π g y)⟫_𝕜 = ⟪B x, B y⟫_𝕜) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x y, ⟪B x, B y⟫_𝕜 = (c : 𝕜) * ⟪x, y⟫_𝕜 := by
  obtain ⟨c, hc0, hc⟩ := hπ.exists_adjoint_comp_eq_smul hirr B hB
  refine ⟨c, hc0, fun x y ↦ ?_⟩
  rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, hc]
  simp [inner_smul_left]

/-- **Unitarity from a unitary irreducible restriction to a normal subgroup.** On a
finite-dimensional inner product space, let `π` restrict irreducibly and unitarily to a normal
subgroup `N`. Then `π` is unitary exactly when every `det (π g)` has norm one, for instance when the
determinant has finite image. No finiteness or compactness of `G` or of `G ⧸ N` is assumed. -/
theorem isUnitary_iff_forall_norm_det_eq_one {π : ContRepresentation 𝕜 G V} {N : Subgroup G}
    [N.Normal] (hirr : (π.restrict N.subtype).toRepresentation.IsIrreducible)
    (hN : IsUnitary (π.restrict N.subtype)) :
    IsUnitary π ↔ ∀ g, ‖(π g).det‖ = 1 := by
  refine ⟨fun hπ g ↦ ?_, fun hdet ↦ ?_⟩
  · rw [ContinuousLinearMap.det, ← LinearMap.normDet_eq_norm_det]
    exact LinearIsometry.normDet_eq_one
      { toLinearMap := (π g : V →ₗ[𝕜] V), norm_map' := hπ.norm_map g }
  suffices h : ∀ g x y, ⟪π g⁻¹ x, π g⁻¹ y⟫_𝕜 = ⟪x, y⟫_𝕜 from
    (isUnitary_iff_norm_map π).2 fun g ↦
      (LinearMap.norm_map_iff_inner_map_map (π g)).2 fun x y ↦ by simpa using h g⁻¹ x y
  intro g
  set B : V →ₗ[𝕜] V := (π g⁻¹).toLinearMap
  -- The form `⟪B x, B y⟫` is `N`-invariant, since `B ∘ π n = π (g⁻¹ * n * g) ∘ B`, so
  -- `B† B = c • 1`.
  obtain ⟨c, hc0, hT⟩ := hN.exists_adjoint_comp_eq_smul hirr B fun n x y ↦ by
    have hmem : g⁻¹ * n * g ∈ N := by simpa using ‹N.Normal›.conj_mem n n.property g⁻¹
    have hBn (v : V) : B (π.restrict N.subtype n v) = π (g⁻¹ * n * g) (B v) := by
      simp only [B, ContinuousLinearMap.coe_coe, restrict_apply_apply, Subgroup.coe_subtype,
        apply_apply]
      congr 1
      group
    rw [hBn, hBn]
    exact hN.inner_map_map ⟨_, hmem⟩ (B x) (B y)
  -- Comparing determinants gives `c ^ dim V = ‖det B‖ ^ 2 = 1`.
  have hd : (c : 𝕜) ^ finrank 𝕜 V = 1 := by
    have hB1 : ‖LinearMap.det B‖ = 1 := hdet g⁻¹
    have h : 1 = (c : 𝕜) ^ finrank 𝕜 V := by
      simpa [hT, LinearMap.det_smul, LinearMap.normDet_eq_norm_det, hB1] using B.normDet_sq
    exact h.symm
  have := hirr.nontrivial
  have hc1 : c = 1 := (pow_eq_one_iff_of_nonneg hc0 finrank_pos.ne').1 (by exact_mod_cast hd)
  intro x y
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, hT,
    hc1]
  simp

end ContRepresentation
