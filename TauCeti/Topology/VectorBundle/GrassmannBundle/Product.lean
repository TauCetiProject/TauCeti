/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.GrassmannBundle.Basic

/-!
# The Grassmann bundle of a bundle with a global isometric frame

Let `E` be a vector bundle over `B` with inner products on its fibres, whose preferred
trivializations are all defined over `B` and are all given by one family of linear isometries
`U_x : E_x ≃ V`. Then the Grassmann bundle `G_k(E)` is the product `B × G(V, k)`, by the
homeomorphism `(x, P) ↦ (x, U_x P U_x⁻¹)` (`TauCeti.grassmannBundle.homeomorphProd`).

This applies to the tangent bundles of a Euclidean space and of its open subsets, see
`TauCeti.Geometry.Manifold.Riemannian.GrassmannBundle.Euclidean`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983, §38.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap

namespace TauCeti.grassmannBundle

variable {B V : Type*} {E : B → Type*} [TopologicalSpace B] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [∀ b, CompleteSpace (E b)] [TopologicalSpace (TotalSpace V E)]
  [FiberBundle V E] [VectorBundle ℝ V E] {k : ℕ} (U : ∀ b, E b ≃ₗᵢ[ℝ] V)
  (hb : ∀ x₀ x, x ∈ (trivializationAt V E x₀).baseSet)
  (hU : ∀ x₀ x v, (trivializationAt V E x₀).symmL ℝ x v = (U x).symm v)

include hb hU in
/-- When the trivializations are given by `U`, an endomorphism `P` of a fibre is `U_x P U_x⁻¹` in
coordinates. -/
private theorem inCoordinates_eq_conj (x₀ x : B) (P : E x →L[ℝ] E x) :
    inCoordinates V E V E x₀ x x₀ x P = (U x).conjStarAlgEquiv P := by
  ext v
  rw [inCoordinates, comp_apply, comp_apply, hU, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have h := (trivializationAt V E x₀).symmL_continuousLinearMapAt (R := ℝ) (hb x₀ x)
    (P ((U x).symm v))
  rwa [hU, LinearIsometryEquiv.symm_apply_eq] at h

variable (k) in
/-- **The Grassmann bundle of a bundle with a global isometric frame.** If all trivializations of
`E` are given by the linear isometries `U_x : E_x ≃ V`, then `(x, P) ↦ (x, U_x P U_x⁻¹)` is a
homeomorphism of `G_k(E)` with `B × G(V, k)`. -/
def homeomorphProd : grassmannBundle V E k ≃ₜ B × Euclidean.grassmannian ℝ V k where
  toFun p := (p.val.proj, (U p.val.proj).grassmannianCongr k
    ⟨p.val.snd, mem_grassmannBundle.1 p.property⟩)
  invFun q := ⟨⟨q.1, ((U q.1).grassmannianCongr k).symm q.2⟩,
    mem_grassmannBundle.2 (((U q.1).grassmannianCongr k).symm q.2).property⟩
  left_inv p := by
    refine Subtype.ext (TotalSpace.ext rfl (heq_of_eq ?_))
    exact congrArg Subtype.val (((U p.val.proj).grassmannianCongr k).symm_apply_apply
      ⟨p.val.snd, mem_grassmannBundle.1 p.property⟩)
  right_inv q := Prod.ext rfl (((U q.1).grassmannianCongr k).apply_symm_apply q.2)
  continuous_toFun := by
    refine (continuous_proj.congr proj_apply).prodMk (continuous_induced_rng.2 ?_)
    refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
    refine ((continuousAt_hom_bundle (f := fun p : grassmannBundle V E k ↦ p.val)).1
      continuous_subtypeVal.continuousAt).2.congr (.of_forall fun p ↦ ?_)
    exact (inCoordinates_eq_conj U hb hU _ _ _).trans
      ((U p.val.proj).coe_grassmannianCongr_apply
        (⟨p.val.snd, mem_grassmannBundle.1 p.property⟩ :
          Euclidean.grassmannian ℝ (E p.val.proj) k)).symm
  continuous_invFun := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun q₀ ↦ ?_)
    refine (continuousAt_hom_bundle _ _).2 ⟨continuous_fst.continuousAt, ?_⟩
    refine (continuous_subtypeVal.comp continuous_snd).continuousAt.congr (.of_forall fun q ↦ ?_)
    exact ((inCoordinates_eq_conj U hb hU _ _ _).trans
      (((U q.1).coe_grassmannianCongr_apply _).symm.trans (congrArg Subtype.val
        (((U q.1).grassmannianCongr k).apply_symm_apply q.2)))).symm

/-- The base point of the pair of a point of `G_k(E)`. -/
@[simp]
theorem homeomorphProd_apply_fst (p : grassmannBundle V E k) :
    (homeomorphProd k U hb hU p).1 = p.val.proj := (rfl)

/-- The plane of the pair of a point `(x, P)` of `G_k(E)` is `U_x P U_x⁻¹`. -/
@[simp]
theorem coe_homeomorphProd_apply_snd (p : grassmannBundle V E k) :
    ((homeomorphProd k U hb hU p).2 : V →L[ℝ] V) = (U p.val.proj).conjStarAlgEquiv p.val.snd :=
  LinearIsometryEquiv.coe_grassmannianCongr_apply _ _

/-- The point of `G_k(E)` of a pair `(x, P)` is `(x, U_x⁻¹ P U_x)`. -/
@[simp]
theorem homeomorphProd_symm_apply (x : B) (P : Euclidean.grassmannian ℝ V k) :
    (homeomorphProd k U hb hU).symm (x, P) =
      fiberIncl V E k x (((U x).grassmannianCongr k).symm P) :=
  Subtype.ext (coe_fiberIncl_apply _ _).symm

end TauCeti.grassmannBundle
