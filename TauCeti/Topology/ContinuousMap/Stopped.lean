/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Interpolate
import TauCeti.Topology.ContinuousMap.Glue.Halves

/-!
# Stopping a continuous path

`TauCeti.stopAt a` holds a path constant after time `a`. For fixed `a`, this operation is
continuous in the compact-open topology by `TauCeti.continuous_stopAt`. It commutes with scalar
multiplication by `TauCeti.stopAt_smul`.

For `a ≥ 1/2`, a path is determined by the path stopped at `a` and by the reversed path stopped at
`a`, which read it on `[0, a]` and on `[1 - a, 1]`. For paths in a Hausdorff space, this is a closed
embedding, `TauCeti.isClosedEmbedding_stopAt_prodMk_stopAt_comp_symm`.

The linear interpolation `TauCeti.interpolate n f` stopped at `a` depends only on the values
`f k`, `k ≤ ⌈n a⌉` (`TauCeti.stopAt_interpolate_congr`).
-/

public section

open Set Topology unitInterval

namespace TauCeti

/-- The path `f` **stopped at time `a`**: `t ↦ f (min t a)`. -/
noncomputable def stopAt {α : Type*} [TopologicalSpace α] (a : I) (f : C(I, α)) : C(I, α) :=
  f.comp ⟨fun t ↦ min t a, continuous_id.min continuous_const⟩

@[simp]
theorem stopAt_apply {α : Type*} [TopologicalSpace α] (a : I) (f : C(I, α)) (t : I) :
    stopAt a f t = f (min t a) := (rfl)

/-- Stopping a path at a fixed time commutes with scalar multiplication. -/
@[simp]
theorem stopAt_smul {R α : Type*} [TopologicalSpace α] [SMul R α] [ContinuousConstSMul R α]
    (a : I) (c : R) (f : C(I, α)) : stopAt a (c • f) = c • stopAt a f := by
  ext t
  simp

/-- Stopping at a fixed time is continuous for the compact-open topology. -/
@[fun_prop]
theorem continuous_stopAt {α : Type*} [TopologicalSpace α] (a : I) :
    Continuous (stopAt (α := α) a) :=
  ContinuousMap.continuous_precomp _

/-- The interpolation at speed `n` stopped at time `a` depends only on the values at the grid points
`k ≤ ⌈n a⌉`. When `n a` is not an integer, the values at the grid points `k ≤ ⌊n a⌋` do not
suffice. -/
theorem stopAt_interpolate_congr {n : ℕ} {f g : ℕ → ℝ} {a : I}
    (h : ∀ k ≤ ⌈(n : ℝ) * a⌉₊, f k = g k) :
    stopAt a (interpolate n f) = stopAt a (interpolate n g) := by
  ext t
  rw [stopAt_apply, stopAt_apply]
  refine interpolate_apply_congr fun k hk ↦ h k (hk.trans (Nat.ceil_le_ceil ?_))
  exact mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 (min_le_right t a)) n.cast_nonneg

/-- **Two overlapping windows determine a path.** For `a ≥ 1/2`, the map that sends a path in a
Hausdorff space to the pair formed by the path stopped at `a` and the reversed path stopped at `a`
is a closed embedding. -/
theorem isClosedEmbedding_stopAt_prodMk_stopAt_comp_symm {α : Type*} [TopologicalSpace α]
    [T2Space α] {a : I} (ha : (1 / 2 : ℝ) ≤ a) :
    IsClosedEmbedding
      fun f : C(I, α) ↦ (stopAt a f, stopAt a (f.comp ⟨σ, continuous_symm⟩)) := by
  have ha' : (2⁻¹ : ℝ) ≤ a := one_div (2 : ℝ) ▸ ha
  have hσ (t : I) (ht : (2⁻¹ : ℝ) ≤ t) : σ t ≤ a := by
    rw [← Subtype.coe_le_coe, coe_symm_eq]
    linarith
  -- The pairs of paths that are stopped at `a` and agree on the overlap form a closed set `R`.
  let R : Set (C(I, α) × C(I, α)) := {p | ∀ t, p.1 t = p.1 (min t a) ∧ p.2 t = p.2 (min t a) ∧
    (t ≤ a → σ t ≤ a → p.1 t = p.2 (σ t))}
  have hR : IsClosed R := by
    simp only [R, ofPred_forall, ofPred_and]
    refine isClosed_iInter fun t ↦
      .inter ?_ (.inter ?_ (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_)) <;>
      exact isClosed_eq (by fun_prop) (by fun_prop)
  -- Glue the two paths of such a pair at the time `1/2`, continuously in the pair.
  let g : C(R × I, α) := .glueHalves ⟨Prod.snd, continuous_snd⟩
    ⟨fun q ↦ q.1.val.1 q.2, by fun_prop⟩ ⟨fun q ↦ q.1.val.2 (σ q.2), by fun_prop⟩ fun q hq ↦
      (q.1.property q.2).2.2 (Subtype.coe_le_coe.1 (hq.trans_le ha')) (hσ q.2 hq.ge)
  have hg₁ (p : R) (t : I) (ht : t ≤ a) : g (p, t) = p.val.1 t := by
    by_cases h : (t : ℝ) ≤ 2⁻¹
    · exact ContinuousMap.glueHalves_of_le _ _ _ _ h
    · exact (ContinuousMap.glueHalves_of_not_le _ _ _ _ h).trans
        ((p.property t).2.2 ht (hσ t (not_le.1 h).le)).symm
  have hg₂ (p : R) (t : I) (ht : t ≤ a) : g (p, σ t) = p.val.2 t := by
    by_cases h : ((σ t : I) : ℝ) ≤ 2⁻¹
    · have h' : σ t ≤ a := Subtype.coe_le_coe.1 (h.trans ha')
      rw [hg₁ _ _ h']
      simpa [ht] using (p.property (σ t)).2.2 h' (by simpa using ht)
    · exact (ContinuousMap.glueHalves_of_not_le _ _ _ _ h).trans
        (congrArg p.val.2 (symm_symm t))
  have hF (f : C(I, α)) : (stopAt a f, stopAt a (f.comp ⟨σ, continuous_symm⟩)) ∈ R := fun t ↦
    ⟨by simp, by simp, fun h₁ h₂ ↦ by simp [h₁, h₂]⟩
  let e : C(I, α) ≃ₜ R :=
    { toFun f := ⟨_, hF f⟩
      invFun := g.curry
      left_inv f := by
        ext t
        rcases le_total (t : ℝ) 2⁻¹ with h | h
        · have ht : t ≤ a := Subtype.coe_le_coe.1 (h.trans ha')
          simp [hg₁ _ t ht, ht]
        · simpa [hσ t h] using hg₂ ⟨_, hF f⟩ (σ t) (hσ t h)
      right_inv p := by
        refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t ↦ ?_) (ContinuousMap.ext fun t ↦ ?_))
        · simpa [hg₁] using ((p.property t).1).symm
        · simpa [hg₂] using ((p.property t).2.1).symm
      continuous_toFun := by fun_prop
      continuous_invFun := g.curry.continuous }
  exact hR.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding

end TauCeti
