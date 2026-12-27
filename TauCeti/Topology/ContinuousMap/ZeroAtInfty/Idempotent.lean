/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Idempotent matrices over functions vanishing at infinity

Let `X` be a connected space that is not compact and let `A` be a normed ring, possibly without
unit. The norm of an idempotent of a normed ring is `0` or at least `1`, so the norm of an
idempotent matrix over `C₀(X, A)`, a continuous function on `X` that tends to `0` at infinity,
vanishes. Hence `0` is the only idempotent matrix over `C₀(X, A)`
(`IsIdempotentElem.matrix_zeroAtInfty_eq_zero`), and the monoid `V(C₀(X, A))` of Murray–von Neumann
classes of matrix projections is trivial. This does not make the K-theory of `C₀(X, A)` trivial,
since it is defined with projections over the unitization.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*, London
  Mathematical Society Student Texts 49, Cambridge University Press (2000), Chapter 3.
-/

public section

open Filter Set Topology
open scoped ZeroAtInfty

variable {X A : Type*} [TopologicalSpace X] [PreconnectedSpace X] [NoncompactSpace X]
  [NonUnitalNormedRing A]

attribute [local instance] Matrix.linftyOpNonUnitalNormedRing in
/-- **Idempotent matrices over a connected noncompact space vanish.** If `X` is connected and not
compact, then every idempotent matrix over `C₀(X, A)` is `0`. -/
theorem IsIdempotentElem.matrix_zeroAtInfty_eq_zero {n : Type*} [Fintype n]
    {p : Matrix n n C₀(X, A)} (hp : IsIdempotentElem p) : p = 0 := by
  let P (x : X) : Matrix n n A := p.map fun f ↦ f x
  have hP (x : X) : IsIdempotentElem (P x) := by
    ext i j
    simpa [P, Matrix.mul_apply] using DFunLike.congr_fun (congr_fun₂ hp.eq i j) x
  have hc : Continuous P :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (p i j).continuous
  have h0 : Tendsto P (cocompact X) (𝓝 0) :=
    tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ zero_at_infty (p i j)
  obtain ⟨y, hy⟩ := (h0.norm.eventually_lt_const (by simp : ‖(0 : Matrix n n A)‖ < 2⁻¹)).exists
  have hz (x : X) : P x = 0 := by
    by_contra hx
    -- Otherwise the norm takes the value `1/2`, which is not the norm of an idempotent.
    obtain ⟨z, hz : ‖P z‖ = 2⁻¹⟩ := intermediate_value_univ y x hc.norm
      ⟨hy.le, (by norm_num : (2⁻¹ : ℝ) ≤ 1).trans ((hP x).one_le_norm_iff.2 hx)⟩
    have hz' : P z = 0 := (hP z).norm_lt_one_iff.1 (by rw [hz]; norm_num)
    norm_num [hz'] at hz
  ext i j x
  exact congr_fun₂ (hz x) i j

/-- The monoid `V(C₀(X, A))` of classes of matrix projections is trivial when `X` is connected and
not compact. -/
instance TauCeti.ProjectionMonoid.instSubsingletonZeroAtInfty [StarRing A] [ContinuousStar A] :
    Subsingleton (ProjectionMonoid C₀(X, A)) :=
  subsingleton_of_forall_eq 0 fun v ↦ by
    induction v using ProjectionMonoid.ind with
    | mk k p hp =>
      obtain rfl := hp.isIdempotentElem.matrix_zeroAtInfty_eq_zero
      exact ProjectionMonoid.mk_zero
