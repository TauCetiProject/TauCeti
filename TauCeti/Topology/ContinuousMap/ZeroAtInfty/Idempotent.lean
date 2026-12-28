/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Topology.Algebra.Ring.Idempotent

/-!
# Idempotent matrices over functions vanishing at infinity

Let `X` be a connected space that is not compact and let `A` be a normed ring, possibly without
unit. An idempotent matrix over `C₀(X, A)` is a continuous family of idempotent matrices over `A`
that tends to `0` at infinity. An idempotent of norm less than `1` is `0`, so the family vanishes at
some point, and hence everywhere (`Continuous.eq_zero_of_isIdempotentElem`). So `0` is the only
idempotent matrix over `C₀(X, A)` (`IsIdempotentElem.matrix_zeroAtInfty_eq_zero`). This does not
make the K-theory of `C₀(X, A)` trivial, since it is defined with projections over the unitization.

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
    continuous_matrix fun i j ↦ by simpa [P] using (p i j).continuous
  have h0 : Tendsto P (cocompact X) (𝓝 0) :=
    tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ zero_at_infty (p i j)
  -- Near infinity the norm of the idempotent `P y` is less than `1`, so `P y = 0`.
  obtain ⟨y, hy⟩ := (h0.norm.eventually_lt_const (by simp : ‖(0 : Matrix n n A)‖ < 1)).exists
  have hz := hc.eq_zero_of_isIdempotentElem hP ((hP y).norm_lt_one_iff.1 hy)
  ext i j x
  simpa [P] using congr_fun₂ (hz x) i j
