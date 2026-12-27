/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.DegreeTwo
public import TauCeti.Topology.FiberBundle.Prod
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney
public import TauCeti.Topology.VectorBundle.Pi

/-!
# The Euler class of a direct sum of complex line bundles

Let `L₀, …, L_r` be complex line bundles over a common base `B`. Their direct sum
`L₀ ⊕ ⋯ ⊕ L_r`, the fibrewise product `fun b ↦ ∀ j, L j b` (`VectorBundle.pi`), is a complex
vector bundle of rank `r + 1`, and its Euler class is the product of the first Chern classes of the
lines:

`e(L₀ ⊕ ⋯ ⊕ L_r) = c₁(L₀) ⌣ ⋯ ⌣ c₁(L_r)`

(`TauCeti.complexEulerClass_pi_of_finrank_eq_one`), the iterated cup product
`TopCat.degreeTwoCupMultilinear` of the classes `c₁(Lⱼ) ∈ H²(B; ℤ)`
(`TauCeti.firstChernClass`). This is the Whitney product formula
(`TauCeti.complexEulerClass_prod`) iterated: the direct sum of `r + 2` lines splits as the first
line plus the direct sum of the others.

As for the Whitney product formula, the base, the fibres and the model fibres lie in the lowest
universe.

## Main results

* `TauCeti.complexEulerClass_pi_of_finrank_eq_one`: the Euler class of a direct sum of complex line
  bundles is the iterated cup product of their first Chern classes.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the Whitney product formula and the top Chern class of a sum of lines).
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti

variable {B : Type} [TopologicalSpace B]

/-- **The Euler class of a direct sum of complex line bundles is the product of their first Chern
classes.** For complex line bundles `L₀, …, L_r` over a common base, the direct sum
`L₀ ⊕ ⋯ ⊕ L_r = fun b ↦ ∀ j, L j b` has Euler class
`e(L₀ ⊕ ⋯ ⊕ L_r) = c₁(L₀) ⌣ ⋯ ⌣ c₁(L_r)`. -/
theorem complexEulerClass_pi_of_finrank_eq_one {r : ℕ} {F : Fin (r + 1) → Type}
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, NormedSpace ℂ (F j)]
    [∀ j, IsScalarTower ℝ ℂ (F j)] [∀ j, FiniteDimensional ℂ (F j)]
    {L : Fin (r + 1) → B → Type} [∀ j, TopologicalSpace (TotalSpace (F j) (L j))]
    [∀ j b, AddCommGroup (L j b)] [∀ j b, Module ℝ (L j b)] [∀ j b, Module ℂ (L j b)]
    [∀ j b, IsScalarTower ℝ ℂ (L j b)] [∀ j b, TopologicalSpace (L j b)]
    [∀ j, FiberBundle (F j) (L j)] [∀ j, VectorBundle ℂ (F j) (L j)]
    (hF : ∀ j, finrank ℂ (F j) = 1) (h : finrank ℂ (∀ j, F j) = r + 1) :
    complexEulerClass (∀ j, F j) (fun b ↦ ∀ j, L j b) h =
      (TopCat.of B).degreeTwoCupMultilinear r fun j ↦ firstChernClass (F j) (L j) := by
  induction r with
  | zero =>
    -- A direct sum of one line is that line.
    rw [TopCat.degreeTwoCupMultilinear_zero_apply, firstChernClass_eq_lineFirstChernClass (hF 0),
      lineFirstChernClass_def]
    exact complexEulerClass_eq_of_fiberwise (hF 0) h
      (φ := fun b ↦ ContinuousLinearEquiv.piUnique ℂ fun j : Fin 1 ↦ L j b)
      (FiberBundle.Pi.continuous_component 0)
  | succ r ih =>
    have hr : finrank ℂ (∀ j : Fin (r + 1), F j.succ) = r + 1 := by
      simp [Module.finrank_pi_fintype, hF]
    have hp : finrank ℂ (F 0 × ∀ j : Fin (r + 1), F j.succ) = r + 1 + 1 := by
      rw [finrank_prod, hF 0, hr, add_comm]
    -- Split off the first line, `L₀ ⊕ ⋯ ⊕ L_{r+1} ≅ L₀ ⊕ (L₁ ⊕ ⋯ ⊕ L_{r+1})`, and apply the
    -- Whitney product formula.
    rw [complexEulerClass_eq_of_fiberwise hp h
        (φ := fun b ↦ (Fin.consEquivL ℂ fun j ↦ L j b).symm)
        (FiberBundle.Prod.continuous_iff.2 ⟨FiberBundle.Pi.continuous_component 0,
          FiberBundle.Pi.continuous_iff.2 ⟨FiberBundle.Pi.continuous_proj,
            fun j ↦ FiberBundle.Pi.continuous_component j.succ⟩⟩),
      complexEulerClass_prod (r₁ := 0) (hF 0) hr hp, ih (fun j ↦ hF j.succ) hr,
      TopCat.degreeTwoCupMultilinear_succ_apply, firstChernClass_eq_lineFirstChernClass (hF 0),
      lineFirstChernClass_def]
    -- The two sides differ only in the degree `2 * 0 + 2 = 2` and in `Fin.tail`.
    rfl

end TauCeti
