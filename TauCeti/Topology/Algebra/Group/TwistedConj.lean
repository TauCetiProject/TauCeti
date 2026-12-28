/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.Topology.Algebra.IsUniformGroup.InfiniteProduct
import Mathlib.Tactic.Group

/-!
# Successive approximation for twisted conjugation

Let `G` be a complete topological group and let `F 0 ≥ F 1 ≥ ⋯` be closed subgroups that shrink to
the identity: every neighbourhood of `1` contains some `F k`. For elements `g k ∈ F k` the products
`g 0 * g 1 * ⋯ * g (k - 1)` converge (`Subgroup.exists_tendsto_prod_and_forall_inv_mul_mem`).

This gives a method for bringing the twisted conjugates `g⁻¹ * y * σ g` of an element `y` into a
closed set `T`, for an endomorphism `σ` such as a continuous one. If each element of `F k * T` can
be moved into `F (k + 1) * T` by an element of `F k`, then each element of `F 0 * T` can be moved
into `T` by an element of `F 0` (`MonoidHom.exists_twistedConjugate_mem_of_forall_step`). For
`T = {1}` this is the usual reduction of Lang's theorem for a complete filtered group to the graded
pieces.
-/

public section

open Filter Topology
open scoped Pointwise

namespace MonoidHom

variable {G : Type*} [Group G] [UniformSpace G] [IsLeftUniformGroup G] [CompleteSpace G]

/-- **Successive approximation for twisted conjugation.** Let `F` be a decreasing sequence of closed
subgroups of a complete group, shrinking to the identity. Let `σ` be an endomorphism for which the
images `σ (F k)` also shrink to the identity, for instance a continuous one, and let `T` be a closed
set. If every element of `F k * T` has a twisted conjugate by an element of `F k` in
`F (k + 1) * T`, for every `k`, then every element of `F 0 * T` has a twisted conjugate by an
element of `F 0` in `T`. -/
theorem exists_twistedConjugate_mem_of_forall_step {F : ℕ → Subgroup G} (hF : Antitone F)
    (hsmall : Tendsto (fun k ↦ (F k : Set G)) atTop (𝓝 1).smallSets)
    (hclosed : ∀ k, IsClosed (F k : Set G)) {σ : G →* G}
    (hσ : Tendsto (fun k ↦ σ '' F k) atTop (𝓝 1).smallSets) {T : Set G} (hT : IsClosed T)
    (hstep : ∀ k, ∀ y ∈ (F k : Set G) * T, ∃ g ∈ F k,
      σ.twistedConjugate y g ∈ (F (k + 1) : Set G) * T)
    {y : G} (hy : y ∈ (F 0 : Set G) * T) : ∃ g ∈ F 0, σ.twistedConjugate y g ∈ T := by
  choose! g hgF hg using hstep
  -- `z k` is the `k`-th approximation, the twisted conjugate of `y` by `g₀ ⋯ gₖ₋₁`.
  let z : ℕ → G := fun k ↦ k.rec y fun k z ↦ σ.twistedConjugate z (g k z)
  have hz_zero : z 0 = y := rfl
  have hz_succ (k : ℕ) : z (k + 1) = σ.twistedConjugate (z k) (g k (z k)) := rfl
  have hz (k : ℕ) : z k ∈ (F k : Set G) * T := by
    induction k with
    | zero => rw [hz_zero]; exact hy
    | succ k ih => rw [hz_succ]; exact hg k _ ih
  have hzP (k : ℕ) :
      z k = σ.twistedConjugate y ((List.range k).map fun k ↦ g k (z k)).prod := by
    induction k with
    | zero => simp [hz_zero]
    | succ k ih => rw [List.prod_range_succ, ← twistedConjugate_twistedConjugate, ← ih, hz_succ]
  obtain ⟨x, hPx, hx⟩ := Subgroup.exists_tendsto_prod_and_forall_inv_mul_mem hF hsmall hclosed
    fun k ↦ hgF k (z k) (hz k)
  refine ⟨x, by simpa using hx 0, ?_⟩
  have hzx : Tendsto z atTop (𝓝 (σ.twistedConjugate y x)) := by
    refine Tendsto.congr (fun k ↦ (hzP k).symm) ?_
    have hσP : Tendsto (fun k ↦ σ x * (σ (((List.range k).map fun k ↦ g k (z k)).prod⁻¹ * x))⁻¹)
        atTop (𝓝 (σ x * 1⁻¹)) :=
      (hσ.of_smallSets (.of_forall fun k ↦ Set.mem_image_of_mem σ (hx k))).inv.const_mul (σ x)
    have hP (p : G) : p⁻¹ * y * (σ x * (σ (p⁻¹ * x))⁻¹) = σ.twistedConjugate y p := by
      rw [twistedConjugate_apply, map_mul, map_inv]
      group
    have hx' : x⁻¹ * y * (σ x * 1⁻¹) = σ.twistedConjugate y x := by
      rw [twistedConjugate_apply, inv_one, mul_one]
    exact hx' ▸ ((hPx.inv.mul_const y).mul hσP).congr fun k ↦ hP _
  choose c hc t ht hct using hz
  have htz (k : ℕ) : t k = (c k)⁻¹ * z k := by rw [← hct k, inv_mul_cancel_left]
  refine hT.mem_of_tendsto (f := t) (b := atTop) ?_ (.of_forall ht)
  rw [← one_mul (σ.twistedConjugate y x), funext htz]
  exact (hsmall.of_smallSets (.of_forall fun k ↦ inv_mem (hc k))).mul hzx

end MonoidHom
