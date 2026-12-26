/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
public import TauCeti.Algebra.Group.Action.TwistedConj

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

namespace Subgroup

variable {G : Type*} [Group G] [UniformSpace G] [IsLeftUniformGroup G] [CompleteSpace G]

/-- **Convergence of infinite products.** Let `F` be a decreasing sequence of closed subgroups of a
complete group, shrinking to the identity. If `g k ∈ F k` for all `k`, then the products
`g 0 * ⋯ * g (k - 1)` converge to an element `x`, and `x` agrees with the `k`-th product up to right
multiplication by an element of `F k`. -/
theorem exists_tendsto_prod_and_forall_inv_mul_mem {F : ℕ → Subgroup G} (hF : Antitone F)
    (hsmall : Tendsto (fun k ↦ (F k : Set G)) atTop (𝓝 1).smallSets)
    (hclosed : ∀ k, IsClosed (F k : Set G)) {g : ℕ → G} (hg : ∀ k, g k ∈ F k) :
    ∃ x, Tendsto (fun k ↦ ((List.range k).map g).prod) atTop (𝓝 x) ∧
      ∀ k, ((List.range k).map g).prod⁻¹ * x ∈ F k := by
  set P : ℕ → G := fun k ↦ ((List.range k).map g).prod
  have hP {k n : ℕ} (hkn : k ≤ n) : (P k)⁻¹ * P n ∈ F k := by
    induction n, hkn using Nat.le_induction with
    | base => simp
    | succ n hkn ih =>
      have : P (n + 1) = P n * g n := by simp [P, List.range_succ]
      rw [this, ← mul_assoc]
      exact mul_mem ih (hF hkn (hg n))
  have hcauchy : CauchySeq P := by
    rw [cauchySeq_iff_tendsto, uniformity_eq_comap_inv_mul_nhds_one, tendsto_comap_iff]
    intro s hs
    obtain ⟨k, hk⟩ := (hsmall.eventually (eventually_smallSets_subset.mpr hs)).exists
    refine (eventually_ge_atTop (k, k)).mono fun n hn ↦ hk ?_
    simpa [mul_assoc] using mul_mem (inv_mem (hP hn.1)) (hP hn.2)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨x, hx, fun k ↦ (hclosed k).mem_of_tendsto (hx.const_mul _)
    ((eventually_ge_atTop k).mono fun _ ↦ hP)⟩

end Subgroup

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
  have hz (k : ℕ) : z k ∈ (F k : Set G) * T := by
    induction k with
    | zero => exact hy
    | succ k ih => exact hg k _ ih
  have hzP (k : ℕ) :
      z k = σ.twistedConjugate y ((List.range k).map fun k ↦ g k (z k)).prod := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, twistedConjugate_mul, ← ih, ← twistedConjugate_apply]
  obtain ⟨x, hPx, hx⟩ := Subgroup.exists_tendsto_prod_and_forall_inv_mul_mem hF hsmall hclosed
    fun k ↦ hgF k (z k) (hz k)
  refine ⟨x, by simpa using hx 0, ?_⟩
  have hzx : Tendsto z atTop (𝓝 (σ.twistedConjugate y x)) := by
    refine Tendsto.congr (fun k ↦ (hzP k).symm) ?_
    have hσP : Tendsto (fun k ↦ σ x * (σ (((List.range k).map fun k ↦ g k (z k)).prod⁻¹ * x))⁻¹)
        atTop (𝓝 (σ x * 1⁻¹)) :=
      (hσ.of_smallSets (.of_forall fun k ↦ Set.mem_image_of_mem σ (hx k))).inv.const_mul (σ x)
    simpa [mul_assoc] using (hPx.inv.mul_const y).mul hσP
  choose c hc t ht hct using hz
  have htz (k : ℕ) : t k = (c k)⁻¹ * z k := by rw [← hct k, inv_mul_cancel_left]
  refine hT.mem_of_tendsto (f := t) (b := atTop) ?_ (.of_forall ht)
  simpa [funext htz] using (hsmall.of_smallSets (.of_forall fun k ↦ inv_mem (hc k))).mul hzx

end MonoidHom
