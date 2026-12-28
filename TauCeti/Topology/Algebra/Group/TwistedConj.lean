/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.Topology.Algebra.IsUniformGroup.InfiniteProduct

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

The argument only uses that the products `g 0 * ⋯ * g (k - 1)` have a limit with respect to the
filtration, and that `T` contains the elements which can be moved arbitrarily close to it. In this
form it needs no topology
(`MonoidHom.exists_twistedConjugate_mem_of_forall_exists_prod_inv_mul_mem`), which is convenient for
groups of matrices over an adically complete ring.
-/

public section

open Filter Topology
open scoped Pointwise

namespace MonoidHom

variable {G : Type*} [Group G]

/-- **Successive approximation for twisted conjugation, without a topology.** Let `F` be a sequence
of subgroups which is complete, in the sense that for all `g k ∈ F k` there is an element that
agrees with every product `g 0 * ⋯ * g (k - 1)` up to right multiplication by an element of `F k`.
Let `T` be a set that contains every `y` which has, for every `k`, a twisted conjugate by an element
of `F k` in `F k * T`. If every element of `F k * T` has a twisted conjugate by an element of `F k`
in `F (k + 1) * T`, for every `k`, then every element of `F 0 * T` has a twisted conjugate by an
element of `F 0` in `T`. -/
theorem exists_twistedConjugate_mem_of_forall_exists_prod_inv_mul_mem {F : ℕ → Subgroup G}
    (hcomplete : ∀ g : ℕ → G, (∀ k, g k ∈ F k) →
      ∃ x, ∀ k, ((List.range k).map g).prod⁻¹ * x ∈ F k) {σ : G →* G} {T : Set G}
    (hT : ∀ y, (∀ k, ∃ g ∈ F k, σ.twistedConjugate y g ∈ (F k : Set G) * T) → y ∈ T)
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
  obtain ⟨x, hx⟩ := hcomplete _ fun k ↦ hgF k (z k) (hz k)
  refine ⟨x, by simpa using hx 0, hT _ fun k ↦ ⟨_, inv_mem (hx k), ?_⟩⟩
  rw [twistedConjugate_twistedConjugate, mul_inv_rev, inv_inv, mul_inv_cancel_left, ← hzP]
  exact hz k

variable [UniformSpace G] [IsLeftUniformGroup G] [CompleteSpace G]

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
  refine exists_twistedConjugate_mem_of_forall_exists_prod_inv_mul_mem (fun g hg ↦
    (Subgroup.exists_tendsto_prod_and_forall_inv_mul_mem hF hsmall hclosed hg).imp
      fun _ ↦ And.right) (fun y hy ↦ ?_) hstep hy
  -- The elements `t k = (c k)⁻¹ * (g k)⁻¹ * y * σ (g k)` of `T` converge to `y`.
  choose g hg c hc t ht hct using hy
  have htg (k : ℕ) : t k = (c k)⁻¹ * ((g k)⁻¹ * y * σ (g k)) := by
    rw [← twistedConjugate_apply, ← hct k, inv_mul_cancel_left]
  have hlim : Tendsto t atTop (𝓝 (1⁻¹ * (1⁻¹ * y * 1))) := by
    rw [funext htg]
    exact (hsmall.of_smallSets (.of_forall hc)).inv.mul
      (((hsmall.of_smallSets (.of_forall hg)).inv.mul_const y).mul
        (hσ.of_smallSets (.of_forall fun k ↦ Set.mem_image_of_mem σ (hg k))))
  exact hT.mem_of_tendsto (by simpa using hlim) (.of_forall ht)

end MonoidHom
