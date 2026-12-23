/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HighestWeightSystem.Basic

import TauCeti.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.LinearCombination

/-!
# Changing the signs of a highest-weight system

Let the `αᵢ` be linearly independent, `σᵢ` signs, and `pᵢ : Q → ℤ` additive with
`σᵢ^(pᵢ(αᵢ)) = 1`, for instance `pᵢ(αᵢ) = 2`, and `σᵢ^(pᵢ(αⱼ)) = σⱼ^(pⱼ(αᵢ))`. If the coefficients
of the commutation relations of a highest-weight system are `σᵢ^(t (pᵢ(μ) + a - b - t)) c'`, one can
change the signs of the operators `Eᵢ^(a)` and `Fᵢ^(b)`, separately on each graded piece, so that
the coefficients become `c'`.

This compares highest-weight modules over quantized enveloping algebras at two parameters that
differ by a sign: the coefficient `[m choose t]` at `v = ±1` is `(±1)^(t (m - t))` times the integer
binomial coefficient. No colouring of the Dynkin diagram is needed.

## Main results

* `TauCeti.exists_signs_mul_eq_zpow`: the signs.
* `TauCeti.IsHighestWeightSystem.exists_signTwist`: the change of signs.
* `TauCeti.IsHighestWeightSystem.exists_linearEquiv_of_signs`: two highest-weight systems of the
  same highest weight, whose coefficients differ by the signs above, are isomorphic up to signs.
-/

public section

open Finset DirectSum

namespace TauCeti

variable {ι Q k M M' : Type*} [AddCommGroup Q]

/-! ### The signs -/

section Signs

variable {α : ι → Q}

/-- For a linear order on `ι`, the sign `σᵢ^(pᵢ(αⱼ))` if `i < j`, and `1` otherwise. -/
private def orderSign [LinearOrder ι] (α : ι → Q) (σ : ι → ℤˣ) (p : ι → Q →+ ℤ) (i j : ι) : ℤˣ :=
  if i < j then σ i ^ p i (α j) else 1

private theorem orderSign_mul_orderSign [LinearOrder ι] {σ : ι → ℤˣ} {p : ι → Q →+ ℤ}
    (hσ : ∀ i, σ i ^ p i (α i) = 1) (hsymm : ∀ i j, σ i ^ p i (α j) = σ j ^ p j (α i)) (i j : ι) :
    orderSign α σ p i j * orderSign α σ p j i = σ i ^ p i (α j) := by
  obtain h | rfl | h := lt_trichotomy i j
  · simp [orderSign, h, h.le]
  · simp [orderSign, hσ]
  · simp [orderSign, h, h.le, hsymm i j]

/-- Let the `αᵢ` be linearly independent, `σᵢ` signs, `pᵢ : Q → ℤ` additive, `σᵢ^(pᵢ(αᵢ)) = 1` and
`σᵢ^(pᵢ(αⱼ)) = σⱼ^(pⱼ(αᵢ))`. There are sign-valued functions `eᵢ`, `hᵢ` on `Q` with product
`σᵢ^(pᵢ - 1)` and signs `θᵢⱼ`, `θᵢᵢ = 1`, such that `eᵢ` changes by `θᵢⱼ` and `hᵢ` by `θⱼᵢ` in the
direction `αⱼ`. -/
theorem exists_signs_mul_eq_zpow (hα : LinearIndependent ℤ α) {σ : ι → ℤˣ} {p : ι → Q →+ ℤ}
    (hσ : ∀ i, σ i ^ p i (α i) = 1) (hsymm : ∀ i j, σ i ^ p i (α j) = σ j ^ p j (α i)) :
    ∃ (e h : ι → Q → ℤˣ) (θ : ι → ι → ℤˣ), (∀ i, θ i i = 1) ∧
      (∀ i j μ (z : ℤ), e i (μ + z • α j) = e i μ * θ i j ^ z) ∧
      (∀ i j μ (z : ℤ), h i (μ + z • α j) = h i μ * θ j i ^ z) ∧
      ∀ i μ, e i μ * h i μ = σ i ^ (p i μ - 1) := by
  classical
  obtain ⟨_, -⟩ := exists_wellFoundedLT (α := ι)
  -- `r μ` represents the coset of `μ` modulo the span of the `αᵢ`, and `n μ` has the coordinates of
  -- `μ - r μ`.
  let S := Submodule.span ℤ (Set.range α)
  let r (μ : Q) : Q := (Submodule.Quotient.mk (p := S) μ).out
  have hr (μ : Q) : μ - r μ ∈ S :=
    (Submodule.Quotient.eq S).1 (Quotient.out_eq (Submodule.Quotient.mk (p := S) μ)).symm
  choose n hn using fun μ => (Finsupp.mem_span_range_iff_exists_finsupp).1 (hr μ)
  have hn' (μ : Q) : Finsupp.linearCombination ℤ α (n μ) = μ - r μ := hn μ
  have hradd (μ : Q) (j : ι) (z : ℤ) : r (μ + z • α j) = r μ := by
    refine congrArg Quotient.out ((Submodule.Quotient.eq S).2 ?_)
    rw [add_sub_cancel_left]
    exact S.smul_mem z (Submodule.subset_span ⟨j, rfl⟩)
  have hnadd (μ : Q) (j : ι) (z : ℤ) : n (μ + z • α j) = n μ + Finsupp.single j z := by
    refine hα ?_
    rw [map_add, hn', hn', hradd, Finsupp.linearCombination_single]
    abel
  let P (f : ι → ℤˣ) (n : ι →₀ ℤ) : ℤˣ := n.prod fun j z => f j ^ z
  have hP (f : ι → ℤˣ) (n n' : ι →₀ ℤ) : P f (n + n') = P f n * P f n' :=
    Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ => zpow_add _)
  have hPs (f : ι → ℤˣ) (j : ι) (z : ℤ) : P f (Finsupp.single j z) = f j ^ z :=
    Finsupp.prod_single_index (zpow_zero _)
  let θ := orderSign α σ p
  have hPθ (i : ι) (n : ι →₀ ℤ) : P (θ i) n * P (fun j => θ j i) n =
      σ i ^ p i (Finsupp.linearCombination ℤ α n) := by
    induction n using Finsupp.induction_linear with
    | zero => simp [P]
    | add n n' h h' => rw [hP, hP, mul_mul_mul_comm, h, h', map_add, map_add, zpow_add]
    | single j z =>
      rw [hPs, hPs, ← mul_zpow, orderSign_mul_orderSign hσ hsymm,
        Finsupp.linearCombination_single, map_zsmul, ← zpow_mul, smul_eq_mul, mul_comm z]
  refine ⟨fun i μ => P (θ i) (n μ), fun i μ => σ i ^ (p i (r μ) - 1) * P (fun j => θ j i) (n μ), θ,
    fun i => by simp [θ, orderSign], fun i j μ z => ?_, fun i j μ z => ?_, fun i μ => ?_⟩
  · dsimp only
    rw [hnadd, hP, hPs]
  · dsimp only
    rw [hnadd, hradd, hP, hPs, mul_assoc]
  · dsimp only
    rw [mul_left_comm, hPθ, hn', ← zpow_add, map_sub]
    congr 1
    ring

/-- The identity of signs behind the commutation of `Eᵢ^(a)` and `Fⱼ^(b)` for `i ≠ j`. -/
private theorem cross_identity (θ e h σ τ : ℤˣ) (a b : ℕ) :
    h ^ b * σ * ((e * θ ^ (-(b : ℤ))) ^ a * τ) = e ^ a * τ * ((h * θ ^ (a : ℤ)) ^ b * σ) := by
  rw [zpow_neg, Int.units_inv_eq_self, zpow_natCast, zpow_natCast, mul_pow, mul_pow, ← pow_mul,
    ← pow_mul, mul_comm b a]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- The identity of signs behind the change of the commutation relation of `Eᵢ^(a)` and
`Fᵢ^(b)`. -/
private theorem sign_identity {σ e h : ℤˣ} {P : ℤ} (heh : e * h = σ ^ (P - 1)) (a b t : ℕ) :
    h ^ (b + t) * σ ^ (b + t).choose 2 * (e ^ (a + t) * σ ^ (a + t).choose 2) *
        σ ^ ((t : ℤ) * (P + (a + t : ℕ) - (b + t : ℕ) - t)) =
      e ^ a * σ ^ a.choose 2 * (h ^ b * σ ^ b.choose 2) := by
  have h1 : h ^ (b + t) * e ^ (a + t) = e ^ a * h ^ b * σ ^ ((P - 1) * t) := by
    rw [pow_add, pow_add, zpow_mul, ← heh, zpow_natCast, mul_pow]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h2 : σ ^ ((P - 1) * t) * σ ^ (b + t).choose 2 * σ ^ (a + t).choose 2 *
      σ ^ ((t : ℤ) * (P + (a + t : ℕ) - (b + t : ℕ) - t)) = σ ^ a.choose 2 * σ ^ b.choose 2 := by
    simp only [← zpow_natCast σ, ← zpow_add]
    have h3 : (P - 1) * t + ((b + t).choose 2 : ℕ) + ((a + t).choose 2 : ℕ) +
        (t : ℤ) * (P + (a + t : ℕ) - (b + t : ℕ) - t) =
        2 * (t * P - t + a * t) + ((a.choose 2 : ℕ) + (b.choose 2 : ℕ)) := by
      have h4 : (t : ℤ) * t = 2 * (t.choose 2 : ℕ) + t := by
        have h5 := Nat.sq_eq_add_two_mul_choose_two t
        zify at h5
        linear_combination h5
      rw [Nat.add_choose_two, Nat.add_choose_two]
      push_cast
      linear_combination -h4
    rw [h3, zpow_add, zpow_mul, zpow_ofNat, Int.units_sq, one_zpow, one_mul]
  calc _ = h ^ (b + t) * e ^ (a + t) * (σ ^ (b + t).choose 2 * σ ^ (a + t).choose 2 *
        σ ^ ((t : ℤ) * (P + (a + t : ℕ) - (b + t : ℕ) - t))) := by ac_rfl
    _ = e ^ a * h ^ b * (σ ^ ((P - 1) * t) * σ ^ (b + t).choose 2 * σ ^ (a + t).choose 2 *
        σ ^ ((t : ℤ) * (P + (a + t : ℕ) - (b + t : ℕ) - t))) := by rw [h1]; ac_rfl
    _ = _ := by rw [h2]; ac_rfl

end Signs

variable [DecidableEq Q] [DivisionRing k] [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M'] {G : InternalGrading k M Q}

/-! ### Operators with signs on the graded pieces -/

section Twist

omit [AddCommGroup Q]

/-- The operator `T` multiplied by the sign `s μ` on the piece of degree `μ`. The diagonal operators
`DirectSum.IsInternal.diagonalAlgHom` need commutative scalars, so they are not used here. -/
private noncomputable def signTwist (G : InternalGrading k M Q) (s : Q → ℤˣ) (T : M →ₗ[k] M) :
    M →ₗ[k] M :=
  toModule k Q M (fun μ => s μ • T ∘ₗ (G.piece μ).subtype) ∘ₗ
    (decomposeLinearEquiv G.piece).toLinearMap

private theorem signTwist_apply (s : Q → ℤˣ) (T : M →ₗ[k] M) {μ : Q} {x : M}
    (hx : x ∈ G.piece μ) : signTwist G s T x = s μ • T x := by
  rw [signTwist, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply,
    decompose_of_mem _ hx, ← lof_eq_of k, toModule_lof, LinearMap.smul_apply, LinearMap.comp_apply,
    Submodule.subtype_apply]

private theorem signTwist_eq_self {s : Q → ℤˣ} (hs : ∀ μ, s μ = 1) (T : M →ₗ[k] M) :
    signTwist G s T = T :=
  G.linearMap_ext fun μ x hx => by rw [signTwist_apply s T hx, hs, one_smul]

/-- A graded subspace stable under `T` with signs is stable under `T`. -/
private theorem apply_mem_of_signTwist {N : Submodule k M} (hN : SetLike.IsHomogeneous G.piece N)
    {T : M →ₗ[k] M} {s : Q → ℤˣ} (hT : ∀ x ∈ N, signTwist G s T x ∈ N) {x : M} (hx : x ∈ N) :
    T x ∈ N := by
  classical
  rw [← sum_support_decompose G.piece x, map_sum]
  refine sum_mem fun μ _ => (N.smul_mem_iff' (s μ)).1 ?_
  rw [← signTwist_apply s T (decompose G.piece x μ).property]
  exact hT _ (hN μ hx)

end Twist

namespace IsHighestWeightSystem

variable {α : ι → Q} {c c' : ι → Q → ℕ → ℕ → ℕ → k} {G' : InternalGrading k M' Q}
  {E F : ι → ℕ → M →ₗ[k] M} {E' F' : ι → ℕ → M' →ₗ[k] M'} {lam : Q} {m : M} {m' : M'}

/-- **Change of signs.** Let `σᵢ` be signs and `pᵢ : Q → ℤ` additive with `σᵢ^(pᵢ(αᵢ)) = 1` and
`σᵢ^(pᵢ(αⱼ)) = σⱼ^(pⱼ(αᵢ))`, and let the `αᵢ` be linearly independent. A highest-weight system with
coefficients `σᵢ^(t (pᵢ(μ) + a - b - t)) c'` becomes one with coefficients `c'`, on the same graded
space with the same highest-weight vector, when `Eᵢ^(n)` and `Fᵢ^(n)` are multiplied on the piece of
degree `μ` by suitable signs `uᵢₙ(μ)` and `wᵢₙ(μ)`. -/
theorem exists_signTwist (hs : IsHighestWeightSystem α c G E F lam m)
    (hα : LinearIndependent ℤ α) {σ : ι → ℤˣ} {p : ι → Q →+ ℤ} (hσ : ∀ i, σ i ^ p i (α i) = 1)
    (hsymm : ∀ i j, σ i ^ p i (α j) = σ j ^ p j (α i))
    (hc : ∀ i μ a b t, c i μ a b t =
      σ i ^ ((t : ℤ) * (p i μ + (a : ℕ) - (b : ℕ) - t)) • c' i μ a b t) :
    ∃ (u w : ι → ℕ → Q → ℤˣ) (E' F' : ι → ℕ → M →ₗ[k] M),
      (∀ i n μ, ∀ x ∈ G.piece μ, E' i n x = u i n μ • E i n x ∧ F' i n x = w i n μ • F i n x) ∧
      IsHighestWeightSystem α c' G E' F' lam m := by
  obtain ⟨e, h, θ, hθ, he, hh, heh⟩ := exists_signs_mul_eq_zpow hα hσ hsymm
  let u (i : ι) (a : ℕ) (μ : Q) : ℤˣ := e i μ ^ a * σ i ^ a.choose 2
  let w (i : ι) (b : ℕ) (μ : Q) : ℤˣ := h i μ ^ b * σ i ^ b.choose 2
  have he' (i j : ι) (μ : Q) (b : ℕ) : e i (μ + -(b • α j)) = e i μ * θ i j ^ (-(b : ℤ)) := by
    rw [← he, neg_smul, natCast_zsmul]
  have hh' (i j : ι) (μ : Q) (a : ℕ) : h i (μ + a • α j) = h i μ * θ j i ^ (a : ℤ) := by
    rw [← hh, natCast_zsmul]
  let E' (i : ι) (a : ℕ) := signTwist G (u i a) (E i a)
  let F' (i : ι) (b : ℕ) := signTwist G (w i b) (F i b)
  have hE {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i : ι) (a : ℕ) :
      E' i a x = u i a μ • E i a x := signTwist_apply _ _ hx
  have hF {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i : ι) (b : ℕ) :
      F' i b x = w i b μ • F i b x := signTwist_apply _ _ hx
  have hEF {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i j : ι) (a b : ℕ) :
      E' i a (F' j b x) = (w j b μ * u i a (μ + -(b • α j))) • E i a (F j b x) := by
    rw [hF hx, LinearMap.map_smul_of_tower, hE ((hs.isHomogeneous_f j b).map_mem hx), smul_smul]
  have hFE {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i j : ι) (a b : ℕ) :
      F' j b (E' i a x) = (u i a μ * w j b (μ + a • α i)) • F j b (E i a x) := by
    rw [hE hx, LinearMap.map_smul_of_tower, hF ((hs.isHomogeneous_e i a).map_mem hx), smul_smul]
  refine ⟨u, w, E', F', fun i n μ x hx => ⟨hE hx i n, hF hx i n⟩, ?_⟩
  exact {
    f_zero i x := by
      rw [show F' i 0 = F i 0 from signTwist_eq_self (fun μ => by simp [w]) _, hs.f_zero]
    e_zero i x := by
      rw [show E' i 0 = E i 0 from signTwist_eq_self (fun μ => by simp [u]) _, hs.e_zero]
    isHomogeneous_f i n := LinearMap.isHomogeneous_def.2 fun μ x hx =>
      hF hx i n ▸ Submodule.smul_of_tower_mem _ _ ((hs.isHomogeneous_f i n).map_mem hx)
    e_f_of_ne {μ x} hx i j hij a b := by
      rw [hEF hx, hFE hx, hs.e_f_of_ne hx hij]
      congr 1
      simp only [u, w, he', hh']
      exact cross_identity _ _ _ _ _ a b
    e_f_self {μ x} hx i a b := by
      rw [hEF hx, hs.e_f_self hx, smul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [mem_range, Nat.lt_succ_iff, le_min_iff] at ht
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ht.1
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ht.2
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hFE hx, hc, smul_assoc, smul_smul,
        smul_comm (c' _ _ _ _ _)]
      congr 1
      simp only [u, w, he', hh', hθ, one_zpow, mul_one]
      exact sign_identity (heh i μ) a b t
    mem := hs.mem
    ne_zero := hs.ne_zero
    e_add_one_apply_eq_zero i n := by rw [hE hs.mem, hs.e_add_one_apply_eq_zero, smul_zero]
    eq_bot_or_eq_top N hNE hNF hN := hs.eq_bot_or_eq_top N
      (fun i n _ hx => apply_mem_of_signTwist hN (hNE i n) hx)
      (fun i n _ hx => apply_mem_of_signTwist hN (hNF i n) hx) hN }

/-- Two highest-weight systems of the same highest weight are isomorphic as graded vector spaces if
their coefficients differ by the signs of `IsHighestWeightSystem.exists_signTwist`, under the
hypotheses there on `αᵢ`, `σᵢ` and `pᵢ`. The isomorphism sends `m` to `m'` and commutes with
`Eᵢ^(n)` and `Fᵢ^(n)` up to signs `uᵢₙ(μ)` and `wᵢₙ(μ)` on the piece of degree `μ`. -/
theorem exists_linearEquiv_of_signs (hs : IsHighestWeightSystem α c G E F lam m)
    (hs' : IsHighestWeightSystem α c' G' E' F' lam m') (hα : LinearIndependent ℤ α) {σ : ι → ℤˣ}
    {p : ι → Q →+ ℤ} (hσ : ∀ i, σ i ^ p i (α i) = 1)
    (hsymm : ∀ i j, σ i ^ p i (α j) = σ j ^ p j (α i))
    (hc : ∀ i μ a b t, c i μ a b t =
      σ i ^ ((t : ℤ) * (p i μ + (a : ℕ) - (b : ℕ) - t)) • c' i μ a b t) :
    ∃ (u w : ι → ℕ → Q → ℤˣ) (f : M ≃ₗ[k] M'), f m = m' ∧
      (∀ μ x, x ∈ G.piece μ ↔ f x ∈ G'.piece μ) ∧
      ∀ i n μ, ∀ x ∈ G.piece μ,
        f (E i n x) = u i n μ • E' i n (f x) ∧ f (F i n x) = w i n μ • F' i n (f x) := by
  obtain ⟨u, w, E₁, F₁, h₁, hs₁⟩ := hs.exists_signTwist hα hσ hsymm hc
  obtain ⟨f, ⟨hm, hE, hF, hG⟩, -⟩ := hs₁.existsUnique_linearEquiv_of_linearIndependent hs' hα
  refine ⟨u, w, f, hm, hG, fun i n μ x hx => ⟨?_, ?_⟩⟩
  · rw [← hE, (h₁ i n μ x hx).1, ← f.coe_toLinearMap, LinearMap.map_smul_of_tower, smul_smul,
      Int.units_mul_self, one_smul]
  · rw [← hF, (h₁ i n μ x hx).2, ← f.coe_toLinearMap, LinearMap.map_smul_of_tower, smul_smul,
      Int.units_mul_self, one_smul]

end IsHighestWeightSystem

end TauCeti
