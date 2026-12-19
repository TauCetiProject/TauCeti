/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Connected.Clopen

/-!
# Matrix coefficients on subgroups of finite index

Let `G` be connected. Suppose every polynomial in matrix coefficients of `ρ` that
vanishes on `W` vanishes on `G`. Let `J` be a subgroup of finite index in `W`.
Then each continuous matrix coefficient that is constant on `J` is constant on `G`,
provided all the matrix coefficients are continuous.

The common level sets at the identity define a closed submonoid. Its translates by
representatives of `W / J` cover `G`. Otherwise a product of separating equations
would vanish on `W` and have a nonzero value at a point outside the cover.
Every representative has a positive power in `J`. Thus each translate that contains
the identity lies in the submonoid. The submonoid is open, so it equals `G`.
-/

public section

open Set Filter Topology

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {W : Subgroup G} {J : Subgroup W} {ρ : Representation k G V}

/-- Elements where each matrix coefficient that is constant on `J` has its value at one. -/
private def matrixCoeffHull (ρ : Representation k G V) (J : Subgroup W) : Submonoid G where
  carrier := {a | ∀ (v : V) (L : V →ₗ[k] k), (∀ b ∈ J,
    L (ρ b.val v) = L v) → L (ρ a v) = L v}
  one_mem' := by
    intro v L _
    rw [map_one, one_apply_eq_self]
  mul_mem' := by
    intro a b ha hb v L h
    rw [map_mul, mul_apply_eq_comp]
    refine Eq.trans ?_ (ha v L h)
    refine hb v (L ∘ₗ ρ a) ?_
    intro c hc
    simp only [LinearMap.comp_apply]
    rw [ha v L h, ← h c hc]
    apply ha
    intro d hd
    rw [h c hc]
    simpa only [Subgroup.coe_mul, map_mul, mul_apply_eq_comp] using h _ (J.mul_mem hd hc)

private theorem matrixCoeffHull_cover [IsDomain k] {n : ℕ} (r : Fin n → W)
    (hr : ∀ a : W, ∃ i, (r i)⁻¹ * a ∈ J)
    (hd : ∀ (z : Fin n → V) (L : Fin n → V →ₗ[k] k) (P : MvPolynomial (Fin n) k),
      (∀ a ∈ W, MvPolynomial.eval (fun i ↦ L i (ρ a (z i))) P = 0) →
      ∀ b : G, MvPolynomial.eval (fun i ↦ L i (ρ b (z i))) P = 0)
    (b : G) : ∃ i, (r i).val⁻¹ * b ∈ matrixCoeffHull ρ J := by
  by_contra! hn
  have hbad (i : Fin n) : ∃ (v : V) (L : V →ₗ[k] k),
      (∀ a ∈ J, L (ρ a.val v) = L v) ∧
      L (ρ ((r i).val⁻¹ * b) v) ≠ L v := by
    by_contra! h
    exact hn i h
  choose z L hJ hne using hbad
  let T (i : Fin n) := L i ∘ₗ ρ ((r i).val⁻¹)
  let P : MvPolynomial (Fin n) k := ∏ i, (MvPolynomial.X i - MvPolynomial.C (L i (z i)))
  have he (a : G) :
      MvPolynomial.eval (fun i ↦ T i (ρ a (z i))) P =
        ∏ i, (L i (ρ ((r i).val⁻¹ * a) (z i)) - L i (z i)) := by
    simp only [P, T, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      LinearMap.comp_apply, map_mul, mul_apply_eq_comp]
  have hz : MvPolynomial.eval (fun i ↦ T i (ρ b (z i))) P = 0 := by
    refine hd z T P ?_ b
    intro a ha
    obtain ⟨i, hi⟩ := hr ⟨a, ha⟩
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr (hJ i _ hi))
  rw [he, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  exact hne i (sub_eq_zero.mp hi)

variable [TopologicalSpace G]

private theorem isClosed_matrixCoeffHull [TopologicalSpace k] [T1Space k]
    (hc : ∀ (v : V) (L : V →ₗ[k] k), Continuous (fun g ↦ L (ρ g v))) :
    IsClosed (matrixCoeffHull ρ J : Set G) := by
  apply closure_subset_iff_isClosed.mp
  intro a ha v L h
  have he : IsClosed {g : G | L (ρ g v) = L v} := isClosed_singleton.preimage (hc v L)
  exact closure_minimal (s := (matrixCoeffHull ρ J : Set G)) (fun _ hb ↦ hb v L h) he ha

variable [ContinuousMul G]

private theorem eq_univ_of_finite_cover [ConnectedSpace G] [J.FiniteIndex]
    {M : Submonoid G} (hc : IsClosed (M : Set G)) (hJ : ∀ a ∈ J, a.val ∈ M)
    {n : ℕ} {r : Fin n → W} (hcov : ∀ b : G, ∃ i, (r i).val⁻¹ * b ∈ M) :
    (M : Set G) = univ := by
  have hpow (a : W) (ha : a.val⁻¹ ∈ M) : a.val ∈ M := by
    obtain ⟨n, hn, _, hj⟩ :=
      Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero (H := J)) a
    cases n with
    | zero => exact (lt_irrefl _ hn).elim
    | succ n =>
      have hp := M.mul_mem (M.pow_mem ha n) (hJ _ hj)
      rw [Subgroup.coe_pow, pow_succ, inv_pow, inv_mul_cancel_left] at hp
      exact hp
  have hnear : ∀ᶠ b in 𝓝 (1 : G), ∀ i, (r i).val⁻¹ * b ∈ M → (r i).val ∈ M := by
    apply eventually_all.mpr
    intro i
    by_cases hi : (r i).val ∈ M
    · exact Eventually.of_forall fun _ _ ↦ hi
    have ht : Continuous (fun b : G ↦ (r i).val⁻¹ * b) := continuous_const.mul continuous_id
    have h₁ : (r i).val⁻¹ * 1 ∈ (M : Set G)ᶜ := by
      rw [mul_one]
      exact fun h ↦ hi (hpow _ h)
    have he : ∀ᶠ b in 𝓝 (1 : G), (r i).val⁻¹ * b ∉ M :=
      (ht.tendsto 1) (hc.isOpen_compl.mem_nhds h₁)
    exact he.mono fun _ hb h ↦ (hb h).elim
  have h₁ : ∀ᶠ b in 𝓝 (1 : G), b ∈ M := by
    filter_upwards [hnear] with b hb
    obtain ⟨i, hi⟩ := hcov b
    simpa only [mul_inv_cancel_left] using M.mul_mem (hb i hi) hi
  have ho : IsOpen (M : Set G) := by
    refine isOpen_iff_mem_nhds.mpr fun a ha ↦ ?_
    have ht : Tendsto (fun b : G ↦ a⁻¹ * b) (𝓝 a) (𝓝 1) := by
      simpa only [inv_mul_cancel] using
        (show Continuous (fun b : G ↦ a⁻¹ * b) from continuous_const.mul continuous_id).tendsto a
    exact (ht.eventually h₁).mono fun b hb ↦ by
      change b ∈ M
      simpa only [mul_inv_cancel_left] using M.mul_mem ha hb
  exact IsClopen.eq_univ ⟨hc, ho⟩ ⟨1, M.one_mem⟩

/-- If polynomial identities in matrix coefficients extend from `W` to `G`, a matrix
coefficient that is constant on a subgroup of finite index in `W` is constant on `G`.
This applies, for example, to the adjoint action of a connected group when the image
of `W` is Zariski dense in the adjoint image of the group. -/
theorem matrixCoeff_eq_of_finiteIndex [IsDomain k] [TopologicalSpace k] [T1Space k]
    [ConnectedSpace G] [J.FiniteIndex]
    (hc : ∀ (v : V) (L : V →ₗ[k] k), Continuous (fun g ↦ L (ρ g v)))
    (hd : ∀ (n : ℕ) (z : Fin n → V) (L : Fin n → V →ₗ[k] k) (P : MvPolynomial (Fin n) k),
      (∀ a ∈ W, MvPolynomial.eval (fun i ↦ L i (ρ a (z i))) P = 0) →
      ∀ b : G, MvPolynomial.eval (fun i ↦ L i (ρ b (z i))) P = 0) :
    ∀ (v : V) (L : V →ₗ[k] k), (∀ a ∈ J, L (ρ a.val v) = L v) →
      ∀ a : G, L (ρ a v) = L v := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (W ⧸ J)
  let r : Fin n → W := fun i ↦ (e.symm i).out
  have hr (a : W) : ∃ i, (r i)⁻¹ * a ∈ J := by
    refine ⟨e (a : W ⧸ J), QuotientGroup.eq.mp ?_⟩
    exact (QuotientGroup.out_eq' _).trans (e.symm_apply_apply _)
  have he : (matrixCoeffHull ρ J : Set G) = univ :=
    eq_univ_of_finite_cover (J := J) (r := r) (isClosed_matrixCoeffHull (J := J) hc)
      (fun _ ha v L h ↦ h _ ha) (matrixCoeffHull_cover (ρ := ρ) (J := J) r hr (hd n))
  intro v L h a
  have hm : a ∈ matrixCoeffHull ρ J := Set.eq_univ_iff_forall.mp he a
  exact hm v L h

end Representation
