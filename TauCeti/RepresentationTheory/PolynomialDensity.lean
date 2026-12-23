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
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Matrix coefficients on subgroups of finite index

Let `G` be preconnected. Suppose every polynomial in matrix coefficients of `ρ` that
vanishes on `W` vanishes on `G`. Let `J` be a subgroup of finite index in `W`.
Then each continuous matrix coefficient that is constant on `J` is constant on `G`,
provided all the matrix coefficients are continuous.

The common level sets at the identity define a closed submonoid. Its translates by
representatives of `W / J` cover `G`. Otherwise a product of separating equations
would vanish on `W` and have a nonzero value at a point outside the cover.
Every representative has a positive power in `J`. Thus each translate that contains
the identity lies in the submonoid. The submonoid is open, so it equals `G`.

## References

The bounded volume argument and the family of subgroups in the following
references motivate this finite index step.

* S. G. Dani and G. A. Margulis, *Limit distributions of orbits of unipotent flows and
  values of quadratic forms*, Advances in Soviet Mathematics 16, Part I (1993), Theorem 5.1.
* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis,
  Tata Institute of Fundamental Research (1994), Notation 2.15 and Proposition 2.16.
-/

public section

open Set

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {W : Subgroup G} {J : Subgroup W} {ρ : Representation k G V}

/-- Elements where each matrix coefficient that is constant on `J` has its value at one. -/
private def matrixCoefficientHull (ρ : Representation k G V) (J : Subgroup W) : Submonoid G where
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

private theorem mem_matrixCoefficientHull {a : G} :
    a ∈ matrixCoefficientHull ρ J ↔ ∀ (v : V) (L : V →ₗ[k] k),
      (∀ b ∈ J, L (ρ b.val v) = L v) → L (ρ a v) = L v := Iff.rfl

private theorem matrixCoefficientHull_cover [IsDomain k] {n : ℕ} (r : Fin n → W)
    (hr : ∀ a : W, ∃ i, (r i)⁻¹ * a ∈ J)
    (hd : ∀ (z : Fin n → V) (L : Fin n → V →ₗ[k] k) (P : MvPolynomial (Fin n) k),
      (∀ a ∈ W, MvPolynomial.eval (fun i ↦ L i (ρ a (z i))) P = 0) →
      ∀ b : G, MvPolynomial.eval (fun i ↦ L i (ρ b (z i))) P = 0)
    (b : G) : ∃ i, (r i).val⁻¹ * b ∈ matrixCoefficientHull ρ J := by
  by_contra! hn
  have hbad (i : Fin n) : ∃ (v : V) (L : V →ₗ[k] k),
      (∀ a ∈ J, L (ρ a.val v) = L v) ∧
      L (ρ ((r i).val⁻¹ * b) v) ≠ L v := by
    by_contra! h
    exact hn i (mem_matrixCoefficientHull.mpr h)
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

private theorem isClosed_matrixCoefficientHull [TopologicalSpace k] [T1Space k]
    (hc : ∀ (v : V) (L : V →ₗ[k] k), Continuous (fun g ↦ L (ρ g v))) :
    IsClosed (matrixCoefficientHull ρ J : Set G) := by
  apply closure_subset_iff_isClosed.mp
  intro a ha
  apply mem_matrixCoefficientHull.mpr
  intro v L h
  have he : IsClosed {g : G | L (ρ g v) = L v} := isClosed_singleton.preimage (hc v L)
  exact closure_minimal (s := (matrixCoefficientHull ρ J : Set G))
    (fun _ hb ↦ mem_matrixCoefficientHull.mp hb v L h) he ha

variable [SeparatelyContinuousMul G]

/-- Let `G` be preconnected and suppose all matrix coefficients of `ρ` are continuous.
If polynomial identities in these coefficients extend from `W` to `G`, a coefficient
that is constant on a subgroup of finite index in `W` is constant on `G`.
This applies, for example, to the adjoint action of a preconnected group when the image
of `W` is Zariski dense in the adjoint image of the group. -/
theorem matrixCoefficient_eq_of_finiteIndex [IsDomain k] [TopologicalSpace k] [T1Space k]
    [PreconnectedSpace G] [J.FiniteIndex]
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
  have hp (i : Fin n) : ∃ m : ℕ, 0 < m ∧ (r i).val ^ m ∈ matrixCoefficientHull ρ J := by
    obtain ⟨m, hm, _, hj⟩ :=
      Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero (H := J)) (r i)
    exact ⟨m, hm, mem_matrixCoefficientHull.mpr fun _ _ h ↦ h _ hj⟩
  have he : matrixCoefficientHull ρ J = ⊤ :=
    Submonoid.eq_top_of_isClosed_of_finite_cover_of_pow_mem (r := fun i ↦ (r i).val)
      (isClosed_matrixCoefficientHull (J := J) hc) hp
      (matrixCoefficientHull_cover (ρ := ρ) (J := J) r hr (hd n))
  intro v L h a
  have hm : a ∈ matrixCoefficientHull ρ J := by
    rw [he]
    exact Submonoid.mem_top _
  exact mem_matrixCoefficientHull.mp hm v L h

end Representation
