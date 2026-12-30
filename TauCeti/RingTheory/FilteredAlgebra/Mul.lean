/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.FilteredAlgebra.Basic

/-!
# The product of two filtrations

Let `F` and `G` be decreasing multiplicative filtrations of a commutative semiring by ideals. Their
product `F.mul G` has the terms `∑ₖ F ^ (i - k) * G ^ k`. It is the smallest filtration which
contains `F` and `G`.

A derivation which lowers each of the two filtrations by at most one step does the same with their
product.

## Main definitions

* `TauCeti.AlgFiltration.mul`: the product of two filtrations.

## Main results

* `TauCeti.AlgFiltration.forall_mul_ideal_le_iff`: the universal property.
* `Derivation.apply_mem_mul_ideal_smul_top`: derivations and the product filtration.
-/

public section

namespace TauCeti.AlgFiltration

variable {A : Type*} [CommSemiring A] (F G : AlgFiltration A)

/-- The product of two filtrations, with the terms `∑ₖ F ^ (i - k) * G ^ k`. The summands with
`k > i` are contained in the one with `k = i`. -/
noncomputable def mul : AlgFiltration A where
  ideal i := ⨆ k, F.ideal (i - k) * G.ideal k
  isTwoSided _ := inferInstance
  antitone _ _ h := iSup_mono fun k ↦ Ideal.mul_mono_left (F.antitone (Nat.sub_le_sub_right h k))
  ideal_zero := top_le_iff.1 <| le_iSup_of_le 0 (by simp)
  mul_mem {i j x y} hx hy := by
    have h := Ideal.mul_mem_mul hx hy
    rw [Ideal.iSup_mul] at h
    refine iSup_le (fun k ↦ (Ideal.mul_iSup _ _).trans_le <| iSup_le fun l ↦ ?_) h
    rw [mul_mul_mul_comm]
    exact (Ideal.mul_mono ((F.ideal_mul_le _ _).trans (F.antitone (by omega)))
      (G.ideal_mul_le k l)).trans (le_iSup (fun m ↦ F.ideal (i + j - m) * G.ideal m) (k + l))

/-- The defining supremum of the product of two filtrations. -/
theorem mul_ideal (i : ℕ) : (F.mul G).ideal i = ⨆ k, F.ideal (i - k) * G.ideal k := (rfl)

variable {F G}

/-- An ideal contains the term of order `i` of the product if and only if it contains the products
of the terms of orders `i - k` and `k`, for all `k`. -/
theorem mul_ideal_le_iff {i : ℕ} {I : Ideal A} :
    (F.mul G).ideal i ≤ I ↔ ∀ k, F.ideal (i - k) * G.ideal k ≤ I := by
  rw [mul_ideal, iSup_le_iff]

variable (F G) in
/-- The product of the terms of orders `a` and `b` lies in the term of order `i ≤ a + b`. -/
theorem ideal_mul_ideal_le_mul_ideal {a b i : ℕ} (h : i ≤ a + b) :
    F.ideal a * G.ideal b ≤ (F.mul G).ideal i :=
  (Ideal.mul_mono_left (F.antitone (by omega))).trans (mul_ideal_le_iff.1 le_rfl b)

variable (F G) in
/-- The product contains the first filtration. -/
theorem ideal_le_mul_ideal_left (i : ℕ) : F.ideal i ≤ (F.mul G).ideal i := by
  simpa using F.ideal_mul_ideal_le_mul_ideal G (a := i) (b := 0) le_rfl

variable (F G) in
/-- The product contains the second filtration. -/
theorem ideal_le_mul_ideal_right (i : ℕ) : G.ideal i ≤ (F.mul G).ideal i := by
  simpa using F.ideal_mul_ideal_le_mul_ideal G (a := 0) (b := i) (by omega)

/-- **Universal property**: the product is the smallest filtration which contains both factors. -/
theorem forall_mul_ideal_le_iff {H : AlgFiltration A} :
    (∀ i, (F.mul G).ideal i ≤ H.ideal i) ↔
      (∀ i, F.ideal i ≤ H.ideal i) ∧ ∀ i, G.ideal i ≤ H.ideal i := by
  refine ⟨fun h ↦ ⟨fun i ↦ (F.ideal_le_mul_ideal_left G i).trans (h i),
    fun i ↦ (F.ideal_le_mul_ideal_right G i).trans (h i)⟩, fun h i ↦ mul_ideal_le_iff.2 fun k ↦ ?_⟩
  exact (Ideal.mul_mono (h.1 _) (h.2 k)).trans
    ((H.ideal_mul_le _ _).trans (H.antitone (by omega)))

end TauCeti.AlgFiltration

namespace Derivation

open TauCeti

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
  [Module R M] [Module A M] {F G : AlgFiltration A}

/-- A derivation which lowers each of two filtrations by at most one step lowers their product by
at most one step. -/
theorem apply_mem_mul_ideal_smul_top (θ : Derivation R A M)
    (hF : ∀ i, ∀ x ∈ F.ideal (i + 1), θ x ∈ F.ideal i • (⊤ : Submodule A M))
    (hG : ∀ i, ∀ x ∈ G.ideal (i + 1), θ x ∈ G.ideal i • (⊤ : Submodule A M)) {i : ℕ} {x : A}
    (hx : x ∈ (F.mul G).ideal (i + 1)) : θ x ∈ (F.mul G).ideal i • (⊤ : Submodule A M) := by
  -- the products of the terms of orders `a` and `b` contribute to step `i` if `i ≤ a + b`
  have key {a b : ℕ} (h : i ≤ a + b) {u : A} {m : M} (hu : u ∈ F.ideal a)
      (hm : m ∈ G.ideal b • (⊤ : Submodule A M)) :
      u • m ∈ (F.mul G).ideal i • (⊤ : Submodule A M) := by
    refine Submodule.smul_mono_left (F.ideal_mul_ideal_le_mul_ideal G h) ?_
    rw [Submodule.mul_smul]
    exact Submodule.smul_mem_smul hu hm
  have key' {a b : ℕ} (h : i ≤ a + b) {v : A} {m : M} (hv : v ∈ G.ideal b)
      (hm : m ∈ F.ideal a • (⊤ : Submodule A M)) :
      v • m ∈ (F.mul G).ideal i • (⊤ : Submodule A M) := by
    refine Submodule.smul_mono_left (F.ideal_mul_ideal_le_mul_ideal G h) ?_
    rw [mul_comm, Submodule.mul_smul]
    exact Submodule.smul_mem_smul hv hm
  rw [AlgFiltration.mul_ideal] at hx
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => exact map_add θ x y ▸ add_mem hx hy
  | mem k x hx =>
    induction hx using Submodule.mul_induction_on' with
    | add x _ y _ hx hy => exact map_add θ x y ▸ add_mem hx hy
    | mem_mul_mem u hu v hv =>
      rw [leibniz]
      refine add_mem ?_ ?_
      · cases k with
        | zero => exact key (b := 0) (by omega) hu (by simp)
        | succ k => exact key (by omega) hu (hG k v hv)
      · obtain h | ⟨a, ha⟩ : i + 1 - k = 0 ∨ ∃ a, i + 1 - k = a + 1 := by
          cases i + 1 - k <;> simp
        · exact key' (a := 0) (by omega) hv (by simp)
        · exact key' (a := a) (by omega) hv (hF a u (ha ▸ hu))

end Derivation
