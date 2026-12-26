/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.QDividedCompletion
import TauCeti.RingTheory.Prismatic.QDividedIndecomposable

/-!
# A completed Nygaard filtration that is not generated in degree one

We detect the coefficient of the normalized monomial of weight `p` modulo the Jacobson
radical. This works in the completed algebra even when the ideal of definition is
larger than the principal ideal used in the Nygaard filtration.
-/

public section

namespace TauCeti

open Ideal

variable {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B] {I L : Ideal A}
  (c : AdicBasis ι I B) (hI : I ≤ L) {P : ι → Prop}

include hI in
private theorem AdicBasis.apply_mem_of_coord_mem (f : B →ₗ[A] A) {x : B}
    (hx : ∀ i, P i → c.coord i x ∈ L) (hf : ∀ i, ¬P i → f (c.b i) ∈ L) :
    f x ∈ L := by
  change x ∈ Submodule.comap f L
  refine c.mem_of_coord (n := 1) ((Submodule.smul_top_le_comap_smul_top _ f).trans
    (Submodule.comap_mono ?_)) ?_
  · rwa [pow_one, Ideal.smul_eq_mul, Ideal.mul_top]
  intro i
  rw [Submodule.mem_comap, map_smul, smul_eq_mul]
  by_cases hi : P i
  · exact L.mul_mem_right _ (hx i hi)
  · exact L.mul_mem_left _ (hf i hi)

include hI in
/-- To detect a basis vector outside `J² + J'`, it suffices to control the coefficients on
`P` of elements of `J`, one structure constant outside `P`, and the target coordinate on `J'`. -/
theorem AdicBasis.notMem_sq_sup_of_coord {J J' : Ideal B} {k : ι} (hn : L ≠ ⊤)
    (hJ : ∀ x ∈ J, ∀ i, P i → c.coord i x ∈ L)
    (hm : ∀ i j, ¬P i → ¬P j → c.coord k (c.b i * c.b j) ∈ L)
    (hJ' : ∀ x ∈ J', c.coord k x ∈ L) :
    c.b k ∉ J ^ 2 ⊔ J' := by
  have h (z : B) (hz : z ∈ J ^ 2) : c.coord k z ∈ L := by
    rw [Submodule.pow_succ, Submodule.pow_one] at hz
    refine Submodule.mul_induction_on hz ?_ (fun x y hx hy ↦ by
      rw [map_add]
      exact L.add_mem hx hy)
    intro x hx y hy
    refine c.apply_mem_of_coord_mem hI ((c.coord k).comp (LinearMap.mul A B x))
      (hJ y hy) fun j hj ↦ ?_
    change c.coord k (x * c.b j) ∈ L
    rw [mul_comm]
    refine c.apply_mem_of_coord_mem hI ((c.coord k).comp (LinearMap.mul A B (c.b j)))
      (hJ x hx) fun i hi ↦ hm j i hj hi
  intro hk
  apply hn
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hk
  have hs := L.add_mem (h x hx) (hJ' y hy)
  rw [← map_add, he, AdicBasis.coord_b_self] at hs
  exact (eq_top_iff_one _).mpr hs

namespace Prismatic.QDividedAlgebra

open QCrys Nygaard rootExponents

variable {K : Type*} [Field K] [Algebra A K] [FaithfulSMul A K]
  {q : A} {p : ℕ} {φ : A ≃+* A} {f : K →+* K}
  [IsAdicComplete (span {(p : A), qInteger q p}) A]
  (hp : p.Prime) (hq : φ q = q ^ p) (hd : IsLeftRegular (qInteger q p))
  (hf : ∀ a, f (algebraMap A K a) = algebraMap A K (φ a))
  (hdiv : ∀ k : ℕ, ∃ l : ℕ, ∀ a, qInteger q p * a ∈
    span {(p : A), qInteger q p} ^ l → a ∈ span {(p : A), qInteger q p} ^ k)

local notation "δ" => qInteger q p
local notation "R" => algebra K q (@weight p)
local notation "C" => AdicCompletion (Ideal.map (algebraMap A R) (span {(p : A), δ})) R
local notation "D" => algebraMap A C δ
local notation "Ψ" => completedFrobenius hp hq hd hf
local notation "c₀" => completedBasis hp hq hd K

private theorem coord_mul_mem_jacobson {k i j : rootExponents p} (hk : weight k = p)
    (hi : weight i ≠ 0) (hj : weight j ≠ 0) :
    (c₀).coord k ((c₀).b i * (c₀).b j) ∈ Ring.jacobson A := by
  have := (algebraMap A K).domain_nontrivial
  have hn (a : rootExponents p) : qFactorial q (weight a) ≠ 0 :=
    qFactorial_ne_zero hp hq hd _
  have h (a : rootExponents p) (ha : weight a ≠ 0) (l : rootExponents p) (hl : weight l = 0) :
      (basis K add_weight_le hn).repr (generator K q weight a) l ∈ Ring.jacobson A := by
    rw [← basis_apply K add_weight_le hn, Module.Basis.repr_self_apply,
      ite_eq_right (show a ≠ l from fun e ↦ ha (e ▸ hl))]
    exact zero_mem _
  rw [completedBasis_b, completedBasis_b, ← map_mul, completedBasis_coord_algebraMap]
  exact repr_mul_mem K add_weight_le hn (fun n hlt ↦ isUnit_qFactorial_of_div_eq_zero
    (isUnit_qInteger hp) (Nat.div_eq_of_lt hlt)) (IsAdicComplete.le_jacobson
      (span {(p : A), δ}) (subset_span (by simp))) (h i hi) (h j hj) hk

include hdiv in
/-- In the completed root algebra the normalized monomial of weight `p` lies outside
the square of the first Nygaard step even modulo the next step. In particular its
graded class cannot be a sum of products of positive-degree classes. -/
theorem generator_notMem_fil_one_sq_sup_completed {k : rootExponents p} (hk : weight k = p) :
    algebraMap R C (generator K q weight k) ∉
      fil Ψ (span {D}) 1 ^ 2 ⊔ fil Ψ (span {D}) (p + 1) := by
  have := (algebraMap A K).domain_nontrivial
  have hI := IsAdicComplete.le_jacobson (span {(p : A), δ})
  have hδ : φ.symm δ ∈ Ring.jacobson A := by
    have h := Ideal.mem_map_of_mem φ.symm.toRingHom (hI (show δ ∈ span {(p : A), δ} from
      subset_span (by simp)))
    rwa [← Ideal.jacobson_bot, Ideal.map_jacobson_of_bijective (f := φ.symm.toRingHom)
      φ.symm.bijective, Ideal.map_bot, Ideal.jacobson_bot] at h
  rw [← completedBasis_b hp hq hd]
  refine (c₀).notMem_sq_sup_of_coord (P := fun i ↦ weight i = 0) hI ?_ ?_
    (fun i j ↦ coord_mul_mem_jacobson hp hq hd hk) ?_
  · rw [← Ideal.jacobson_bot, Ne, Ideal.jacobson_eq_top_iff]
    exact bot_ne_top
  · intro x hx i hi
    obtain ⟨z, hz, -⟩ := (mem_fil_completed_iff hp hq hd hf hdiv).mp hx
    rw [hz, hi, Nat.sub_zero, pow_one, ← map_qInteger]
    exact Ideal.mul_mem_right _ _ hδ
  intro x hx
  obtain ⟨z, hz, -⟩ := (mem_fil_completed_iff hp hq hd hf hdiv).mp hx
  rw [hz, hk, Nat.add_sub_cancel_left, pow_one, ← map_qInteger]
  exact Ideal.mul_mem_right _ _ hδ

include hdiv in
/-- No monomial of weight `p` belongs to the square of the first step. -/
theorem generator_notMem_fil_one_sq_completed {k : rootExponents p} (hk : weight k = p) :
    algebraMap R C (generator K q weight k) ∉ fil Ψ (span {D}) 1 ^ 2 :=
  fun h ↦ generator_notMem_fil_one_sq_sup_completed hp hq hd hf hdiv hk
    (Submodule.mem_sup_left h)

include hdiv in
/-- The witness `Y^p / [p]_q!` separates the true Nygaard step from the ordinary
`p`-th ideal power in the completed algebra. -/
theorem fil_ne_pow_fil_one_completed : fil Ψ (span {D}) p ≠ fil Ψ (span {D}) 1 ^ p := by
  intro he
  have h := generator_mem_fil_completed hp hq hd hf (p : rootExponents p)
  rw [weight_natCast, he] at h
  exact generator_notMem_fil_one_sq_completed hp hq hd hf hdiv (weight_natCast p p)
    (Ideal.pow_le_pow_right hp.two_le h)

end Prismatic.QDividedAlgebra

end TauCeti
