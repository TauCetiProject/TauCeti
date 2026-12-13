/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Recovering ideal powers from successive layers

Let `Jₙ` be a filtration of an `R`-module `M` with `Jₙ = Iⁿ M + Jₙ₊₁`. If the
images of `Jₙ` in the quotients `M / Iⁿ M` jointly detect zero in the `I`-adic
completion, then `Jₙ = Iⁿ M` for every `n`. The proof represents an element of
`Jₙ` by successively deeper remainders that retain its residue modulo `Iⁿ M`.
They form an adic Cauchy sequence whose limit lies in every lifted filtration term.

For a contraction of an exceptional curve, the ideals of functions vanishing on
its thickenings give such a filtration. The comparison identifies those ideals
with powers of the maximal ideal at the contracted point.

## References

* The completed-ring argument in Stacks Project, [Lemma 54.16.4](https://stacks.math.columbia.edu/tag/0C2L).
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/RingTheory/AdicCompletion/IdealFiltration.lean` and its application in
  `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/LocalFiltration.lean`.
-/

public section

open AdicCompletion

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Suppose `Jₙ = Iⁿ M + Jₙ₊₁`, and the only element of the `I`-adic completion whose
`n`th coordinate lies in `Jₙ / Iⁿ M` for every `n` is zero. Then `Jₙ = Iⁿ M` for every `n`. -/
theorem Submodule.eq_pow_smul_top_of_sup_succ_of_adicCompletion (I : Ideal R)
    (J : ℕ → Submodule R M) (hstep : ∀ n, I ^ n • ⊤ ⊔ J (n + 1) = J n)
    (hsep : ∀ a : AdicCompletion I M,
      (∀ n, eval I M n a ∈ (J n).map (I ^ n • (⊤ : Submodule R M)).mkQ) → a = 0)
    (n : ℕ) : J n = I ^ n • ⊤ := by
  have hJ : Antitone J := antitone_nat_of_succ_le fun j ↦ le_sup_right.trans_eq (hstep j)
  refine le_antisymm (fun x hx ↦ ?_) (le_sup_left.trans_eq (hstep n))
  have lift (j : ℕ) (y : J (n + j)) :
      ∃ z : J (n + j + 1), (y : M) - z ∈ I ^ (n + j) • (⊤ : Submodule R M) := by
    have hy : (y : M) ∈ I ^ (n + j) • ⊤ ⊔ J (n + j + 1) := by
      rw [hstep]
      exact y.property
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy
    exact ⟨⟨b, hb⟩, by simpa [← hab] using ha⟩
  classical
  choose next hnext using lift
  -- Keep the remainder in a deeper filtration term at each step.
  let r : (j : ℕ) → J (n + j) :=
    Nat.rec ⟨x, hx⟩ fun j y ↦ next j y
  -- `r (j + 1)` unfolds to `next j (r j)`, since `n + (j + 1)` reduces to `n + j + 1`.
  have hr_succ (j : ℕ) : (r (j + 1)).val = (next j (r j)).val := rfl
  have hdiff (j : ℕ) : (r j).val - (r (j + 1)).val ∈ I ^ (n + j) • (⊤ : Submodule R M) := by
    rw [hr_succ]
    exact hnext j (r j)
  let c := AdicCauchySequence.mk (I := I) (M := M) (fun j ↦ (r j).val) fun j ↦ by
    rw [SModEq.sub_mem]
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_left j n)) (hdiff j)
  have hc : AdicCompletion.mk I M c = 0 := by
    apply hsep
    intro j
    rw [eval_apply, mk_apply_coe]
    exact Submodule.mem_map_of_mem (hJ (Nat.le_add_left j n) (r j).property)
  -- All remainders retain the original residue modulo the fixed power.
  have hr (j : ℕ) : x - (r j).val ∈ I ^ n • (⊤ : Submodule R M) := by
    induction j with
    | zero => exact sub_self x ▸ zero_mem _
    | succ j ih =>
      rw [← sub_add_sub_cancel x (r j).val (r (j + 1)).val]
      exact add_mem ih (Submodule.smul_mono_left
        (Ideal.pow_le_pow_right (Nat.le_add_right n j)) (hdiff j))
  have hn : (r n).val ∈ I ^ n • (⊤ : Submodule R M) := by
    have h := congrArg (eval I M n) hc
    rw [map_zero, eval_apply, mk_apply_coe, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h
    exact h
  exact sub_add_cancel x (r n).val ▸ add_mem (hr n) hn

/-- An ideal filtration with `Jₙ = Iⁿ + Jₙ₊₁` agrees with the powers of `I` if an
element of the `I`-adic completion whose residue lies in `Jₙ / Iⁿ` at every level
is zero. -/
theorem Ideal.eq_pow_of_sup_succ_of_adicCompletion (I : Ideal R) (J : ℕ → Ideal R)
    (hstep : ∀ n, I ^ n ⊔ J (n + 1) = J n)
    (hsep : ∀ a : AdicCompletion I R,
      (∀ n, evalₐ I n a ∈ (J n).map (Ideal.Quotient.mk (I ^ n))) → a = 0)
    (n : ℕ) : J n = I ^ n := by
  have hpow (j : ℕ) : I ^ j • (⊤ : Ideal R) = I ^ j := by simp
  rw [← hpow n]
  refine Submodule.eq_pow_smul_top_of_sup_succ_of_adicCompletion I J
    (fun j ↦ by rw [hpow, hstep]) (fun a ha ↦ hsep a fun j ↦ ?_) n
  obtain ⟨x, hx, heq⟩ := ha j
  rw [← factor_eval_eq_evalₐ I a (hpow j).le, ← heq, Submodule.factor_mk,
    Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk]
  exact Ideal.mem_map_of_mem _ hx
