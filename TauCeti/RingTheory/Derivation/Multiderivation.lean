/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.LinearAlgebra.Alternating.RestrictScalars

/-!
# Alternating multiderivations

Let `A` be a commutative `R`-algebra and `N` an `A`-module. An `R`-alternating map
`D : A [⋀^ι]→ₗ[R] N` is an *alternating multiderivation* when it is a derivation in each argument:
it vanishes when an argument is `1` and satisfies the Leibniz rule
`D (…, a b, …) = a • D (…, b, …) + b • D (…, a, …)`. Degree-one multiderivations are derivations,
and in degree two these are the biderivations of Poisson geometry. When `N` is cancellative, as
for the derivations built by `Derivation.mk'`, the Leibniz rule implies the vanishing at `1`.

## Main definitions

* `AlternatingMap.multiderivations R A N ι`: the `A`-submodule of alternating multiderivations.
* `AlternatingMap.derivationAt`: a multiderivation with all arguments but one fixed, as a
  `Derivation`.

## Main results

* `AlternatingMap.curryLeft_mem_multiderivations`: fixing the first argument of a
  multiderivation leaves a multiderivation. Conversely, an alternating map in at least two arguments
  is a multiderivation when this holds for every first argument
  (`AlternatingMap.mem_multiderivations_of_curryLeft_mem`).
* `AlternatingMap.mem_multiderivations_one_of_eq_derivation`: an alternating map in one argument
  that is a derivation is a multiderivation.
* `AlternatingMap.mem_multiderivations_of_leibniz`: for an alternating map to a cancellative
  module, the Leibniz rule in one argument implies that it is a multiderivation.
* `AlternatingMap.restrictScalars_compLinearMap_mem_multiderivations`: an `A`-alternating map
  applied to the values of an `R`-linear derivation is a multiderivation. For instance a
  multivector field applied to differentials of functions.
-/

public section

open Function

namespace AlternatingMap

section Submodule

variable (R A N ι : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid N]
  [Module A N] [Module R N] [IsScalarTower R A N]

/-- The alternating multiderivations: the `R`-alternating maps `A [⋀^ι]→ₗ[R] N` that are
derivations in each argument, vanishing when that argument is `1` and satisfying the Leibniz rule
`D (…, a b, …) = a • D (…, b, …) + b • D (…, a, …)`. They form an `A`-submodule. -/
def multiderivations : Submodule A (A [⋀^ι]→ₗ[R] N) where
  carrier := {D | ∀ [DecidableEq ι] (v : ι → A) (i : ι), D (update v i 1) = 0 ∧
    ∀ a b, D (update v i (a * b)) = a • D (update v i b) + b • D (update v i a)}
  add_mem' {D D'} hD hD' := by
    intro _ v i
    refine ⟨by simp [(hD v i).1, (hD' v i).1], fun a b ↦ ?_⟩
    simp only [add_apply, (hD v i).2 a b, (hD' v i).2 a b, smul_add]
    abel
  zero_mem' := by
    intro _ v i
    simp
  smul_mem' c D hD := by
    intro _ v i
    refine ⟨by simp [(hD v i).1], fun a b ↦ ?_⟩
    simp only [smul_apply, (hD v i).2 a b, smul_add, smul_comm c a, smul_comm c b]

variable {R A N ι}

theorem mem_multiderivations {D : A [⋀^ι]→ₗ[R] N} :
    D ∈ multiderivations R A N ι ↔ ∀ [DecidableEq ι] (v : ι → A) (i : ι), D (update v i 1) = 0 ∧
      ∀ a b, D (update v i (a * b)) = a • D (update v i b) + b • D (update v i a) :=
  Iff.rfl

variable (D : A [⋀^ι]→ₗ[R] N) (hD : D ∈ multiderivations R A N ι)

/-- A multiderivation as a derivation in its argument `i`, the other arguments being fixed to those
of `v`. -/
def derivationAt [DecidableEq ι] (v : ι → A) (i : ι) : Derivation R A N where
  toLinearMap := D.toMultilinearMap.toLinearMap v i
  map_one_eq_zero' := by simpa using (mem_multiderivations.1 hD v i).1
  leibniz' a b := by simpa using (mem_multiderivations.1 hD v i).2 a b

@[simp]
theorem derivationAt_apply [DecidableEq ι] (v : ι → A) (i : ι) (a : A) :
    derivationAt D hD v i a = D (update v i a) := by
  simp [derivationAt]

/-- Fixing the first argument of an alternating multiderivation leaves an alternating
multiderivation of the remaining arguments. -/
theorem curryLeft_mem_multiderivations {n : ℕ} {D : A [⋀^Fin (n + 1)]→ₗ[R] N}
    (hD : D ∈ multiderivations R A N (Fin (n + 1))) (a : A) :
    D.curryLeft a ∈ multiderivations R A N (Fin n) := by
  rw [mem_multiderivations]
  intro inst v i
  obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
  simp only [curryLeft_apply_apply, Matrix.vecCons, Fin.cons_update]
  exact mem_multiderivations.1 hD _ i.succ

/-- An alternating map in one argument that is a derivation is a multiderivation. -/
theorem mem_multiderivations_one_of_eq_derivation {D : A [⋀^Fin 1]→ₗ[R] N} (δ : Derivation R A N)
    (h : ∀ a, D ![a] = δ a) : D ∈ multiderivations R A N (Fin 1) := by
  refine mem_multiderivations.2 fun v i ↦ ?_
  have hv (c : A) : update v i c = ![c] := funext fun j ↦ by
    rw [Subsingleton.elim j i, update_self, Matrix.cons_val_fin_one]
  simp only [hv, h, δ.map_one_eq_zero, δ.leibniz, implies_true, and_self]

end Submodule

section Leibniz

variable {R A N ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid N] [Module A N] [Module R N]

omit [Module A N] in
/-- Moving the argument `i` to `i₀` by a transposition gives a value of `D` that adds up to zero
with the original one. -/
private theorem map_update_comp_swap_add [DecidableEq ι] (D : A [⋀^ι]→ₗ[R] N) (v : ι → A)
    {i i₀ : ι} (hi : i ≠ i₀) (c : A) :
    D (update (v ∘ Equiv.swap i i₀) i₀ c) + D (update v i c) = 0 := by
  have hcomp : update (v ∘ Equiv.swap i i₀) i₀ c = update v i c ∘ Equiv.swap i i₀ := by
    rw [update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
  rw [hcomp, D.map_swap_add _ hi]

/-- The Leibniz rule in the argument `i₀` implies it in every argument `i`. No cancellativity is
needed: for `i ≠ i₀` the values of `D` have additive inverses. -/
private theorem map_update_mul_of_leibniz [DecidableEq ι] {D : A [⋀^ι]→ₗ[R] N} (i₀ : ι)
    (h : ∀ (v : ι → A) (a b : A),
      D (update v i₀ (a * b)) = a • D (update v i₀ b) + b • D (update v i₀ a))
    (v : ι → A) (i : ι) (a b : A) :
    D (update v i (a * b)) = a • D (update v i b) + b • D (update v i a) := by
  obtain rfl | hi := eq_or_ne i i₀
  · exact h v a b
  have hswap := map_update_comp_swap_add D v hi
  refine (IsAddUnit.of_add_eq_zero _ (hswap (a * b))).add_left_cancel ?_
  rw [hswap, h, add_add_add_comm, ← smul_add, ← smul_add, hswap, hswap, smul_zero, smul_zero,
    add_zero]

/-- An alternating map in at least two arguments is a multiderivation when fixing its first argument
always leaves a multiderivation. -/
theorem mem_multiderivations_of_curryLeft_mem [IsScalarTower R A N] {n : ℕ}
    {D : A [⋀^Fin (n + 2)]→ₗ[R] N}
    (h : ∀ a, D.curryLeft a ∈ multiderivations R A N (Fin (n + 1))) :
    D ∈ multiderivations R A N (Fin (n + 2)) := by
  have hv (v : Fin (n + 2) → A) (c : A) :
      D (update v 1 c) = D.curryLeft (v 0) (update (Fin.tail v) 0 c) := by
    rw [curryLeft_apply_apply, Matrix.vecCons, Fin.cons_update, Fin.cons_self_tail,
      Fin.succ_zero_eq_one]
  have hone (v : Fin (n + 2) → A) : D (update v 1 1) = 0 := by
    rw [hv]
    exact (mem_multiderivations.1 (h (v 0)) (Fin.tail v) 0).1
  rw [mem_multiderivations]
  intro inst v i
  obtain rfl : inst = instDecidableEqFin (n + 2) := Subsingleton.elim _ _
  refine ⟨?_, map_update_mul_of_leibniz 1 (fun v a b ↦ ?_) v i⟩
  · obtain rfl | hi := eq_or_ne i 1
    · exact hone v
    · simpa only [hone, zero_add] using map_update_comp_swap_add D v hi 1
  · rw [hv, hv, hv]
    exact (mem_multiderivations.1 (h (v 0)) (Fin.tail v) 0).2 a b

end Leibniz

section LeibnizCancel

variable {R A N ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCancelCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- **One argument suffices.** An alternating map to a cancellative module that satisfies the
Leibniz rule in the argument `i₀` is a multiderivation. It satisfies the Leibniz rule in every
argument, as its values before and after the transposition of `i` and `i₀` add up to zero, and the
Leibniz rule for `1 * 1` makes it vanish when an argument is `1`. -/
theorem mem_multiderivations_of_leibniz [hι : DecidableEq ι] {D : A [⋀^ι]→ₗ[R] N} (i₀ : ι)
    (h : ∀ (v : ι → A) (a b : A),
      D (update v i₀ (a * b)) = a • D (update v i₀ b) + b • D (update v i₀ a)) :
    D ∈ multiderivations R A N ι := by
  rw [mem_multiderivations]
  intro inst v i
  -- The Leibniz rule does not depend on the choice of decidable equality on `ι`.
  obtain rfl : inst = hι := Subsingleton.elim _ _
  have hleib := map_update_mul_of_leibniz i₀ h v i
  exact ⟨by simpa using hleib 1 1, hleib⟩

end LeibnizCancel

section Compose

variable {R A P N ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid P] [Module A P] [Module R P] [IsScalarTower R A P]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- An `A`-alternating map applied to the values of a derivation `δ` is an alternating
multiderivation: `(a₁, …, aₖ) ↦ Φ (δ a₁, …, δ aₖ)`. -/
theorem restrictScalars_compLinearMap_mem_multiderivations (Φ : P [⋀^ι]→ₗ[A] N)
    (δ : Derivation R A P) :
    (Φ.restrictScalars R).compLinearMap (δ : A →ₗ[R] P) ∈ multiderivations R A N ι := by
  refine mem_multiderivations.2 fun v i ↦ ?_
  have hupd (c : A) : (fun j ↦ δ (update v i c j)) = update (fun j ↦ δ (v j)) i (δ c) :=
    comp_update δ v i c
  simp only [compLinearMap_apply, restrictScalars_apply, Derivation.coeFn_coe, hupd,
    Derivation.map_one_eq_zero, Φ.map_update_zero, Derivation.leibniz, Φ.map_update_add,
    Φ.map_update_smul, implies_true, and_self]

end Compose

end AlternatingMap
