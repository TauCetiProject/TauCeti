/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Semilinear maps on adic completions

A semilinear map extends to completions when the scalar map carries the
source ideal into the target ideal. This construction preserves retractions
and intertwining equations, without completeness or finiteness assumptions.
-/

public section

noncomputable section

namespace AdicCompletion

variable {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {σ : R →+* S} (h : I.map σ ≤ J) (u : M →ₛₗ[σ] N)

private def reduceSemilinear (n : ℕ) :
    (M ⧸ (I ^ n • ⊤ : Submodule R M)) →ₛₗ[σ] (N ⧸ (J ^ n • ⊤ : Submodule S N)) :=
  Submodule.mapQ _ _ u (by
    rw [Submodule.smul_le]
    intro r hr x _
    rw [Submodule.mem_comap, map_smulₛₗ]
    refine Submodule.smul_mem_smul ?_ (Submodule.mem_top : u x ∈ (⊤ : Submodule S N))
    have hm := Ideal.mem_map_of_mem σ hr
    rw [Ideal.map_pow] at hm
    exact pow_le_pow_left h n hm)

/-- Reduce the semilinear map at every finite level of the adic tower. -/
def mapSemilinear : AdicCompletion I M →ₛₗ[σ] AdicCompletion J N where
  toFun x := ⟨fun n ↦ reduceSemilinear h u n (x.val n), fun {m n} hmn ↦ by
    beta_reduce
    rw [← transitionMap_comp_eval_apply I M hmn x]
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    rw [← hy]
    rfl⟩
  map_add' x y := AdicCompletion.ext fun n ↦ map_add (reduceSemilinear h u n) (x.val n) (y.val n)
  map_smul' r x := AdicCompletion.ext fun n ↦ map_smulₛₗ (reduceSemilinear h u n) r (x.val n)

lemma mapSemilinear_of (x : M) :
    mapSemilinear h u (of I M x) = of J N (u x) := by
  exact AdicCompletion.ext fun _ ↦ rfl

lemma mapSemilinear_mapSemilinear {τ : S →+* R} (h' : J.map τ ≤ I)
    (v : N →ₛₗ[τ] M) (hv : Function.LeftInverse v u) :
    Function.LeftInverse (mapSemilinear h' v) (mapSemilinear h u) := by
  intro x
  refine AdicCompletion.ext fun n ↦ ?_
  change reduceSemilinear h' v n (reduceSemilinear h u n (x.val n)) = x.val n
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← hy]
  exact congrArg Submodule.Quotient.mk (hv y)

lemma mapSemilinear_intertwine (a : Module.End R M) (b : Module.End S N)
    (hab : ∀ x, b (u x) = u (a x)) (x : AdicCompletion I M) :
    map J b (mapSemilinear h u x) = mapSemilinear h u (map I a x) := by
  refine AdicCompletion.ext fun n ↦ ?_
  change b.reduceModIdeal (J ^ n) (reduceSemilinear h u n (x.val n)) =
    reduceSemilinear h u n (a.reduceModIdeal (I ^ n) (x.val n))
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← hy]
  exact congrArg Submodule.Quotient.mk (hab y)

end AdicCompletion
