/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps

/-!
# Semilinear maps and the adic filtration

Let `φ : R → S` be a ring homomorphism, `I` an ideal of `R` and `J` an ideal of `S` with
`φ I ⊆ J`. A `φ`-semilinear map `f : M → N` sends `I M` into `J N`, and `I ^ n M` into `J ^ n N`
for every `n`. So `f` respects the adic filtrations, and in particular it induces a map
`M / I M → N / J N`. For linear maps and `I = J` this is Mathlib's
`Submodule.smul_top_le_comap_smul_top`.

## Main results

* `Submodule.smul_top_le_comap_smul_topₛₗ`: `f` maps `I M` into `J N`.
* `Submodule.pow_smul_top_le_comap_pow_smul_topₛₗ`: `f` maps `I ^ n M` into `J ^ n N`.
-/

public section

namespace Submodule

variable {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module S N] {φ : R →+* S} {I : Ideal R} {J : Ideal S}

/-- If `φ` maps the ideal `I` into the ideal `J`, then a `φ`-semilinear map `f : M → N` maps `I M`
into `J N`. -/
theorem smul_top_le_comap_smul_topₛₗ (h : I.map φ ≤ J) (f : M →ₛₗ[φ] N) :
    (I • ⊤ : Submodule R M) ≤ (J • ⊤ : Submodule S N).comap f :=
  smul_le.2 fun c hc x _ => by
    rw [mem_comap, map_smulₛₗ]
    exact smul_mem_smul (h (Ideal.mem_map_of_mem φ hc)) mem_top

/-- If `φ` maps the ideal `I` into the ideal `J`, then a `φ`-semilinear map `f : M → N` maps
`I ^ n M` into `J ^ n N`. -/
theorem pow_smul_top_le_comap_pow_smul_topₛₗ (h : I.map φ ≤ J) (f : M →ₛₗ[φ] N) (n : ℕ) :
    (I ^ n • ⊤ : Submodule R M) ≤ (J ^ n • ⊤ : Submodule S N).comap f :=
  smul_top_le_comap_smul_topₛₗ (Ideal.map_le_iff_le_comap.2 <| by
    induction n with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | succ n ih =>
      rw [Submodule.pow_succ]
      refine Ideal.mul_le.2 fun a ha b hb => ?_
      rw [Ideal.mem_comap, map_mul, Submodule.pow_succ]
      exact Ideal.mul_mem_mul (ih ha) (h (Ideal.mem_map_of_mem φ hb))) f

end Submodule
