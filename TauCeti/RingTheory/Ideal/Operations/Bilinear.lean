/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.Module.Submodule.Bilinear

/-!
# Ideal multiples and images of submodules under bilinear maps

For a bilinear map `f` over a commutative semiring `R`, the submodule `map₂ f p q` spanned by the
values `f m n` with `m ∈ p` and `n ∈ q` is compatible with multiplication of either argument by an
ideal `I` of `R`: `map₂ f (I • p) q = I • map₂ f p q = map₂ f p (I • q)`.

## Main results

* `Submodule.map₂_smul_left`, `Submodule.map₂_smul_right`: the two equalities.
* `Submodule.apply_mem_smul_map₂_left`, `Submodule.apply_mem_smul_map₂_right`: the values `f m n`
  with `m ∈ I • p` or `n ∈ I • q` lie in `I • map₂ f p q`.
* `Submodule.apply_sub_apply_mem_smul_map₂`: congruent arguments have congruent values.
* `Submodule.map₂_le_span_image2_sup_smul`: over a ring, if `s` generates `p` modulo `I • p` and `t`
  generates `q` modulo `I • q`, then the values `f m n` with `m ∈ s` and `n ∈ t` generate
  `map₂ f p q` modulo `I • map₂ f p q`.
-/

public section

namespace Submodule

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- The image of `I • p` and `q` under a bilinear map is `I` times the image of `p` and `q`. -/
@[simp]
theorem map₂_smul_left (f : M →ₗ[R] N →ₗ[R] P) (I : Ideal R) (p : Submodule R M)
    (q : Submodule R N) : map₂ f (I • p) q = I • map₂ f p q := by
  rw [smul_eq_map₂, smul_eq_map₂]
  exact map₂_assoc (fun r m n => by simp) I p q

/-- The image of `p` and `I • q` under a bilinear map is `I` times the image of `p` and `q`. -/
@[simp]
theorem map₂_smul_right (f : M →ₗ[R] N →ₗ[R] P) (I : Ideal R) (p : Submodule R M)
    (q : Submodule R N) : map₂ f p (I • q) = I • map₂ f p q := by
  rw [← map₂_flip, map₂_smul_left, map₂_flip]

/-- For `m ∈ I • p` and `n ∈ q`, the value `f m n` lies in `I • map₂ f p q`. -/
theorem apply_mem_smul_map₂_left (f : M →ₗ[R] N →ₗ[R] P) {I : Ideal R} {p : Submodule R M}
    {q : Submodule R N} {m : M} {n : N} (hm : m ∈ I • p) (hn : n ∈ q) : f m n ∈ I • map₂ f p q :=
  map₂_smul_left f I p q ▸ apply_mem_map₂ f hm hn

/-- For `m ∈ p` and `n ∈ I • q`, the value `f m n` lies in `I • map₂ f p q`. -/
theorem apply_mem_smul_map₂_right (f : M →ₗ[R] N →ₗ[R] P) {I : Ideal R} {p : Submodule R M}
    {q : Submodule R N} {m : M} {n : N} (hm : m ∈ p) (hn : n ∈ I • q) : f m n ∈ I • map₂ f p q :=
  map₂_smul_right f I p q ▸ apply_mem_map₂ f hm hn

/-- If `m ≡ m'` modulo `I • p` and `n ≡ n'` modulo `I • q`, for `m' ∈ p` and `n ∈ q`, then
`f m n ≡ f m' n'` modulo `I • map₂ f p q`. -/
theorem apply_sub_apply_mem_smul_map₂ {R M N P : Type*} [CommSemiring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N →ₗ[R] P) {I : Ideal R} {p : Submodule R M} {q : Submodule R N} {m m' : M}
    {n n' : N} (hm : m - m' ∈ I • p) (hn : n - n' ∈ I • q) (hm' : m' ∈ p) (hnq : n ∈ q) :
    f m n - f m' n' ∈ I • map₂ f p q := by
  have h := add_mem (apply_mem_smul_map₂_left f hm hnq) (apply_mem_smul_map₂_right f hm' hn)
  rwa [map_sub, LinearMap.sub_apply, map_sub, sub_add_sub_cancel] at h

/-- If `s` generates a submodule that contains `p` modulo `I • p`, and `t` one that contains `q`
modulo `I • q`, then the values `f m n` with `m ∈ s` and `n ∈ t` generate a submodule that contains
`map₂ f p q` modulo `I • map₂ f p q`. In particular, products of generators modulo `I` are
generators modulo `I`. -/
theorem map₂_le_span_image2_sup_smul {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] (f : M →ₗ[R] N →ₗ[R] P)
    {I : Ideal R} {p : Submodule R M} {q : Submodule R N} {s : Set M} {t : Set N}
    (hp : p ≤ span R s ⊔ I • p) (hq : q ≤ span R t ⊔ I • q) :
    map₂ f p q ≤ span R (Set.image2 (fun m n => f m n) s t) ⊔ I • map₂ f p q := by
  have hp' : p ≤ I • p ⊔ span R s ⊓ p := by
    rw [← sup_inf_assoc_of_le _ smul_le_right, sup_comm]
    exact le_inf hp le_rfl
  have h₁ : map₂ f p q ≤ I • map₂ f p q ⊔ map₂ f (span R s ⊓ p) q := by
    rw [← map₂_smul_left, ← map₂_sup_left]
    exact map₂_le_map₂_left hp'
  have h₂ : map₂ f (span R s ⊓ p) q ≤
      map₂ f (span R s) (span R t) ⊔ I • map₂ f p q := by
    refine (map₂_le_map₂_right hq).trans ?_
    rw [map₂_sup_right, map₂_smul_right]
    exact sup_le_sup (map₂_le_map₂_left inf_le_left)
      (smul_mono_right I (map₂_le_map₂_left inf_le_right))
  rw [map₂_span_span] at h₂
  exact h₁.trans (sup_le le_sup_right h₂)

end Submodule
