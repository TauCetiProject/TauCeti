/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.Module.Submodule.Bilinear
import TauCeti.RingTheory.Ideal.Operations.LinearMap

/-!
# Ideal multiples and images of submodules under bilinear maps

For a bilinear map `f` over a commutative semiring `R`, the submodule `map₂ f p q` spanned by the
values `f m n` with `m ∈ p` and `n ∈ q` is compatible with multiplication of either argument by an
ideal `I` of `R`: `map₂ f (I • p) q = I • map₂ f p q = map₂ f p (I • q)`.

## Main results

* `Submodule.map₂_smul_left`, `Submodule.map₂_smul_right`: the two equalities.
* `LinearMap.apply_mem_smul_map₂_left`, `LinearMap.apply_mem_smul_map₂_right`: the value `f m n`
  lies in `I • map₂ f p q` if `m ∈ I • p` and `n ∈ q`, or if `m ∈ p` and `n ∈ I • q`.
* `LinearMap.apply_sub_apply_mem_smul_map₂`: for `m, m' ∈ p` and `n, n' ∈ q`, if `m ≡ m'` modulo
  `I • p` and `n ≡ n'` modulo `I • q`, then `f m n ≡ f m' n'` modulo `I • map₂ f p q`.
* `LinearMap.apply_sub_ite_mem_smul_map₂`: let endomorphisms `G`, `G₁` and `G₂` preserve
  `map₂ f p q`, `p` and `q`. For `m, m' ∈ p` and `n, n' ∈ q` with `m ≡ m'` and `n ≡ n'`, if
  `G (f m' n')` is congruent to `f (G₁ m') n'` or to `f m' (G₂ n')`, then so is `G (f m n)` to
  `f (G₁ m) n` or to `f m (G₂ n)`.
* `LinearMap.mem_smul_map₂_or_exists_sub_mem`: let `m ∈ p ∩ s` and `n ∈ q ∩ t` for sets `s` and `t`.
  If `m'` is congruent to `0` or to a member of `s`, and `n'` to `0` or to a member of `t`, then a
  vector congruent to `f m' n` or to `f m n'` is congruent to `0` or to a value of `f` on `s × t`.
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

end Submodule

namespace LinearMap

open Submodule

section CommSemiring

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- For `m ∈ I • p` and `n ∈ q`, the value `f m n` lies in `I • map₂ f p q`. -/
theorem apply_mem_smul_map₂_left (f : M →ₗ[R] N →ₗ[R] P) {I : Ideal R} {p : Submodule R M}
    {q : Submodule R N} {m : M} {n : N} (hm : m ∈ I • p) (hn : n ∈ q) : f m n ∈ I • map₂ f p q :=
  map₂_smul_left f I p q ▸ apply_mem_map₂ f hm hn

/-- For `m ∈ p` and `n ∈ I • q`, the value `f m n` lies in `I • map₂ f p q`. -/
theorem apply_mem_smul_map₂_right (f : M →ₗ[R] N →ₗ[R] P) {I : Ideal R} {p : Submodule R M}
    {q : Submodule R N} {m : M} {n : N} (hm : m ∈ p) (hn : n ∈ I • q) : f m n ∈ I • map₂ f p q :=
  map₂_smul_right f I p q ▸ apply_mem_map₂ f hm hn

end CommSemiring

section AddCommGroup

variable {R M N P : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup P] [Module R P] (f : M →ₗ[R] N →ₗ[R] P) {I : Ideal R}
  {p : Submodule R M} {q : Submodule R N}

/-- If `m ≡ m'` modulo `I • p` and `n ≡ n'` modulo `I • q`, for `m' ∈ p` and `n ∈ q`, then
`f m n ≡ f m' n'` modulo `I • map₂ f p q`. -/
theorem apply_sub_apply_mem_smul_map₂ {m m' : M} {n n' : N} (hm : m - m' ∈ I • p)
    (hn : n - n' ∈ I • q) (hm' : m' ∈ p) (hnq : n ∈ q) :
    f m n - f m' n' ∈ I • map₂ f p q := by
  have h := add_mem (f.apply_mem_smul_map₂_left hm hnq) (f.apply_mem_smul_map₂_right hm' hn)
  rwa [map_sub, LinearMap.sub_apply, map_sub, sub_add_sub_cancel] at h

/-- Let `m ∈ p` and `n ∈ q` lie in sets `s` and `t`. Let `m'` be congruent to `0` or to a member of
`s` modulo `I • p`, and `n'` to `0` or to a member of `t` modulo `I • q`. If `z` is congruent to
`f m' n` or to `f m n'` modulo `I • map₂ f p q`, then it is congruent to `0` or to a value of `f` on
`s × t`. -/
theorem mem_smul_map₂_or_exists_sub_mem {s : Set M} {t : Set N} {c : Prop} [Decidable c] {z : P}
    {m m' : M} {n n' : N} (hmp : m ∈ p) (hnq : n ∈ q) (hms : m ∈ s) (hnt : n ∈ t)
    (h : z - (if c then f m' n else f m n') ∈ I • map₂ f p q)
    (hm' : m' ∈ I • p ∨ ∃ b ∈ s, m' - b ∈ I • p) (hn' : n' ∈ I • q ∨ ∃ b ∈ t, n' - b ∈ I • q) :
    z ∈ I • map₂ f p q ∨ ∃ b ∈ Set.image2 (fun m n => f m n) s t, z - b ∈ I • map₂ f p q := by
  split_ifs at h
  · refine hm'.imp (fun h0 => by simpa using add_mem h (f.apply_mem_smul_map₂_left h0 hnq))
      fun ⟨b, hb, hc⟩ => ⟨_, ⟨b, hb, n, hnt, rfl⟩, ?_⟩
    simpa using add_mem h (f.apply_mem_smul_map₂_left hc hnq)
  · refine hn'.imp (fun h0 => by simpa using add_mem h (f.apply_mem_smul_map₂_right hmp h0))
      fun ⟨b, hb, hc⟩ => ⟨_, ⟨m, hms, b, hb, rfl⟩, ?_⟩
    simpa using add_mem h (f.apply_mem_smul_map₂_right hmp hc)

end AddCommGroup

section CommRing

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] (f : M →ₗ[R] N →ₗ[R] P) {I : Ideal R} {p : Submodule R M}
  {q : Submodule R N}

/-- Let endomorphisms `G`, `G₁` and `G₂` preserve `map₂ f p q`, `p` and `q`, and let `m ≡ m'` modulo
`I • p` and `n ≡ n'` modulo `I • q`, for `m ∈ p` and `n ∈ q`. If `G (f m' n')` is congruent to
`f (G₁ m') n'` or to `f m' (G₂ n')` modulo `I • map₂ f p q`, then `G (f m n)` is congruent to
`f (G₁ m) n` or to `f m (G₂ n)`, respectively. -/
theorem apply_sub_ite_mem_smul_map₂ {G : Module.End R P} {G₁ : Module.End R M}
    {G₂ : Module.End R N} {c : Prop} [Decidable c] {m m' : M} {n n' : N}
    (hG : ∀ z ∈ map₂ f p q, G z ∈ map₂ f p q) (hG₁ : ∀ z ∈ p, G₁ z ∈ p) (hG₂ : ∀ z ∈ q, G₂ z ∈ q)
    (hmp : m ∈ p) (hnq : n ∈ q) (hm : m - m' ∈ I • p) (hn : n - n' ∈ I • q)
    (h : G (f m' n') - (if c then f (G₁ m') n' else f m' (G₂ n')) ∈ I • map₂ f p q) :
    G (f m n) - (if c then f (G₁ m) n else f m (G₂ n)) ∈ I • map₂ f p q := by
  have hm' : m' ∈ p := (sub_mem_iff_right _ hmp).1 (smul_le_right hm)
  have h := add_mem (map_mem_smul hG (f.apply_sub_apply_mem_smul_map₂ hm hn hm' hnq)) h
  rw [map_sub, sub_add_sub_cancel] at h
  split_ifs at h ⊢
  · have h' := sub_mem h (f.apply_sub_apply_mem_smul_map₂ (map_sub G₁ m m' ▸ map_mem_smul hG₁ hm)
      hn (hG₁ _ hm') hnq)
    rwa [sub_sub_sub_cancel_right] at h'
  · have h' := sub_mem h (f.apply_sub_apply_mem_smul_map₂ hm
      (map_sub G₂ n n' ▸ map_mem_smul hG₂ hn) hm' (hG₂ _ hnq))
    rwa [sub_sub_sub_cancel_right] at h'

end CommRing

end LinearMap

namespace Submodule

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
