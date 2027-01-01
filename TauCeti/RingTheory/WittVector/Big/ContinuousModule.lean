/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Full
public import TauCeti.RingTheory.WittVector.Big.Select

/-!
# Continuous modules over the big Witt vectors

Let `W(R)` be the ring of full big Witt vectors of a commutative ring `R`. A `W(R)`-module `M` is
**continuous** (`TauCeti.BigWittVector.IsContinuousModule`) if every element of `M` is killed by the
kernel of the restriction `W(R) → W_{{1, …, N}}(R)` for some `N`. Equivalently, the action is
continuous for the discrete topology on `M` and the inverse limit topology on `W(R)`. The groups
`NKⱼ(A) = ker(Kⱼ(A[x]) → Kⱼ(A))` of an `R`-algebra `A` are modules of this kind.

The integers act on such a module in a way controlled by `R`:

* if `n` is invertible in `R`, it is invertible in `W(R)`, so multiplication by `n` is bijective on
  every `W(R)`-module;
* if `n` is nilpotent in `R`, it is nilpotent in every `W_{{1, …, N}}(R)`, so every element of a
  continuous module is killed by a power of `n`.

Weibel applies this, for `n = p` prime, to the continuous `W(R)`-modules `NKⱼ(A)`: they are
uniquely `p`-divisible if `p` is invertible in `R`, and `p`-primary torsion groups if `p` is
nilpotent in `R`.

## Main definitions

* `TauCeti.BigWittVector.IsContinuousModule`: continuity of a `W(R)`-module.

## Main results

* `TauCeti.BigWittVector.bijective_natCast_nsmul`: an integer invertible in `R` acts bijectively.
* `TauCeti.BigWittVector.IsContinuousModule.exists_pow_nsmul_eq_zero`: if `n` is nilpotent in `R`,
  every element of a continuous module is killed by a power of `n`.

## References

* C. A. Weibel, *Mayer–Vietoris sequences and module structures on NK_**, in: Algebraic K-theory,
  Evanston 1980, Lecture Notes in Mathematics 854, Springer, 1981, 466–493; Theorem 3.1 and
  Corollary 3.3.
-/

public section

namespace TauCeti.BigWittVector

open BigWitt Function

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module (BigWittVector ⊤ R) M]
  [AddCommGroup M'] [Module (BigWittVector ⊤ R) M']

variable (R M) in
/-- A module over the full big Witt vectors `W(R)` is **continuous** if each of its elements is
killed by the kernel of the restriction `W(R) → W_{{1, …, N}}(R)` for some `N`. -/
class IsContinuousModule : Prop where
  /-- Every element is killed by all big Witt vectors whose coordinates up to some `N` vanish. -/
  exists_forall_smul_eq_zero (x : M) : ∃ N : ℕ, ∀ a : BigWittVector ⊤ R,
    restrict (T := TruncationSet.Ioc N) le_top a = 0 → a • x = 0

/-- A module is continuous if the elements killed by some restriction kernel generate it as an
additive group. -/
theorem isContinuousModule_of_closure_eq_top {s : Set M} (hs : AddSubgroup.closure s = ⊤)
    (h : ∀ x ∈ s, ∃ N : ℕ, ∀ a : BigWittVector ⊤ R,
      restrict (T := TruncationSet.Ioc N) le_top a = 0 → a • x = 0) :
    IsContinuousModule R M where
  exists_forall_smul_eq_zero x := by
    induction hs.ge (AddSubgroup.mem_top x) using AddSubgroup.closure_induction with
    | mem x hx => exact h x hx
    | zero => exact ⟨0, fun a _ ↦ smul_zero a⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨N', hN'⟩ := hy
      refine ⟨max N N', fun a ha ↦ ?_⟩
      rw [restrict_eq_zero_iff] at ha
      rw [smul_add, hN a, hN' a, add_zero] <;> rw [restrict_eq_zero_iff]
      · exact fun d hd ↦ ha d (TruncationSet.monotone_Ioc (le_max_right N N') hd)
      · exact fun d hd ↦ ha d (TruncationSet.monotone_Ioc (le_max_left N N') hd)
    | neg x _ hx =>
      obtain ⟨N, hN⟩ := hx
      exact ⟨N, fun a ha ↦ by rw [smul_neg, hN a ha, neg_zero]⟩

namespace IsContinuousModule

/-- A module that embeds into a continuous module, such as a submodule, is continuous. -/
theorem of_injective [IsContinuousModule R M'] (f : M →ₗ[BigWittVector ⊤ R] M')
    (hf : Injective f) : IsContinuousModule R M where
  exists_forall_smul_eq_zero x := by
    obtain ⟨N, hN⟩ := exists_forall_smul_eq_zero (R := R) (f x)
    exact ⟨N, fun a ha ↦ hf (by rw [map_smul, hN a ha, map_zero])⟩

/-- A module that is an image of a continuous module, such as a quotient, is continuous. -/
theorem of_surjective [IsContinuousModule R M] (f : M →ₗ[BigWittVector ⊤ R] M')
    (hf : Surjective f) : IsContinuousModule R M' where
  exists_forall_smul_eq_zero := hf.forall.2 fun x ↦ by
    obtain ⟨N, hN⟩ := exists_forall_smul_eq_zero (R := R) x
    exact ⟨N, fun a ha ↦ by rw [← map_smul, hN a ha, map_zero]⟩

variable (R) in
/-- **Torsion in continuous modules.** If `n` is nilpotent in `R`, every element of a continuous
`W(R)`-module is killed by a power of `n`. -/
theorem exists_pow_nsmul_eq_zero [IsContinuousModule R M] {n : ℕ} (hn : IsNilpotent (n : R))
    (x : M) : ∃ k : ℕ, n ^ k • x = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_smul_eq_zero (R := R) x
  obtain ⟨r, hr⟩ := hn
  refine ⟨r * N, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul (BigWittVector ⊤ R)]
  exact hN _ (by rw [map_natCast, Nat.cast_pow, natCast_pow_mul_eq_zero hr le_rfl])

end IsContinuousModule

variable (R M) in
/-- **Unique divisibility of modules over `W(R)`.** If `n` is invertible in `R`, multiplication by
`n` is bijective on every `W(R)`-module. -/
theorem bijective_natCast_nsmul {n : ℕ} (hn : IsUnit (n : R)) : Bijective (n • · : M → M) := by
  simpa only [Nat.cast_smul_eq_nsmul] using
    (isUnit_natCast (S := ⊤) hn).smul_bijective (β := M)

end TauCeti.BigWittVector
