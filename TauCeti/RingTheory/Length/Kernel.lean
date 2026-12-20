/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Algebra.Module.SnakeLemma
import TauCeti.RingTheory.Length

/-!
# Lengths of kernels and power torsion

The kernel of a composite sits in a short exact sequence with the kernel of the first map
and the intersection of its image with the kernel of the second. Iterating the resulting
length bound controls power torsion by the first torsion layer, even when the ambient module
has infinite length. For a scalar `r` on a module of finite length, the kernel `M[r]` and the
cokernel `M ⧸ rM` of multiplication by `r` have the same length
(`TauCeti.length_quotSMulTop_eq_length_torsionBy`). Along a short exact sequence
`0 → N₁ → N₂ → N₃ → 0` the snake lemma for multiplication by `r` gives the six-term exact sequence
`0 → N₁[r] → N₂[r] → N₃[r] → N₁ ⧸ rN₁ → N₂ ⧸ rN₂ → N₃ ⧸ rN₃ → 0`, whence the additivity of
`ℓ(N ⧸ rN) - ℓ(N[r])` whenever these lengths are finite
(`TauCeti.length_torsionBy_add_length_torsionBy_add_length_quotSMulTop_eq_of_exact`). Two
comparisons of quotient lengths along a linear map are also recorded: by a preimage, and modulo
torsion along a surjection.

The scalar-power estimate is used in the length argument for the minus part of the wild
kernel in Levent Alpöge's Riemann hypothesis formalization (`UpperTheory.V.Odd.StickBound`,
`Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/ZeroMemUnrHom.lean`).
-/

public section

namespace LinearMap

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The extra length in the kernel of `g ∘ f`, beyond that of `ker f`, is the length
of the part of `ker g` in the image of `f`. -/
theorem length_ker_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Module.length R (ker (g ∘ₗ f)) =
      Module.length R (ker f) + Module.length R ↥(ker g ⊓ range f) := by
  have h := (f.submoduleComap (ker g)).length_eq_length_ker_add_length_range
  rw [ker_submoduleComap, range_submoduleComap, ← ker_comp,
    (Submodule.submoduleOfEquivOfLe (ker_le_ker_comp f g)).length_eq,
    (Submodule.submoduleOfEquivInf (range f) (ker g)).length_eq] at h
  exact h

/-- The kernel of a composite has length at most the sum of the two kernel lengths. -/
theorem length_ker_comp_le (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Module.length R (ker (g ∘ₗ f)) ≤ Module.length R (ker f) + Module.length R (ker g) := by
  rw [f.length_ker_comp g]
  exact add_le_add le_rfl (Submodule.length_mono inf_le_left)

/-- If `p` is the preimage of `q` under `f`, then `M ⧸ p` is no longer than `N ⧸ q`. -/
theorem length_quotient_le_of_comap_eq (f : M →ₗ[R] N) {p : Submodule R M}
    {q : Submodule R N} (h : q.comap f = p) :
    Module.length R (M ⧸ p) ≤ Module.length R (N ⧸ q) := by
  subst h
  exact Module.length_le_of_injective (Submodule.mapQ _ _ f le_rfl)
    (ker_eq_bot.1 (by rw [Submodule.ker_mapQ, Submodule.mkQ_map_self]))

end LinearMap

namespace Module.End

/-- The kernel of the `n`th iterate has length at most `n` times the length of the kernel
of the original endomorphism. The ambient module need not have finite length. -/
theorem length_ker_pow_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : End R M) (n : ℕ) :
    Module.length R (LinearMap.ker (f ^ n)) ≤ n * Module.length R (LinearMap.ker f) := by
  induction n with
  | zero => simp [subsingleton_iff]
  | succ n ih =>
    rw [pow_succ', mul_eq_comp, Nat.cast_succ, add_mul, one_mul]
    exact ((f ^ n).length_ker_comp_le f).trans (add_le_add ih le_rfl)

end Module.End

namespace Submodule

/-- The elements killed by `a ^ n` have length at most `n` times the length of the elements
killed by `a`, with lengths measured in `ℕ∞`. -/
theorem length_torsionBy_pow_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (n : ℕ) :
    Module.length R (torsionBy R M (a ^ n)) ≤ n * Module.length R (torsionBy R M a) := by
  have hker (r : R) : LinearMap.ker (algebraMap R (Module.End R M) r) = torsionBy R M r := by
    ext x
    simp [LinearMap.mem_ker, mem_torsionBy_iff]
  rw [← hker, ← hker, map_pow]
  exact Module.End.length_ker_pow_le _ n

/-- A submodule of the `a ^ n`-torsion can be bounded using the `a`-torsion of the ambient
module; the ambient module itself need not be torsion. -/
theorem length_le_mul_length_torsionBy_of_le {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] (P : Submodule R M) {a : R} {n : ℕ}
    (hP : P ≤ torsionBy R M (a ^ n)) :
    Module.length R P ≤ n * Module.length R (torsionBy R M a) :=
  (length_mono hP).trans (length_torsionBy_pow_le a n)

/-- If `f` is surjective and `C' • f x = 0` implies `C • x = 0`, then `M` modulo its
`C`-torsion is no longer than `N` modulo its `C'`-torsion. -/
theorem length_quotient_torsionBy_le_of_surjective {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    (hf : Function.Surjective f) {C C' : R} (h : ∀ x, C' • f x = 0 → C • x = 0) :
    Module.length R (M ⧸ torsionBy R M C) ≤ Module.length R (N ⧸ torsionBy R N C') := by
  rw [← f.length_quotient_comap_of_surjective hf (torsionBy R N C')]
  exact TauCeti.length_quotient_anti fun x hx ↦
    (mem_torsionBy_iff _ _).2 (h x ((mem_torsionBy_iff _ _).1 (mem_comap.1 hx)))

end Submodule

namespace TauCeti

open Submodule

open scoped Pointwise

/-- **The kernel and the cokernel of a scalar on a module of finite length have the same length**:
`length (M ⧸ rM) = length M[r]` when `M` has finite length. -/
theorem length_quotSMulTop_eq_length_torsionBy {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) (hM : Module.length R M ≠ ⊤) :
    Module.length R (QuotSMulTop r M) = Module.length R (torsionBy R M r) := by
  have hrange : LinearMap.range (DistribSMul.toLinearMap R M r) = r • ⊤ := by
    rw [pointwise_smul_def, Submodule.map_top]
  have hker : LinearMap.ker (DistribSMul.toLinearMap R M r) = torsionBy R M r := by
    ext x
    simp [mem_torsionBy_iff]
  rw [← (quotEquivOfEq _ _ hrange).length_eq,
    LinearMap.length_quotient_range_eq_length_ker _ hM, hker]

section Snake

variable {R : Type*} [CommRing R] (r : R)

/-- `M[r]` is the kernel of multiplication by `r`. -/
private lemma exact_subtype_torsionBy_lsmul (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Exact (torsionBy R M r).subtype (LinearMap.lsmul R M r) := fun x ↦ by
  simp [mem_torsionBy_iff]

/-- `r M` is the image of multiplication by `r`. -/
private lemma exact_lsmul_mkQ (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Exact (LinearMap.lsmul R M r) (r • ⊤ : Submodule R M).mkQ := by
  refine LinearMap.exact_iff.mpr ?_
  rw [ker_mkQ, range_lsmul_eq_smul_top]

private lemma comp_lsmul {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) : φ ∘ₗ LinearMap.lsmul R M r = LinearMap.lsmul R N r ∘ₗ φ := by
  ext x
  simp

private lemma map_mem_torsionBy {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (φ : M →ₗ[R] N) (x : M) (hx : x ∈ torsionBy R M r) : φ x ∈ torsionBy R N r := by
  rw [mem_torsionBy_iff] at hx ⊢
  rw [← map_smul, hx, map_zero]

/-- The length of the `r`-torsion `M[r]` is invariant under linear equivalence. -/
theorem length_torsionBy_congr {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) :
    Module.length R (torsionBy R M r) = Module.length R (torsionBy R N r) := by
  refine (e.ofSubmodules _ _ ?_).length_eq
  ext y
  rw [mem_map_equiv, mem_torsionBy_iff, mem_torsionBy_iff, ← map_smul,
    LinearEquiv.map_eq_zero_iff]

/-- **Lengths along the snake sequence of a scalar.** For a short exact sequence
`0 → N₁ → N₂ → N₃ → 0` and a scalar `r`, the snake lemma gives the exact sequence
`0 → N₁[r] → N₂[r] → N₃[r] → N₁ ⧸ rN₁ → N₂ ⧸ rN₂ → N₃ ⧸ rN₃ → 0`, so that
`ℓ(N₁[r]) + ℓ(N₃[r]) + ℓ(N₂ ⧸ rN₂) = ℓ(N₂[r]) + ℓ(N₁ ⧸ rN₁) + ℓ(N₃ ⧸ rN₃)`. When the lengths are
finite, this is the additivity of `ℓ(N ⧸ rN) - ℓ(N[r])` in short exact sequences. -/
theorem length_torsionBy_add_length_torsionBy_add_length_quotSMulTop_eq_of_exact
    {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    [AddCommGroup N₃] [Module R N₃] {f : N₁ →ₗ[R] N₂} {g : N₂ →ₗ[R] N₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Module.length R (torsionBy R N₁ r) + Module.length R (torsionBy R N₃ r) +
        Module.length R (QuotSMulTop r N₂) =
      Module.length R (torsionBy R N₂ r) + Module.length R (QuotSMulTop r N₁) +
        Module.length R (QuotSMulTop r N₃) := by
  -- The connecting map `N₃[r] → N₁ ⧸ rN₁` of the snake lemma.
  let δ := SnakeLemma.δ' (LinearMap.lsmul R N₁ r) (LinearMap.lsmul R N₂ r)
    (LinearMap.lsmul R N₃ r) f g hfg f g hfg (comp_lsmul r f) (comp_lsmul r g)
    (torsionBy R N₃ r).subtype (exact_subtype_torsionBy_lsmul r N₃)
    (r • ⊤ : Submodule R N₁).mkQ (exact_lsmul_mkQ r N₁) hg hf
  refine length_add_length_add_length_eq_of_exact (f₀ := f.restrict (map_mem_torsionBy r f))
    (g₀ := g.restrict (map_mem_torsionBy r g)) (δ := δ) (f₁ := QuotSMulTop.map r f)
    (g₁ := QuotSMulTop.map r g) (fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h))) ?_ ?_ ?_
    (QuotSMulTop.map_exact r hfg hg) (QuotSMulTop.map_surjective r hg)
  · -- Exactness at `N₂[r]`: a preimage in `N₁` of an `r`-torsion element is `r`-torsion.
    refine fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := (hfg x).mp (congrArg Subtype.val hx)
      refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
      rw [mem_torsionBy_iff]
      apply hf
      rw [map_smul, hy, map_zero, ← mem_torsionBy_iff]
      exact x.property
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (hfg.apply_apply_eq_zero y.val)
  · exact SnakeLemma.exact_δ'_right _ _ _ _ _ hfg _ _ hfg _ _ _
      (exact_subtype_torsionBy_lsmul r N₂) _ (exact_subtype_torsionBy_lsmul r N₃) _
      (exact_lsmul_mkQ r N₁) hg hf _ rfl (torsionBy R N₃ r).injective_subtype
  · exact SnakeLemma.exact_δ'_left _ _ _ _ _ hfg _ _ hfg _ _ _
      (exact_subtype_torsionBy_lsmul r N₃) _ (exact_lsmul_mkQ r N₁) _ (exact_lsmul_mkQ r N₂) hg hf
      (QuotSMulTop.map r f) (QuotSMulTop.map_comp_mkQ r f) (mkQ_surjective _)

end Snake

end TauCeti
