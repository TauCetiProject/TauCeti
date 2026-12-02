/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Adic completeness with a bounded-torsion quotient

Let `P` be a submodule of `M` such that `I ^ k • M ⊆ P`. If `P` is `I`-adically complete,
then so is `M`. Neither finite generation nor Noetherianity is needed: the filtrations on `P`
induced by `I ^ n • M` and by `I ^ n • P` are cofinal, with a uniform shift of `k`.
Separatedness and precompleteness also pass separately from `P` to `M`.

In particular, over an `I`-adically complete Noetherian ring, a module receiving a map from a
finite module with cokernel annihilated by a power of `I` is `I`-adically complete. The target
module need not be finite.
This is the completeness step in the comparison of sections on a punctured spectrum with
formal sections: the image of the original finite module is finite, and its cokernel is the
first local cohomology module.

The same holds for an injective map from a complete module whose range contains `I ^ k • M`.
For a ring, this applies to localizations at nonzerodivisors which all divide a fixed `a`: such a
localization `S` satisfies `a • S ⊆ R`, so it is `a`-adically complete whenever `R` is. This is
how localizations of complete valuation rings at primes containing `a` stay complete.

## References

* [The Stacks Project, Lemma 10.96.4](https://stacks.math.columbia.edu/tag/0BNG),
  the cofinal-filtration argument for a quotient annihilated by an ideal power.
* [The Stacks Project, Lemma 52.12.7](https://stacks.math.columbia.edu/tag/0EII),
  the formal-section comparison using this completeness consequence.
-/

public section

variable {R : Type*} [CommRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

namespace Submodule

/-- If `I ^ k • M ⊆ P`, shifting by `k` compares the ambient `I`-adic filtration with that
of `P`. -/
theorem pow_add_smul_top_le_pow_smul (P : Submodule R M) {I : Ideal R} {k : ℕ}
    (hk : I ^ k • (⊤ : Submodule R M) ≤ P) (n : ℕ) :
    I ^ (n + k) • (⊤ : Submodule R M) ≤ I ^ n • P := by
  rw [pow_add, mul_smul]
  exact smul_mono_right _ hk

/-- If a submodule is `I`-adically separated and its quotient is annihilated by a power of `I`,
then the ambient module is `I`-adically separated. -/
theorem isHausdorff_of_pow_smul_top_le (P : Submodule R M) {I : Ideal R}
    [IsHausdorff I P] {k : ℕ}
    (hk : I ^ k • (⊤ : Submodule R M) ≤ P) : IsHausdorff I M := by
  refine ⟨fun x hx ↦ ?_⟩
  let y : P := ⟨x, hk (SModEq.zero.mp (hx k))⟩
  have hy : y = 0 := IsHausdorff.haus' (I := I) y fun n ↦
    SModEq.zero.mpr ((mem_smul_top_iff _ _ _).mpr
      (P.pow_add_smul_top_le_pow_smul hk n (SModEq.zero.mp (hx (n + k)))))
  exact congrArg P.subtype hy

/-- If a submodule is `I`-adically precomplete and its quotient is annihilated by a power of `I`,
then the ambient module is `I`-adically precomplete. -/
theorem isPrecomplete_of_pow_smul_top_le (P : Submodule R M) {I : Ideal R}
    [IsPrecomplete I P] {k : ℕ}
    (hk : I ^ k • (⊤ : Submodule R M) ≤ P) : IsPrecomplete I M := by
  refine ⟨fun x hx ↦ ?_⟩
  -- Translate a tail of the Cauchy sequence into `P`, where it has a limit.
  let y (n : ℕ) : P := ⟨x (n + k) - x k,
    hk (SModEq.sub_mem.mp (hx (Nat.le_add_left k n)).symm)⟩
  have hy {m n : ℕ} (hmn : m ≤ n) :
      y m ≡ y n [SMOD (I ^ m • ⊤ : Submodule R P)] := by
    rw [SModEq.sub_mem, mem_smul_top_iff]
    exact P.pow_add_smul_top_le_pow_smul hk m (by
      simpa only [Submodule.coe_sub, y, sub_sub_sub_cancel_right] using
        SModEq.sub_mem.mp (hx (Nat.add_le_add_right hmn k)))
  obtain ⟨z, hz⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I P) @hy
  refine ⟨x k + z, fun n ↦ (hx (Nat.le_add_right n k)).trans ?_⟩
  have h := (hz n).map P.subtype
  simp only [map_smul'', map_top, range_subtype] at h
  have h' := h.mono (smul_mono_right (I ^ n) le_top)
  simpa only [subtype_apply, y, add_sub_cancel] using (SModEq.refl (x k)).add h'

/-- An `I`-adically complete submodule with quotient annihilated by a power of `I` makes the
ambient module `I`-adically complete as well. -/
theorem isAdicComplete_of_pow_smul_top_le (P : Submodule R M) {I : Ideal R}
    [IsAdicComplete I P] {k : ℕ}
    (hk : I ^ k • (⊤ : Submodule R M) ≤ P) : IsAdicComplete I M where
  toIsHausdorff := Submodule.isHausdorff_of_pow_smul_top_le P hk
  toIsPrecomplete := Submodule.isPrecomplete_of_pow_smul_top_le P hk

end Submodule

/-- Over an `I`-adically complete Noetherian ring, a module receiving a map from a finite module
with cokernel annihilated by a power of `I` is `I`-adically complete. No finiteness of the target
is required. -/
theorem LinearMap.isAdicComplete_of_finite_of_pow_smul_top_le_range
    [IsNoetherianRing R] [IsAdicComplete I R] {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] (f : N →ₗ[R] M) {k : ℕ}
    (hk : I ^ k • (⊤ : Submodule R M) ≤ LinearMap.range f) : IsAdicComplete I M := by
  have : IsAdicComplete I (LinearMap.range f) := IsAdicComplete.of_finite I _
  exact Submodule.isAdicComplete_of_pow_smul_top_le (LinearMap.range f) hk

/-- An `R`-module containing an injective image of an `I`-adically complete module, with quotient
annihilated by a power of `I`, is `I`-adically complete. -/
theorem LinearMap.isAdicComplete_of_injective_of_pow_smul_top_le_range {N : Type*}
    [AddCommGroup N] [Module R N] [IsAdicComplete I N] (f : N →ₗ[R] M)
    (hf : Function.Injective f) {k : ℕ}
    (hk : I ^ k • (⊤ : Submodule R M) ≤ LinearMap.range f) : IsAdicComplete I M := by
  have : IsAdicComplete I (LinearMap.range f) :=
    { toIsHausdorff := .of_injective I (LinearEquiv.ofInjective f hf).symm.toLinearMap
        (LinearEquiv.ofInjective f hf).symm.injective
      toIsPrecomplete := .of_surjective I f.rangeRestrict f.surjective_rangeRestrict }
  exact Submodule.isAdicComplete_of_pow_smul_top_le (LinearMap.range f) hk

/-- Let `S` be the localization of `R` at a submonoid `T` of nonzerodivisors each of which divides
`a`. If `R` is `a`-adically complete, then so is `S`: multiplication by `a` maps `S` into `R`. -/
theorem IsLocalization.isAdicComplete_of_forall_dvd {T : Submonoid R} (hT : T ≤ nonZeroDivisors R)
    {a : R} (ha : ∀ t ∈ T, t ∣ a) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization T S]
    [IsAdicComplete (Ideal.span {a}) R] : IsAdicComplete (Ideal.span {algebraMap R S a}) S := by
  have hk : Ideal.span {a} ^ 1 • (⊤ : Submodule R S) ≤ LinearMap.range (Algebra.linearMap R S) := by
    rw [pow_one, Submodule.smul_le]
    intro r hr x _
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨⟨y, m⟩, hy : x * algebraMap R S m = algebraMap R S y⟩ := IsLocalization.surj T x
    obtain ⟨t, ht⟩ := ha m m.property
    -- `a = m * t`, so `a * x = t * (x * m) = t * y`.
    refine ⟨c * t * y, ?_⟩
    simp only [Algebra.linearMap_apply, Algebra.smul_def, ht, map_mul]
    linear_combination -(algebraMap R S c * algebraMap R S t) * hy
  have := (Algebra.linearMap R S).isAdicComplete_of_injective_of_pow_smul_top_le_range
    (IsLocalization.injective S hT) hk
  rw [← Set.image_singleton, ← Ideal.map_span]
  exact (IsAdicComplete.map_algebraMap_iff _ _).mpr this
