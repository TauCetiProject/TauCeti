/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ENat.LeastBound
public import TauCeti.RepresentationTheory.Irreducible.Absolute.Residual
public import TauCeti.RepresentationTheory.QuotSMulTop

/-!
# The reducibility depth of a representation

Let `ρ` be a representation of a monoid `G` on a module `R` over a commutative ring `O`, and let
`ϖ ∈ O`; the case of interest is a discrete valuation ring `O` with uniformiser `ϖ` and a torsion
`O[G]`-module `R` of finite type. Following Liu, Tian, Xiao, Zhang and Zhu, the
*reducibility depth* of `R` is the least `r ≥ 0` such that

1. every `G`-stable `O`-submodule `R' ⊆ R` not contained in `ϖ R` contains `ϖ ^ r R`, and
2. for every `m`, every `O`-linear `G`-endomorphism of `R / ϖ ^ m R` becomes a scalar after
   multiplication by `ϖ ^ r`.

It measures how far `R` is from having an absolutely irreducible reduction: it vanishes when the
reduction `R / ϖ R` is absolutely irreducible, and in general it enters the error terms of the
error-tolerant Euler and Kolyvagin system bounds, which reduce to the classical ones when it is
zero. When `ϖ ^ n` kills `R`, both conditions hold with `r = n`, so the depth is finite.

The vanishing theorem has two halves. A `G`-stable submodule `W` not inside `ϖ R` reduces to a
nonzero subrepresentation of `R / ϖ R`, so `W + ϖ R = R` and `W = R` by Nakayama's lemma
(`Subrepresentation.eq_top_of_isIrreducible_baseChange`). For endomorphisms, Schur's lemma for
`R / ϖ R` is lifted one power of `ϖ` at a time: for `M = R / ϖ ^ m R`, an endomorphism `ψ` of `M`
with image in `ϖ ^ j M` induces, after dividing by `ϖ ^ j`, an endomorphism of `M / ϖ M`, which is
a scalar `b`, so `ψ - ϖ ^ j b` has image in `ϖ ^ (j + 1) M`
(`Representation.algebraMap_intertwiningMap_surjective_of_isTorsionBy`).

## Main definitions

* `Representation.IsReducibilityDepthBound ρ ϖ r`: conditions (1) and (2) above hold for `r`.
* `Representation.reducibilityDepth ρ ϖ`: the least such `r`, in `ℕ∞`.

## Main results

* `Representation.reducibilityDepth_le_iff`: `reducibilityDepth ρ ϖ ≤ r` exactly when `r` is a
  reducibility depth bound.
* `Representation.reducibilityDepth_le_of_isTorsionBy`: if `ϖ ^ n` kills `R`, the depth is at
  most `n`.
* `Representation.lt_reducibilityDepth_of_not_le`: a `G`-stable submodule not inside `ϖ R` and
  missing `ϖ ^ d R` shows that the depth exceeds `d`.
* `Representation.reducibilityDepth_eq_zero_of_isAbsolutelyIrreducible_baseChange`: over a local
  ring with principal maximal ideal `(ϖ)`, a representation on a finite module whose reduction is
  absolutely irreducible has reducibility depth zero.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), §2.3, Definition 2.3.2.
-/

public section

open IsLocalRing
open scoped Pointwise

variable {O G R : Type*} [CommRing O] [Monoid G] [AddCommGroup R] [Module O R]

namespace Representation

/-! ### The definition -/

/-- `r` bounds the **reducibility depth** of `ρ` with respect to `ϖ` (Liu–Tian–Xiao–Zhang–Zhu,
Definition 2.3.2): every subrepresentation not contained in `ϖ R` contains `ϖ ^ r R`, and for every
`m`, `ϖ ^ r` times any intertwining endomorphism of the reduction `R / ϖ ^ m R` is a scalar. -/
structure IsReducibilityDepthBound (ρ : Representation O G R) (ϖ : O) (r : ℕ) : Prop where
  /-- A subrepresentation not contained in `ϖ R` contains `ϖ ^ r R`. -/
  pow_smul_top_le (W : Subrepresentation ρ) (hW : ¬W.toSubmodule ≤ ϖ • ⊤) :
    ϖ ^ r • ⊤ ≤ W.toSubmodule
  /-- `ϖ ^ r` times an intertwining endomorphism of `R / ϖ ^ m R` is a scalar. -/
  exists_pow_smul_eq_algebraMap (m : ℕ)
    (f : IntertwiningMap (ρ.quotSMulTop (ϖ ^ m)) (ρ.quotSMulTop (ϖ ^ m))) :
    ∃ a : O, ϖ ^ r • f = algebraMap O _ a

variable {ρ : Representation O G R} {ϖ : O}

/-- A reducibility depth bound remains a bound when it is enlarged. -/
theorem IsReducibilityDepthBound.mono {r s : ℕ} (h : ρ.IsReducibilityDepthBound ϖ r)
    (hrs : r ≤ s) : ρ.IsReducibilityDepthBound ϖ s where
  pow_smul_top_le W hW := by
    refine le_trans ?_ (h.pow_smul_top_le W hW)
    rw [← Nat.sub_add_cancel hrs, pow_add, mul_smul]
    exact Submodule.smul_le_self_of_tower _ _
  exists_pow_smul_eq_algebraMap m f := by
    obtain ⟨a, ha⟩ := h.exists_pow_smul_eq_algebraMap m f
    refine ⟨ϖ ^ (s - r) * a, ?_⟩
    rw [← Nat.sub_add_cancel hrs, pow_add, mul_smul, ha]
    simp [mul_smul]

/-- The **reducibility depth** of a representation `ρ` with respect to `ϖ`
(Liu–Tian–Xiao–Zhang–Zhu, Definition 2.3.2): the least `r` such that every subrepresentation not
contained in `ϖ R` contains `ϖ ^ r R`, and `ϖ ^ r` times every intertwining endomorphism of every
reduction `R / ϖ ^ m R` is a scalar. It is `⊤` when there is no such `r`. -/
noncomputable def reducibilityDepth (ρ : Representation O G R) (ϖ : O) : ℕ∞ :=
  TauCeti.leastENatBound (ρ.IsReducibilityDepthBound ϖ)

/-- The reducibility depth is at most `r` exactly when `r` is a reducibility depth bound. -/
@[simp]
theorem reducibilityDepth_le_iff {r : ℕ} :
    ρ.reducibilityDepth ϖ ≤ r ↔ ρ.IsReducibilityDepthBound ϖ r :=
  TauCeti.leastENatBound_le_iff_of_monotone (fun _ _ hrs h ↦ h.mono hrs) r

/-- The reducibility depth vanishes exactly when `0` is a reducibility depth bound. -/
@[simp]
theorem reducibilityDepth_eq_zero_iff :
    ρ.reducibilityDepth ϖ = 0 ↔ ρ.IsReducibilityDepthBound ϖ 0 :=
  TauCeti.leastENatBound_eq_zero_iff

/-- The reducibility depth is infinite exactly when no `r` is a reducibility depth bound. -/
@[simp]
theorem reducibilityDepth_eq_top_iff :
    ρ.reducibilityDepth ϖ = ⊤ ↔ ∀ r : ℕ, ¬ρ.IsReducibilityDepthBound ϖ r :=
  TauCeti.leastENatBound_eq_top_iff

/-- If `ϖ ^ n` kills `R`, then `n` is a reducibility depth bound: `ϖ ^ n R = 0`, and `ϖ ^ n` kills
every endomorphism of a quotient of `R`. -/
theorem isReducibilityDepthBound_of_isTorsionBy {n : ℕ}
    (hn : Module.IsTorsionBy O R (ϖ ^ n)) : ρ.IsReducibilityDepthBound ϖ n where
  pow_smul_top_le W _ := by
    rintro _ hx
    obtain ⟨y, -, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hx
    rw [hn (x := y)]
    exact W.toSubmodule.zero_mem
  exists_pow_smul_eq_algebraMap m f := by
    refine ⟨0, IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (f x)
    simp [← hy, ← Submodule.Quotient.mk_smul, hn (x := y)]

/-- If `ϖ ^ n` kills `R`, the reducibility depth is at most `n`; in particular it is finite. -/
theorem reducibilityDepth_le_of_isTorsionBy {n : ℕ} (hn : Module.IsTorsionBy O R (ϖ ^ n)) :
    ρ.reducibilityDepth ϖ ≤ n :=
  reducibilityDepth_le_iff.mpr (isReducibilityDepthBound_of_isTorsionBy hn)

/-- A subrepresentation that is not contained in `ϖ R` and does not contain `ϖ ^ d R` shows that
the reducibility depth exceeds `d`. -/
theorem lt_reducibilityDepth_of_not_le {d : ℕ} (W : Subrepresentation ρ)
    (hW : ¬W.toSubmodule ≤ ϖ • ⊤) (hd : ¬ϖ ^ d • ⊤ ≤ W.toSubmodule) :
    (d : ℕ∞) < ρ.reducibilityDepth ϖ :=
  not_le.mp fun h ↦ hd ((reducibilityDepth_le_iff.mp h).pow_smul_top_le W hW)

/-! ### Vanishing of the reducibility depth -/

/-- **Absolutely irreducible reduction forces reducibility depth zero**
(Liu–Tian–Xiao–Zhang–Zhu, §2.3). Let `O` be a local ring with principal maximal ideal `(ϖ)`, such
as a discrete valuation ring with uniformiser `ϖ` or one of its quotients `O / ϖ ^ n`, and let `R`
be a finite `O`-module. If the reduction `κ ⊗_O R = R / ϖ R` of `ρ` is absolutely irreducible, then
every subrepresentation not contained in `ϖ R` is `R`, and every intertwining endomorphism of every
`R / ϖ ^ m R` is a scalar. -/
theorem reducibilityDepth_eq_zero_of_isAbsolutelyIrreducible_baseChange [IsLocalRing O]
    [Module.Finite O R] (hϖ : maximalIdeal O = Ideal.span {ϖ})
    (h : (ρ.baseChange (ResidueField O)).IsAbsolutelyIrreducible) :
    ρ.reducibilityDepth ϖ = 0 := by
  have hres {k : ℕ} (hk : k ≠ 0) : algebraMap O (ResidueField O) (ϖ ^ k) = 0 := by
    rw [map_pow, ResidueField.algebraMap_eq,
      (residue_eq_zero_iff ϖ).mpr (hϖ ▸ Ideal.mem_span_singleton_self ϖ), zero_pow hk]
  have hsmul (M : Type _) [AddCommGroup M] [Module O M] :
      maximalIdeal O • (⊤ : Submodule O M) = ϖ • ⊤ := by
    rw [hϖ, Submodule.ideal_span_singleton_smul]
  refine reducibilityDepth_eq_zero_iff.mpr ⟨fun W hW ↦ ?_, fun m f ↦ ?_⟩
  · rw [Subrepresentation.eq_top_of_isIrreducible_baseChange h.isIrreducible W (hsmul R ▸ hW)]
    exact le_top
  rw [pow_zero, one_smul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (QuotSMulTop (ϖ ^ 0) R) :=
      QuotSMulTop.subsingleton_of_isUnit (by simp)
    exact ⟨0, IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
  -- Both `M = R / ϖ ^ m R` and `M / ϖ M` have the same reduction `κ ⊗_O R` as `R`.
  have hσ : ((ρ.quotSMulTop (ϖ ^ m)).baseChange (ResidueField O)).IsAbsolutelyIrreducible :=
    (ρ.baseChangeQuotSMulTopEquiv (hres hm.ne')).isAbsolutelyIrreducible_iff.mp h
  have hσ' : (((ρ.quotSMulTop (ϖ ^ m)).quotSMulTop ϖ).baseChange
      (ResidueField O)).IsAbsolutelyIrreducible :=
    ((ρ.quotSMulTop (ϖ ^ m)).baseChangeQuotSMulTopEquiv
      (by simpa using hres one_ne_zero)).isAbsolutelyIrreducible_iff.mp hσ
  refine (algebraMap_intertwiningMap_surjective_of_isTorsionBy (ϖ := ϖ) (n := m) ?_ ?_ ?_
    f).imp fun a ha ↦ ha.symm
  · exact Module.isTorsionBy_quotient_element_smul R (ϖ ^ m)
  · exact fun W hW ↦
      Subrepresentation.eq_top_of_isIrreducible_baseChange hσ.isIrreducible W
        (hsmul (QuotSMulTop (ϖ ^ m) R) ▸ hW)
  · intro θ
    obtain ⟨a, ha⟩ :=
      IntertwiningMap.exists_sub_smul_mem_of_isAbsolutelyIrreducible_baseChange hσ' θ
    refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)⟩
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
      (hsmul (QuotSMulTop ϖ (QuotSMulTop (ϖ ^ m) R)) ▸ ha v)
    rw [Module.isTorsionBy_quotient_element_smul (QuotSMulTop (ϖ ^ m) R) ϖ (x := y), eq_comm,
      sub_eq_zero] at hy
    simpa using hy.symm

end Representation
