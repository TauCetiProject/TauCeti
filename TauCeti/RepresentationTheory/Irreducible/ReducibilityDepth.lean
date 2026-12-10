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
* `Representation.algebraMap_intertwiningMap_surjective_of_isTorsionBy`: Schur's lemma modulo
  `ϖ` lifts to a module killed by a power of `ϖ` whose `G`-stable submodules not inside `ϖ M` are
  all of `M`.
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
    rw [← Nat.sub_add_cancel hrs, pow_add, mul_smul, ha, Nat.add_sub_cancel,
      IntertwiningMap.algebraMap_apply, IntertwiningMap.algebraMap_apply, mul_smul]

/-- The **reducibility depth** of a representation `ρ` with respect to `ϖ`
(Liu–Tian–Xiao–Zhang–Zhu, Definition 2.3.2): the least `r` such that every subrepresentation not
contained in `ϖ R` contains `ϖ ^ r R`, and `ϖ ^ r` times every intertwining endomorphism of every
reduction `R / ϖ ^ m R` is a scalar. It is `⊤` when there is no such `r`. -/
noncomputable def reducibilityDepth (ρ : Representation O G R) (ϖ : O) : ℕ∞ :=
  TauCeti.leastENatBound (ρ.IsReducibilityDepthBound ϖ)

/-- The reducibility depth is at most `r` exactly when `r` is a reducibility depth bound. -/
theorem reducibilityDepth_le_iff {r : ℕ} :
    ρ.reducibilityDepth ϖ ≤ r ↔ ρ.IsReducibilityDepthBound ϖ r :=
  TauCeti.leastENatBound_le_iff_of_monotone (fun _ _ hrs h ↦ h.mono hrs) r

/-- The reducibility depth vanishes exactly when `0` is a reducibility depth bound. -/
theorem reducibilityDepth_eq_zero_iff :
    ρ.reducibilityDepth ϖ = 0 ↔ ρ.IsReducibilityDepthBound ϖ 0 :=
  TauCeti.leastENatBound_eq_zero_iff

/-- If `ϖ ^ n` kills `R`, then `n` is a reducibility depth bound: `ϖ ^ n R = 0`, and `ϖ ^ n` kills
every endomorphism of a quotient of `R`. -/
theorem isReducibilityDepthBound_of_isTorsionBy {n : ℕ}
    (hn : Module.IsTorsionBy O R (ϖ ^ n)) : ρ.IsReducibilityDepthBound ϖ n where
  pow_smul_top_le W _ := by
    rintro _ hx
    obtain ⟨y, -, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hx
    rw [hn]
    exact W.toSubmodule.zero_mem
  exists_pow_smul_eq_algebraMap m f := by
    refine ⟨0, IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (f x)
    rw [IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply,
      IntertwiningMap.smul_apply, map_zero, IntertwiningMap.coe_zero, Pi.zero_apply, ← hy,
      ← Submodule.Quotient.mk_smul, hn, Submodule.Quotient.mk_zero]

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

/-! ### Lifting Schur's lemma -/

section Lifting

/-- **Division by `ϖ ^ j` modulo `ϖ`.** Suppose that multiplication by `ϖ ^ j` is injective from
`R / ϖ R` to `R / ϖ ^ (j + 1) R`. Then an intertwining endomorphism `ψ` with image in `ϖ ^ j R` is
`ϖ ^ j` times an intertwining endomorphism `θ` of `R / ϖ R`, modulo `ϖ ^ (j + 1) R`. -/
private theorem exists_mulPow_intertwiningMap_eq {j : ℕ}
    (hinj : Function.Injective (QuotSMulTop.mulPow R ϖ j)) (ψ : IntertwiningMap ρ ρ)
    (hψ : ∀ x, ψ x ∈ ϖ ^ j • (⊤ : Submodule O R)) :
    ∃ θ : IntertwiningMap (ρ.quotSMulTop ϖ) (ρ.quotSMulTop ϖ), ∀ x,
      QuotSMulTop.mulPow R ϖ j (θ (Submodule.Quotient.mk x)) = Submodule.Quotient.mk (ψ x) := by
  let μ := QuotSMulTop.mulPow R ϖ j
  -- `ν` is the reduction of `ψ`, from `R / ϖ R` to `R / ϖ ^ (j + 1) R`.
  have hν : ϖ • (⊤ : Submodule O R) ≤
      (ϖ ^ (j + 1) • ⊤ : Submodule O R).comap ψ.toLinearMap := by
    rintro _ hx
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hψ y)
    rw [Submodule.mem_comap, map_smul, IntertwiningMap.toLinearMap_apply, ← hz, smul_smul,
      ← pow_succ']
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  let ν := Submodule.mapQ _ _ _ hν
  have hrange : LinearMap.range ν ≤ LinearMap.range μ := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hψ x)
    exact ⟨Submodule.Quotient.mk y, by simp [μ, ν, hy]⟩
  let e := LinearEquiv.ofInjective μ hinj
  let θ : QuotSMulTop ϖ R →ₗ[O] QuotSMulTop ϖ R :=
    e.symm.toLinearMap ∘ₗ ν.codRestrict (LinearMap.range μ) fun v ↦ hrange ⟨v, rfl⟩
  have hθ (v : QuotSMulTop ϖ R) : μ (θ v) = ν v := by
    simp [θ, e]
  -- `θ` is intertwining, because `μ` is injective and `μ ∘ θ = ν` reduces `ψ`.
  have hθg (g : G) (v : QuotSMulTop ϖ R) :
      θ (ρ.quotSMulTop ϖ g v) = ρ.quotSMulTop ϖ g (θ v) := by
    apply hinj
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (θ (Submodule.Quotient.mk x))
    have h1 := hθ (Submodule.Quotient.mk x)
    rw [← hy] at h1 ⊢
    rw [hθ, quotSMulTop_apply_mk, quotSMulTop_apply_mk]
    simp only [μ, ν, QuotSMulTop.mulPow_mk, Submodule.mapQ_apply,
      IntertwiningMap.toLinearMap_apply] at h1 ⊢
    rw [Submodule.Quotient.eq] at h1 ⊢
    rw [ψ.isIntertwining, ← map_smul, ← map_sub]
    exact smul_top_le_comap_smul_top ρ _ g (by simpa using neg_mem h1)
  exact ⟨⟨θ, fun g ↦ LinearMap.ext (hθg g)⟩, fun x ↦ hθ (Submodule.Quotient.mk x)⟩

/-- **One step of the lifting argument.** Suppose that every subrepresentation not contained in
`ϖ R` is all of `R` and that every intertwining endomorphism of `R / ϖ R` is a scalar. If an
intertwining endomorphism `ψ` has image in `ϖ ^ j R`, then `ψ - ϖ ^ j b` has image in
`ϖ ^ (j + 1) R` for some scalar `b`. -/
private theorem exists_sub_pow_mul_smul_mem
    (hW : ∀ W : Subrepresentation ρ, ¬W.toSubmodule ≤ ϖ • ⊤ → W = ⊤)
    (hS : Function.Surjective (algebraMap O (IntertwiningMap (ρ.quotSMulTop ϖ)
      (ρ.quotSMulTop ϖ))))
    (ψ : IntertwiningMap ρ ρ) {j : ℕ} (hψ : ∀ x, ψ x ∈ ϖ ^ j • (⊤ : Submodule O R)) :
    ∃ b : O, ∀ x, ψ x - (ϖ ^ j * b) • x ∈ ϖ ^ (j + 1) • (⊤ : Submodule O R) := by
  -- `L` is the preimage of `ϖ ^ (j + 1) R` under multiplication by `ϖ ^ j`; it contains `ϖ R`.
  let L : Subrepresentation ρ :=
    { toSubmodule := (ϖ ^ (j + 1) • ⊤ : Submodule O R).comap ((ϖ ^ j) • LinearMap.id)
      apply_mem_toSubmodule := fun g x hx ↦ by
        simp only [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
        rw [← map_smul]
        exact smul_top_le_comap_smul_top ρ _ g hx }
  by_cases hL : L.toSubmodule ≤ ϖ • ⊤
  swap
  · -- `L` is everything, so `ϖ ^ j R = ϖ ^ (j + 1) R` contains the image of `ψ`.
    have hL' := congrArg Subrepresentation.toSubmodule (hW L hL)
    refine ⟨0, fun x ↦ ?_⟩
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hψ x)
    have : y ∈ L.toSubmodule := hL' ▸ Submodule.mem_top
    simpa [L, hy] using this
  -- Otherwise `L = ϖ R`, multiplication by `ϖ ^ j` is injective on `R / ϖ R`, and `ψ / ϖ ^ j`
  -- is a scalar `b` modulo `ϖ`.
  have hinj : Function.Injective (QuotSMulTop.mulPow R ϖ j) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [LinearMap.mem_ker, QuotSMulTop.mulPow_mk, Submodule.Quotient.mk_eq_zero] at hv
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hL (by simpa [L] using hv)
  obtain ⟨θ, hθ⟩ := exists_mulPow_intertwiningMap_eq hinj ψ hψ
  obtain ⟨b, rfl⟩ := hS θ
  refine ⟨b, fun x ↦ ?_⟩
  have h2 := hθ x
  rw [IntertwiningMap.algebraMap_apply, IntertwiningMap.smul_apply, IntertwiningMap.coe_one,
    id_eq, ← Submodule.Quotient.mk_smul, QuotSMulTop.mulPow_mk, Submodule.Quotient.eq] at h2
  rw [mul_smul]
  simpa using neg_mem h2

/-- **Lifting Schur's lemma.** Let `ϖ ^ n` kill `R`. Suppose that every subrepresentation of `R`
not contained in `ϖ R` is all of `R`, and that every intertwining endomorphism of the reduction
`R / ϖ R` is a scalar. Then every intertwining endomorphism of `R` is a scalar: subtracting
scalars one power of `ϖ` at a time pushes its image into `ϖ ^ n R = 0`. -/
theorem algebraMap_intertwiningMap_surjective_of_isTorsionBy {n : ℕ}
    (hn : Module.IsTorsionBy O R (ϖ ^ n))
    (hW : ∀ W : Subrepresentation ρ, ¬W.toSubmodule ≤ ϖ • ⊤ → W = ⊤)
    (hS : Function.Surjective (algebraMap O (IntertwiningMap (ρ.quotSMulTop ϖ)
      (ρ.quotSMulTop ϖ)))) :
    Function.Surjective (algebraMap O (IntertwiningMap ρ ρ)) := by
  intro f
  have key (j : ℕ) : ∃ a : O, ∀ x, f x - a • x ∈ ϖ ^ j • (⊤ : Submodule O R) := by
    induction j with
    | zero => exact ⟨0, fun x ↦ by simp⟩
    | succ j ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := exists_sub_pow_mul_smul_mem hW hS (f - algebraMap O _ a) (j := j)
        (by simpa using ha)
      exact ⟨a + ϖ ^ j * b, fun x ↦ by simpa [add_smul, sub_sub] using hb x⟩
  obtain ⟨a, ha⟩ := key n
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (ha x)
  rw [hn] at hy
  simpa using (sub_eq_zero.mp hy.symm).symm

end Lifting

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
  refine reducibilityDepth_eq_zero_iff.mpr ⟨fun W hW ↦ ?_, fun m f ↦ ?_⟩
  · rw [Subrepresentation.eq_top_of_isIrreducible_baseChange h.isIrreducible W
    (by rwa [hϖ, Submodule.ideal_span_singleton_smul])]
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
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · exact fun W hW ↦
      Subrepresentation.eq_top_of_isIrreducible_baseChange hσ.isIrreducible W
        (by rwa [hϖ, Submodule.ideal_span_singleton_smul])
  · intro θ
    obtain ⟨a, ha⟩ :=
      IntertwiningMap.exists_sub_smul_mem_of_isAbsolutelyIrreducible_baseChange hσ' θ
    refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)⟩
    have hv := ha v
    rw [hϖ, Submodule.ideal_span_singleton_smul] at hv
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top), eq_comm, sub_eq_zero] at hy
    simpa using hy.symm

end Representation
