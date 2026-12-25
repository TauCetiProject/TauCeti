/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Data.ENat.LeastBound
public import TauCeti.RepresentationTheory.Irreducible.Absolute.Residual
public import TauCeti.RepresentationTheory.QuotSMulTop
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
import TauCeti.RingTheory.LocalRing.Module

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

For a lattice, that is a free module `R` of finite rank over a discrete valuation ring with
fraction field `K`, whose generic fibre `K ⊗_O R` is absolutely irreducible, the reductions
`R / ϖ ^ m R` need not have absolutely irreducible reduction, but their depths are bounded
independently of `m`. The operators `ρ g` span `End_K(K ⊗_O R)`, so their `O`-span contains
`ϖ ^ r End_O(R)` for some `r`. This one inclusion bounds the depth of every quotient `M` of `R`.
A vector of `M` outside `ϖ M` lifts to a vector `w` of `R` on which some linear functional `f`
takes the value `1`; the operator `ϖ ^ r (x ↦ f x • v)` is a combination of the `ρ g` sending `w`
to `ϖ ^ r v`, so a subrepresentation containing the image of `w` contains `ϖ ^ r M`. Likewise an
intertwining endomorphism of `M` commutes with the images of these operators, which forces
`ϖ ^ r` times it to be a scalar.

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
* `Representation.isReducibilityDepthBound_of_pow_smul_top_le_span_range`: over a local ring with
  principal maximal ideal `(ϖ)`, if `ϖ ^ r` times every endomorphism of a free module `R` lies in
  the span of the operators `ρ g`, then `r` bounds the reducibility depth of every quotient of
  `ρ`.
* `Representation.exists_forall_reducibilityDepth_quotSMulTop_le`: for a lattice over a discrete
  valuation ring whose generic fibre is absolutely irreducible, the reducibility depths of all its
  reductions `R / ϖ ^ m R` are bounded by a single `r` (Liu–Tian–Xiao–Zhang–Zhu, Lemma 2.3.3).

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), §2.3, Definition 2.3.2 and Lemma 2.3.3.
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
  pow_smul_top_le W _ := hn.smul_top_eq_bot.trans_le bot_le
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
    have hv := ha v
    rw [hsmul,
      (Module.isTorsionBy_quotient_element_smul (QuotSMulTop (ϖ ^ m) R) ϖ).smul_top_eq_bot,
      Submodule.mem_bot, sub_eq_zero] at hv
    simpa using hv.symm

/-! ### Quotients of a representation whose image spans up to bounded index -/

section Quotient

variable {M : Type*} [AddCommGroup M] [Module O M] {σ : Representation O G M}

/-- Let `ρ` be a representation on a projective module over a local ring, and suppose that `c`
times every endomorphism of `R` is a linear combination of operators `ρ g`. Then on every quotient
`σ` of `ρ`, each subrepresentation not contained in `𝔪 M` contains `c M`. -/
theorem smul_top_le_of_smul_top_le_span_range [IsLocalRing O] [Module.Projective O R] {c : O}
    (hc : c • (⊤ : Submodule O (Module.End O R)) ≤ Submodule.span O (Set.range ρ))
    (π : IntertwiningMap ρ σ) (hπ : Function.Surjective π) (W : Subrepresentation σ)
    (hW : ¬W.toSubmodule ≤ maximalIdeal O • ⊤) : c • ⊤ ≤ W.toSubmodule := by
  obtain ⟨y, hyW, hy⟩ := not_le_iff_exists_mem_notMem.mp hW
  obtain ⟨w, rfl⟩ := hπ y
  -- `w` lies outside `𝔪 R`, so some linear functional `f` takes the value `1` at `w`.
  have hw : w ∉ maximalIdeal O • (⊤ : Submodule O R) := fun hw ↦
    hy (by simpa using Submodule.smul_top_le_comap_smul_top (maximalIdeal O) π.toLinearMap hw)
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp
    (Module.isUnimodular_iff_notMem_maximalIdeal_smul_top.mpr hw)
  intro x hx
  obtain ⟨z, rfl⟩ := Submodule.mem_smul_top_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := hπ z
  -- `c • (x ↦ f x • v)` is the action of some `a` in the monoid algebra, and sends `w` to `c • v`.
  have ha := hc (Submodule.smul_mem_pointwise_smul (f.smulRight v) c ⊤ Submodule.mem_top)
  rw [← toSubmodule_range_asAlgebraHom, Subalgebra.mem_toSubmodule, AlgHom.mem_range] at ha
  obtain ⟨a, ha⟩ := ha
  have haw : ρ.asAlgebraHom a w = c • v := by simp [ha, hf]
  rw [← map_smul, ← haw, π.apply_asAlgebraHom]
  exact σ.asAlgebraHom_mem_of_forall_mem W.toSubmodule (fun g _ h ↦ W.apply_mem_toSubmodule g h)
    _ hyW a

/-- Let `ρ` be a representation on a free module, and suppose that `c` times every endomorphism
of `R` is a linear combination of operators `ρ g`. Then on every quotient `σ` of `ρ`, `c` times
an intertwining endomorphism is a scalar. -/
theorem exists_smul_eq_algebraMap_of_smul_top_le_span_range [Module.Free O R] {c : O}
    (hc : c • (⊤ : Submodule O (Module.End O R)) ≤ Submodule.span O (Set.range ρ))
    (π : IntertwiningMap ρ σ) (hπ : Function.Surjective π) (F : IntertwiningMap σ σ) :
    ∃ a : O, c • F = algebraMap O _ a := by
  let b := Module.Free.chooseBasis O R
  cases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex O R) with
  | inl _ =>
    -- `R = 0`, hence `M = 0`.
    have : Subsingleton M := (hπ.comp b.repr.symm.surjective).subsingleton
    exact ⟨0, IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
  | inr h =>
    obtain ⟨i⟩ := h
    -- With `f` the `i`-th coordinate, `c • (x ↦ f x • v)` is the action of some `a` in the monoid
    -- algebra, which commutes on `M` with `F`. Evaluating at `w = b i`, where `f w = 1`, shows
    -- that `c • F` is multiplication by `c * f y`, for any lift `y` of `F (π w)`.
    obtain ⟨y, hy⟩ := hπ (F (π (b i)))
    refine ⟨c * b.coord i y, IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
    obtain ⟨v, rfl⟩ := hπ x
    have ha := hc
      (Submodule.smul_mem_pointwise_smul ((b.coord i).smulRight v) c ⊤ Submodule.mem_top)
    rw [← toSubmodule_range_asAlgebraHom, Subalgebra.mem_toSubmodule, AlgHom.mem_range] at ha
    obtain ⟨a, ha⟩ := ha
    have hw : ρ.asAlgebraHom a (b i) = c • v := by simp [ha]
    have hyv : ρ.asAlgebraHom a y = (c * b.coord i y) • v := by simp [ha, mul_smul]
    simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.smul_apply,
      IntertwiningMap.algebraMap_apply, IntertwiningMap.coe_one, id]
    rw [← map_smul, ← map_smul π c v, ← hw, π.apply_asAlgebraHom, F.apply_asAlgebraHom, ← hy,
      ← π.apply_asAlgebraHom, hyv, map_smul]

/-- **A quotient of a representation whose span has bounded index has bounded reducibility
depth.** Let `ρ` be a representation on a free module over a local ring with maximal ideal `(ϖ)`,
and suppose that `ϖ ^ r` times every endomorphism of `R` is a linear combination of operators
`ρ g`. Then `r` bounds the reducibility depth of every quotient `σ` of `ρ`. -/
theorem isReducibilityDepthBound_of_pow_smul_top_le_span_range [IsLocalRing O] [Module.Free O R]
    (hϖ : maximalIdeal O = Ideal.span {ϖ}) {r : ℕ}
    (hr : ϖ ^ r • (⊤ : Submodule O (Module.End O R)) ≤ Submodule.span O (Set.range ρ))
    (π : IntertwiningMap ρ σ) (hπ : Function.Surjective π) :
    σ.IsReducibilityDepthBound ϖ r where
  pow_smul_top_le W hW := smul_top_le_of_smul_top_le_span_range hr π hπ W
    (by rwa [hϖ, Submodule.ideal_span_singleton_smul])
  exists_pow_smul_eq_algebraMap m F :=
    -- `σ.quotSMulTop (ϖ ^ m)` is again a quotient of `ρ`, through `R → M → M ⧸ ϖ ^ m M`.
    exists_smul_eq_algebraMap_of_smul_top_le_span_range hr ((σ.quotSMulTopMkQ (ϖ ^ m)).comp π)
      ((σ.quotSMulTopMkQ_surjective _).comp hπ) F

end Quotient

/-! ### Lattices with absolutely irreducible generic fibre -/

/-- **The reducibility depth of the reductions of a lattice is uniformly bounded**
(Liu–Tian–Xiao–Zhang–Zhu, Lemma 2.3.3). Let `O` be a discrete valuation ring with uniformiser `ϖ`
and fraction field `K`, and let `ρ` be a representation on a free `O`-module `R` of finite rank
whose operators span the endomorphisms of the generic fibre `K ⊗_O R`, for instance because
`K ⊗_O R` is absolutely irreducible (`Representation.IsAbsolutelyIrreducible.span_range_eq_top`).
Then a single `r` bounds the reducibility depth of every reduction `R / a R`; in particular it
bounds the depth of every `R / ϖ ^ m R`, and that of `R = R / 0 R`. -/
theorem exists_forall_reducibilityDepth_quotSMulTop_le [IsDomain O] [IsDiscreteValuationRing O]
    [Module.Free O R] [Module.Finite O R] (hϖ : Irreducible ϖ) (K : Type*) [CommRing K]
    [Algebra O K] [IsFractionRing O K] (h : Submodule.span K (Set.range (baseChange K ρ)) = ⊤) :
    ∃ r : ℕ, ∀ a : O, (ρ.quotSMulTop a).reducibilityDepth ϖ ≤ r := by
  -- Some nonzero `d` multiplies `End_O(R)` into the span of the `ρ g`, and `d = ϖ ^ r · unit`.
  obtain ⟨d, hd, hdρ⟩ := exists_mem_smul_top_le_span_range (nonZeroDivisors O) K h
  obtain ⟨r, u, hu⟩ :=
    IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero hd) hϖ
  have hr : ϖ ^ r • (⊤ : Submodule O (Module.End O R)) ≤ Submodule.span O (Set.range ρ) := by
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.mem_smul_top_iff_exists.mp hx
    rw [← hu, mul_smul]
    exact hdρ (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  exact ⟨r, fun a ↦ reducibilityDepth_le_iff.mpr <|
    isReducibilityDepthBound_of_pow_smul_top_le_span_range hϖ.maximalIdeal_eq hr
      (ρ.quotSMulTopMkQ a) (ρ.quotSMulTopMkQ_surjective a)⟩

end Representation
