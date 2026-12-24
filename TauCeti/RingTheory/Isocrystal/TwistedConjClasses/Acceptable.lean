/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.NewtonSlopes

/-!
# Acceptable classes in `GL_n`

Let `σ` be an endomorphism of a field `L` which fixes `π` and preserves a valuation `v` with
`v π = exp (-1)`. For a cocharacter `μ` of the diagonal torus of `GL_n`, that is a tuple of
integers, this file defines the set `B(GL_n, {μ})` of *acceptable* `σ`-conjugacy classes: those
whose Newton slopes are majorized by `μ`. These are Kottwitz's two conditions, that the Newton point
is bounded by `μ` and that the Kottwitz invariant is the image of `μ`
(`TauCeti.GeneralLinear.mem_acceptableClasses_iff_kottwitzInvariant`). Majorization does not depend
on the order of the coordinates, so the set depends only on the conjugacy class of `μ`, and neither
`μ` nor the slopes have to be sorted.

If `σ` has elements of every minimal period, the set is finite. It contains exactly one basic class,
whose slopes are majorized by those of every other member, and the slopes of every member are
majorized by those of the ordinary class, the class of the diagonal matrix with entries `π ^ μ i`.

## Main definitions

* `TauCeti.GeneralLinear.acceptableClasses σ π μ`: the set `B(GL_n, {μ})`.

## Main results

* `TauCeti.GeneralLinear.mem_acceptableClasses_iff_kottwitzInvariant`: the description by the Newton
  slopes and the Kottwitz invariant.
* `TauCeti.GeneralLinear.mk_diagonal_zpow_mem_acceptableClasses`: the ordinary class is acceptable.
* `TauCeti.GeneralLinear.acceptableClasses_subset_iff`: `B(GL_n, {μ}) ⊆ B(GL_n, {μ'})` exactly when
  `μ` is majorized by `μ'`.
* `TauCeti.GeneralLinear.existsUnique_isBasic_mem_acceptableClasses`: exactly one basic class is
  acceptable.
* `TauCeti.GeneralLinear.finite_acceptableClasses`: `B(GL_n, {μ})` is finite.
* `TauCeti.GeneralLinear.acceptableClasses_const`: for a central cocharacter the only acceptable
  class is the ordinary one.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), §2.
-/

public section

open Function Matrix MonoidHom MonoidHom.TwistedConjClasses
open scoped WithZero

namespace TauCeti.GeneralLinear

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L] {σ : L →+* L} {π : L}

/-- The set `B(GL_n, {μ})` of **acceptable classes** for a tuple `μ` of integers: the `σ`-conjugacy
classes in `GL_n(L)` whose Newton slopes with respect to `π` are majorized by `μ`. -/
def acceptableClasses (σ : L →+* L) (π : L) (μ : ι → ℤ) :
    Set (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses :=
  {c | ∃ s : ι → ℚ, c.HasNewtonSlopes π s ∧ Majorizes s fun i ↦ (μ i : ℚ)}

variable {c b : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses} {μ μ' : ι → ℤ}

/-- A class is acceptable exactly when some tuple of its Newton slopes is majorized by `μ`. -/
theorem mem_acceptableClasses :
    c ∈ acceptableClasses σ π μ ↔
      ∃ s : ι → ℚ, c.HasNewtonSlopes π s ∧ Majorizes s fun i ↦ (μ i : ℚ) :=
  Iff.rfl

/-- The set of acceptable classes depends only on `μ` up to permutation, that is on the conjugacy
class of the cocharacter. -/
@[simp]
theorem acceptableClasses_comp_perm (τ : Equiv.Perm ι) :
    acceptableClasses σ π (μ ∘ τ) = acceptableClasses σ π μ := by
  ext c
  exact exists_congr fun s ↦ and_congr_right fun _ ↦
    majorizes_comp_perm_right_iff (b := fun i ↦ (μ i : ℚ)) τ

/-- The set of acceptable classes grows with `μ` in the majorization order. -/
theorem acceptableClasses_mono (h : Majorizes (fun i ↦ (μ i : ℚ)) fun i ↦ (μ' i : ℚ)) :
    acceptableClasses σ π μ ⊆ acceptableClasses σ π μ' :=
  fun _ ⟨s, hs, hsμ⟩ ↦ ⟨s, hs, hsμ.trans h⟩

/-- **The ordinary class is acceptable**: the class of the diagonal matrix with entries `π ^ μ i`,
whose Newton slopes are the `μ i`. -/
theorem mk_diagonal_zpow_mem_acceptableClasses (σ : L →+* L) (ϖ : Lˣ) (μ : ι → ℤ) :
    mk (GeneralLinearGroup.map σ) (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ μ i) ∈
      acceptableClasses σ (ϖ : L) μ :=
  ⟨_, hasNewtonSlopes_mk_diagonal_zpow σ ϖ μ, .refl _⟩

section Valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- Whether a class is acceptable can be read off from any tuple of its Newton slopes. -/
theorem mem_acceptableClasses_iff_majorizes (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1)
    (hσπ : σ π = π) {s : ι → ℚ} (hs : c.HasNewtonSlopes π s) :
    c ∈ acceptableClasses σ π μ ↔ Majorizes s fun i ↦ (μ i : ℚ) := by
  refine ⟨fun ⟨t, ht, htμ⟩ ↦ ?_, fun h ↦ ⟨s, hs, h⟩⟩
  obtain ⟨ε, rfl⟩ := hs.exists_equiv hv hvπ hσπ ht
  exact (majorizes_comp_perm_left_iff ε).2 htμ

/-- `B(GL_n, {μ}) ⊆ B(GL_n, {μ'})` exactly when `μ` is majorized by `μ'`. -/
theorem acceptableClasses_subset_iff (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (hσπ : σ π = π) :
    acceptableClasses σ π μ ⊆ acceptableClasses σ π μ' ↔
      Majorizes (fun i ↦ (μ i : ℚ)) fun i ↦ (μ' i : ℚ) := by
  refine ⟨fun h ↦ ?_, acceptableClasses_mono⟩
  let ϖ := Units.mk0 π hπ
  exact (mem_acceptableClasses_iff_majorizes hv hvπ hσπ
    (hasNewtonSlopes_mk_diagonal_zpow σ ϖ μ)).1 (h (mk_diagonal_zpow_mem_acceptableClasses σ ϖ μ))

end Valuation

variable {v : Valuation L ℤᵐ⁰}

/-- The Kottwitz invariant of an acceptable class is the sum of the `μ i`, the image of `μ` in
`π₁(GL_n) = ℤ`. -/
theorem kottwitzInvariant_eq_of_mem_acceptableClasses (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (hc : c ∈ acceptableClasses σ π μ) :
    kottwitzInvariant hv c = ∑ i, μ i := by
  obtain ⟨s, hs, hsμ⟩ := hc
  exact_mod_cast (hs.sum_eq_kottwitzInvariant hv hvπ).symm.trans hsμ.sum

/-- **Kottwitz's conditions.** A class is acceptable exactly when its Kottwitz invariant is the
image of `μ` and its Newton slopes are weakly majorized by `μ`: the largest sums of `k` slopes are
at most those of `μ`. -/
theorem mem_acceptableClasses_iff_kottwitzInvariant (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π) {s : ι → ℚ} (hs : c.HasNewtonSlopes π s) :
    c ∈ acceptableClasses σ π μ ↔
      kottwitzInvariant hv c = ∑ i, μ i ∧ WeaklyMajorizes s fun i ↦ (μ i : ℚ) := by
  rw [mem_acceptableClasses_iff_majorizes hv (by simp [hvπ, ← WithZero.exp_zero]) hσπ hs,
    majorizes_iff_weaklyMajorizes, and_comm,
    hs.sum_eq_kottwitzInvariant hv hvπ]
  norm_cast

/-! ### The basic acceptable class -/

/-- **The basic class is the smallest.** The slopes of a basic class are majorized by the slopes of
every class with the same Kottwitz invariant. -/
theorem _root_.MonoidHom.TwistedConjClasses.IsBasic.majorizes (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π) (hb : b.IsBasic π)
    (hκ : kottwitzInvariant hv b = kottwitzInvariant hv c) {s t : ι → ℚ}
    (hs : b.HasNewtonSlopes π s) (ht : c.HasNewtonSlopes π t) : Majorizes s t := by
  obtain ⟨ε, rfl⟩ := hs.exists_equiv hv (by simp [hvπ, ← WithZero.exp_zero]) hσπ
    (hb.hasNewtonSlopes hv hvπ)
  rw [hκ, ← ht.sum_eq_kottwitzInvariant hv hvπ]
  exact majorizes_const_sum_div_card t

/-- A basic class is acceptable exactly when its Kottwitz invariant is the image of `μ`. -/
theorem _root_.MonoidHom.TwistedConjClasses.IsBasic.mem_acceptableClasses_iff
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1)) (hb : b.IsBasic π) :
    b ∈ acceptableClasses σ π μ ↔ kottwitzInvariant hv b = ∑ i, μ i := by
  refine ⟨kottwitzInvariant_eq_of_mem_acceptableClasses hv hvπ, fun h ↦
    ⟨_, hb.hasNewtonSlopes hv hvπ, ?_⟩⟩
  rw [h, Int.cast_sum]
  exact majorizes_const_sum_div_card _

/-- **There is exactly one basic acceptable class.** -/
theorem existsUnique_isBasic_mem_acceptableClasses {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n) (μ : ι → ℤ) :
    ∃! b, b.IsBasic π ∧ b ∈ acceptableClasses σ π μ := by
  obtain ⟨b, hb⟩ := exists_hasNewtonSlopes_div_card (ι := ι) (σ := σ) hπ hσπ (∑ i, μ i)
  refine ⟨b, ⟨isBasic_iff.2 ⟨_, hb⟩, _, hb, ?_⟩, fun c ⟨hc, hcμ⟩ ↦ ?_⟩
  · rw [Int.cast_sum]
    exact majorizes_const_sum_div_card _
  · obtain ⟨q, hq⟩ := isBasic_iff.1 hc
    refine HasNewtonSlopes.eq_of_hasNewtonSlopes hσπ hper hq ?_
    -- The slope `q` is determined by `n * q = ∑ i, μ i`.
    have hsum := ((mem_acceptableClasses_iff_majorizes hv hvπ hσπ hq).1 hcμ).sum
    convert hb using 2 with i
    have : Nonempty ι := ⟨i⟩
    rw [Int.cast_sum, ← hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by simp)]

/-- **A central cocharacter has one acceptable class**, that of the scalar matrix `ϖ ^ m`. -/
theorem acceptableClasses_const {ϖ : Lˣ} (hσ : σ ϖ = ϖ)
    (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n) (m : ℤ) :
    acceptableClasses σ (ϖ : L) (fun _ : ι ↦ m) =
      {TwistedConjClasses.mk (GeneralLinearGroup.map σ)
        (GeneralLinearGroup.diagonal fun _ ↦ ϖ ^ m)} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨mk_diagonal_zpow_mem_acceptableClasses σ ϖ fun _ ↦ m, fun c ⟨s, hs, hsm⟩ ↦ ?_⟩
  -- A tuple majorized by a constant one is a permutation of it, since the constant tuple with the
  -- same sum is majorized by every tuple.
  have h := majorizes_const_sum_div_card s
  rw [hsm.sum] at h
  obtain ⟨τ, rfl⟩ := majorizes_both_iff_exists_perm.1 ⟨hsm, by
    convert h using 2 with i
    have : Nonempty ι := ⟨i⟩
    simp⟩
  exact hs.eq_of_hasNewtonSlopes hσ hper (hasNewtonSlopes_mk_diagonal_zpow σ ϖ _)

/-! ### Comparison with Newton vectors, and finiteness -/

/-- For decreasing `μ`, a class with the decreasing tuple `ν` of Newton slopes is acceptable exactly
when `ν` lies in the set `TauCeti.admissibleNewtonVectors μ` of Newton vectors. -/
theorem mem_acceptableClasses_iff_mem_admissibleNewtonVectors (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π) {n : ℕ} {μ : Fin n → ℤ} (hμ : Antitone μ)
    {c : (GeneralLinearGroup.map (n := Fin n) σ).TwistedConjClasses} {ν : Fin n → ℚ}
    (hν : Antitone ν) (hc : c.HasNewtonSlopes π ν) :
    c ∈ acceptableClasses σ π μ ↔ ν ∈ admissibleNewtonVectors μ := by
  rw [mem_acceptableClasses_iff_majorizes hv (by simp [hvπ, ← WithZero.exp_zero]) hσπ hc,
    mem_admissibleNewtonVectors,
    and_iff_right (hc.isNewtonVector hv hvπ hν), dominates_iff_forall_prefixSum_le,
    majorizes_iff_prefixSum_of_antitone hν fun _ _ h ↦ Int.cast_le.2 (hμ h), and_comm, eq_comm]

/-- **The set of acceptable classes is finite.** -/
theorem finite_acceptableClasses (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
    (hσπ : σ π = π) (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n) (μ : ι → ℤ) :
    (acceptableClasses σ π μ).Finite := by
  let e := (Fintype.equivFin ι).symm
  let μ' := fun j ↦ (μ (e j) : ℚ)
  -- The classes are determined by their decreasing slopes, which lie in a finite set.
  refine ((finite_admissibleNewtonVectors (μ ∘ e ∘ Tuple.sortDesc μ')).biUnion fun ν _ ↦
    Set.Subsingleton.finite (s := {c : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses |
      c.HasNewtonSlopes π ν}) fun c hc c' hc' ↦
      hc.eq_of_hasNewtonSlopes hσπ hper hc').subset fun c ⟨s, hs, hsμ⟩ ↦ ?_
  have hc := (hasNewtonSlopes_comp_equiv_iff (Tuple.sortDesc (s ∘ e))).2
    ((hasNewtonSlopes_comp_equiv_iff e).2 hs)
  exact Set.mem_biUnion (mem_admissibleNewtonVectors.2
    ⟨hc.isNewtonVector hv hvπ (Tuple.antitone_sortDesc _),
      (majorizes_iff_dominates (s ∘ e) μ').1 ((majorizes_comp_equiv_iff e).2 hsμ)⟩) hc

end TauCeti.GeneralLinear
