/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Operations

import TauCeti.RingTheory.Ideal.Span.Pair

import Mathlib.Tactic.LinearCombination

/-!
# Powers of weakly regular pairs

For a weakly regular pair `(a, b)` on a module `M`, powers `bʲ` remain regular on
`M ⧸ aⁿ M`, and powers `aʲ` remain regular on `M ⧸ bⁿ M`, even when `b` itself is not
regular on `M`. Their powered scalar images intersect in `(aʳ bˢ)M`, without a flatness
assumption. For `M = R`, this gives the corresponding powered principal-ideal intersection.
These results supply torsion-freeness of principal-adic completions, patching over
`D(a) ∪ D(b)`, and powered principal intersections. In ideal form for `M = R`,
`TauCeti.mem_span_singleton_of_mul_mem_swap` says that `a` is a nonzerodivisor modulo `(b)`
(`TauCeti.isSMulRegular_quotient_span_singleton_sup_of_swap` is the version relative to an ideal),
`RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_mk_quotient_span_pow` that it is one modulo
every `(bⁿ)`, and `RingTheory.Sequence.IsWeaklyRegular.mem_span_singleton_pow_of_pow_mul_mem`
that `bⁿ` is a nonzerodivisor modulo every `(a)ᵏ`. If `M` is separated for the powers of `a`, then
`b` is regular on `M` itself (`RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_right`). The second
element of a weakly regular pair may be replaced by a divisor
(`RingTheory.Sequence.IsWeaklyRegular.of_dvd_right`).
Over a Noetherian local ring, a pair `a, b` extending `f` to a weakly regular sequence `f, a, b`
stays weakly regular modulo every power of `f`
(`RingTheory.Sequence.IsWeaklyRegular.isWeaklyRegular_quotSMulTop_pow`).

For a submodule `N ⊆ M` and `s ∈ M`, suppose that `r s ∈ N` for finitely many scalars `r` with no
common torsion in `M`. If a localization of `N` has a weakly regular pair in the radical of the
ideal `{r | r s ∈ N}`, then `s` lies in `N` after multiplication by a denominator of that
localization (`RingTheory.Sequence.IsWeaklyRegular.exists_smul_mem_range_of_mem_radical_map_colon`).
This is the algebraic step of Hartogs extension at a point of a scheme whose local ring contains a
regular pair.

This file also records `TauCeti.eq_zero_or_isSMulRegular_quotSMulTop_pow` (extending regularity
of `p` on `M ⧸ zⁿ M` to include the degenerate case `p = 0`) and
`LinearMap.comap_span_pow_pair_smul_top_le` (lifting `comap β ((a, t) • ⊤) ≤ (a, t) • ⊤` to
`comap β ((tⁿ, a) • ⊤) ≤ (tⁿ, a) • ⊤` under regularity of `t` on `M ⧸ a M`), which supply
`TauCeti.exists_adicBasis` in `TauCeti/RingTheory/AdicCompletion/TopologicalBasis.lean`.

## Provenance

`LinearMap.comap_span_pow_pair_smul_top_le` is adapted from `New.comap_span_pow_smul_le` in
`src/Lib/General/Algebra/AdicCompletion.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* The Stacks Project, [Regular sequences](https://stacks.math.columbia.edu/tag/0AUH).
-/

public section

universe u v

open RingTheory.Sequence Module Pointwise

section Pow

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- In a weakly regular pair the second element may be replaced by any of its divisors, for example
by another generator of the ideal which it generates. -/
theorem RingTheory.Sequence.IsWeaklyRegular.of_dvd_right {a b c : R}
    (h : IsWeaklyRegular M [a, b]) (hcb : c ∣ b) : IsWeaklyRegular M [a, c] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at h ⊢
  obtain ⟨d, rfl⟩ := hcb
  rw [mul_comm] at h
  exact ⟨h.1, IsSMulRegular.of_mul h.2⟩

/-- An element `b` is regular on `M ⧸ a M` exactly when `a c = b m` forces `m ∈ a M`. -/
theorem TauCeti.isSMulRegular_quotSMulTop_iff {a b : R} :
    IsSMulRegular (QuotSMulTop a M) b ↔
      ∀ m c : M, a • c = b • m → m ∈ a • (⊤ : Submodule R M) :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem _ b).trans <| forall_congr' fun m ↦ by
    simp [Submodule.mem_smul_pointwise_iff_exists (b • m)]

/-- If `a, b` is a weakly `M`-regular sequence, then `bʲ` is regular on `M ⧸ aⁿ M`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotSMulTop_pow {a b : R}
    (h : IsWeaklyRegular M [a, b]) (n j : ℕ) : IsSMulRegular (QuotSMulTop (a ^ n) M) (b ^ j) := by
  obtain ⟨ha, hb⟩ := (isWeaklyRegular_cons_iff M a [b]).1 h
  rw [isWeaklyRegular_singleton_iff] at hb
  refine isSMulRegular_iff_right_eq_zero_of_smul.2 fun q hq ↦ ?_
  induction q using Submodule.Quotient.induction_on with | H x => ?_
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
  rw [Submodule.Quotient.mk_eq_zero]
  -- Show by induction on `n` that `bʲ x ∈ aⁿ M` implies `x ∈ aⁿ M`.
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hq
    -- First `x ∈ a M`, since `b` is regular on `M ⧸ a M`.
    have hxa : x ∈ a • (⊤ : Submodule R M) := by
      refine (Submodule.Quotient.mk_eq_zero _).1 ((hb.pow j).right_eq_zero_of_smul ?_)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← hy, pow_succ',
        mul_smul]
      exact Submodule.smul_mem_pointwise_smul _ a ⊤ trivial
    obtain ⟨x', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hxa
    -- Then cancel `a`, which is `M`-regular, and apply the induction hypothesis.
    have hx' : b ^ j • x' = a ^ n • y := ha <| by
      simp only [smul_comm a (b ^ j), ← mul_smul, ← pow_succ', hy]
    obtain ⟨c, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
      (ih x' (hx' ▸ Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial))
    rw [smul_smul, ← pow_succ']
    exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial

/-- If `a, b` is a weakly `M`-regular sequence, then `aʲ` is regular on `M ⧸ bⁿ M`. Here `b` need
not be regular on `M`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotSMulTop_pow_swap {a b : R}
    (h : IsWeaklyRegular M [a, b]) (n j : ℕ) : IsSMulRegular (QuotSMulTop (b ^ n) M) (a ^ j) := by
  have ha : IsSMulRegular M (a ^ j) := ((isWeaklyRegular_cons_iff M a [b]).1 h).1.pow j
  refine TauCeti.isSMulRegular_quotSMulTop_iff.2 fun m c hc ↦ ?_
  -- From `bⁿ c = aʲ m`, first `c ∈ aʲ M`, since `bⁿ` is regular on `M ⧸ aʲ M`.
  obtain ⟨d, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
    (TauCeti.isSMulRegular_quotSMulTop_iff.1 (h.isSMulRegular_quotSMulTop_pow j n) c m hc.symm)
  -- Then cancel `aʲ`, which is `M`-regular, from `aʲ (bⁿ d) = aʲ m`.
  obtain rfl : b ^ n • d = m := ha <| by simp only [← hc, smul_comm (a ^ j)]
  exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial

/-- For a weakly regular pair `(a, b)` on `M`, the element `a` is regular on `M ⧸ bⁿ M` for
every `n`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotient_pow_smul_top {a b : R}
    (h : IsWeaklyRegular M [a, b]) (n : ℕ) :
    IsSMulRegular (M ⧸ (Ideal.span {b} ^ n • ⊤ : Submodule R M)) a := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  simpa only [pow_one] using h.isSMulRegular_quotSMulTop_pow_swap n 1

/-- For a weakly regular pair `(a, b)` on `M`, the element `b` is regular on `M ⧸ aⁿ M` for
every `n`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_quotient_pow_smul_top_left {a b : R}
    (h : IsWeaklyRegular M [a, b]) (n : ℕ) :
    IsSMulRegular (M ⧸ (Ideal.span {a} ^ n • ⊤ : Submodule R M)) b := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  simpa only [pow_one] using h.isSMulRegular_quotSMulTop_pow n 1

/-- If `(a, b)` is a weakly regular pair on a module `M` which is separated for the powers of `a`,
then `b` is regular on `M`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_right {a b : R}
    [IsHausdorff (Ideal.span {a}) M] (h : IsWeaklyRegular M [a, b]) : IsSMulRegular M b := by
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun m hm ↦ ?_
  refine IsHausdorff.haus (I := Ideal.span {a}) inferInstance m fun n ↦ ?_
  rw [SModEq.zero, ← Submodule.Quotient.mk_eq_zero]
  refine isSMulRegular_iff_right_eq_zero_of_smul.mp
    (h.isSMulRegular_quotient_pow_smul_top_left n) _ ?_
  rw [← Submodule.Quotient.mk_smul, hm, Submodule.Quotient.mk_zero]

/-- For a weakly regular pair `(a, b)` on `R`, the image of `a` is regular on `R ⧸ (bⁿ)` for
every `n`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isSMulRegular_mk_quotient_span_pow {a b : R}
    (h : IsWeaklyRegular R [a, b]) (n : ℕ) :
    IsSMulRegular (R ⧸ Ideal.span {b ^ n}) (Ideal.Quotient.mk (Ideal.span {b ^ n}) a) := by
  have := h.isSMulRegular_quotient_pow_smul_top n
  rw [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top] at this
  intro x y hxy
  exact this (by simpa [Algebra.smul_def] using hxy)

/-- For a weakly regular pair `(a, b)` on `R`, every power `bⁿ` is a nonzerodivisor modulo every
power of `(a)`: `bⁿ x ∈ (a)ᵏ` forces `x ∈ (a)ᵏ`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.mem_span_singleton_pow_of_pow_mul_mem {a b : R}
    (h : IsWeaklyRegular R [a, b]) (n k : ℕ) {x : R}
    (hx : b ^ n * x ∈ Ideal.span {a} ^ k) : x ∈ Ideal.span {a} ^ k := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx ⊢
  obtain ⟨c, hc⟩ := hx
  have := TauCeti.isSMulRegular_quotSMulTop_iff.mp (h.isSMulRegular_quotSMulTop_pow k n) x c
    (by simpa [smul_eq_mul, mul_comm] using hc)
  rwa [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top,
    Ideal.mem_span_singleton'] at this

/-- If `a` is regular in `R` and `b` is a nonzerodivisor modulo `a`, then `a` is a nonzerodivisor
modulo `b`: `a z ∈ (b)` forces `z ∈ (b)`. This is the swap of the weakly regular pair `(a, b)`
in ideal form; `b` need not be regular in `R`. -/
theorem TauCeti.mem_span_singleton_of_mul_mem_swap {a b : R} (ha : IsLeftRegular a)
    (hb : ∀ z, b * z ∈ Ideal.span {a} → z ∈ Ideal.span {a}) {z : R}
    (hz : a * z ∈ Ideal.span {b}) : z ∈ Ideal.span {b} := by
  have h : IsWeaklyRegular R [a, b] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    refine ⟨ha.isSMulRegular, (isSMulRegular_quotient_iff_mem_of_smul_mem _ b).mpr fun y hy ↦ ?_⟩
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top] at hy ⊢
    exact hb y hy
  have := h.isSMulRegular_quotient_pow_smul_top 1
  rw [pow_one, Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem] at this
  exact this z hz

/-- If `a` is regular modulo `I` and `b` is regular modulo `(a) + I`, then `a` is regular modulo
`(b) + I`: the swap of the weakly regular pair `(a, b)` on `R ⧸ I` in ideal form. -/
theorem TauCeti.isSMulRegular_quotient_span_singleton_sup_of_swap {I : Ideal R} {a b : R}
    (ha : IsSMulRegular (R ⧸ I) a) (hb : IsSMulRegular (R ⧸ (Ideal.span {a} ⊔ I)) b) :
    IsSMulRegular (R ⧸ (Ideal.span {b} ⊔ I)) a := by
  have hmem (r x : R) : Ideal.Quotient.mk I x ∈ Ideal.span {Ideal.Quotient.mk I r} ↔
      x ∈ Ideal.span {r} ⊔ I := by
    rw [← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Set.image_singleton]
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hb ⊢
  refine fun f hf ↦ (hmem b f).mp (TauCeti.mem_span_singleton_of_mul_mem_swap
    (a := Ideal.Quotient.mk I a) (fun x y hxy ↦ ha ?_) (Ideal.Quotient.mk_surjective.forall.mpr
      fun z hz ↦ (hmem a z).mpr (hb z ((hmem a _).mp ?_))) ?_)
  · simpa [Algebra.smul_def] using hxy
  · simpa using hz
  · simpa using (hmem b _).mpr hf

namespace RingTheory.Sequence.IsWeaklyRegular

/-- On a module with weakly regular pair `(a, b)`, the images of powers of `a` and `b`
intersect in the image of their product. Neither flatness nor regularity of `b` on `M` is needed. -/
theorem pow_smul_top_inf_pow_smul_top_eq_mul_smul_top
    {a b : R} (h : IsWeaklyRegular M [a, b]) (r s : ℕ) :
    a ^ r • (⊤ : Submodule R M) ⊓ b ^ s • ⊤ = (a ^ r * b ^ s) • ⊤ := by
  apply le_antisymm
  · simpa only [smul_smul, inf_comm, mul_comm] using
      smul_top_inf_eq_smul_of_isSMulRegular_on_quot (h.isSMulRegular_quotSMulTop_pow r s)
  · rw [mul_smul]
    apply le_inf
    · exact smul_mono_right _ le_top
    · rw [smul_comm]
      exact smul_mono_right _ le_top

/-- For a weakly regular pair in a commutative ring, the principal ideals generated by any
powers intersect in the ideal generated by their product. No domain assumption is needed. -/
theorem span_singleton_pow_inf_span_singleton_pow_eq_span_singleton_mul
    {a b : R} (h : IsWeaklyRegular R [a, b]) (r s : ℕ) :
    Ideal.span {a ^ r} ⊓ Ideal.span {b ^ s} = Ideal.span {a ^ r * b ^ s} := by
  simpa only [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top,
    Ideal.span_singleton_mul_span_singleton] using
      h.pow_smul_top_inf_pow_smul_top_eq_mul_smul_top r s

/-- Over a Noetherian local ring, if `f, a, b` in the maximal ideal is a weakly regular sequence
on a Noetherian module `M`, then `a, b` stays weakly regular on every `M ⧸ fⁿ⁺¹ M`. -/
theorem isWeaklyRegular_quotSMulTop_pow [IsLocalRing R] [IsNoetherian R M] {f a b : R}
    (h : IsWeaklyRegular M [f, a, b]) (hf : f ∈ IsLocalRing.maximalIdeal R)
    (ha : a ∈ IsLocalRing.maximalIdeal R) (hb : b ∈ IsLocalRing.maximalIdeal R) (n : ℕ) :
    IsWeaklyRegular (QuotSMulTop (f ^ (n + 1)) M) [a, b] := by
  have hmem {g : R} (hg : g ∈ IsLocalRing.maximalIdeal R) :
      ∀ r ∈ [g, a, b], r ∈ IsLocalRing.maximalIdeal R := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  -- In a local ring weakly regular sequences may be permuted: move `f` to the end, where it may
  -- be replaced by its power, and move the power back to the front.
  have h' := IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal h
    (List.perm_append_singleton f [a, b]).symm (hmem hf)
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h'
  have h'' : IsWeaklyRegular M ([a, b] ++ [f ^ (n + 1)]) := by
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
    exact ⟨h'.1, h'.2.pow _⟩
  exact ((isWeaklyRegular_cons_iff M _ _).mp
    (IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal h''
      (List.perm_append_singleton _ _) fun r hr ↦ hmem (Ideal.pow_mem_of_mem _ hf _ n.succ_pos) r
        ((List.perm_append_singleton _ _).subset hr))).2

end RingTheory.Sequence.IsWeaklyRegular

/-- If `p` is zero or regular on `M` and `z` is regular on `M ⧸ p M`, then `p` is zero or regular
on `M ⧸ z ^ n M`. -/
theorem TauCeti.eq_zero_or_isSMulRegular_quotSMulTop_pow {p z : R}
    (hp : p = 0 ∨ IsSMulRegular M p) (hz : IsSMulRegular (QuotSMulTop p M) z) (n : ℕ) :
    p = 0 ∨ IsSMulRegular (QuotSMulTop (z ^ n) M) p := by
  refine hp.imp_right fun hp_reg ↦ ?_
  have hreg : IsWeaklyRegular M [p, z] :=
    (isWeaklyRegular_cons_iff M p [z]).2 ⟨hp_reg, (isWeaklyRegular_singleton_iff _ z).2 hz⟩
  simpa only [pow_one] using hreg.isSMulRegular_quotSMulTop_pow_swap n 1

/-- If `β : F →ₗ[R] M` satisfies `comap β ((a, t) • ⊤) ≤ (a, t) • ⊤` and `t` is either zero or
regular on `M ⧸ a M`, then `comap β ((t ^ n, a) • ⊤) ≤ (t ^ n, a) • ⊤` for all `n`. -/
theorem LinearMap.comap_span_pow_pair_smul_top_le {F : Type*} [AddCommGroup F] [Module R F]
    (β : F →ₗ[R] M) {a : R} (t : R)
    (hone : Submodule.comap β (Ideal.span {a, t} • ⊤) ≤ Ideal.span {a, t} • ⊤)
    (hreg : t = 0 ∨ IsSMulRegular (QuotSMulTop a M) t) (n : ℕ) :
    Submodule.comap β (Ideal.span {t ^ n, a} • ⊤) ≤ Ideal.span {t ^ n, a} • ⊤ := by
  induction n with
  | zero =>
    intro x _
    rw [Ideal.mem_span_pair_smul_top_iff]
    exact ⟨x, 0, by simp⟩
  | succ n ih =>
    intro x hx
    rw [Submodule.mem_comap, Ideal.mem_span_pair_smul_top_iff] at hx
    obtain ⟨v, u, hx⟩ := hx
    have hx₁ : β x ∈ Ideal.span {a, t} • (⊤ : Submodule R M) := by
      rw [Ideal.mem_span_pair_smul_top_iff]
      exact ⟨u, t ^ n • v, by rw [← hx, pow_succ']; module⟩
    obtain ⟨u', c, rfl⟩ := Ideal.mem_span_pair_smul_top_iff.1 (hone hx₁)
    have hrel : a • (u - β u') = t • (β c - t ^ n • v) := by
      have hx' : t ^ (n + 1) • v + a • u = a • β u' + t • β c := by
        simpa only [map_add, map_smul] using hx
      rw [pow_succ'] at hx'
      linear_combination (norm := module) hx'
    rw [Ideal.mem_span_pair_smul_top_iff]
    rcases hreg with rfl | ht_reg
    · exact ⟨0, u', by simp⟩
    · obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 <|
        TauCeti.isSMulRegular_quotSMulTop_iff.1 ht_reg _ _ hrel
      have hc : β c ∈ Ideal.span {t ^ n, a} • (⊤ : Submodule R M) := by
        rw [Ideal.mem_span_pair_smul_top_iff]
        exact ⟨v, w, by rw [hw, add_sub_cancel]⟩
      obtain ⟨m, m', rfl⟩ := Ideal.mem_span_pair_smul_top_iff.1 (ih hc)
      exact ⟨m, u' + t • m', by module⟩

end Pow

section Extension

variable {R S N' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup N'] [Module R N'] [Module S N'] [IsScalarTower R S N']

/-- The scalars `t` such that the equations `t uₖ = vₖ x` have a common solution `x` form an ideal:
if all elements of an ideal `I` of `R` have this property, so do all elements of `I S`. -/
private theorem TauCeti.exists_forall_smul_eq_smul_of_mem_map {I : Ideal R} {ι : Type*}
    {u : ι → N'} {v : ι → S} (h : ∀ r ∈ I, ∃ x : N', ∀ k, r • u k = v k • x) {t : S}
    (ht : t ∈ I.map (algebraMap R S)) : ∃ x : N', ∀ k, t • u k = v k • x := by
  induction ht using Submodule.span_induction with
  | mem _ hr =>
    obtain ⟨r, hr, rfl⟩ := hr
    simpa only [algebraMap_smul] using h r hr
  | zero => exact ⟨0, fun k ↦ by rw [zero_smul, smul_zero]⟩
  | add t t' _ _ ht ht' =>
    obtain ⟨x, hx⟩ := ht
    obtain ⟨x', hx'⟩ := ht'
    exact ⟨x + x', fun k ↦ by rw [add_smul, smul_add, hx, hx']⟩
  | smul c t _ ht =>
    obtain ⟨x, hx⟩ := ht
    exact ⟨c • x, fun k ↦ by rw [smul_assoc, hx, smul_comm]⟩

/-- **Extension at a localization with a regular pair.** Let `f : N → M` be an injective map of
`R`-modules and `s ∈ M`, and let `I = {r | r s ∈ f(N)}`. Suppose that `I` contains a finite set `F`
such that no nonzero element of `M` is killed by `F`. Let `N'` be the localization of `N` at a
submonoid `W` of `R`, and let `S` be an `R`-algebra acting on `N'`, for instance the localization of
`R` at `W`. If the radical of `I S` contains a weakly regular pair `a, b` on `N'`, then
`w s ∈ f(N)` for some `w ∈ W`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.exists_smul_mem_range_of_mem_radical_map_colon
    {N M : Type*} [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
    (W : Submonoid R) (g : N →ₗ[R] N') [IsLocalizedModule W g]
    {f : N →ₗ[R] M} (hf : Function.Injective f) {s : M} (F : Finset R)
    (hF : ∀ r ∈ F, r • s ∈ LinearMap.range f) (hF' : ∀ t : M, (∀ r ∈ F, r • t = 0) → t = 0)
    {a b : S} (h : IsWeaklyRegular N' [a, b])
    (ha : a ∈ (((LinearMap.range f).colon {s}).map (algebraMap R S)).radical)
    (hb : b ∈ (((LinearMap.range f).colon {s}).map (algebraMap R S)).radical) :
    ∃ w ∈ W, w • s ∈ LinearMap.range f := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  -- There is `x : N'` which plays the role of `aⁿ s`: if `i s = f z`, then `aⁿ z = i x`.
  obtain ⟨x, hx⟩ := TauCeti.exists_forall_smul_eq_smul_of_mem_map
    (u := fun k : {k : R × N // f k.2 = k.1 • s} ↦ g k.val.2)
    (v := fun k ↦ algebraMap R S k.val.1) (fun r hr ↦ by
      obtain ⟨y, hy⟩ := Submodule.mem_colon_singleton.1 hr
      refine ⟨g y, fun ⟨⟨i, z⟩, hz⟩ ↦ ?_⟩
      rw [algebraMap_smul, ← map_smul, ← map_smul]
      exact congrArg g (hf (by rw [map_smul, map_smul, hz, hy, smul_comm]))) hn
  -- Hence `bᵐ x` is divisible by `aⁿ`, and so is `x`, since `bᵐ` is regular modulo `aⁿ`.
  obtain ⟨y, hy⟩ := TauCeti.exists_forall_smul_eq_smul_of_mem_map
    (u := fun _ : Unit ↦ x) (v := fun _ ↦ a ^ n) (fun r hr ↦ by
      obtain ⟨y, hy⟩ := Submodule.mem_colon_singleton.1 hr
      exact ⟨g y, fun _ ↦ by rw [hx ⟨(r, y), hy⟩, algebraMap_smul]⟩) hm
  obtain ⟨c, -, hc⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
    (TauCeti.isSMulRegular_quotSMulTop_iff.1 (h.isSMulRegular_quotSMulTop_pow n m) x y (hy ()).symm)
  -- So `c : N'` plays the role of `s`: if `i s = f z`, then `z = i c`. Write `w c = z`.
  have hc' (i : R) (z : N) (hz : f z = i • s) : g z = i • c :=
    ((isWeaklyRegular_cons_iff N' a [b]).1 h).1.pow n <|
      (hx ⟨(i, z), hz⟩).trans (by rw [algebraMap_smul, ← hc, smul_comm])
  obtain ⟨⟨z, w⟩, hz⟩ := IsLocalizedModule.surj W g c
  have key (r : R) : ∃ v : W, r ∈ F → v.val • r • (w.val • s - f z) = 0 := by
    by_cases hr : r ∈ F
    swap
    · exact ⟨1, fun h ↦ absurd h hr⟩
    obtain ⟨e, he⟩ := hF r hr
    obtain ⟨v, hv⟩ := (IsLocalizedModule.eq_iff_exists W g (x₁ := w.val • e) (x₂ := r • z)).1 <| by
      rw [map_smul, map_smul, hc' r e he, ← hz, Submonoid.smul_def, smul_comm]
    refine ⟨v, fun _ ↦ ?_⟩
    rw [smul_sub r, smul_comm r, ← he, ← map_smul, ← map_smul, smul_sub, ← map_smul, ← map_smul,
      sub_eq_zero]
    exact congrArg f hv
  choose v hv using key
  -- The product of these elements kills `w s - f z`.
  refine ⟨(∏ r ∈ F, v r : W) * w.val, mul_mem (SetLike.coe_mem _) w.property,
    ((∏ r ∈ F, v r : W) : R) • z, (sub_eq_zero.1 (hF' _ fun r hr ↦ ?_)).symm⟩
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem v hr
  rw [map_smul, mul_smul, ← smul_sub, smul_comm, hd, mul_comm (v r), Submonoid.coe_mul, mul_smul,
    hv r hr, smul_zero]

end Extension
