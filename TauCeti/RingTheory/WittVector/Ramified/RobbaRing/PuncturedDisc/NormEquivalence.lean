/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.Map
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Norms of solutions of a Frobenius equation over a punctured relative period disc

Let `B_(0,r]` be the ring of functions on the punctured relative period disc with exponents in
`(0, r]` (`TauCeti.RamifiedWittVector.PuncturedPeriodDiscRing`). It is a Fréchet ring: its topology
is defined by the norms on the annuli with exponents in `[s, t]`, for `0 < s ≤ t ≤ r`, and these
norms are not equivalent. Let `ρ` and `φ` be the restriction and the Frobenius from `B_(0,q r]` to
`B_(0,r]`, and consider the vectors `y` over `B_(0,q r]` that satisfy a pair of equations

```text
ρ(y) = M φ(y),    φ(y) = N ρ(y)
```

for two matrices `M` and `N` over `B_(0,r]`. This file shows that on these vectors the norms for all
annuli are equivalent, including the norms on circles. So a closed subgroup of such vectors is a
closed subgroup of a finite power of the Banach ring of functions on a single annulus.

The Frobenius identifies the norm of `y` on the circle with exponent `q u` with the norm of `φ(y)`
on the circle with exponent `u`. So the first equation bounds the norm on a circle by the norm on
the circle with `q` times its exponent, and the second equation bounds it the other way round. The
norm on an annulus is the maximum of the norms on its boundary circles, which gives the exponents in
between.

## Main results

* `TauCeti.RamifiedWittVector.norm_puncturedDiscToInterval_comp_mulVec_le`: the norm of a matrix
  times a vector on an annulus.
* `TauCeti.RamifiedWittVector.exists_forall_norm_puncturedDiscToInterval_le`: the norms for two
  annuli are equivalent on the solutions.
* `TauCeti.RamifiedWittVector.isClosedEmbedding_puncturedDiscToInterval_comp`: restriction to an
  annulus is a closed embedding on a closed subgroup of solutions.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 6.3.17.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Set Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1} {r : ℝ}

local notation "q" => Nat.card (ResidueField O)

/-- The ring of functions on the punctured disc. -/
local notation "D" => PuncturedPeriodDiscRing hpow hπ hc

private theorem q_pos : (0 : ℝ) < q := Nat.cast_pos.2 Nat.card_pos

private theorem one_lt_q : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card

/-- A property of the exponents `u ∈ (0, R]` that is invariant under `u ↦ u / Q` in both directions,
for `Q > 1`, and that passes to the exponents between two others, holds for all of them if it holds
for one. -/
private theorem forall_of_forall_div {Q R t : ℝ} (hQ : 1 < Q) (ht : 0 < t) (htR : t ≤ R)
    {P : ℝ → Prop} (hPt : P t) (down : ∀ u, 0 < u → u ≤ R → P u → P (u / Q))
    (up : ∀ u, 0 < u → u ≤ R → P (u / Q) → P u)
    (between : ∀ u v w, 0 < u → u ≤ w → w ≤ v → v ≤ R → P u → P v → P w) (u : ℝ) (hu : 0 < u)
    (huR : u ≤ R) : P u := by
  have hQ₀ : 0 < Q := one_pos.trans hQ
  have hn (n : ℕ) : 0 < Q ^ n := pow_pos hQ₀ n
  -- The exponents `t / Q ^ n` tend to zero, so the property holds for all exponents at most `t`.
  have hpow (n : ℕ) : P (t / Q ^ n) := by
    induction n with
    | zero => simpa using hPt
    | succ n ih =>
      rw [pow_succ, ← div_div]
      exact down _ (div_pos ht (hn n)) ((div_le_self ht.le (one_le_pow₀ hQ.le)).trans htR) ih
  have hsmall (u : ℝ) (hu : 0 < u) (hut : u ≤ t) : P u := by
    obtain ⟨n, h⟩ := exists_div_pow_lt t hQ hu
    exact between _ _ _ (div_pos ht (hn n)) h.le hut htR (hpow n) hPt
  -- A larger exponent `u` is reached from `u / Q ^ n ≤ t`.
  have hlarge (n : ℕ) : ∀ u, 0 < u → u ≤ R → u / Q ^ n ≤ t → P u := by
    induction n with
    | zero => exact fun u hu _ hut ↦ hsmall u hu (by simpa using hut)
    | succ n ih =>
      refine fun u hu huR hut ↦ up u hu huR (ih _ (div_pos hu hQ₀) ?_ ?_)
      · exact (div_le_self hu.le hQ.le).trans huR
      · rwa [div_div, ← pow_succ']
  obtain ⟨n, h⟩ := exists_div_pow_lt u hQ ht
  exact hlarge n u hu huR h.le

variable {κ : Type*} [Fintype κ]

/-- The norm of `M v` on an annulus is at most the product of the norms of `M` and `v`. -/
theorem norm_puncturedDiscToInterval_comp_mulVec_le {κ' : Type*} [Fintype κ'] {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r)
    (M : Matrix κ' κ (D r)) (v : κ → D r) :
    ‖puncturedDiscToInterval hs hst htr ∘ (M *ᵥ v)‖ ≤
      ‖M.map (puncturedDiscToInterval hs hst htr)‖ * ‖puncturedDiscToInterval hs hst htr ∘ v‖ := by
  have h : puncturedDiscToInterval hs hst htr ∘ (M *ᵥ v) =
      M.map (puncturedDiscToInterval hs hst htr) *ᵥ (puncturedDiscToInterval hs hst htr ∘ v) :=
    funext fun i ↦ RingHom.map_mulVec (puncturedDiscToInterval hs hst htr).toRingHom M v i
  rw [h]
  exact elementwise_norm_mulVec_le_of_isUltrametricDist _ _

private theorem norm_comp_eq_max {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r)
    (y : κ → D r) :
    ‖puncturedDiscToInterval hs hst htr ∘ y‖ =
      max ‖puncturedDiscToInterval hs le_rfl (hst.trans htr) ∘ y‖
        ‖puncturedDiscToInterval (hs.trans_le hst) le_rfl htr ∘ y‖ := by
  refine eq_of_forall_ge_iff fun C ↦ ?_
  rcases lt_or_ge C 0 with hC | hC
  · exact ⟨fun h ↦ absurd (h.trans_lt hC) (norm_nonneg _).not_gt,
      fun h ↦ absurd ((le_max_left _ _).trans_lt (h.trans_lt hC)) (norm_nonneg _).not_gt⟩
  · simp only [max_le_iff, pi_norm_le_iff_of_nonneg hC, Function.comp_apply,
      norm_puncturedDiscToInterval_eq_max hs hst htr, forall_and]

/-- The norm on a circle inside an annulus is at most the norms on the boundary circles. -/
private theorem norm_comp_le_max {u v w : ℝ} (hu : 0 < u) (huw : u ≤ w) (hwv : w ≤ v) (hvr : v ≤ r)
    (y : κ → D r) :
    ‖puncturedDiscToInterval (hu.trans_le huw) le_rfl (hwv.trans hvr) ∘ y‖ ≤
      max ‖puncturedDiscToInterval hu le_rfl (huw.trans (hwv.trans hvr)) ∘ y‖
        ‖puncturedDiscToInterval (hu.trans_le (huw.trans hwv)) le_rfl hvr ∘ y‖ := by
  rw [← norm_comp_eq_max hu (huw.trans hwv) hvr]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ le_trans ?_ (norm_le_pi_norm _ k)
  rw [Function.comp_apply, ← intervalRingRestrict_puncturedDiscToInterval hu (huw.trans hwv) hvr
    huw le_rfl hwv]
  exact norm_intervalRingRestrict_le ..

private theorem norm_comp_frobenius {u : ℝ} (hu : 0 < u) (hur : u ≤ r) (y : κ → D (q * r)) :
    ‖puncturedDiscToInterval hu le_rfl hur ∘ puncturedDiscFrobenius hpow hπ hc r ∘ y‖ =
      ‖puncturedDiscToInterval (mul_pos q_pos hu) le_rfl
        (mul_le_mul_of_nonneg_left hur q_pos.le) ∘ y‖ := by
  simp only [Pi.norm_def, Function.comp_apply, puncturedDiscToInterval_puncturedDiscFrobenius]
  exact congrArg _ (Finset.sup_congr rfl fun k _ ↦ NNReal.eq (norm_intervalRingFrobenius _))

/-- **The norms on all annuli are equivalent on the solutions of a Frobenius equation.** Let `ρ` and
`φ` be the restriction and the Frobenius `B_(0,q r] → B_(0,r]`. For given matrices `M` and `N` over
`B_(0,r]` and given annuli with exponents in `(0, q r]`, the norm on the second annulus is at most a
constant multiple of the norm on the first one, for all vectors `y` over `B_(0,q r]` that satisfy
`ρ(y) = M φ(y)` and `φ(y) = N ρ(y)`. The condition `r ≤ q r` is satisfied for `0 ≤ r`. -/
theorem exists_forall_norm_puncturedDiscToInterval_le (h : r ≤ q * r) (M N : Matrix κ κ (D r))
    {s t s' t' : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ q * r) (hs' : 0 < s') (hst' : s' ≤ t')
    (htr' : t' ≤ q * r) :
    ∃ C, ∀ y : κ → D (q * r),
      puncturedDiscRestrict hpow hπ hc h ∘ y =
        M *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ y) →
      puncturedDiscFrobenius hpow hπ hc r ∘ y =
        N *ᵥ (puncturedDiscRestrict hpow hπ hc h ∘ y) →
      ‖puncturedDiscToInterval hs' hst' htr' ∘ y‖ ≤
        C * ‖puncturedDiscToInterval hs hst htr ∘ y‖ := by
  have hq : (0 : ℝ) < q := q_pos
  let S : Set (κ → D (q * r)) := {y | puncturedDiscRestrict hpow hπ hc h ∘ y =
    M *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ y) ∧ puncturedDiscFrobenius hpow hπ hc r ∘ y =
      N *ᵥ (puncturedDiscRestrict hpow hπ hc h ∘ y)}
  -- `P u`: the norm on the circle with exponent `u` is bounded by the given one.
  let P (u : ℝ) : Prop := ∀ (hu : 0 < u) (hur : u ≤ q * r), ∃ C, ∀ y ∈ S,
    ‖puncturedDiscToInterval hu le_rfl hur ∘ y‖ ≤ C * ‖puncturedDiscToInterval hs hst htr ∘ y‖
  have hrestrict {u : ℝ} (hu : 0 < u) (hur : u ≤ r) (y : κ → D (q * r)) :
      puncturedDiscToInterval hu le_rfl hur ∘ puncturedDiscRestrict hpow hπ hc h ∘ y =
        puncturedDiscToInterval hu le_rfl (hur.trans h) ∘ y :=
    funext fun k ↦ by simp
  -- The first equation bounds the circle `u / q` by the circle `u`, the second one conversely.
  have down (u : ℝ) (_ : 0 < u) (hur : u ≤ q * r) (hP : P u) : P (u / q) := fun hu' _ ↦ by
    have hur' : u / q ≤ r := (div_le_iff₀' hq).2 hur
    rw [← mul_div_cancel₀ u hq.ne'] at hP
    obtain ⟨C, hC⟩ := hP (mul_pos hq hu') (mul_le_mul_of_nonneg_left hur' hq.le)
    refine ⟨‖M.map (puncturedDiscToInterval hu' le_rfl hur')‖ * C, fun y hy ↦ ?_⟩
    rw [← hrestrict hu' hur', hy.1, mul_assoc]
    refine (norm_puncturedDiscToInterval_comp_mulVec_le ..).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_comp_frobenius ..).trans_le (hC y hy)
  have up (u : ℝ) (hu : 0 < u) (hur : u ≤ q * r) (hP : P (u / q)) : P u := by
    have hu' : 0 < u / q := div_pos hu hq
    have hur' : u / q ≤ r := (div_le_iff₀' hq).2 hur
    obtain ⟨C, hC⟩ := hP hu' (hur'.trans h)
    rw [← mul_div_cancel₀ u hq.ne']
    refine fun _ _ ↦ ⟨‖N.map (puncturedDiscToInterval hu' le_rfl hur')‖ * C, fun y hy ↦ ?_⟩
    rw [← norm_comp_frobenius hu' hur', hy.2, mul_assoc]
    refine (norm_puncturedDiscToInterval_comp_mulVec_le ..).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [hrestrict]
    exact hC y hy
  have between (u v w : ℝ) (hu : 0 < u) (huw : u ≤ w) (hwv : w ≤ v) (hv : v ≤ q * r) (hPu : P u)
      (hPv : P v) : P w := fun _ _ ↦ by
    obtain ⟨C, hC⟩ := hPu hu (huw.trans (hwv.trans hv))
    obtain ⟨C', hC'⟩ := hPv (hu.trans_le (huw.trans hwv)) hv
    refine ⟨max C C', fun y hy ↦ (norm_comp_le_max hu huw hwv hv y).trans ?_⟩
    rw [max_mul_of_nonneg _ _ (norm_nonneg _)]
    exact max_le_max (hC y hy) (hC' y hy)
  have hPt : P t := fun _ _ ↦ ⟨1, fun y _ ↦ by
    rw [one_mul, norm_comp_eq_max hs hst htr]
    exact le_max_right _ _⟩
  have hall := forall_of_forall_div one_lt_q (hs.trans_le hst) htr hPt down up between
  obtain ⟨C, hC⟩ := hall _ hs' (hst'.trans htr') hs' (hst'.trans htr')
  obtain ⟨C', hC'⟩ := hall _ (hs'.trans_le hst') htr' (hs'.trans_le hst') htr'
  refine ⟨max C C', fun y h₁ h₂ ↦ ?_⟩
  rw [norm_comp_eq_max, max_mul_of_nonneg _ _ (norm_nonneg _)]
  exact max_le_max (hC y ⟨h₁, h₂⟩) (hC' y ⟨h₁, h₂⟩)

/-- **Closed groups of solutions of a Frobenius equation embed into the functions on one annulus.**
Let `ρ` and `φ` be the restriction and the Frobenius `B_(0,q r] → B_(0,r]`, and let `G` be a closed
subgroup of a finite power of `B_(0,q r]`, given by a closed embedding `g`. If `ρ(y) = M φ(y)` and
`φ(y) = N ρ(y)` for all `y` in `G`, for two matrices `M` and `N` over `B_(0,r]`, then restriction to
any annulus with exponents in `(0, q r]` is still a closed embedding of `G`. -/
theorem isClosedEmbedding_puncturedDiscToInterval_comp {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] {g : G →+ (κ → D (q * r))}
    (hg : IsClosedEmbedding g) (h : r ≤ q * r) {M N : Matrix κ κ (D r)}
    (hM : ∀ x, puncturedDiscRestrict hpow hπ hc h ∘ g x =
      M *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ g x))
    (hN : ∀ x, puncturedDiscFrobenius hpow hπ hc r ∘ g x =
      N *ᵥ (puncturedDiscRestrict hpow hπ hc h ∘ g x))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ q * r) :
    IsClosedEmbedding fun x ↦ puncturedDiscToInterval hs hst htr ∘ g x := by
  have hr : 0 < q * r := hs.trans_le (hst.trans htr)
  have : IsTopologicalAddGroup G := hg.isInducing.isTopologicalAddGroup g
  let ρ : G →+ (κ → IntervalRing hpow hπ hc hs (hs.trans_le hst)) :=
    ((puncturedDiscToInterval hs hst htr).toLinearMap.toAddMonoidHom.compLeft κ).comp g
  have hρg : ⇑ρ = fun x ↦ puncturedDiscToInterval hs hst htr ∘ g x := by
    ext
    simp [ρ]
  have hρ : Continuous ρ := hρg ▸ continuous_pi fun k ↦
    (continuous_puncturedDiscToInterval hs hst htr).comp ((continuous_apply k).comp hg.continuous)
  have hind : IsInducing ρ := by
    refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 (le_antisymm ?_ ?_)
    · simpa only [map_zero] using (hρ.tendsto 0).le_comap
    · rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero.1 hg.isInducing, ← tendsto_iff_comap,
        tendsto_pi_nhds]
      refine fun k ↦ (hasBasis_nhds_zero_puncturedPeriodDiscRing hr).tendsto_right_iff.2
        fun ⟨⟨u, hu, hur⟩, ε⟩ hε ↦ ?_
      obtain ⟨C, hC⟩ :=
        exists_forall_norm_puncturedDiscToInterval_le h M N hs hst htr hu hur le_rfl
      have h0 : Tendsto (fun x ↦ C * ‖ρ x‖) (comap ρ (𝓝 0)) (𝓝 0) := by
        simpa using (tendsto_comap (f := ρ) (x := 𝓝 0)).norm.const_mul C
      filter_upwards [h0.eventually_lt_const hε] with x hx
      rw [hρg] at hx
      exact (norm_le_pi_norm (puncturedDiscToInterval hu hur le_rfl ∘ g x) k).trans_lt
        ((hC _ (hM x) (hN x)).trans_lt hx)
  have hinj : Function.Injective ρ := fun x y hxy ↦ hg.injective <| funext fun k ↦
    puncturedDiscToInterval_injective hs hst htr (congrFun (by simpa only [hρg] using hxy) k)
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace G := (completeSpace_iff_isComplete_range
    (AddMonoidHom.isUniformInducing_of_isInducing hg.isInducing)).2 hg.isClosed_range.isComplete
  exact hρg ▸ (AddMonoidHom.isUniformEmbedding_of_isEmbedding ⟨hind, hinj⟩).isClosedEmbedding

end TauCeti.RamifiedWittVector
