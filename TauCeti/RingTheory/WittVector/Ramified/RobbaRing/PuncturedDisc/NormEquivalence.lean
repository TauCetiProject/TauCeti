/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.Map
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Algebra.Order.Archimedean.Dilation
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Norms of solutions of a Frobenius equation over a punctured relative period disc

Let `B_(0,r]` be the ring of functions on the punctured relative period disc with exponents in
`(0, r]` (`TauCeti.RamifiedWittVector.PuncturedPeriodDiscRing`). It is a Fréchet ring: its topology
is defined by the norms on the annuli with exponents in `[s, t]`, for `0 < s ≤ t ≤ r`, and these
norms need not be equivalent. Let `ρ` and `φ` be the restriction and the Frobenius from
`B_(0,q r]` to `B_(0,r]`, and consider the vectors `y` over `B_(0,q r]` that satisfy a pair of
equations

```text
ρ(y) = M φ(y),    φ(y) = N ρ(y)
```

for two matrices `M` and `N` over `B_(0,r]`. This file shows that on these vectors the norms for all
annuli are equivalent, including the norms on circles. So a closed subgroup of such vectors is a
closed subgroup of a finite power of the Banach ring of functions on a single annulus.

The Frobenius identifies the norm of `y` on the circle with exponent `q u` with the norm of `φ(y)`
on the circle with exponent `u`. So, by the first equation, the norm of `y` on the circle with
exponent `u` is at most `‖M‖` times its norm on the circle with exponent `q u`, and by the second
equation the latter is at most `‖N‖` times the former. Here `‖M‖` and `‖N‖` are the norms of the
matrices on the circle with exponent `u`. The norm on an annulus is the maximum of the norms on its
boundary circles, which gives bounds, with a constant factor, for the exponents in between.

## Main results

* `TauCeti.RamifiedWittVector.norm_puncturedDiscToInterval_comp_mulVec_le`: the norm of a matrix
  times a vector on an annulus.
* `TauCeti.RamifiedWittVector.exists_forall_norm_puncturedDiscToInterval_le`: the norms for two
  annuli are equivalent on the solutions.
* `TauCeti.RamifiedWittVector.isClosed_setOf_puncturedDiscRestrict_comp_eq_mulVec`: the solutions of
  the first equation form a closed set.
* `Topology.IsClosedEmbedding.puncturedDiscToInterval_comp`: restriction to an annulus is a closed
  embedding on a closed subgroup of solutions.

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

private theorem comp_restrict {κ' : Type*} (h : r ≤ q * r) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (htr : t ≤ r) (y : κ' → D (q * r)) :
    puncturedDiscToInterval hs hst htr ∘ puncturedDiscRestrict hpow hπ hc h ∘ y =
      puncturedDiscToInterval hs hst (htr.trans h) ∘ y :=
  funext fun k ↦ by simp

/-- If `ρ(y) = M φ(y)`, then the norm of `y` on the annulus with exponents in `[s, t]` is at most
`‖M‖` times its norm on the annulus with exponents in `[q s, q t]`, where `‖M‖` is the norm of `M`
on the annulus with exponents in `[s, t]`. -/
private theorem norm_le_of_restrict_eq (h : r ≤ q * r) {M : Matrix κ κ (D r)} {y : κ → D (q * r)}
    (hy : puncturedDiscRestrict hpow hπ hc h ∘ y = M *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ y))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) :
    ‖puncturedDiscToInterval hs hst (htr.trans h) ∘ y‖ ≤
      ‖M.map (puncturedDiscToInterval hs hst htr)‖ *
        ‖puncturedDiscToInterval (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)
          (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)) ∘ y‖ := by
  rw [← comp_restrict h, hy, ← norm_puncturedDiscToInterval_comp_puncturedDiscFrobenius_comp]
  exact norm_puncturedDiscToInterval_comp_mulVec_le ..

/-- If `φ(y) = N ρ(y)`, then the norm of `y` on the annulus with exponents in `[q s, q t]` is at
most `‖N‖` times its norm on the annulus with exponents in `[s, t]`, where `‖N‖` is the norm of `N`
on the annulus with exponents in `[s, t]`. -/
private theorem norm_le_of_frobenius_eq (h : r ≤ q * r) {N : Matrix κ κ (D r)} {y : κ → D (q * r)}
    (hy : puncturedDiscFrobenius hpow hπ hc r ∘ y = N *ᵥ (puncturedDiscRestrict hpow hπ hc h ∘ y))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) :
    ‖puncturedDiscToInterval (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)
        (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)) ∘ y‖ ≤
      ‖N.map (puncturedDiscToInterval hs hst htr)‖ *
        ‖puncturedDiscToInterval hs hst (htr.trans h) ∘ y‖ := by
  rw [← norm_puncturedDiscToInterval_comp_puncturedDiscFrobenius_comp hs hst htr, hy,
    ← comp_restrict h hs hst htr]
  exact norm_puncturedDiscToInterval_comp_mulVec_le ..

/-- If the norms of `y` on the two boundary circles of an annulus are at most `C B` and `C' B`, then
its norm on the annulus is at most `max C C' * B`. -/
private theorem norm_le_max_mul {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) {y : κ → D r}
    {B C C' : ℝ} (hB : 0 ≤ B)
    (hC : ‖puncturedDiscToInterval hs le_rfl (hst.trans htr) ∘ y‖ ≤ C * B)
    (hC' : ‖puncturedDiscToInterval (hs.trans_le hst) le_rfl htr ∘ y‖ ≤ C' * B) :
    ‖puncturedDiscToInterval hs hst htr ∘ y‖ ≤ max C C' * B := by
  rw [norm_puncturedDiscToInterval_comp_eq_max, max_mul_of_nonneg _ _ hB]
  exact max_le_max hC hC'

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
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 Nat.card_pos
  let S : Set (κ → D (q * r)) := {y | puncturedDiscRestrict hpow hπ hc h ∘ y =
    M *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ y) ∧ puncturedDiscFrobenius hpow hπ hc r ∘ y =
      N *ᵥ (puncturedDiscRestrict hpow hπ hc h ∘ y)}
  -- `P u`: the norm on the circle with exponent `u` is at most a constant times the given one.
  let P (u : ℝ) : Prop := ∀ (hu : 0 < u) (hur : u ≤ q * r), ∃ C, ∀ y ∈ S,
    ‖puncturedDiscToInterval hu le_rfl hur ∘ y‖ ≤ C * ‖puncturedDiscToInterval hs hst htr ∘ y‖
  -- By the first equation, the norm on the circle `u / q` is at most `‖M‖` times the one on the
  -- circle `u`; by the second equation, the latter is at most `‖N‖` times the former.
  have hdiv (u : ℝ) (hu : u ∈ Ioc 0 (q * r)) : P (u / q) ↔ P u := by
    have hu' : 0 < u / q := div_pos hu.1 hq
    have hur' : u / q ≤ r := (div_le_iff₀' hq).2 hu.2
    nth_rw 2 [← mul_div_cancel₀ u hq.ne']
    refine ⟨fun hP _ _ ↦ ?_, fun hP _ _ ↦ ?_⟩
    · obtain ⟨C, hC⟩ := hP hu' (hur'.trans h)
      refine ⟨‖N.map (puncturedDiscToInterval hu' le_rfl hur')‖ * C, fun y hy ↦ ?_⟩
      rw [mul_assoc]
      exact (norm_le_of_frobenius_eq h hy.2 hu' le_rfl hur').trans
        (mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _))
    · obtain ⟨C, hC⟩ := hP (mul_pos hq hu') (mul_le_mul_of_nonneg_left hur' hq.le)
      refine ⟨‖M.map (puncturedDiscToInterval hu' le_rfl hur')‖ * C, fun y hy ↦ ?_⟩
      rw [mul_assoc]
      exact (norm_le_of_restrict_eq h hy.1 hu' le_rfl hur').trans
        (mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _))
  have hconn : (Ioc 0 (q * r) ∩ {u | P u}).OrdConnected := by
    refine ⟨fun u ⟨⟨hu, _⟩, hPu⟩ v ⟨⟨_, hv⟩, hPv⟩ w ⟨huw, hwv⟩ ↦
      ⟨⟨hu.trans_le huw, hwv.trans hv⟩, fun _ _ ↦ ?_⟩⟩
    obtain ⟨C, hC⟩ := hPu hu (huw.trans (hwv.trans hv))
    obtain ⟨C', hC'⟩ := hPv (hu.trans_le (huw.trans hwv)) hv
    exact ⟨max C C', fun y hy ↦
      (norm_puncturedDiscToInterval_comp_le hu (huw.trans hwv) hv huw le_rfl hwv y).trans
        (norm_le_max_mul _ _ _ (norm_nonneg _) (hC y hy) (hC' y hy))⟩
  have hPt : P t := fun _ _ ↦ ⟨1, fun y _ ↦ by
    rw [one_mul]
    exact norm_puncturedDiscToInterval_comp_le hs hst htr hst le_rfl le_rfl y⟩
  have hall := forall_mem_Ioc_of_div_iff (Nat.one_lt_cast.2 Finite.one_lt_card)
    ⟨hs.trans_le hst, htr⟩ hPt hdiv hconn
  obtain ⟨C, hC⟩ := hall _ ⟨hs', hst'.trans htr'⟩ hs' (hst'.trans htr')
  obtain ⟨C', hC'⟩ := hall _ ⟨hs'.trans_le hst', htr'⟩ (hs'.trans_le hst') htr'
  exact ⟨max C C', fun y h₁ h₂ ↦
    norm_le_max_mul _ _ _ (norm_nonneg _) (hC y ⟨h₁, h₂⟩) (hC' y ⟨h₁, h₂⟩)⟩

/-- The vectors `y` over `B_(0,q r]` that satisfy the equation `ρ(y) = M φ(y)` over `B_(0,r]`, for
the restriction `ρ` and the Frobenius `φ`, form a closed set. -/
theorem isClosed_setOf_puncturedDiscRestrict_comp_eq_mulVec (h : r ≤ q * r)
    (M : Matrix κ κ (D r)) :
    IsClosed {y : κ → D (q * r) | puncturedDiscRestrict hpow hπ hc h ∘ y =
      M *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ y)} :=
  isClosed_eq
    (continuous_pi fun k ↦ (continuous_puncturedDiscRestrict _).comp (continuous_apply k))
    (continuous_const.matrix_mulVec
      (continuous_pi fun k ↦ continuous_puncturedDiscFrobenius.comp (continuous_apply k)))

/-- **Closed groups of solutions of a Frobenius equation embed into the functions on one annulus.**
Let `ρ` and `φ` be the restriction and the Frobenius `B_(0,q r] → B_(0,r]`, and let `G` be a closed
subgroup of a finite power of `B_(0,q r]`, given by a closed embedding `g`. If `ρ(y) = M φ(y)` and
`φ(y) = N ρ(y)` for all `y` in `G`, for two matrices `M` and `N` over `B_(0,r]`, then restriction to
any annulus with exponents in `(0, q r]` is still a closed embedding of `G`. -/
theorem _root_.Topology.IsClosedEmbedding.puncturedDiscToInterval_comp {G : Type*} [AddCommGroup G]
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
