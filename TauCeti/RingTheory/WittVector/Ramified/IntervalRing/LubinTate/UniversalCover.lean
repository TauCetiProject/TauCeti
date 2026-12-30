/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.UniversalCover
public import TauCeti.RingTheory.FormalGroup.LubinTate.RamifiedHondaLogarithm.Lift
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Eigenspace
public import TauCeti.Topology.Algebra.IsUniformGroup.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.Scaling
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The universal cover of a Lubin–Tate formal module and the eigenspace of the Frobenius

Let `O` be a local ring with finite residue field of cardinality `q` and maximal ideal generated
by a nonzerodivisor `π`. Let `A` be a perfect commutative `O`-algebra with `π = 0`, complete for a
power-multiplicative ring norm `f`, and let `A⁺ ⊆ A` be a subalgebra with
`{f < 1} ⊆ A⁺ ⊆ {f ≤ 1}`. For `0 < r ≤ s`, consider the series

```text
Θ(x) = ∑ᵢ πⁱ [x ^ (q⁻ⁱ)],    i ∈ ℤ,
```

of `TauCeti.RamifiedWittVector.teichmullerSeries`, as a function on an annulus. The map `Θ` need not
be additive for the addition of `A`. This file proves that it is `O`-linear for the module structure
on the points over `A⁺` of a formal `O`-module `ρ` whose series `[π]` is the Lubin–Tate series with
logarithm `ℓ = ∑ X ^ qⁿ / πⁿ` (`TauCeti.HasRamifiedHondaLog`). The Frobenius `φ` maps functions on
the annulus with exponents in `[r, q s]` to functions on the annulus with exponents in `[r, s]`. The
eigenspace considered here consists of the functions `b` on the larger annulus `[r, q s]` such that
`φ(b) = π b` after restriction of `b` to `[r, s]`. Since `Θ` is a bijection from `{f < 1}` to this
eigenspace (`TauCeti.RamifiedWittVector.bijOn_teichmullerSeries`), this gives `O`-linear
equivalences of the eigenspace with the points of `ρ` over `A⁺`, and with the points over `A⁺` of
the universal cover of `ρ`. The second is then deduced for every Lubin–Tate series, by the strict
isomorphism of the formal group laws, if `O` is a discrete valuation ring.

For a perfectoid Banach algebra `A`, Fargues and Scholze identify in this way the universal cover of
the Lubin–Tate formal group with the global sections of `O(1)` on the relative Fargues–Fontaine
curve. This file treats one annulus at a time, and it does not construct `O(1)`.

## Method

The terms of `Θ(x)` with `i ≤ 0` form the series `ℓ([x])`, and the others have norm at most
`c = ‖π‖`. The Teichmüller lift `x ↦ [x]` is a homomorphism of `O`-algebras on `A⁺` modulo elements
of norm at most `c`, and so `ℓ([x])`, and with it `Θ`, is `O`-linear up to an error of norm at most
`c` (`TauCeti.FormalModule.norm_ramifiedHondaLog_lift_add_sub_le`). Now `[π]` acts bijectively on
the points, by `x ↦ x ^ q`, and `Θ(x ^ q) = π Θ(x)`. So every error is `π` times another error,
hence divisible by all powers of `π` with a bounded quotient, and it vanishes.

## Main definitions

* `TauCeti.FormalModule.teichmullerSeriesPointHom`: the map `Θ`, as an `O`-linear map on the
  points of `ρ` over `A⁺`.
* `TauCeti.FormalModule.teichmullerSeriesPointEquiv`: the `O`-linear equivalence from the
  points of `ρ` over `A⁺` to the eigenspace for the eigenvalue `π`.
* `TauCeti.FormalModule.universalCoverEquivFrobeniusEigenspace`: the `O`-linear equivalence
  `(xₙ) ↦ Θ(x₀)` from the points over `A⁺` of the universal cover of `ρ` to this eigenspace.
* `TauCeti.IsLubinTateSeries.universalCoverEquivFrobeniusEigenspace`: the same for the formal module
  of an arbitrary Lubin–Tate series.

## Main results

* `IsPowMul.isLinearTopology_subalgebra`: the topology of `A⁺` is linear.
* `IsPowMul.norm_teichmullerSeries_sub_ramifiedHondaLog_le`: `Θ(a)` agrees with the logarithm
  `ℓ([a])` up to an error of norm at most `c`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.2.2, p. 60.
* P. Scholze and J. Weinstein, *Moduli of `p`-divisible groups*, Camb. J. Math. 1 (2013),
  Proposition 3.1.3 and Lemma 3.5.1.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Filter Topology

section LocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A] {F : FormalGroup O}
  (ρ : FormalModule O F)
  {F' : Type*} [FunLike F' A ℝ] [RingSeminormClass F' A ℝ] {f : F'} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
  (hr : 0 < r) (hs : 0 < s)

local notation "B" => IntervalRing hpow hπ hc hr hs
local notation "t" => teichmullerMonomial hpow hπ hc hr hs
local notation "u" => intervalRingUniformizer hpow hπ hc hr hs
local notation "Θ" => teichmullerSeries hpow hπ hc hr hs
local notation "q" => Nat.card (ResidueField O)

variable [PerfectRing A (Nat.card (ResidueField O))]

/-- The iterated `q`-th powers and `q`-th roots on `A`. -/
local notation "ψ" => powMulEquiv A q

/-- The terms of the logarithm of `[a]` are the terms of the Teichmüller series `Θ(a)` with
nonpositive exponent of `π`. -/
private theorem uniformizer_inv_pow_mul_teichmullerMonomial_pow (a : A) (n : ℕ) :
    (((u)⁻¹ ^ n : Bˣ) : B) * t 0 a ^ q ^ n = t (-(n : ℤ)) ((ψ ^ (n : ℤ)) a) := by
  simp [← powMulEquiv_pow, powMulEquiv_apply, teichmullerMonomial_def]

/-- The terms of the Teichmüller series `Θ(a)` with nonpositive exponent of `π` are those of the
logarithm of `[a]`, and the others have norm at most `c` if `f a < 1`. If `f a ≥ 1`, then neither
series converges, and both sums are zero by convention. -/
theorem _root_.IsPowMul.norm_teichmullerSeries_sub_ramifiedHondaLog_le (a : A) :
    ‖Θ a - (u).ramifiedHondaLog q (t 0 a)‖ ≤ c := by
  have hlog : (u).ramifiedHondaLog q (t 0 a) = ∑' n : ℕ, t (-(n : ℤ)) ((ψ ^ (n : ℤ)) a) := by
    rw [Units.ramifiedHondaLog_def]
    exact tsum_congr (uniformizer_inv_pow_mul_teichmullerMonomial_pow hpow hπ hc hr hs a)
  rcases le_or_gt 1 (f a) with ha | ha
  · -- The terms with exponents `-n` have norm at least one.
    have hnot : ¬ Summable fun n : ℕ ↦ t (-(n : ℤ)) ((ψ ^ (n : ℤ)) a) := fun h ↦ by
      obtain ⟨n, hn⟩ := (h.tendsto_atTop_zero.norm.eventually_lt_const
        (by simp : ‖(0 : B)‖ < 1)).exists
      have h₁ := norm_teichmullerMonomial_zpow_powMulEquiv (hpow := hpow) (hπ := hπ) (hc := hc)
        (hr := hr) (hs := hs) (-(n : ℤ)) a
      rw [neg_neg] at h₁
      rw [h₁, zpow_neg, zpow_natCast] at hn
      refine hn.not_ge (one_le_mul_of_one_le_of_one_le
        ((one_le_inv₀ (pow_pos hc.1 n)).2 (pow_le_one₀ hc.1.le hc.2.le)) (le_max_of_le_left ?_))
      exact Real.one_le_rpow ha (by positivity)
    rw [hlog, tsum_eq_zero_of_not_summable hnot, teichmullerSeries_eq_zero_of_one_le ha, sub_zero,
      norm_zero]
    exact hc.1.le
  have hsum := (Equiv.neg ℤ).summable_iff.2 (hpow.summable_teichmullerSeries hπ hc hr hs ha)
  have hsplit : Θ a = ∑' n : ℕ, t (-(n : ℤ)) ((ψ ^ (n : ℤ)) a) +
      ∑' n : ℕ, t ((n : ℤ) + 1) ((ψ ^ (-((n : ℤ) + 1))) a) := by
    rw [teichmullerSeries_def, ← (Equiv.neg ℤ).tsum_eq]
    refine (tsum_of_nat_of_neg_add_one (hsum.comp_injective Nat.cast_injective)
      (hsum.comp_injective fun m n h ↦ by simpa using h)).trans ?_
    simp only [Function.comp_apply, Equiv.neg_apply, neg_neg]
  rw [hsplit, hlog, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hc.1.le fun n ↦ ?_
  rw [norm_teichmullerMonomial_zpow_powMulEquiv]
  have hle : c ^ ((n : ℤ) + 1) ≤ c := by
    rw [← Nat.cast_succ, zpow_natCast]
    exact pow_le_of_le_one hc.1.le hc.2.le n.succ_ne_zero
  refine (mul_le_of_le_one_right (zpow_nonneg hc.1.le _) (max_le ?_ ?_)).trans hle
  · exact Real.rpow_le_one (apply_nonneg f a) ha.le (by positivity)
  · exact Real.rpow_le_one (apply_nonneg f a) ha.le (by positivity)

/-! ### Linearity for the formal module law -/

section Points

variable {hpow hπ hc hr hs}
  (hlog : HasRamifiedHondaLog π (Nat.card (ResidueField O)) (ρ.act π).toPowerSeries)
  {A' : Subalgebra O A} (hA' : ∀ a ∈ A', f a ≤ 1) (hA'' : ∀ a, f a < 1 → a ∈ A')
  [UniformSpace A] [T2Space A] [IsUniformAddGroup A'] [CompleteSpace A']
  (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε})

omit [IsLocalRing O] [Finite (ResidueField O)] [PerfectRing A (Nat.card (ResidueField O))]
  [T2Space A] [IsUniformAddGroup A'] [CompleteSpace A'] in
include hpow hf in
/-- The topologically nilpotent elements of `A⁺` are those with `f < 1`. -/
private theorem isTopologicallyNilpotent_iff_apply_lt_one {a : A'} :
    IsTopologicallyNilpotent a ↔ f (a : A) < 1 :=
  (Topology.IsInducing.isTopologicallyNilpotent_map_iff (φ := A'.val)
    Topology.IsInducing.subtypeVal).symm.trans (hpow.isTopologicallyNilpotent_iff_apply_lt_one hf)

omit [Fact (π ∈ nonZeroDivisors O)] [PerfectRing A (Nat.card (ResidueField O))] [T2Space A]
  [IsUniformAddGroup A'] [CompleteSpace A'] in
variable (hpow hπ) in
include hpow hπ hA' hf in
/-- The topology of `A⁺` is linear: the sets `{f < ε}` are ideals of `A⁺`. -/
theorem _root_.IsPowMul.isLinearTopology_subalgebra : IsLinearTopology A' A' :=
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out)
    hπ).isLinearTopology_of_forall_mem_apply_le_one hf hA'

include hlog hA' hf in
/-- `Θ` is compatible with the addition and the scalar multiplication of points up to an error of
norm at most `c`. -/
private theorem norm_teichmullerSeries_sub_le [IsTopologicalRing A'] [IsLinearTopology A' A'] :
    (∀ x y : F.TopNilpotentPoint A',
      ‖Θ ((x + y).val : A) - (Θ (x.val : A) + Θ (y.val : A))‖ ≤ c) ∧
    ∀ (a : O) (x : F.TopNilpotentPoint A'),
      ‖Θ (((ρ.act a).toTopNilpotentPointHom A' x).val : A) - algebraMap O B a * Θ (x.val : A)‖ ≤
        c := by
  have hϖ := (coe_intervalRingUniformizer hpow hπ hc hr hs).symm
  have hu (b : B) : ‖(u : B) * b‖ = c * ‖b‖ := by
    rw [← hϖ, norm_algebraMap_self_mul_intervalRing]
  have hpowB := isPowMul_norm_intervalRing hpow hπ hc hr hs
  have hle := hpow.norm_teichmullerLift_le_one hπ hc hr hs hA'
  have hadd := hpow.norm_teichmullerLift_add_sub_le hπ hc hr hs hA'
  have halg := hpow.norm_teichmullerLift_algebraMap_sub_le hπ hc hr hs hA'
  have hf₀ : Tendsto f (𝓝 0) (𝓝 0) := tendsto_order.2
    ⟨fun ε hε ↦ .of_forall fun a ↦ hε.trans_le (apply_nonneg f a), fun ε hε ↦ hf.mem_of_mem hε⟩
  have hcont := hpow.eventually_norm_teichmullerLift_le hπ hc hr hs hA' hf₀
  have hΘ (z : F.TopNilpotentPoint A') := hpow.norm_teichmullerSeries_sub_ramifiedHondaLog_le
    hπ hc hr hs (z.val : A)
  have hmax {b₁ b₂ : B} (h₁ : ‖b₁‖ ≤ c) (h₂ : ‖b₂‖ ≤ c) : ‖b₁ + b₂‖ ≤ c :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁ h₂)
  have hmax' {b₁ b₂ : B} (h₁ : ‖b₁‖ ≤ c) (h₂ : ‖b₂‖ ≤ c) : ‖b₁ - b₂‖ ≤ c :=
    (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le h₁ h₂)
  refine ⟨fun x y ↦ ?_, fun a x ↦ ?_⟩
  · have h := ρ.norm_ramifiedHondaLog_lift_add_sub_le hc hu hϖ Finite.one_lt_card hlog
      hle hadd halg hpowB hcont x y
    convert hmax' (hmax (hΘ (x + y)) h) (hmax (hΘ x) (hΘ y)) using 2
    simp only [IsPowMul.teichmullerLift_eq_teichmullerMonomial]
    ring
  · have h := ρ.norm_ramifiedHondaLog_lift_smul_sub_le hc hu hϖ Finite.one_lt_card hlog
      hle hadd halg hpowB hcont a x
    have ha := norm_mul_le_of_norm_le_one_left (norm_algebraMap_intervalRing_le_one (c := c)
      (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr) (hs := hs) a)
    convert hmax' (hmax (hΘ ((ρ.act a).toTopNilpotentPointHom A' x)) h)
      ((ha _).trans (hΘ x)) using 2
    simp only [IsPowMul.teichmullerLift_eq_teichmullerMonomial]
    ring

omit [Fact (π ∈ nonZeroDivisors O)] in
include hpow hπ hA'' hf in
/-- The uniformizer acts bijectively on the points over `A⁺`. The elements of `A⁺` need not have
`q`-th roots in `A⁺`, but those with `f < 1` do. -/
private theorem bijective_toTopNilpotentPointHom_act_self [IsTopologicalRing A']
    [IsLinearTopology A' A'] (hg : IsLubinTateSeries π q (ρ.act π).toPowerSeries) :
    Function.Bijective ((ρ.act π).toTopNilpotentPointHom A') :=
  hg.bijective_toTopNilpotentPointHom_subalgebra
    (maximalIdeal_le_ker_algebraMap_subalgebra (le_of_eq Fact.out) hπ A')
    (powMulEquiv A q).bijective fun a ha ↦ hA'' a <| by
      rwa [hpow.isTopologicallyNilpotent_iff_apply_lt_one hf, hpow a Nat.card_pos,
        pow_lt_one_iff_of_nonneg (apply_nonneg f a) Nat.card_pos.ne'] at ha

omit [PerfectRing A (Nat.card (ResidueField O))] [CommRing A] [Algebra O A] in
include hlog in
private theorem isLubinTateSeries_act_self :
    IsLubinTateSeries π q (ρ.act π).toPowerSeries :=
  have hmax : maximalIdeal O = Ideal.span {π} := Fact.out
  hlog.isLubinTateSeries (dvd_natCard_residueField hmax.le) Fact.out Finite.one_lt_card
    (hmax ▸ Ideal.mem_span_singleton_self π)

variable (hpow hπ hc hr hs) in
/-- **`Θ` is linear for the formal module law.** The `O`-linear map
`x ↦ Θ(x) = ∑ᵢ πⁱ [x ^ (q⁻ⁱ)]` from the points over `A⁺` of a formal `O`-module `ρ` to the interval
ring. Here `[π]` is the Lubin–Tate series with logarithm `∑ X ^ qⁿ / πⁿ`, and
`{f < 1} ⊆ A⁺ ⊆ {f ≤ 1}`. -/
noncomputable def _root_.TauCeti.FormalModule.teichmullerSeriesPointHom :
    haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
    haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    F.TopNilpotentPoint A' →ₗ[O] B :=
  haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
  haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule A'
  have hg := isLubinTateSeries_act_self ρ hlog
  have hker := maximalIdeal_le_ker_algebraMap_subalgebra (le_of_eq Fact.out) hπ A'
  have hu (b : B) := norm_algebraMap_self_mul_intervalRing hpow hπ hc hr hs b
  have hΘ (x : F.TopNilpotentPoint A') :
      Θ (((ρ.act π).toTopNilpotentPointHom A' x).val : A) = algebraMap O B π * Θ (x.val : A) := by
    rw [FormalGroupHom.val_toTopNilpotentPointHom_of_map_eq_X_pow _ (hg.map_eq_X_pow hker),
      SubmonoidClass.coe_pow, teichmullerSeries_pow_natCard_residueField]
  have hsurj := (bijective_toTopNilpotentPointHom_act_self (hpow := hpow) (hπ := hπ) ρ hA'' hf hg).2
  { toFun x := Θ (x.val : A)
    map_add' x y := by
      rw [← sub_eq_zero]
      refine NormedRing.eq_zero_of_forall_exists_eq_mul hc.2 hu
        (X := F.TopNilpotentPoint A' × F.TopNilpotentPoint A')
        (d := fun z ↦ Θ ((z.1 + z.2).val : A) - (Θ (z.1.val : A) + Θ (z.2.val : A)))
        (fun z ↦ (norm_teichmullerSeries_sub_le ρ hlog hA' hf).1 z.1 z.2) (fun z ↦ ?_) (x, y)
      obtain ⟨x', hx'⟩ := hsurj z.1
      obtain ⟨y', hy'⟩ := hsurj z.2
      refine ⟨(x', y'), ?_⟩
      rw [← hx', ← hy', ← map_add, hΘ, hΘ, hΘ]
      ring
    map_smul' a x := by
      rw [← sub_eq_zero, RingHom.id_apply, Algebra.smul_def]
      refine NormedRing.eq_zero_of_forall_exists_eq_mul hc.2 hu
        (d := fun z : F.TopNilpotentPoint A' ↦
          Θ ((a • z).val : A) - algebraMap O B a * Θ (z.val : A))
        (fun z ↦ by
          rw [ρ.smul_topNilpotentPoint]
          exact (norm_teichmullerSeries_sub_le ρ hlog hA' hf).2 a z) (fun z ↦ ?_) x
      obtain ⟨x', hx'⟩ := hsurj z
      refine ⟨x', ?_⟩
      rw [← hx', ← ρ.smul_topNilpotentPoint, smul_comm, ρ.smul_topNilpotentPoint π, hΘ,
        ρ.smul_topNilpotentPoint π, hΘ]
      ring }

@[simp]
theorem _root_.TauCeti.FormalModule.teichmullerSeriesPointHom_apply (x : F.TopNilpotentPoint A') :
    ρ.teichmullerSeriesPointHom hpow hπ hc hr hs hlog hA' hA'' hf x = Θ (x.val : A) :=
  (rfl)

end Points

section Equiv

/-! ### The equivalences with the eigenspace -/

variable (hlog : HasRamifiedHondaLog π (Nat.card (ResidueField O)) (ρ.act π).toPowerSeries)
  {A' : Subalgebra O A} (hA' : ∀ a ∈ A', f a ≤ 1) (hA'' : ∀ a, f a < 1 → a ∈ A')
  [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] (hrs : r ≤ s)
  (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε})

local notation "hqs" =>
  (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (hr.trans_le hrs) : 0 < (q : ℝ) * s)

/-- The map `Θ` as an `O`-linear map from the points over `A⁺` to the eigenspace. -/
private noncomputable def teichmullerSeriesPointLinearMap [IsUniformAddGroup A']
    [CompleteSpace A'] [IsTopologicalRing A'] [IsLinearTopology A' A'] :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    F.TopNilpotentPoint A' →ₗ[O] frobeniusEigenspace hpow hπ hc hr hrs π :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule A'
  (ρ.teichmullerSeriesPointHom hpow hπ hc hr hqs hlog hA' hA'' hf).codRestrict _ fun x ↦ by
    rw [FormalModule.teichmullerSeriesPointHom_apply]
    exact teichmullerSeries_mem_frobeniusEigenspace _

omit [IsUniformAddGroup A] [CompleteSpace A] in
private theorem coe_teichmullerSeriesPointLinearMap [IsUniformAddGroup A'] [CompleteSpace A']
    [IsTopologicalRing A'] [IsLinearTopology A' A'] (x : F.TopNilpotentPoint A') :
    (teichmullerSeriesPointLinearMap ρ hpow hπ hc hr hlog hA' hA'' hrs hf x :
      IntervalRing hpow hπ hc hr hqs) = teichmullerSeries hpow hπ hc hr hqs (x.val : A) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule A'
  rw [teichmullerSeriesPointLinearMap, LinearMap.codRestrict_apply,
    FormalModule.teichmullerSeriesPointHom_apply]

private theorem bijective_teichmullerSeriesPointLinearMap [IsUniformAddGroup A']
    [CompleteSpace A'] [IsTopologicalRing A'] [IsLinearTopology A' A'] : Function.Bijective
      (teichmullerSeriesPointLinearMap ρ hpow hπ hc hr hlog hA' hA'' hrs hf) := by
  have hbij := bijOn_teichmullerSeries (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
    (hrs := hrs) hf
  have hlt (x : F.TopNilpotentPoint A') : f (x.val : A) < 1 :=
    (isTopologicallyNilpotent_iff_apply_lt_one (hpow := hpow) hf).1 x.hasEval
  refine ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
  · rw [Subtype.ext_iff, coe_teichmullerSeriesPointLinearMap,
      coe_teichmullerSeriesPointLinearMap] at hxy
    exact FormalGroup.TopNilpotentPoint.ext <| Subtype.ext <| hbij.injOn (hlt x) (hlt y) hxy
  · obtain ⟨a, ha, hab⟩ := hbij.surjOn b.property
    refine ⟨⟨⟨a, hA'' a ha⟩, (isTopologicallyNilpotent_iff_apply_lt_one (hpow := hpow) hf).2 ha⟩,
      Subtype.ext ?_⟩
    rw [coe_teichmullerSeriesPointLinearMap, hab]

/-- **Points of the formal module and the eigenspace of the Frobenius.** The `O`-linear equivalence
`x ↦ Θ(x) = ∑ᵢ πⁱ [x ^ (q⁻ⁱ)]` from the points over `A⁺` of a formal `O`-module `ρ` to the functions
`b` on the annulus with exponents in `[r, q s]` such that `φ(b) = π b` on the annulus with exponents
in `[r, s]`, for `0 < r ≤ s`. Here `[π]` is the Lubin–Tate series with logarithm `∑ X ^ qⁿ / πⁿ`,
and `{f < 1} ⊆ A⁺ ⊆ {f ≤ 1}`. -/
noncomputable def _root_.TauCeti.FormalModule.teichmullerSeriesPointEquiv :
    haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
    haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
      mem_of_superset (hf.mem_of_mem one_pos) hA''
    haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
    haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    F.TopNilpotentPoint A' ≃ₗ[O] frobeniusEigenspace hpow hπ hc hr hrs π :=
  haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
  haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
    mem_of_superset (hf.mem_of_mem one_pos) hA''
  haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
  haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule A'
  .ofBijective _
    (bijective_teichmullerSeriesPointLinearMap ρ hpow hπ hc hr hlog hA' hA'' hrs hf)

@[simp]
theorem _root_.TauCeti.FormalModule.coe_teichmullerSeriesPointEquiv (x : F.TopNilpotentPoint A') :
    haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
    haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
      mem_of_superset (hf.mem_of_mem one_pos) hA''
    haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
    haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    (ρ.teichmullerSeriesPointEquiv hpow hπ hc hr hlog hA' hA'' hrs hf x :
      IntervalRing hpow hπ hc hr hqs) = teichmullerSeries hpow hπ hc hr hqs (x.val : A) := by
  have : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
  have : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
    mem_of_superset (hf.mem_of_mem one_pos) hA''
  have : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
  have : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule A'
  rw [FormalModule.teichmullerSeriesPointEquiv, LinearEquiv.ofBijective_apply,
    coe_teichmullerSeriesPointLinearMap]

/-- The point corresponding to an eigenvector `b` is the solution `x` of `Θ(x) = b`. -/
@[simp]
theorem _root_.TauCeti.FormalModule.teichmullerSeries_teichmullerSeriesPointEquiv_symm
    (b : frobeniusEigenspace hpow hπ hc hr hrs π) :
    haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
    haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
      mem_of_superset (hf.mem_of_mem one_pos) hA''
    haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
    haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    teichmullerSeries hpow hπ hc hr hqs
      (((ρ.teichmullerSeriesPointEquiv hpow hπ hc hr hlog hA' hA'' hrs hf).symm b).val : A) =
        b := by
  have : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
  have : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
    mem_of_superset (hf.mem_of_mem one_pos) hA''
  have : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
  have : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule A'
  rw [← ρ.coe_teichmullerSeriesPointEquiv hpow hπ hc hr hlog hA' hA'' hrs hf,
    LinearEquiv.apply_symm_apply]

/-- **The universal cover and the eigenspace of the Frobenius.** Let `ρ` be a formal
`O`-module whose series `[π]` is the Lubin–Tate series with logarithm `∑ X ^ qⁿ / πⁿ`. Then
`(xₙ) ↦ Θ(x₀) = ∑ᵢ πⁱ [x₀ ^ (q⁻ⁱ)]` is an `O`-linear equivalence from the points of the universal
cover of `ρ` over `A⁺` to the functions `b` on the annulus with exponents in `[r, q s]` such that
`φ(b) = π b` on the annulus with exponents in `[r, s]`, for `0 < r ≤ s`. -/
noncomputable def _root_.TauCeti.FormalModule.universalCoverEquivFrobeniusEigenspace :
    haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
    haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
      mem_of_superset (hf.mem_of_mem one_pos) hA''
    haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
    haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    ρ.universalCover π A' ≃ₗ[O] frobeniusEigenspace hpow hπ hc hr hrs π :=
  haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
  haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
    mem_of_superset (hf.mem_of_mem one_pos) hA''
  haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
  haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule A'
  (LinearEquiv.ofBijective (ρ.universalCoverProj π A' 0).toLinearMap <|
    ρ.universalCoverProj_zero_bijective <| bijective_toTopNilpotentPointHom_act_self (hpow := hpow)
      (hπ := hπ) ρ hA'' hf (isLubinTateSeries_act_self ρ hlog)).trans
    (ρ.teichmullerSeriesPointEquiv hpow hπ hc hr hlog hA' hA'' hrs hf)

@[simp]
theorem _root_.TauCeti.FormalModule.coe_universalCoverEquivFrobeniusEigenspace :
    haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
    haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
      mem_of_superset (hf.mem_of_mem one_pos) hA''
    haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
    haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
    ∀ x : ρ.universalCover π A',
      (ρ.universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hlog hA' hA'' hrs hf x :
        IntervalRing hpow hπ hc hr hqs) = teichmullerSeries hpow hπ hc hr hqs
          (((x : ℕ → F.TopNilpotentPoint A') 0).val : A) := by
  have : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
  have : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
    mem_of_superset (hf.mem_of_mem one_pos) hA''
  have : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
  have : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule A'
  intro x
  rw [FormalModule.universalCoverEquivFrobeniusEigenspace, LinearEquiv.trans_apply,
    FormalModule.coe_teichmullerSeriesPointEquiv, LinearEquiv.ofBijective_apply,
    ContinuousLinearMap.coe_coe, FormalModule.universalCoverProj_apply]

/-- The point `(xₙ)` of the universal cover corresponding to an eigenvector `b` satisfies
`Θ(x₀) = b`. -/
@[simp]
theorem _root_.TauCeti.FormalModule.teichmullerSeries_universalCoverEquivFrobeniusEigenspace_symm
    (b : frobeniusEigenspace hpow hπ hc hr hrs π) :
    haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
    haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
      mem_of_superset (hf.mem_of_mem one_pos) hA''
    haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
    haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    teichmullerSeries hpow hπ hc hr hqs
      ((((ρ.universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hlog hA' hA'' hrs hf).symm b :
        ℕ → F.TopNilpotentPoint A') 0).val : A) = b := by
  have : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
  have : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
    mem_of_superset (hf.mem_of_mem one_pos) hA''
  have : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
  have : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule A'
  rw [← ρ.coe_universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hlog hA' hA'' hrs hf,
    LinearEquiv.apply_symm_apply]

end Equiv

end LocalRing

/-! ### An arbitrary Lubin–Tate series -/

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  [PerfectRing A (Nat.card (ResidueField O))] {g : PowerSeries O}
  (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)
  {F' : Type*} [FunLike F' A ℝ] [RingSeminormClass F' A ℝ] {f : F'} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r)
  {A' : Subalgebra O A} (hA' : ∀ a ∈ A', f a ≤ 1) (hA'' : ∀ a, f a < 1 → a ∈ A')
  [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] (hrs : r ≤ s)
  (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε})

local notation "q" => Nat.card (ResidueField O)
local notation "hqs" =>
  (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (hr.trans_le hrs) : 0 < (q : ℝ) * s)
local notation "hirr" =>
  Iff.mpr (IsDiscreteValuationRing.irreducible_iff_uniformizer π) Fact.out
local notation "hg₀" => isLubinTateSeries_ramifiedHondaSeries (O := O) (π := π)
  (dvd_natCard_residueField (le_of_eq Fact.out)) Fact.out Finite.one_lt_card
  (Iff.mp (Ideal.span_singleton_le_iff_mem _) (ge_of_eq Fact.out))

/-- For every Lubin–Tate series `g` for `π`, the points over `A⁺` of the universal cover of its
formal module are the functions `b` on the annulus with exponents in `[r, q s]` such that
`φ(b) = π b` on the annulus with exponents in `[r, s]`, as `O`-modules, for `0 < r ≤ s`. The
equivalence passes from `g` to the Lubin–Tate series with logarithm `∑ X ^ qⁿ / πⁿ`
(`TauCeti.ramifiedHondaSeries`), along the strict isomorphism of their formal group laws. -/
noncomputable def _root_.TauCeti.IsLubinTateSeries.universalCoverEquivFrobeniusEigenspace :
    haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
    haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
      mem_of_superset (hf.mem_of_mem one_pos) hA''
    haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
    haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
    letI := (hg.formalModule hirr).isComm
    letI := (hg.formalModule hirr).topNilpotentPointModule A'
    (hg.formalModule hirr).universalCover π A' ≃ₗ[O] frobeniusEigenspace hpow hπ hc hr hrs π :=
  haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
  haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
    mem_of_superset (hf.mem_of_mem one_pos) hA''
  haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
  haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
  letI := (hg.formalModule hirr).isComm
  letI := (hg.formalModule hirr).topNilpotentPointModule A'
  letI := ((hg₀).formalModule hirr).isComm
  letI := ((hg₀).formalModule hirr).topNilpotentPointModule A'
  (FormalModule.universalCoverContinuousLinearEquiv π A' ((hg₀).formalGroupIso hg hirr 1)
    ((FormalModule.eq_conj_iff _ _ _).1 ((hg₀).formalModule_conj_formalGroupIso hg hirr 1).symm)
    ).toLinearEquiv.trans
    (((hg₀).formalModule hirr).universalCoverEquivFrobeniusEigenspace hpow hπ hc hr
      (by
        rw [(hg₀).formalModule_act_uniformizer]
        exact hasRamifiedHondaLog_ramifiedHondaSeries _ _) hA' hA'' hrs hf)

@[simp]
theorem _root_.TauCeti.IsLubinTateSeries.coe_universalCoverEquivFrobeniusEigenspace :
    haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
    haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
      mem_of_superset (hf.mem_of_mem one_pos) hA''
    haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
    haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
    ∀ x : (hg.formalModule hirr).universalCover π A',
      (hg.universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hA' hA'' hrs hf x :
        IntervalRing hpow hπ hc hr hqs) =
        teichmullerSeries hpow hπ hc hr hqs
          ((((hg₀).formalModuleHom hg hirr 1).toTopNilpotentPointHom A'
            ((x : ℕ → (hg.formalGroup hirr).TopNilpotentPoint A') 0)).val : A) := by
  have : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
  have : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
    mem_of_superset (hf.mem_of_mem one_pos) hA''
  have : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
  have : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
  intro x
  rw [IsLubinTateSeries.universalCoverEquivFrobeniusEigenspace, LinearEquiv.trans_apply,
    FormalModule.coe_universalCoverEquivFrobeniusEigenspace]
  simp

/-- The point `(xₙ)` of the universal cover corresponding to an eigenvector `b` satisfies
`Θ(h(x₀)) = b`, for the strict isomorphism `h` to the formal group law of
`TauCeti.ramifiedHondaSeries`. -/
@[simp]
theorem
    _root_.TauCeti.IsLubinTateSeries.teichmullerSeries_universalCoverEquivFrobeniusEigenspace_symm
    (b : frobeniusEigenspace hpow hπ hc hr hrs π) :
    haveI : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
    haveI : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
      mem_of_superset (hf.mem_of_mem one_pos) hA''
    haveI : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
    haveI : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
    letI := (hg.formalModule hirr).isComm
    letI := (hg.formalModule hirr).topNilpotentPointModule A'
    teichmullerSeries hpow hπ hc hr hqs
      (((hg₀).formalModuleHom hg hirr 1).toTopNilpotentPointHom A'
        (((hg.universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hA' hA'' hrs hf).symm b :
          ℕ → (hg.formalGroup hirr).TopNilpotentPoint A') 0)).val = b := by
  have : IsUniformAddGroup A' := A'.toSubring.toAddSubgroup.isUniformAddGroup
  have : CompleteSpace A' := A'.toSubring.toAddSubgroup.completeSpace_of_mem_nhds_zero <|
    mem_of_superset (hf.mem_of_mem one_pos) hA''
  have : IsLinearTopology A' A' := hpow.isLinearTopology_subalgebra hπ hA' hf
  have : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
  let _ := (hg.formalModule hirr).isComm
  let _ := (hg.formalModule hirr).topNilpotentPointModule A'
  rw [← hg.coe_universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hA' hA'' hrs hf,
    LinearEquiv.apply_symm_apply]

end DiscreteValuationRing

end TauCeti.RamifiedWittVector
