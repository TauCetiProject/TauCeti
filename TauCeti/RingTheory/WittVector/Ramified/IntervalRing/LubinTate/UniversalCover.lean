/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.UniversalCover
public import TauCeti.RingTheory.FormalGroup.LubinTate.RamifiedHondaLogarithm.Lift
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Eigenspace

import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The universal cover of a Lubin–Tate formal module and the eigenspace of the Frobenius

Let `O` be a local ring with finite residue field of cardinality `q` and maximal ideal generated
by a nonzerodivisor `π`. Let `A` be a perfect commutative `O`-algebra with `π = 0`, complete for a
power-multiplicative ring norm `f`, and let `A⁺ ⊆ A` be a subalgebra with
`{f < 1} ⊆ A⁺ ⊆ {f ≤ 1}`. On the annulus with exponents in `[r, s]`, consider the series

```text
Θ(x) = ∑ᵢ πⁱ [x ^ (q⁻ⁱ)],    i ∈ ℤ,
```

of `TauCeti.RamifiedWittVector.teichmullerSeries`. The map `Θ` need not be additive for the addition
of `A`. This file proves that it is `O`-linear for the module structure on the points over `A⁺` of a
formal `O`-module `ρ` whose series `[π]` is the Lubin–Tate series with logarithm
`ℓ = ∑ X ^ qⁿ / πⁿ` (`TauCeti.HasRamifiedHondaLog`). Since `Θ` is a bijection from `{f < 1}` to the
functions `b` with `φ(b) = π b` (`TauCeti.RamifiedWittVector.bijOn_teichmullerSeries`), this gives
`O`-linear equivalences of this eigenspace with the points of `ρ` over `A⁺`, and with the points
over `A⁺` of the universal cover of `ρ`. The second is then deduced for every Lubin–Tate series, by
the strict isomorphism of the formal group laws, if `O` is a discrete valuation ring.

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

* `TauCeti.RamifiedWittVector.teichmullerSeriesPointHom`: the map `Θ`, as an `O`-linear map on the
  points of `ρ` over `A⁺`.
* `TauCeti.RamifiedWittVector.teichmullerSeriesPointEquiv`: the `O`-linear equivalence from the
  points of `ρ` over `A⁺` to the eigenspace for the eigenvalue `π`.
* `TauCeti.RamifiedWittVector.universalCoverEquivFrobeniusEigenspace`: the `O`-linear equivalence
  `(xₙ) ↦ Θ(x₀)` from the points over `A⁺` of the universal cover of `ρ` to this eigenspace.
* `TauCeti.IsLubinTateSeries.universalCoverEquivFrobeniusEigenspace`: the same for the formal module
  of an arbitrary Lubin–Tate series.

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
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F' : Type*} [FunLike F' A ℝ] [RingSeminormClass F' A ℝ] {f : F'} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
  (hr : 0 < r) (hs : 0 < s)

local notation "B" => IntervalRing hpow hπ hc hr hs
local notation "t" => teichmullerMonomial hpow hπ hc hr hs
local notation "u" => intervalRingUniformizer hpow hπ hc hr hs
local notation "Θ" => teichmullerSeries hpow hπ hc hr hs
local notation "q" => Nat.card (ResidueField O)

/-! ### The Teichmüller lift -/

section Lift

variable {A' : Subalgebra O A} (hA' : ∀ a ∈ A', f a ≤ 1)

/-- The multiplicative map `a ↦ [a]` from `A⁺` to the interval ring. -/
private noncomputable def teichmullerLift : A' →* B :=
  (toIntervalRing hpow hπ hc hr hs hA').toRingHom.toMonoidHom.comp teichmuller

private theorem teichmullerLift_apply (a : A') : teichmullerLift hpow hπ hc hr hs hA' a =
    toIntervalRing hpow hπ hc hr hs hA' (teichmuller a) := rfl

private theorem teichmullerLift_eq_teichmullerMonomial (a : A') :
    teichmullerLift hpow hπ hc hr hs hA' a = t 0 (a : A) := by
  rw [teichmullerLift_apply, toIntervalRing_teichmuller, teichmullerMonomial_zero_left]

private theorem norm_teichmullerLift_le_one (a : A') :
    ‖teichmullerLift hpow hπ hc hr hs hA' a‖ ≤ 1 :=
  norm_toIntervalRing_le_one hpow hπ hc hr hs hA' _

private theorem norm_teichmullerLift_add_sub_le (a b : A') :
    ‖teichmullerLift hpow hπ hc hr hs hA' (a + b) -
      (teichmullerLift hpow hπ hc hr hs hA' a + teichmullerLift hpow hπ hc hr hs hA' b)‖ ≤ c := by
  simp only [teichmullerLift_apply, ← map_add, ← map_sub]
  exact norm_toIntervalRing_le_of_coeff_zero_eq_zero hpow hπ hc hr hs hA' (by
    simp [add_coeff_zero, sub_coeff_zero])

private theorem norm_teichmullerLift_algebraMap_sub_le (a : O) :
    ‖teichmullerLift hpow hπ hc hr hs hA' (algebraMap O A' a) - algebraMap O B a‖ ≤ c := by
  rw [teichmullerLift_apply, ← AlgHom.commutes (toIntervalRing hpow hπ hc hr hs hA'), ← map_sub]
  exact norm_toIntervalRing_le_of_coeff_zero_eq_zero hpow hπ hc hr hs hA' (by
    simp [sub_coeff_zero, algebraMap_coeff_zero])

private theorem eventually_norm_teichmullerLift_le [UniformSpace A]
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) :
    ∀ᶠ a in 𝓝 (0 : A'), ‖teichmullerLift hpow hπ hc hr hs hA' a‖ ≤ c := by
  have hc₀ := hc.1
  have h : ∀ᶠ a in 𝓝 (0 : A), f a < min (c ^ r⁻¹) (c ^ s⁻¹) :=
    hf.mem_of_mem (lt_min (by positivity) (by positivity))
  filter_upwards [(continuous_subtypeVal (p := (· ∈ A'))).tendsto 0 h] with a ha
  rw [teichmullerLift_eq_teichmullerMonomial, norm_teichmullerMonomial, zpow_zero, one_mul]
  have ha' : f (a : A) < c ^ r⁻¹ ∧ f (a : A) < c ^ s⁻¹ := lt_min_iff.1 ha
  exact max_le ((Real.le_rpow_inv_iff_of_pos (apply_nonneg f _) hc₀.le hr).1 ha'.1.le)
    ((Real.le_rpow_inv_iff_of_pos (apply_nonneg f _) hc₀.le hs).1 ha'.2.le)

end Lift

variable [PerfectRing A (Nat.card (ResidueField O))]

/-- The iterated `q`-th powers and `q`-th roots on `A`. -/
local notation "ψ" => powMulEquiv A q

/-- The terms of the Teichmüller series `Θ(a)` with nonpositive exponent of `π` are those of the
logarithm of `[a]`, and the others have norm at most `c`. -/
private theorem norm_teichmullerSeries_sub_ramifiedHondaLog_le {a : A} (ha : f a < 1) :
    ‖Θ a - ramifiedHondaLog u q (t 0 a)‖ ≤ c := by
  have hsum := (Equiv.neg ℤ).summable_iff.2 (hpow.summable_teichmullerSeries hπ hc hr hs ha)
  have hsplit : Θ a = ∑' n : ℕ, t (-(n : ℤ)) ((ψ ^ (n : ℤ)) a) +
      ∑' n : ℕ, t ((n : ℤ) + 1) ((ψ ^ (-((n : ℤ) + 1))) a) := by
    rw [teichmullerSeries_def, ← (Equiv.neg ℤ).tsum_eq]
    refine (tsum_of_nat_of_neg_add_one (hsum.comp_injective Nat.cast_injective)
      (hsum.comp_injective fun m n h ↦ by simpa using h)).trans ?_
    simp only [Function.comp_apply, Equiv.neg_apply, neg_neg]
  have hlog : ramifiedHondaLog u q (t 0 a) = ∑' n : ℕ, t (-(n : ℤ)) ((ψ ^ (n : ℤ)) a) := by
    rw [ramifiedHondaLog_def]
    refine tsum_congr fun n ↦ ?_
    simp [← powMulEquiv_pow, powMulEquiv_apply, teichmullerMonomial_def]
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

variable {hpow hπ hc hr hs} {hrs : r ≤ s} {F : FormalGroup O} (ρ : FormalModule O F)
  (hlog : HasRamifiedHondaLog π (Nat.card (ResidueField O)) (ρ.act π).toPowerSeries)
  {A' : Subalgebra O A} (hA' : ∀ a ∈ A', f a ≤ 1) (hA'' : ∀ a, f a < 1 → a ∈ A')
  [UniformSpace A] [T2Space A] [IsUniformAddGroup A'] [IsTopologicalRing A']
  [CompleteSpace A'] [IsLinearTopology A' A']
  (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε})

omit [IsLocalRing O] [Finite (ResidueField O)] [PerfectRing A (Nat.card (ResidueField O))]
  [T2Space A] [IsUniformAddGroup A'] [IsTopologicalRing A'] [CompleteSpace A']
  [IsLinearTopology A' A'] in
include hpow hf in
/-- The topologically nilpotent elements of `A⁺` are those with `f < 1`. -/
private theorem isTopologicallyNilpotent_iff_apply_lt_one {a : A'} :
    IsTopologicallyNilpotent a ↔ f (a : A) < 1 :=
  (Topology.IsInducing.isTopologicallyNilpotent_map_iff (φ := A'.val)
    Topology.IsInducing.subtypeVal).symm.trans (hpow.isTopologicallyNilpotent_iff_apply_lt_one hf)

include hlog hA' hf in
/-- `Θ` is compatible with the addition and the scalar multiplication of points up to an error of
norm at most `c`. -/
private theorem norm_teichmullerSeries_sub_le :
    (∀ x y : F.TopNilpotentPoint A',
      ‖Θ ((x + y).val : A) - (Θ (x.val : A) + Θ (y.val : A))‖ ≤ c) ∧
    ∀ (a : O) (x : F.TopNilpotentPoint A'),
      ‖Θ (((ρ.act a).toTopNilpotentPointHom A' x).val : A) - algebraMap O B a * Θ (x.val : A)‖ ≤
        c := by
  have hϖ := (coe_intervalRingUniformizer hpow hπ hc hr hs).symm
  have hu (b : B) : ‖(u : B) * b‖ = c * ‖b‖ := by
    rw [← hϖ, norm_algebraMap_self_mul_intervalRing]
  have hpowB := isPowMul_norm_intervalRing hpow hπ hc hr hs
  have hle := norm_teichmullerLift_le_one hpow hπ hc hr hs hA'
  have hadd := norm_teichmullerLift_add_sub_le hpow hπ hc hr hs hA'
  have halg := norm_teichmullerLift_algebraMap_sub_le hpow hπ hc hr hs hA'
  have hcont := eventually_norm_teichmullerLift_le hpow hπ hc hr hs hA' hf
  have hΘ (z : F.TopNilpotentPoint A') := norm_teichmullerSeries_sub_ramifiedHondaLog_le
    hpow hπ hc hr hs ((isTopologicallyNilpotent_iff_apply_lt_one (hpow := hpow) hf).1 z.hasEval)
  have hmax {b₁ b₂ : B} (h₁ : ‖b₁‖ ≤ c) (h₂ : ‖b₂‖ ≤ c) : ‖b₁ + b₂‖ ≤ c :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁ h₂)
  refine ⟨fun x y ↦ ?_, fun a x ↦ ?_⟩
  · have h := ρ.norm_ramifiedHondaLog_lift_add_sub_le hc hu hϖ Finite.one_lt_card hlog
      hle hadd halg hpowB hcont x y
    convert hmax (hmax (hΘ (x + y)) h) ((norm_neg _).trans_le (hmax (hΘ x) (hΘ y))) using 2
    simp only [teichmullerLift_eq_teichmullerMonomial]
    ring
  · have h := ρ.norm_ramifiedHondaLog_lift_smul_sub_le hc hu hϖ Finite.one_lt_card hlog
      hle hadd halg hpowB hcont a x
    have ha := norm_mul_le_of_norm_le_one_left (norm_algebraMap_intervalRing_le_one (c := c)
      (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr) (hs := hs) a)
    convert hmax (hmax (hΘ ((ρ.act a).toTopNilpotentPointHom A' x)) h)
      ((norm_neg _).trans_le ((ha _).trans (hΘ x))) using 2
    simp only [teichmullerLift_eq_teichmullerMonomial]
    ring

omit [PerfectRing A (Nat.card (ResidueField O))] [UniformSpace A] [T2Space A]
  [IsUniformAddGroup A'] in
/-- A bounded map whose values are divisible by all powers of `π` within its image vanishes. -/
private theorem eq_zero_of_forall_exists_eq_mul {X : Type*} {d : X → B} (hd : ∀ x, ‖d x‖ ≤ c)
    (h : ∀ x, ∃ y, d x = algebraMap O B π * d y) (x : X) : d x = 0 := by
  have hle (n : ℕ) : ∀ x, ‖d x‖ ≤ c ^ n * c := by
    induction n with
    | zero => simpa using hd
    | succ n ih =>
      intro x
      obtain ⟨y, hy⟩ := h x
      rw [hy, norm_algebraMap_self_mul_intervalRing, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih y) hc.1.le
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).mul_const c
  rw [zero_mul] at hlim
  exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun n ↦ hle n x)

omit [Fact (π ∈ nonZeroDivisors O)] [Finite (ResidueField O)]
  [PerfectRing A (Nat.card (ResidueField O))] [UniformSpace A] [T2Space A] [IsUniformAddGroup A']
  [IsTopologicalRing A'] [CompleteSpace A'] [IsLinearTopology A' A'] in
include hπ in
/-- The series of the uniformizer becomes `X ^ q` over `A⁺`. -/
private theorem map_toPowerSeries_act_self
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) (ρ.act π).toPowerSeries) :
    (ρ.act π).toPowerSeries.map (algebraMap O A') = PowerSeries.X ^ q :=
  hg.map_eq_X_pow <| by
    rw [(Fact.out : maximalIdeal O = Ideal.span {π}), Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker]
    ext
    rw [Subalgebra.coe_algebraMap, hπ, ZeroMemClass.coe_zero]

omit [Fact (π ∈ nonZeroDivisors O)] in
include hpow hπ hA'' hf in
/-- The uniformizer acts bijectively on the points over `A⁺`. The elements of `A⁺` need not have
`q`-th roots in `A⁺`, but those with `f < 1` do. -/
private theorem bijective_toTopNilpotentPointHom_act_self
    (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) (ρ.act π).toPowerSeries) :
    Function.Bijective ((ρ.act π).toTopNilpotentPointHom A') := by
  refine (ρ.act π).bijective_toTopNilpotentPointHom_of_map_eq_X_pow Nat.card_pos.ne'
    (map_toPowerSeries_act_self (hπ := hπ) ρ hg)
    (PerfectRing.injective_pow_of_submonoidClass A').injOn fun x hx ↦ ?_
  have hy : ((ψ).symm (x : A)) ^ q = x := powMulEquiv_symm_pow_p _ _ _
  rw [isTopologicallyNilpotent_iff_apply_lt_one (hpow := hpow) hf, ← hy,
    hpow _ (Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'),
    pow_lt_one_iff_of_nonneg (apply_nonneg f _) Nat.card_pos.ne'] at hx
  exact ⟨⟨_, hA'' _ hx⟩, Subtype.ext hy⟩

variable (hpow hπ hc hr hs) in
/-- **`Θ` is linear for the formal module law.** The `O`-linear map
`x ↦ Θ(x) = ∑ᵢ πⁱ [x ^ (q⁻ⁱ)]` from the points over `A⁺` of a formal `O`-module `ρ` to the interval
ring. Here `[π]` is the Lubin–Tate series with logarithm `∑ X ^ qⁿ / πⁿ`, and
`{f < 1} ⊆ A⁺ ⊆ {f ≤ 1}`. -/
noncomputable def teichmullerSeriesPointHom :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    F.TopNilpotentPoint A' →ₗ[O] B :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule A'
  have hg := hlog.isLubinTateSeries Fact.out Fact.out
  have hΘ (x : F.TopNilpotentPoint A') :
      Θ (((ρ.act π).toTopNilpotentPointHom A' x).val : A) = algebraMap O B π * Θ (x.val : A) := by
    rw [FormalGroupHom.val_toTopNilpotentPointHom_of_map_eq_X_pow _
      (map_toPowerSeries_act_self (hπ := hπ) ρ hg), SubmonoidClass.coe_pow,
      teichmullerSeries_pow_natCard_residueField]
  have hsurj := (bijective_toTopNilpotentPointHom_act_self (hpow := hpow) (hπ := hπ) ρ hA'' hf hg).2
  { toFun x := Θ (x.val : A)
    map_add' x y := by
      rw [← sub_eq_zero]
      refine eq_zero_of_forall_exists_eq_mul (X := F.TopNilpotentPoint A' × F.TopNilpotentPoint A')
        (d := fun z ↦ Θ ((z.1 + z.2).val : A) - (Θ (z.1.val : A) + Θ (z.2.val : A)))
        (fun z ↦ (norm_teichmullerSeries_sub_le ρ hlog hA' hf).1 z.1 z.2) (fun z ↦ ?_) (x, y)
      obtain ⟨x', hx'⟩ := hsurj z.1
      obtain ⟨y', hy'⟩ := hsurj z.2
      refine ⟨(x', y'), ?_⟩
      rw [← hx', ← hy', ← map_add, hΘ, hΘ, hΘ]
      ring
    map_smul' a x := by
      rw [← sub_eq_zero, RingHom.id_apply, Algebra.smul_def]
      refine eq_zero_of_forall_exists_eq_mul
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
theorem teichmullerSeriesPointHom_apply (x : F.TopNilpotentPoint A') :
    teichmullerSeriesPointHom hpow hπ hc hr hs ρ hlog hA' hA'' hf x = Θ (x.val : A) :=
  (rfl)

variable [IsUniformAddGroup A] [CompleteSpace A]

local notation "hqs" =>
  (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (hr.trans_le hrs) : 0 < (q : ℝ) * s)

variable (hpow hπ hc hr hrs) in
/-- **Points of the formal module and the eigenspace of the Frobenius.** The `O`-linear equivalence
`x ↦ Θ(x) = ∑ᵢ πⁱ [x ^ (q⁻ⁱ)]` from the points over `A⁺` of a formal `O`-module `ρ` to the functions
`b` on the annulus with `φ(b) = π b`. Here `[π]` is the Lubin–Tate series with logarithm
`∑ X ^ qⁿ / πⁿ`, and `{f < 1} ⊆ A⁺ ⊆ {f ≤ 1}`. -/
noncomputable def teichmullerSeriesPointEquiv :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    F.TopNilpotentPoint A' ≃ₗ[O] frobeniusEigenspace hpow hπ hc hr hrs π :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule A'
  LinearEquiv.ofBijective
    ((teichmullerSeriesPointHom hpow hπ hc hr hqs ρ hlog hA' hA'' hf).codRestrict _
      fun x ↦ by
        rw [teichmullerSeriesPointHom_apply]
        exact teichmullerSeries_mem_frobeniusEigenspace _) <| by
    have hbij := bijOn_teichmullerSeries (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
      (hrs := hrs) hf
    have hlt (x : F.TopNilpotentPoint A') : f (x.val : A) < 1 :=
      (isTopologicallyNilpotent_iff_apply_lt_one (hpow := hpow) hf).1 x.hasEval
    refine ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
    · rw [Subtype.ext_iff, LinearMap.codRestrict_apply, LinearMap.codRestrict_apply,
        teichmullerSeriesPointHom_apply, teichmullerSeriesPointHom_apply] at hxy
      exact FormalGroup.TopNilpotentPoint.ext <| Subtype.ext <|
        hbij.injOn (hlt x) (hlt y) hxy
    · obtain ⟨a, ha, hab⟩ := hbij.surjOn b.property
      refine ⟨⟨⟨a, hA'' a ha⟩, (isTopologicallyNilpotent_iff_apply_lt_one (hpow := hpow) hf).2 ha⟩,
        Subtype.ext ?_⟩
      rw [LinearMap.codRestrict_apply, teichmullerSeriesPointHom_apply, hab]

@[simp]
theorem coe_teichmullerSeriesPointEquiv (x : F.TopNilpotentPoint A') :
    (teichmullerSeriesPointEquiv hpow hπ hc hr hrs ρ hlog hA' hA'' hf x :
      IntervalRing hpow hπ hc hr hqs) = teichmullerSeries hpow hπ hc hr hqs (x.val : A) :=
  (rfl)

/-- The point corresponding to an eigenvector `b` is the solution `x` of `Θ(x) = b`. -/
@[simp]
theorem teichmullerSeries_teichmullerSeriesPointEquiv_symm
    (b : frobeniusEigenspace hpow hπ hc hr hrs π) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    teichmullerSeries hpow hπ hc hr hqs
      (((teichmullerSeriesPointEquiv hpow hπ hc hr hrs ρ hlog hA' hA'' hf).symm b).val : A) =
        b := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule A'
  rw [← coe_teichmullerSeriesPointEquiv ρ hlog hA' hA'' hf, LinearEquiv.apply_symm_apply]

variable (hpow hπ hc hr hrs) in
/-- **The universal cover and the eigenspace of the Frobenius.** Let `ρ` be a formal
`O`-module whose series `[π]` is the Lubin–Tate series with logarithm `∑ X ^ qⁿ / πⁿ`. Then
`(xₙ) ↦ Θ(x₀) = ∑ᵢ πⁱ [x₀ ^ (q⁻ⁱ)]` is an `O`-linear equivalence from the points of the universal
cover of `ρ` over `A⁺` to the functions `b` on the annulus with `φ(b) = π b`. -/
noncomputable def universalCoverEquivFrobeniusEigenspace :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    ρ.universalCover π A' ≃ₗ[O] frobeniusEigenspace hpow hπ hc hr hrs π :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule A'
  (LinearEquiv.ofBijective (ρ.universalCoverProj π A' 0).toLinearMap <|
    ρ.universalCoverProj_zero_bijective <| bijective_toTopNilpotentPointHom_act_self (hpow := hpow)
      (hπ := hπ) ρ hA'' hf (hlog.isLubinTateSeries Fact.out Fact.out)).trans
    (teichmullerSeriesPointEquiv hpow hπ hc hr hrs ρ hlog hA' hA'' hf)

@[simp]
theorem coe_universalCoverEquivFrobeniusEigenspace (x : ρ.universalCover π A') :
    (universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hrs ρ hlog hA' hA'' hf x :
      IntervalRing hpow hπ hc hr hqs) = teichmullerSeries hpow hπ hc hr hqs
        (((x : ℕ → F.TopNilpotentPoint A') 0).val : A) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule A'
  -- By definition the equivalence is the zeroth coordinate followed by the equivalence on points.
  refine (coe_teichmullerSeriesPointEquiv ρ hlog hA' hA'' hf
    (ρ.universalCoverProj π A' 0 x)).trans ?_
  rw [FormalModule.universalCoverProj_apply]

/-- The point `(xₙ)` of the universal cover corresponding to an eigenvector `b` satisfies
`Θ(x₀) = b`. -/
@[simp]
theorem teichmullerSeries_universalCoverEquivFrobeniusEigenspace_symm
    (b : frobeniusEigenspace hpow hπ hc hr hrs π) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule A'
    teichmullerSeries hpow hπ hc hr hqs
      ((((universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hrs ρ hlog hA' hA'' hf).symm b :
        ℕ → F.TopNilpotentPoint A') 0).val : A) = b := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule A'
  rw [← coe_universalCoverEquivFrobeniusEigenspace ρ hlog hA' hA'' hf, LinearEquiv.apply_symm_apply]

end Points

end LocalRing

/-! ### An arbitrary Lubin–Tate series -/

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  [PerfectRing A (Nat.card (ResidueField O))]
  {F' : Type*} [FunLike F' A ℝ] [RingSeminormClass F' A ℝ] {f : F'} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r)
  {g : PowerSeries O}
  (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)
  {A' : Subalgebra O A} (hA' : ∀ a ∈ A', f a ≤ 1) (hA'' : ∀ a, f a < 1 → a ∈ A')
  [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
  [IsUniformAddGroup A'] [IsTopologicalRing A'] [CompleteSpace A'] [IsLinearTopology A' A']
  (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) (hrs : r ≤ s)

local notation "q" => Nat.card (ResidueField O)
local notation "hqs" =>
  (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (hr.trans_le hrs) : 0 < (q : ℝ) * s)
local notation "hirr" =>
  Iff.mpr (IsDiscreteValuationRing.irreducible_iff_uniformizer π) Fact.out
local notation "hg₀" => isLubinTateSeries_ramifiedHondaSeries (O := O) (π := π) Fact.out Fact.out

/-- For every Lubin–Tate series `g` for `π`, the points over `A⁺` of the universal cover of its
formal module are the functions `b` on the annulus with `φ(b) = π b`, as `O`-modules. The
equivalence passes from `g` to the Lubin–Tate series with logarithm `∑ X ^ qⁿ / πⁿ`
(`TauCeti.ramifiedHondaSeries`), along the strict isomorphism of their formal group laws. -/
noncomputable def _root_.TauCeti.IsLubinTateSeries.universalCoverEquivFrobeniusEigenspace :
    letI := (hg.formalModule hirr).isComm
    letI := (hg.formalModule hirr).topNilpotentPointModule A'
    (hg.formalModule hirr).universalCover π A' ≃ₗ[O] frobeniusEigenspace hpow hπ hc hr hrs π :=
  letI := (hg.formalModule hirr).isComm
  letI := (hg.formalModule hirr).topNilpotentPointModule A'
  letI := ((hg₀).formalModule hirr).isComm
  letI := ((hg₀).formalModule hirr).topNilpotentPointModule A'
  (FormalModule.universalCoverContinuousLinearEquiv π A' ((hg₀).formalGroupIso hg hirr 1)
    ((FormalModule.eq_conj_iff _ _ _).1 ((hg₀).formalModule_conj_formalGroupIso hg hirr 1).symm)
    ).toLinearEquiv.trans
    (RamifiedWittVector.universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hrs
      ((hg₀).formalModule hirr)
      (by
        rw [(hg₀).formalModule_act_uniformizer]
        exact hasRamifiedHondaLog_ramifiedHondaSeries _ _) hA' hA'' hf)

@[simp]
theorem _root_.TauCeti.IsLubinTateSeries.coe_universalCoverEquivFrobeniusEigenspace
    (x : (hg.formalModule hirr).universalCover π A') :
    (hg.universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hA' hA'' hf hrs x :
      IntervalRing hpow hπ hc hr hqs) =
      teichmullerSeries hpow hπ hc hr hqs
        ((((hg₀).formalModuleHom hg hirr 1).toTopNilpotentPointHom A'
          ((x : ℕ → (hg.formalGroup hirr).TopNilpotentPoint A') 0)).val : A) := by
  rw [IsLubinTateSeries.universalCoverEquivFrobeniusEigenspace, LinearEquiv.trans_apply,
    RamifiedWittVector.coe_universalCoverEquivFrobeniusEigenspace]
  simp

/-- The point `(xₙ)` of the universal cover corresponding to an eigenvector `b` satisfies
`Θ(h(x₀)) = b`, for the strict isomorphism `h` to the formal group law of
`TauCeti.ramifiedHondaSeries`. -/
@[simp]
theorem
    _root_.TauCeti.IsLubinTateSeries.teichmullerSeries_universalCoverEquivFrobeniusEigenspace_symm
    (b : frobeniusEigenspace hpow hπ hc hr hrs π) :
    letI := (hg.formalModule hirr).isComm
    letI := (hg.formalModule hirr).topNilpotentPointModule A'
    teichmullerSeries hpow hπ hc hr hqs
      (((hg₀).formalModuleHom hg hirr 1).toTopNilpotentPointHom A'
        (((hg.universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hA' hA'' hf hrs).symm b :
          ℕ → (hg.formalGroup hirr).TopNilpotentPoint A') 0)).val = b := by
  let _ := (hg.formalModule hirr).isComm
  let _ := (hg.formalModule hirr).topNilpotentPointModule A'
  rw [← hg.coe_universalCoverEquivFrobeniusEigenspace hpow hπ hc hr hA' hA'' hf hrs,
    LinearEquiv.apply_symm_apply]

end DiscreteValuationRing

end TauCeti.RamifiedWittVector
