/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.TypicalLogarithm.Basic

import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.UnitClosedBall

/-!
# The logarithm of a multiplicative lift

Let `B` be a complete ultrametric normed `O`-algebra as in
`TauCeti.RingTheory.FormalGroup.LubinTate.TypicalLogarithm.Basic`, in which `π` scales the norm by
`c < 1`, let `ρ` be a formal `O`-module whose logarithm is `ℓ = ∑ X ^ qⁿ / πⁿ`, and let `S` be a
complete linearly topologised `O`-algebra. Let `τ : S → B` be a multiplicative map into the closed
unit ball which is a homomorphism of `O`-algebras modulo the ball of radius `c`, such as a
Teichmüller lift. Then `x ↦ ℓ(τ(x))` is `O`-linear modulo the ball of radius `c` on the points of
`ρ` in `S`.

Indeed `τ` induces a homomorphism from `S` to the quotient of the closed unit ball by the ball of
radius `c`, so that `τ(x +_F y)` and `τ(x) +_F τ(y)` have the same image in this quotient. Hence
their difference for the formal group law has norm at most `c`, and so has its logarithm.

## Main results

* `TauCeti.FormalModule.norm_typicalLogPoint_sub_le`: points with the same reduction modulo a kernel
  contained in the ball of radius `c` have logarithms congruent modulo this ball.
* `TauCeti.FormalModule.norm_typicalLog_lift_add_sub_le`: `ℓ(τ(x +_F y)) ≡ ℓ(τ(x)) + ℓ(τ(y))`.
* `TauCeti.FormalModule.norm_typicalLog_lift_smul_sub_le`: `ℓ(τ([a](x))) ≡ a ℓ(τ(x))`.
-/

public section

open Filter Topology

namespace TauCeti.FormalModule

variable {B : Type*} [NormedCommRing B] [IsUltrametricDist B]
  {ϖ : Bˣ} {q : ℕ} {c : ℝ} {O : Type*} [CommRing O] [Algebra O B] {π : O}
  {F : FormalGroup O} (ρ : FormalModule O F)
  (hc : c ∈ Set.Ioo 0 1) (hϖ : ∀ b : B, ‖(ϖ : B) * b‖ = c * ‖b‖)
  (hπ : algebraMap O B π = ϖ) (hq : 1 < q)
  (hρ : HasTypicalLogarithm π q (ρ.act π).toPowerSeries)

section Reduction

variable [CompleteSpace B]
  {S T : Type*} [CommRing S] [Algebra O S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  [CommRing T] [Algebra O T] [UniformSpace T] [IsUniformAddGroup T]
  [CompleteSpace T] [T2Space T] [IsTopologicalRing T] [IsLinearTopology T T]
  {ι : S →A[O] B} (hι : ∀ s, ‖ι s‖ ≤ 1) (hB : ∀ s : S, IsTopologicallyNilpotent s → ‖ι s‖ < 1)

/-- Let `κ : S → T` be a continuous homomorphism whose kernel is mapped by `ι` into the ball of
radius `c`. If two points have the same image in `T`, then their logarithms agree modulo this
ball. -/
theorem norm_typicalLogPoint_sub_le (κ : S →A[O] T) (hκ : ∀ s, κ s = 0 → ‖ι s‖ ≤ c)
    {x y : F.TopNilpotentPoint S} (hxy : FormalGroup.TopNilpotentPoint.map F κ x =
      FormalGroup.TopNilpotentPoint.map F κ y) :
    ‖ρ.typicalLogPoint hc hϖ hπ hι hq hρ hB x - ρ.typicalLogPoint hc hϖ hπ hι hq hρ hB y‖ ≤ c := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  rw [← map_sub, typicalLogPoint_apply]
  refine norm_typicalLog_le hc hϖ hq (hκ _ ?_)
  rw [← FormalGroup.TopNilpotentPoint.val_map F, map_sub, hxy, sub_self,
    FormalGroup.TopNilpotentPoint.val_zero]

end Reduction

section UnitBall

variable (hO : ∀ a : O, ‖algebraMap O B a‖ ≤ 1)

/-- The closed unit ball as an algebra over `O`. -/
private def unitBall : Subalgebra O B :=
  (IsUltrametricDist.isNonarchimedean_norm (R := B)).unitClosedBall (f := normRingSeminorm B) hO

private theorem mem_unitBall {b : B} : b ∈ unitBall hO ↔ ‖b‖ ≤ 1 :=
  IsNonarchimedean.mem_unitClosedBall

private theorem norm_le_one (b : unitBall hO) : ‖(b : B)‖ ≤ 1 :=
  (mem_unitBall hO).1 b.property

private instance [CompleteSpace B] : CompleteSpace (unitBall hO) := by
  have h : ((unitBall hO : Subalgebra O B) : Set B) = Metric.closedBall 0 1 := by
    ext b
    rw [SetLike.mem_coe, mem_unitBall, mem_closedBall_zero_iff]
  exact (h ▸ Metric.isClosed_closedBall :
    IsClosed ((unitBall hO : Subalgebra O B) : Set B)).completeSpace_coe

private instance : IsLinearTopology (unitBall hO) (unitBall hO) :=
  isLinearTopology_of_norm_le_one (norm_le_one hO)

/-- The ball of radius `c` in the closed unit ball. -/
private def ballIdeal (hc : c ∈ Set.Ioo 0 1) : Ideal (unitBall hO) where
  carrier := {b | ‖(b : B)‖ ≤ c}
  add_mem' ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simpa using hc.1.le
  smul_mem' a b hb := (norm_mul_le (a : B) b).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_one hO a)).trans hb)

/-- The closed unit ball modulo the ball of radius `c`, with the discrete topology. This is a
separate type because the quotient ring already carries the quotient topology, which is discrete
only propositionally. -/
private def BallQuotient : Type _ := unitBall hO ⧸ ballIdeal hO hc

private instance : CommRing (BallQuotient hc hO) :=
  inferInstanceAs (CommRing (unitBall hO ⧸ ballIdeal hO hc))

private instance : Algebra O (BallQuotient hc hO) :=
  inferInstanceAs (Algebra O (unitBall hO ⧸ ballIdeal hO hc))

private instance : UniformSpace (BallQuotient hc hO) := ⊥

private instance : DiscreteTopology (BallQuotient hc hO) := ⟨rfl⟩

/-- The projection from the closed unit ball. -/
private def ballMk : unitBall hO →ₐ[O] BallQuotient hc hO :=
  Ideal.Quotient.mkₐ O (ballIdeal hO hc)

private theorem ballMk_eq_zero_iff {b : unitBall hO} : ballMk hc hO b = 0 ↔ ‖(b : B)‖ ≤ c :=
  Ideal.Quotient.eq_zero_iff_mem

private theorem ballMk_eq_iff {a b : unitBall hO} :
    ballMk hc hO a = ballMk hc hO b ↔ ‖(a - b : B)‖ ≤ c := by
  rw [← sub_eq_zero, ← map_sub, ballMk_eq_zero_iff, AddSubgroupClass.coe_sub]

variable {S : Type*} [CommRing S] [Algebra O S] {τ : S →* B} (hτ : ∀ a, ‖τ a‖ ≤ 1)
  (hadd : ∀ a b, ‖τ (a + b) - (τ a + τ b)‖ ≤ c)
  (halg : ∀ a, ‖τ (algebraMap O S a) - algebraMap O B a‖ ≤ c)

/-- The homomorphism of `O`-algebras induced by `τ`, from `S` to the closed unit ball modulo the
ball of radius `c`. -/
private def liftHom : S →ₐ[O] BallQuotient hc hO where
  toFun a := ballMk hc hO ⟨τ a, (mem_unitBall hO).2 (hτ a)⟩
  map_one' := (congrArg _ (Subtype.ext (map_one τ))).trans (map_one (ballMk hc hO))
  map_zero' := (ballMk_eq_zero_iff hc hO).2 (by simpa using halg 0)
  map_mul' a b := by
    rw [← map_mul]
    exact congrArg _ (Subtype.ext (map_mul τ a b))
  map_add' a b := by
    rw [← map_add]
    exact (ballMk_eq_iff hc hO).2 (hadd a b)
  commutes' a := by
    rw [← AlgHom.commutes (ballMk hc hO)]
    exact (ballMk_eq_iff hc hO).2 (halg a)

omit [IsUltrametricDist B] in
include hc in
/-- A multiplicative map which is small near zero maps topologically nilpotent elements into the
open unit ball, for a power-multiplicative norm. -/
private theorem norm_lift_lt_one [TopologicalSpace S] (hpow : IsPowMul (‖·‖ : B → ℝ))
    (hcont : ∀ᶠ a in 𝓝 (0 : S), ‖τ a‖ ≤ c) {a : S} (ha : IsTopologicallyNilpotent a) :
    ‖τ a‖ < 1 := by
  obtain ⟨n, hn, hn₀⟩ := ((ha.eventually hcont).and (eventually_ge_atTop 1)).exists
  have h : ‖τ a‖ ^ n ≤ c := by
    rw [map_pow] at hn
    exact (hpow (τ a) hn₀).symm.trans_le hn
  exact lt_of_pow_lt_pow_left₀ n zero_le_one (by simpa using h.trans_lt hc.2)

variable [CompleteSpace B] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  (hpow : IsPowMul (‖·‖ : B → ℝ)) (hcont : ∀ᶠ a in 𝓝 (0 : S), ‖τ a‖ ≤ c)

/-- The point with coordinate `τ x` in the closed unit ball. -/
private def liftPoint (x : F.TopNilpotentPoint S) : F.TopNilpotentPoint (unitBall hO) where
  val := ⟨τ x.val, (mem_unitBall hO).2 (hτ _)⟩
  hasEval := by
    refine Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 ?_
    simpa [Function.comp_def] using
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_lift_lt_one hc hpow hcont x.hasEval)

include hc hϖ hπ hq hρ hτ hadd halg hpow hcont hO in
private theorem norm_typicalLog_lift_sub_le (x y : F.TopNilpotentPoint S) (a : O) :
    ‖typicalLog ϖ q (τ (x + y).val) - (typicalLog ϖ q (τ x.val) + typicalLog ϖ q (τ y.val))‖ ≤ c ∧
    ‖typicalLog ϖ q (τ ((ρ.act a).toTopNilpotentPointHom S x).val) -
      algebraMap O B a * typicalLog ϖ q (τ x.val)‖ ≤ c := by
  let ι : unitBall hO →A[O] B := ⟨(unitBall hO).val, continuous_subtypeVal⟩
  have hι (b : unitBall hO) : ‖ι b‖ ≤ 1 := norm_le_one hO b
  have hB (b : unitBall hO) (hb : IsTopologicallyNilpotent b) : ‖ι b‖ < 1 :=
    (isTopologicallyNilpotent_iff_norm_lt_one_of_isPowMul hpow).1 (hb.map ι.cont)
  let κ : unitBall hO →A[O] BallQuotient hc hO := ⟨ballMk hc hO,
    continuous_of_continuousAt_zero (ballMk hc hO) <| by
      rw [ContinuousAt, map_zero, nhds_discrete (BallQuotient hc hO), tendsto_pure]
      filter_upwards [(continuous_subtypeVal (p := (· ∈ unitBall hO))).tendsto 0
        (Metric.closedBall_mem_nhds 0 hc.1)] with b hb
      exact (ballMk_eq_zero_iff hc hO).2 (mem_closedBall_zero_iff.1 hb)⟩
  let lam : S →A[O] BallQuotient hc hO := ⟨liftHom hc hO hτ hadd halg,
    continuous_of_continuousAt_zero (liftHom hc hO hτ hadd halg) <| by
      rw [ContinuousAt, map_zero, nhds_discrete (BallQuotient hc hO), tendsto_pure]
      exact hcont.mono fun a ha ↦ (ballMk_eq_zero_iff hc hO).2 ha⟩
  have hκ (b : unitBall hO) (hb : κ b = 0) : ‖ι b‖ ≤ c := (ballMk_eq_zero_iff hc hO).1 hb
  let P := liftPoint (F := F) hc hO hτ hpow hcont
  have hP (z : F.TopNilpotentPoint S) : FormalGroup.TopNilpotentPoint.map F κ (P z) =
      FormalGroup.TopNilpotentPoint.map F lam z := by
    ext
    rw [FormalGroup.TopNilpotentPoint.val_map, FormalGroup.TopNilpotentPoint.val_map]
    rfl -- `lam` is by definition the class of `τ`
  have key {v w : F.TopNilpotentPoint (unitBall hO)}
      (h : FormalGroup.TopNilpotentPoint.map F κ v = FormalGroup.TopNilpotentPoint.map F κ w) :=
    ρ.norm_typicalLogPoint_sub_le hc hϖ hπ hq hρ hι hB κ hκ h
  have hL (z : F.TopNilpotentPoint S) : ρ.typicalLogPoint hc hϖ hπ hι hq hρ hB (P z) =
      typicalLog ϖ q (τ z.val) :=
    ρ.typicalLogPoint_apply hc hϖ hπ hι hq hρ hB (P z)
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  let _ := ρ.topNilpotentPointModule (unitBall hO)
  constructor
  · have h := key (v := P (x + y)) (w := P x + P y) (by simp only [hP, map_add])
    rwa [map_add, hL, hL, hL] at h
  · have h := key (v := P (a • x)) (w := a • P x) (by
      rw [hP, smul_topNilpotentPoint, smul_topNilpotentPoint,
        ← FormalGroupHom.toTopNilpotentPointHom_map, ← FormalGroupHom.toTopNilpotentPointHom_map,
        hP])
    rwa [map_smul, Algebra.smul_def, hL, hL, smul_topNilpotentPoint] at h

include hc hϖ hπ hq hρ hτ hadd halg hpow hcont hO in
/-- **Additivity.** `ℓ(τ(x +_F y)) ≡ ℓ(τ(x)) + ℓ(τ(y))` modulo the ball of radius `c`. -/
theorem norm_typicalLog_lift_add_sub_le (x y : F.TopNilpotentPoint S) :
    ‖typicalLog ϖ q (τ (x + y).val) - (typicalLog ϖ q (τ x.val) + typicalLog ϖ q (τ y.val))‖ ≤ c :=
  (ρ.norm_typicalLog_lift_sub_le hc hϖ hπ hq hρ hO hτ hadd halg hpow hcont x y 0).1

include hc hϖ hπ hq hρ hτ hadd halg hpow hcont hO in
/-- **Linearity.** `ℓ(τ([a](x))) ≡ a ℓ(τ(x))` modulo the ball of radius `c`. -/
theorem norm_typicalLog_lift_smul_sub_le (a : O) (x : F.TopNilpotentPoint S) :
    ‖typicalLog ϖ q (τ ((ρ.act a).toTopNilpotentPointHom S x).val) -
      algebraMap O B a * typicalLog ϖ q (τ x.val)‖ ≤ c :=
  (ρ.norm_typicalLog_lift_sub_le hc hϖ hπ hq hρ hO hτ hadd halg hpow hcont x x a).2

end UnitBall

end TauCeti.FormalModule
