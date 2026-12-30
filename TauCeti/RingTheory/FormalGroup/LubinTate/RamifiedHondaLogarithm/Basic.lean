/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.RamifiedHondaLogarithm.Series
public import TauCeti.RingTheory.FormalGroup.Module.Point
public import Mathlib.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.Localization
import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Norm
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Analysis.SpecificLimits.DoublingGrowth

/-!
# The logarithm `∑ x ^ qⁿ / πⁿ` on the points of a formal module

Let `B` be a complete ultrametric normed `O`-algebra in which `π` becomes a unit `ϖ` that scales the
norm by a constant `c < 1`. The series `ℓ(b) = ∑ₙ ϖ⁻ⁿ b ^ qⁿ` (`TauCeti.ramifiedHondaLog`) converges
for `‖b‖ < 1`.

Let `ρ` be a formal `O`-module such that the series `[π]` satisfies `ℓ([π](X)) = π ℓ(X)`
(`TauCeti.HasRamifiedHondaLog`), and let `ι : S → B` be a continuous map of `O`-algebras with values
in the closed unit ball, and in the open unit ball on topologically nilpotent elements. Then `ℓ` is
an `O`-linear map from the points of `ρ` in `S` to `B`
(`TauCeti.FormalModule.ramifiedHondaLogPointHom`): it turns the addition of the formal group law
into the addition of `B`.

No identity between power series over a ring containing `1 / π` is used. Since `[π]` contracts the
points, `[πᵐ](x)` has norm at most a constant times `cᵐ`, while `ℓ(b) - b` and the difference
between the formal and the ordinary sum of two points are of second order. So the defect
`d = ℓ(x +_F y) - ℓ(x) - ℓ(y)` satisfies `‖ϖᵐ d‖ = O(c²ᵐ)`, whence `d = 0`.

## Main definitions

* `TauCeti.ramifiedHondaLog ϖ q b`: the sum `∑ₙ ϖ⁻ⁿ b ^ qⁿ`.
* `TauCeti.FormalModule.ramifiedHondaLogPointHom`: the logarithm as an `O`-linear map on points.

## Main results

* `TauCeti.HasRamifiedHondaLog.ramifiedHondaLog_toTopNilpotentPointHom`: if the series of a
  homomorphism `f` of formal groups satisfies `ℓ(f(X)) = π ℓ(X)`, then `ℓ(f(x)) = ϖ ℓ(x)` at
  every point `x` with `‖ι(x)‖ < 1`.
* `TauCeti.norm_ramifiedHondaLog_sub_le`: `‖ℓ(b) - b‖ ≤ c⁻¹ ‖b‖²` for `‖b‖ ≤ c`.

## References

* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Academic Press (1967), §3.
* P. Scholze and J. Weinstein, *Moduli of `p`-divisible groups*, Camb. J. Math. 1 (2013), §3.2.
-/

public section

open Filter IsUltrametricDist Topology

namespace TauCeti

variable {B : Type*} [NormedCommRing B]

/-- The sum `∑ₙ ϖ⁻ⁿ b ^ qⁿ`, the value at `b` of the series `∑ X ^ qⁿ / ϖⁿ`. -/
noncomputable def ramifiedHondaLog (ϖ : Bˣ) (q : ℕ) (b : B) : B :=
  ∑' n : ℕ, ((ϖ⁻¹ ^ n : Bˣ) : B) * b ^ q ^ n

variable {ϖ : Bˣ} {q : ℕ} {c : ℝ} {b : B}

/-- The defining equation of `TauCeti.ramifiedHondaLog`. -/
theorem ramifiedHondaLog_def (ϖ : Bˣ) (q : ℕ) (b : B) :
    ramifiedHondaLog ϖ q b = ∑' n : ℕ, ((ϖ⁻¹ ^ n : Bˣ) : B) * b ^ q ^ n :=
  (rfl)

@[simp]
theorem ramifiedHondaLog_zero (hq : q ≠ 0) : ramifiedHondaLog ϖ q 0 = 0 := by
  simp [ramifiedHondaLog_def, hq]

section Scaling

variable (hc : c ∈ Set.Ioo 0 1) (hϖ : ∀ b : B, ‖(ϖ : B) * b‖ = c * ‖b‖)
include hϖ

private theorem norm_inv_pow_mul_le (n : ℕ) {b : B} {R : ℝ} (hb : ‖b‖ ≤ R) :
    ‖((ϖ⁻¹ ^ n : Bˣ) : B) * b‖ ≤ |c⁻¹| ^ n * R := by
  have h₁ (e : B) : ‖ϖ⁻¹ • e‖ * 1 = ‖e‖ * c⁻¹ := by
    rcases eq_or_ne c 0 with rfl | hc
    · have h₀ (e : B) : ‖e‖ = 0 := by
        rw [← Units.mul_inv_cancel_left ϖ e, hϖ, zero_mul]
      simp only [h₀, zero_mul]
    · rw [mul_one, eq_mul_inv_iff_mul_eq₀ hc, mul_comm, ← hϖ, Units.smul_def, smul_eq_mul,
        Units.mul_inv_cancel_left]
  have h := norm_pow_smul_mul_pow h₁ n b
  rw [one_pow, mul_one, Units.smul_def, smul_eq_mul, mul_comm ‖b‖] at h
  rw [h, ← abs_pow]
  exact mul_le_mul (le_abs_self _) hb (norm_nonneg b) (abs_nonneg _)

private theorem norm_ramifiedHondaLog_term_le (hq : q ≠ 0) (n : ℕ) (b : B) :
    ‖((ϖ⁻¹ ^ n : Bˣ) : B) * b ^ q ^ n‖ ≤ |c⁻¹| ^ n * ‖b‖ ^ q ^ n :=
  norm_inv_pow_mul_le hϖ n (norm_pow_le' b (pow_pos hq.bot_lt n))

/-- The logarithm series converges for `‖b‖ < 1`. -/
theorem summable_ramifiedHondaLog [IsUltrametricDist B] [CompleteSpace B] (hq : 1 < q)
    (hb : ‖b‖ < 1) : Summable fun n : ℕ ↦ ((ϖ⁻¹ ^ n : Bˣ) : B) * b ^ q ^ n := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (norm_ramifiedHondaLog_term_le hϖ (by omega) · b)
    (tendsto_pow_mul_pow_pow_atTop_nhds_zero |c⁻¹| (by rwa [abs_norm]) hq)

include hc

private theorem eq_zero_of_norm_pow_mul_le {d : B} {M : ℕ}
    (h : ∀ j, ‖(ϖ : B) ^ (M + j) * d‖ ≤ c⁻¹ * (c ^ (j + 1)) ^ 2) : d = 0 := by
  have hc₀ := hc.1
  have hle (j : ℕ) : ‖(ϖ : B) ^ M * d‖ ≤ c * c ^ j := by
    have hj : ‖(ϖ : B) ^ j * ((ϖ : B) ^ M * d)‖ = c ^ j * ‖(ϖ : B) ^ M * d‖ :=
      by simpa only [normRingSeminorm_apply] using
        RingSeminorm.map_pow_mul_of_forall_map_mul_eq (p := normRingSeminorm B)
          (by simpa only [normRingSeminorm_apply] using hϖ) j _
    have := h j
    rw [add_comm, pow_add, mul_assoc, hj] at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (pow_pos hc₀ j)
    field_simp
    ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀.le hc.2).const_mul c
  rw [mul_zero] at hlim
  have h₀ := norm_le_zero_iff.1 (ge_of_tendsto' hlim hle)
  rwa [← Units.val_pow_eq_pow_val, Units.mul_right_eq_zero] at h₀

variable [IsUltrametricDist B] [CompleteSpace B]

/-- The logarithm is the identity to first order: `‖ℓ(b) - b‖ ≤ c⁻¹ ‖b‖²` for `‖b‖ ≤ c`. -/
theorem norm_ramifiedHondaLog_sub_le (hq : 1 < q) (hb : ‖b‖ ≤ c) :
    ‖ramifiedHondaLog ϖ q b - b‖ ≤ c⁻¹ * ‖b‖ ^ 2 := by
  have hc₀ := hc.1
  rw [ramifiedHondaLog_def, (summable_ramifiedHondaLog hϖ hq (hb.trans_lt hc.2)).tsum_eq_zero_add]
  simp only [pow_zero, Units.val_one, one_mul, pow_one, add_sub_cancel_left]
  refine norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n ↦
    (norm_ramifiedHondaLog_term_le hϖ (by omega) _ b).trans ?_
  rw [abs_of_pos (inv_pos.2 hc₀)]
  obtain ⟨m, hm⟩ : ∃ m, q ^ (n + 1) = n + 2 + m :=
    Nat.exists_eq_add_of_le (Nat.lt_pow_self (n := n + 1) hq)
  calc c⁻¹ ^ (n + 1) * ‖b‖ ^ q ^ (n + 1)
      = c⁻¹ ^ (n + 1) * (‖b‖ ^ n * ‖b‖ ^ m) * ‖b‖ ^ 2 := by rw [hm]; ring
    _ ≤ c⁻¹ ^ (n + 1) * (c ^ n * 1) * ‖b‖ ^ 2 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg b) (hb.trans hc.2.le)
    _ = c⁻¹ * ‖b‖ ^ 2 := by rw [inv_pow]; field_simp; ring

private theorem norm_ramifiedHondaLog_sub_le_of_le (hq : 1 < q) {δ : ℝ} (hδ : δ ≤ c)
    (hb : ‖b‖ ≤ δ) :
    ‖ramifiedHondaLog ϖ q b - b‖ ≤ c⁻¹ * δ ^ 2 := by
  have := hc.1
  exact (norm_ramifiedHondaLog_sub_le hc hϖ hq (hb.trans hδ)).trans (by gcongr)

/-- The logarithm maps the ball of radius `c` to itself. -/
theorem norm_ramifiedHondaLog_le (hq : 1 < q) (hb : ‖b‖ ≤ c) : ‖ramifiedHondaLog ϖ q b‖ ≤ c := by
  have hc₀ := hc.1
  rw [← sub_add_cancel (ramifiedHondaLog ϖ q b) b]
  refine (norm_add_le_max _ _).trans (max_le ?_ hb)
  exact (norm_ramifiedHondaLog_sub_le_of_le hc hϖ hq le_rfl hb).trans_eq (by field_simp)

end Scaling

open FormalGroup

variable {O : Type*} [CommRing O] [Algebra O B] {π : O}
  {S : Type*} [CommRing S] [Algebra O S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  {F G : FormalGroup O} {ι : S →A[O] B}

variable [IsUltrametricDist B] (hc : c ∈ Set.Ioo 0 1) (hϖ : ∀ b : B, ‖(ϖ : B) * b‖ = c * ‖b‖)
  (hπ : algebraMap O B π = ϖ) (hι : ∀ s, ‖ι s‖ ≤ 1)

namespace FormalModule

variable (ρ : FormalModule O F)

include hc hϖ hπ hι in
/-- The powers of `π` contract the points geometrically. -/
private theorem norm_map_val_pow_smul_le {R : ℝ} (hcR : c ≤ R) (hR : R ≤ 1)
    (x : F.TopNilpotentPoint S) (hx : ‖ι x.val‖ ≤ R) (m : ℕ) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    ‖ι (π ^ m • x).val‖ ≤ R ^ (m + 1) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  have hR₀ : 0 ≤ R := hc.1.le.trans hcR
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    set y := π ^ m • x
    rw [pow_succ', mul_smul, smul_topNilpotentPoint]
    obtain ⟨e, he⟩ := (ρ.act π).exists_val_toTopNilpotentPointHom_eq y
    have hyR : ‖ι y.val‖ ≤ R := ih.trans (pow_le_of_le_one hR₀ hR m.succ_ne_zero)
    rw [he, ρ.coeff_one_act, Algebra.algebraMap_self_apply, map_add, map_mul, map_mul, map_pow,
      AlgHomClass.commutes, hπ, pow_succ' R]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hϖ]
      gcongr
    · refine (norm_mul_le_of_norm_le_one_right (hι _) _).trans ?_
      rw [pow_two]
      exact (norm_mul_le _ _).trans (by gcongr)

include hc hϖ hπ hι in
/-- Some power of `π` moves a point into the ball of radius `c`. -/
private theorem exists_norm_map_val_pow_smul_le (x : F.TopNilpotentPoint S) (hx : ‖ι x.val‖ < 1) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    ∃ M : ℕ, ∀ N, M ≤ N → ∀ j, ‖ι (π ^ (N + j) • x).val‖ ≤ c ^ (j + 1) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  have hR : max c ‖ι x.val‖ < 1 := max_lt hc.2 hx
  have hR₀ : 0 ≤ max c ‖ι x.val‖ := hc.1.le.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hc.1 hR
  refine ⟨M, fun N hN j ↦ ?_⟩
  rw [add_comm, pow_add, mul_smul]
  refine ρ.norm_map_val_pow_smul_le hc hϖ hπ hι le_rfl hc.2.le _ ?_ j
  refine (ρ.norm_map_val_pow_smul_le hc hϖ hπ hι (le_max_left _ _) hR.le x (le_max_right _ _)
    N).trans (le_trans ?_ hM.le)
  exact pow_le_pow_of_le_one hR₀ hR.le (hN.trans N.le_succ)

end FormalModule

variable [CompleteSpace B] (hq : 1 < q)

omit [IsUltrametricDist B] [CompleteSpace B] in
include hπ in
/-- If `ℓ(f(X)) = π ℓ(X)`, then the partial sums of `ℓ(f(x))` and `ϖ ℓ(x)` differ by a multiple of
`ϖ⁻ᴺ ι(x) ^ q ^ (N + 1)`: this is the congruence for `N` multiplied by `ϖ⁻ᴺ` and evaluated
at `x`. -/
private theorem exists_sum_sub_mul_sum_eq (f : FormalGroupHom F G)
    (hf : HasRamifiedHondaLog π q f.toPowerSeries) (x : F.TopNilpotentPoint S) (N : ℕ) :
    ∃ e : S, (∑ k ∈ Finset.range (N + 1), ((ϖ⁻¹ ^ k : Bˣ) : B) *
      ι (f.toTopNilpotentPointHom S x).val ^ q ^ k) -
        ϖ * ∑ k ∈ Finset.range (N + 2), ((ϖ⁻¹ ^ k : Bˣ) : B) * ι x.val ^ q ^ k =
      ((ϖ⁻¹ ^ N : Bˣ) : B) * (ι x.val ^ q ^ (N + 1) * ι e) := by
  let _ : UniformSpace O := ⊥
  let _ : ContinuousSMul O S := DiscreteTopology.instContinuousSMul O S
  obtain ⟨e, he⟩ := hasRamifiedHondaLog_iff.1 hf N
  refine ⟨PowerSeries.aeval x.hasEval e, ?_⟩
  -- Evaluate the congruence at `x`.
  replace he := congrArg (fun h ↦ ι (PowerSeries.aeval x.hasEval h)) he
  have hfx : PowerSeries.aeval x.hasEval f.toPowerSeries =
      (f.toTopNilpotentPointHom S x).val := by
    rw [FormalGroupHom.val_toTopNilpotentPointHom, PowerSeries.coe_aeval]
  simp only [map_sub, map_add, map_sum, map_mul, map_pow, PowerSeries.aeval_C, hfx,
    AlgHomClass.commutes, hπ, PowerSeries.aeval_X] at he
  -- Multiplication by `ϖ⁻ᴺ` turns the coefficients `ϖ ^ (N - k)` into `ϖ⁻ᵏ`.
  have hcancel (j : ℕ) (b : B) : ((ϖ⁻¹ : Bˣ) : B) ^ j * ((ϖ : B) ^ j * b) = b := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, Units.inv_mul_cancel_left]
  have hterm (d : ℕ → B) : ((ϖ⁻¹ ^ N : Bˣ) : B) *
      ∑ k ∈ Finset.range (N + 1), (ϖ : B) ^ (N - k) * d k =
        ∑ k ∈ Finset.range (N + 1), ((ϖ⁻¹ ^ k : Bˣ) : B) * d k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hk)
    simp [pow_add, mul_assoc, hcancel]
  have hX : ((ϖ⁻¹ ^ N : Bˣ) : B) * ((ϖ : B) ^ (N + 1) * ι x.val) = ϖ * ι x.val := by
    rw [pow_succ, mul_assoc, Units.val_pow_eq_pow_val, hcancel]
  rw [← he, mul_sub, mul_add, hX, hterm, hterm, Finset.sum_range_succ' _ (N + 1)]
  simp [pow_succ', mul_add, Finset.mul_sum, mul_assoc, add_comm]

include hϖ hπ hq hι in
/-- If the series of a homomorphism `f` of formal groups satisfies `ℓ(f(X)) = π ℓ(X)`, then
`ℓ(f(x)) = ϖ ℓ(x)` at every point `x` with `‖ι(x)‖ < 1`. -/
theorem HasRamifiedHondaLog.ramifiedHondaLog_toTopNilpotentPointHom (f : FormalGroupHom F G)
    (hf : HasRamifiedHondaLog π q f.toPowerSeries) (x : F.TopNilpotentPoint S)
    (hx : ‖ι x.val‖ < 1) :
    ramifiedHondaLog ϖ q (ι (f.toTopNilpotentPointHom S x).val) =
      ϖ * ramifiedHondaLog ϖ q (ι x.val) := by
  have hy := (f.norm_map_val_toTopNilpotentPointHom_le hι x).trans_lt hx
  have hs := (summable_ramifiedHondaLog hϖ hq hx).hasSum.tendsto_sum_nat
  have hs' := (summable_ramifiedHondaLog hϖ hq hy).hasSum.tendsto_sum_nat
  rw [← ramifiedHondaLog_def] at hs hs'
  rw [← sub_eq_zero]
  -- The differences of the partial sums converge to the difference of the sums and to zero.
  refine tendsto_nhds_unique (((tendsto_add_atTop_iff_nat 1).2 hs').sub
    (((tendsto_add_atTop_iff_nat 2).2 hs).const_mul (ϖ : B))) ?_
  refine squeeze_zero_norm (a := fun N ↦ |c⁻¹| ^ N * ‖ι x.val‖ ^ q ^ N) (fun N ↦ ?_)
    (tendsto_pow_mul_pow_pow_atTop_nhds_zero |c⁻¹| (by rwa [abs_norm]) hq)
  obtain ⟨e, he⟩ := exists_sum_sub_mul_sum_eq hπ f hf x N
  rw [he]
  refine norm_inv_pow_mul_le hϖ N ?_
  refine (norm_mul_le_of_norm_le_one_right (hι _) _).trans ?_
  refine (norm_pow_le' _ (pow_pos (by omega) _)).trans ?_
  exact pow_le_pow_of_le_one (norm_nonneg _) hx.le (Nat.pow_le_pow_right (by omega) (by omega))

namespace FormalModule

variable (ρ : FormalModule O F)

include hc hϖ hq hι in
/-- The logarithm of a sum of points agrees to second order with the sum of the logarithms. -/
private theorem norm_ramifiedHondaLog_add_sub_le {δ : ℝ} (hδ : δ ≤ c) {x y : F.TopNilpotentPoint S}
    (hx : ‖ι x.val‖ ≤ δ) (hy : ‖ι y.val‖ ≤ δ) :
    ‖ramifiedHondaLog ϖ q (ι (x + y).val) -
      (ramifiedHondaLog ϖ q (ι x.val) + ramifiedHondaLog ϖ q (ι y.val))‖ ≤
      c⁻¹ * δ ^ 2 := by
  have hc₀ := hc.1
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hx
  have hlog {b : B} (hb : ‖b‖ ≤ δ) := norm_ramifiedHondaLog_sub_le_of_le hc hϖ hq hδ hb
  obtain ⟨e, he⟩ := TopNilpotentPoint.exists_val_add_eq F x y
  have hxy : ‖ι x.val * ι y.val * ι e‖ ≤ δ ^ 2 :=
    (norm_mul_le_of_norm_le_one_right (hι e) _).trans <|
      (norm_mul_le _ _).trans <| by rw [pow_two]; gcongr
  have hsum : ‖ι (x + y).val‖ ≤ δ := by
    rw [he, map_add, map_add, map_mul, map_mul]
    exact (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le hx hy))
      (hxy.trans (pow_le_of_le_one hδ₀ (hδ.trans hc.2.le) two_ne_zero)))
  have hle : δ ^ 2 ≤ c⁻¹ * δ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg δ) ((one_le_inv₀ hc₀).2 hc.2.le)
  have hsplit : ramifiedHondaLog ϖ q (ι (x + y).val) -
      (ramifiedHondaLog ϖ q (ι x.val) + ramifiedHondaLog ϖ q (ι y.val)) =
        (ramifiedHondaLog ϖ q (ι (x + y).val) - ι (x + y).val) + ι x.val * ι y.val * ι e -
          ((ramifiedHondaLog ϖ q (ι x.val) - ι x.val) +
            (ramifiedHondaLog ϖ q (ι y.val) - ι y.val)) := by
    rw [he, map_add, map_add, map_mul, map_mul]
    ring
  rw [hsplit, sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans <| max_le
    ((norm_add_le_max _ _).trans (max_le (hlog hsum) (hxy.trans hle)))
    ((norm_neg _).trans_le <| (norm_add_le_max _ _).trans (max_le (hlog hx) (hlog hy)))

include hc hϖ hq hι in
/-- The logarithm of `[a](x)` agrees to second order with `a ℓ(x)`. -/
private theorem norm_ramifiedHondaLog_smul_sub_le {δ : ℝ} (hδ : δ ≤ c) (a : O)
    {x : F.TopNilpotentPoint S} (hx : ‖ι x.val‖ ≤ δ) :
    ‖ramifiedHondaLog ϖ q (ι ((ρ.act a).toTopNilpotentPointHom S x).val) -
      algebraMap O B a * ramifiedHondaLog ϖ q (ι x.val)‖ ≤ c⁻¹ * δ ^ 2 := by
  have hc₀ := hc.1
  have hlog {b : B} (hb : ‖b‖ ≤ δ) := norm_ramifiedHondaLog_sub_le_of_le hc hϖ hq hδ hb
  have ha : ‖algebraMap O B a‖ ≤ 1 := by
    simpa only [AlgHomClass.commutes] using hι (algebraMap O S a)
  obtain ⟨e, he⟩ := (ρ.act a).exists_val_toTopNilpotentPointHom_eq x
  rw [ρ.coeff_one_act, Algebra.algebraMap_self_apply] at he
  have hle : δ ^ 2 ≤ c⁻¹ * δ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg δ) ((one_le_inv₀ hc₀).2 hc.2.le)
  have hxe : ‖ι x.val ^ 2 * ι e‖ ≤ δ ^ 2 :=
    (norm_mul_le_of_norm_le_one_right (hι e) _).trans <|
      (norm_pow_le' _ two_pos).trans (by gcongr)
  have hsplit : ramifiedHondaLog ϖ q (ι ((ρ.act a).toTopNilpotentPointHom S x).val) -
      algebraMap O B a * ramifiedHondaLog ϖ q (ι x.val) =
        (ramifiedHondaLog ϖ q (ι ((ρ.act a).toTopNilpotentPointHom S x).val) -
          ι ((ρ.act a).toTopNilpotentPointHom S x).val) + ι x.val ^ 2 * ι e -
          algebraMap O B a * (ramifiedHondaLog ϖ q (ι x.val) - ι x.val) := by
    rw [he, map_add, map_mul, map_mul, map_pow, AlgHomClass.commutes]
    ring
  rw [hsplit, sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans <| max_le ((norm_add_le_max _ _).trans (max_le
    (hlog (((ρ.act _).norm_map_val_toTopNilpotentPointHom_le hι x).trans hx))
    (hxe.trans hle)))
    ((norm_neg _).trans_le <| (norm_mul_le_of_norm_le_one_left ha _).trans (hlog hx))

variable (hρ : HasRamifiedHondaLog π q (ρ.act π).toPowerSeries)
  (hB : ∀ s : S, IsTopologicallyNilpotent s → ‖ι s‖ < 1)

include hϖ hπ hι hq hρ in
/-- The logarithm carries the action of `πᵐ` on points to multiplication by `ϖᵐ`. -/
private theorem ramifiedHondaLog_pow_smul (x : F.TopNilpotentPoint S) (hx : ‖ι x.val‖ < 1) (m : ℕ) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    ramifiedHondaLog ϖ q (ι (π ^ m • x).val) = (ϖ : B) ^ m * ramifiedHondaLog ϖ q (ι x.val) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  induction m with
  | zero => simp
  | succ m ih =>
    have hy : ‖ι (π ^ m • x).val‖ < 1 := by
      rw [smul_topNilpotentPoint]
      exact ((ρ.act _).norm_map_val_toTopNilpotentPointHom_le hι x).trans_lt hx
    rw [pow_succ', mul_smul, smul_topNilpotentPoint,
      hρ.ramifiedHondaLog_toTopNilpotentPointHom hϖ hπ hι hq _ _ hy, ih, pow_succ', mul_assoc]

/-- **The logarithm on points.** Let `ρ` be a formal `O`-module with `ℓ([π](X)) = π ℓ(X)` for
`ℓ = ∑ X ^ qⁿ / πⁿ`, and let `ι : S → B` be a continuous map of `O`-algebras with values in the
closed unit ball and sending topologically nilpotent elements into the open unit ball. Then
`x ↦ ∑ₙ ϖ⁻ⁿ ι(x) ^ qⁿ` is `O`-linear for the module structure of `ρ` on its points in `S`. -/
noncomputable def ramifiedHondaLogPointHom :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    F.TopNilpotentPoint S →ₗ[O] B :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  { toFun x := ramifiedHondaLog ϖ q (ι x.val)
    map_add' x y := by
      obtain ⟨M, hM⟩ := ρ.exists_norm_map_val_pow_smul_le hc hϖ hπ hι x (hB _ x.hasEval)
      obtain ⟨M', hM'⟩ := ρ.exists_norm_map_val_pow_smul_le hc hϖ hπ hι y (hB _ y.hasEval)
      rw [← sub_eq_zero]
      refine eq_zero_of_norm_pow_mul_le hc hϖ (M := max M M') fun j ↦ ?_
      rw [mul_sub, mul_add, ← ρ.ramifiedHondaLog_pow_smul hϖ hπ hι hq hρ _ (hB _ (x + y).hasEval),
        ← ρ.ramifiedHondaLog_pow_smul hϖ hπ hι hq hρ _ (hB _ x.hasEval),
        ← ρ.ramifiedHondaLog_pow_smul hϖ hπ hι hq hρ _ (hB _ y.hasEval), smul_add]
      exact norm_ramifiedHondaLog_add_sub_le hc hϖ hι hq
        (pow_le_of_le_one hc.1.le hc.2.le j.succ_ne_zero) (hM _ (le_max_left _ _) j)
        (hM' _ (le_max_right _ _) j)
    map_smul' a x := by
      obtain ⟨M, hM⟩ := ρ.exists_norm_map_val_pow_smul_le hc hϖ hπ hι x (hB _ x.hasEval)
      rw [← sub_eq_zero]
      refine eq_zero_of_norm_pow_mul_le hc hϖ (M := M) fun j ↦ ?_
      rw [mul_sub, ← ρ.ramifiedHondaLog_pow_smul hϖ hπ hι hq hρ _ (hB _ (a • x).hasEval),
        smul_comm, RingHom.id_apply, Algebra.smul_def, mul_left_comm,
        ← ρ.ramifiedHondaLog_pow_smul hϖ hπ hι hq hρ _ (hB _ x.hasEval), smul_topNilpotentPoint _ a]
      exact ρ.norm_ramifiedHondaLog_smul_sub_le hc hϖ hι hq
        (pow_le_of_le_one hc.1.le hc.2.le j.succ_ne_zero) a (hM _ le_rfl j) }

@[simp]
theorem ramifiedHondaLogPointHom_apply (x : F.TopNilpotentPoint S) :
    ρ.ramifiedHondaLogPointHom hc hϖ hπ hι hq hρ hB x = ramifiedHondaLog ϖ q (ι x.val) :=
  (rfl)

end FormalModule

end TauCeti
