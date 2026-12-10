/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Mirabolic.FiniteVectors
public import TauCeti.RepresentationTheory.Mirabolic.Kirillov.Functions
public import TauCeti.RepresentationTheory.RestrictScalars
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.Padics.PadicNumbers

/-!
# Kirillov functions of infinite slope

Let `X` be a module over a commutative `ℚ_p`-algebra `K`, let `t ∈ K` act locally nilpotently on
`X`, and let `ε` be an additive character of `ℚ_p` with values in `K`. The mirabolic group
`P = P(ℚ_p)` acts on the functions `φ : ℚ_pˣ → X` by the Kirillov action
`((a b; 0 1) φ)(x) = ε(b x) e^{t b x} φ(a x)` (`Representation.kirillovAction` of
`AddChar.kirillovTwist`), read as a representation over any field `L` acting on `X` compatibly with
`K`. This file computes its vectors of infinite slope (`Representation.infiniteSlope`).

Write `T_n(x) = ∑_{i < p^n} ε(i x) e^{t i x}`. The operator `(∑_{i < p^n} u(i))^k diag(p^m, 1)` of
the infinite-slope condition sends `φ` to `x ↦ T_n(x)^k φ(p^m x)`. Assume that `ε` is trivial on
`ℤ_p` and that `ε(z) - 1` is a unit of `K` whenever `‖z‖ > 1`, as for the character of `ℚ_p` with
values in `L_∞ = L(μ_{p^∞})` attached to a compatible system of `p`-power roots of unity: there
`ε(z)` is a primitive `‖z‖`-th root of unity. On vectors killed by `t`, `T_n(x)` is the scalar
`∑_{i < p^n} ε(i x)`, which is

* `p^n`, a unit, when `x ∈ ℤ_p`;
* a unit when `‖x‖ > p^n`, since `(ε(x) - 1) ∑_{i < p^n} ε(x)^i = ε(p^n x) - 1`;
* zero when `1 < ‖x‖ ≤ p^n`, for the same reason.

Since `t` is locally nilpotent, `T_n(x)` is injective in the first two cases and kills every vector
killed by `t^k` after `k` steps in the third. Hence a function of infinite slope vanishes outside a
compact subset of `ℚ_pˣ`, and conversely a `Γ`-equivariant function supported on finitely many
shells `p^j ℤ_pˣ` has infinite slope. Inside `LP(ℚ_pˣ, X)^Γ` the vectors of infinite slope are thus
exactly the compactly supported functions `LP_c(ℚ_pˣ, X)^Γ`. This is the function-side half of the
identification of the `P`-finite vectors of infinite slope of a representation of `GL₂(ℚ_p)` with
the compactly supported functions of its Kirillov model.

## Main results

* `Representation.hasCompactSupport_of_mem_infiniteSlope`: a function `ℚ_pˣ → X` of infinite slope
  has compact support in `ℚ_pˣ`.
  Hence (`Representation.mem_compactKirillovFunctions_of_mem_infiniteSlope`) a `Γ`-equivariant
  function of infinite slope lies in `LP_c(ℚ_pˣ, X)^Γ`.
* `Representation.compactKirillovFunctions_le_infiniteSlope`: every function in
  `LP_c(ℚ_pˣ, X)^Γ` has infinite slope.
* `Representation.infiniteSlope_inf_kirillovFunctions` and
  `Representation.mem_infiniteSlope_iff_mem_compactKirillovFunctions`: the functions of infinite
  slope in `LP(ℚ_pˣ, X)^Γ` form `LP_c(ℚ_pˣ, X)^Γ`.

## References

* G. Dospinescu, A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands p-adique*, Ann. of Math. 186 (2017), Définition 7.4, Remarque 7.5 and Proposition 7.6.
* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010), §VI.
-/

public section

open Finset Function Multiplicative SemidirectProduct TauCeti

/-! ### The character sums `∑_{i < p^n} ε(i x)` -/

namespace AddChar

variable {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] (ε : AddChar ℚ_[p] K)

/-- For `x ∈ ℤ_p`, the sum `∑_{i < p^n} ε(i x)` is the unit `p^n`. -/
private lemma isUnit_sum_range_of_norm_le_one [Algebra ℚ_[p] K] (hε : ∀ c : ℤ_[p], ε c = 1)
    {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) (n : ℕ) : IsUnit (∑ i ∈ range (p ^ n), ε ((i : ℚ_[p]) * x)) := by
  -- `i x` is the image of `i ⟨x, hx⟩ ∈ ℤ_p`, by the definitional `PadicInt.coe_mul` and
  -- `PadicInt.coe_natCast`.
  have h1 (i : ℕ) : ε ((i : ℚ_[p]) * x) = 1 := by exact hε ((i : ℤ_[p]) * ⟨x, hx⟩)
  have hp : IsUnit ((p : ℚ_[p]) ^ n) :=
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).pow n
  simpa [h1] using hp.map (algebraMap ℚ_[p] K)

/-- For `‖x‖ > p^n`, the sum `∑_{i < p^n} ε(i x)` is a unit, since its product with `ε(x) - 1` is
`ε(p^n x) - 1`. -/
private lemma isUnit_sum_range_of_lt_norm (hεu : ∀ z : ℚ_[p], 1 < ‖z‖ → IsUnit (ε z - 1))
    {x : ℚ_[p]} {n : ℕ} (hx : (p : ℝ) ^ n < ‖x‖) :
    IsUnit (∑ i ∈ range (p ^ n), ε ((i : ℚ_[p]) * x)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine isUnit_of_mul_isUnit_left (y := ε x - 1) ?_
  simp_rw [← nsmul_eq_mul, map_nsmul_eq_pow, geom_sum_mul, ← map_nsmul_eq_pow, nsmul_eq_mul]
  refine hεu _ ?_
  rw [Nat.cast_pow, norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast,
    lt_inv_mul_iff₀ (pow_pos hp n), mul_one]
  exact hx

/-- For `1 < ‖x‖ ≤ p^n`, the sum `∑_{i < p^n} ε(i x)` vanishes, since its product with the unit
`ε(x) - 1` is `ε(p^n x) - 1 = 0`. -/
private lemma sum_range_eq_zero (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεu : ∀ z : ℚ_[p], 1 < ‖z‖ → IsUnit (ε z - 1)) {x : ℚ_[p]} {n : ℕ} (hx₁ : 1 < ‖x‖)
    (hxn : ‖x‖ ≤ (p : ℝ) ^ n) : ∑ i ∈ range (p ^ n), ε ((i : ℚ_[p]) * x) = 0 := by
  have hy : ‖(p : ℚ_[p]) ^ (n : ℤ) * x‖ ≤ 1 := Padic.norm_p_zpow_mul_le_one_iff.2 (by simpa)
  rw [zpow_natCast] at hy
  have h := geom_sum_mul (ε x) (p ^ n)
  simp_rw [← map_nsmul_eq_pow, nsmul_eq_mul] at h
  rw [Nat.cast_pow, show ε ((p : ℚ_[p]) ^ n * x) = 1 from hε ⟨_, hy⟩, sub_self] at h
  exact ((hεu x hx₁).mul_left_eq_zero).1 h

end AddChar

/-! ### The Kirillov action of polynomials in the unipotent elements -/

namespace Representation

/-! ### Vectors of infinite slope -/

section InfiniteSlope

variable {p : ℕ} [Fact p.Prime] {L K X : Type*} [Field L] [CommRing K] [Algebra ℚ_[p] K]
  [AddCommGroup X] [Module K X] [Module ℚ X] [Module L X] [LinearMap.CompatibleSMul X X L K]
  {t : K} (ht : ∀ v : X, ∃ n, t ^ n • v = 0) {ε : AddChar ℚ_[p] K}

/-- The infinite-slope operator `(∑_{i < p^n} u(i))^k diag(p^m, 1)` of the Kirillov action of
`ε(y) e^{t y}` acts on the value at `x` by `T_n(x)^k` after the dilation by `p^m`. -/
private lemma sum_pow_apply_padicPhi_zpow_apply (n k : ℕ) (m : ℤ) (φ : ℚ_[p]ˣ → X)
    (x : ℚ_[p]ˣ) :
    ((∑ i ∈ range (p ^ n),
      kirillovAction ((ε.kirillovTwist t ht).restrictScalars L) (inl (ofAdd (i : ℚ_[p])))) ^ k)
        (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)
          (AffineGroup.padicPhi p ^ m) φ) x =
      ((∑ i ∈ range (p ^ n), ε.kirillovTwist t ht (ofAdd ((i : ℚ_[p]) * x))) ^ k)
        (φ (padicPrimeUnit p ^ m * x)) := by
  rw [kirillovAction_sum_inl_pow_apply, kirillovAction_padicPhi_zpow_apply,
    pow_apply_eq_iterate, pow_apply_eq_iterate]
  -- The restricted operators have the same underlying functions.
  congr 1
  ext w
  simp [LinearMap.sum_apply]

/-- **A function of infinite slope has compact support in `ℚ_pˣ`.** Let `ε` be trivial on `ℤ_p`
with `ε(z) - 1` a unit for `‖z‖ > 1`. A function `φ : ℚ_pˣ → X` of infinite slope for the Kirillov
action of `ε(y) e^{t y}` vanishes near `0` and near `∞`. -/
theorem hasCompactSupport_of_mem_infiniteSlope (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεu : ∀ z : ℚ_[p], 1 < ‖z‖ → IsUnit (ε z - 1)) {φ : ℚ_[p]ˣ → X}
    (hφ : φ ∈ (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)).infiniteSlope) :
    HasCompactSupport φ := by
  obtain ⟨n, k, m, h⟩ := (mem_infiniteSlope_iff _).1 hφ
  set c : ℚ_[p] := ((padicPrimeUnit p ^ (-m) : ℚ_[p]ˣ) : ℚ_[p])
  have hc : c ≠ 0 := Units.ne_zero _
  -- The value at `z` vanishes unless `1 < ‖c z‖ ≤ p^n`.
  have key (z : ℚ_[p]ˣ) (hz : φ z ≠ 0) : 1 < ‖c * z‖ ∧ ‖c * z‖ ≤ (p : ℝ) ^ n := by
    have hx := congr_fun h (padicPrimeUnit p ^ (-m) * z)
    rw [sum_pow_apply_padicPhi_zpow_apply, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero,
      one_mul, Pi.zero_apply] at hx
    have hcz : ((padicPrimeUnit p ^ (-m) * z : ℚ_[p]ˣ) : ℚ_[p]) = c * z := Units.val_mul _ _
    rw [hcz] at hx
    exact ⟨lt_of_not_ge fun h1 ↦ hz <| AddChar.eq_zero_of_sum_kirillovTwist_pow_apply_eq_zero ht ε
        (ε.isUnit_sum_range_of_norm_le_one hε h1 n) hx,
      le_of_not_gt fun h2 ↦ hz <| AddChar.eq_zero_of_sum_kirillovTwist_pow_apply_eq_zero ht ε
        (ε.isUnit_sum_range_of_lt_norm hεu h2) hx⟩
  -- The set `{w : 1 ≤ ‖c w‖ ≤ p^n}` is compact, avoids `0`, and so pulls back to a compact subset
  -- of `ℚ_pˣ`.
  set S : Set ℚ_[p] := {w | 1 ≤ ‖c * w‖ ∧ ‖c * w‖ ≤ (p : ℝ) ^ n}
  have hS : IsCompact S := by
    refine (isCompact_closedBall (0 : ℚ_[p]) (‖c‖⁻¹ * (p : ℝ) ^ n)).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_const.mul continuous_id).norm).inter
        (isClosed_le (continuous_const.mul continuous_id).norm continuous_const)) fun w hw ↦ ?_
    rw [mem_closedBall_zero_iff, le_inv_mul_iff₀ (norm_pos_iff.2 hc), ← norm_mul]
    exact hw.2
  have hSval : S ⊆ Set.range ((↑) : ℚ_[p]ˣ → ℚ_[p]) := fun w hw ↦
    ⟨Units.mk0 w fun hw0 ↦ by norm_num [S, hw0] at hw, rfl⟩
  refine HasCompactSupport.intro
    ((Units.isEmbedding_val₀.isInducing.isCompact_preimage_iff hSval).2 hS) fun z hz ↦ ?_
  by_contra hz'
  exact hz ⟨(key z hz').1.le, (key z hz').2⟩

variable (σ : Representation L ℤ_[p]ˣ X)

/-- **A `Γ`-equivariant function of infinite slope lies in `LP_c(ℚ_pˣ, X)^Γ`.** -/
theorem mem_compactKirillovFunctions_of_mem_infiniteSlope (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεu : ∀ z : ℚ_[p], 1 < ‖z‖ → IsUnit (ε z - 1)) {φ : ℚ_[p]ˣ → X}
    (hφσ : ∀ (a : ℤ_[p]ˣ) (x : ℚ_[p]ˣ), φ (padicIntUnitsInclusion p a * x) = σ a (φ x))
    (hφ : φ ∈ (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)).infiniteSlope) :
    φ ∈ σ.compactKirillovFunctions :=
  mem_compactKirillovFunctions_iff.2 ⟨hφσ, hasCompactSupport_of_mem_infiniteSlope ht hε hεu hφ⟩

variable {σ}

/-- **Every function in `LP_c(ℚ_pˣ, X)^Γ` has infinite slope** for the Kirillov action of
`τ(y) = ε(y) e^{t y}`, when `ε` is trivial on `ℤ_p` with `ε(z) - 1` a unit for `‖z‖ > 1` and
`σ_a τ(y) = τ(a y) σ_a`. -/
theorem compactKirillovFunctions_le_infiniteSlope (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεu : ∀ z : ℚ_[p], 1 < ‖z‖ → IsUnit (ε z - 1))
    (h : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
      σ a ((ε.kirillovTwist t ht).restrictScalars L (ofAdd y) v) =
        (ε.kirillovTwist t ht).restrictScalars L (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ a v)) :
    σ.compactKirillovFunctions ≤
      (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)).infiniteSlope := by
  intro φ hφ
  obtain ⟨-, hfin⟩ := mem_compactKirillovFunctions_iff_finite.1 hφ
  obtain ⟨lo, hlo⟩ := hfin.bddBelow
  obtain ⟨hi, hhi⟩ := hfin.bddAbove
  -- The finitely many nonzero values `φ (p^j)` are killed by a common power of `t`.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ j : ℤ, t ^ k • φ (padicPrimeUnit p ^ j) = 0 := by
    choose kf hkf using fun j : ℤ ↦ ht (φ (padicPrimeUnit p ^ j))
    refine ⟨hfin.toFinset.sup kf, fun j ↦ ?_⟩
    by_cases hj : φ (padicPrimeUnit p ^ j) = 0
    · rw [hj, smul_zero]
    rw [← Nat.sub_add_cancel (Finset.le_sup (hfin.mem_toFinset.2 hj)), pow_add, mul_smul, hkf,
      smul_zero]
  set ρ := kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)
  set n := (hi + 1 - lo).toNat
  refine (mem_infiniteSlope_iff _).2 ⟨n, k, hi + 1, ?_⟩
  -- The image of `φ` lies in `LP(ℚ_pˣ, X)^Γ`, so it suffices to evaluate it at the powers of `p`.
  have hmem (l : ℕ) {ψ : ℚ_[p]ˣ → X} (hψ : ψ ∈ σ.kirillovFunctions) :
      ((∑ i ∈ range (p ^ n), ρ (inl (ofAdd (i : ℚ_[p])))) ^ l) ψ ∈ σ.kirillovFunctions := by
    induction l with
    | zero => simpa using hψ
    | succ l ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun i _ ↦ kirillovAction_apply_mem_kirillovFunctions σ h _ ih
  refine ext_of_mem_kirillovFunctions (hmem k (kirillovAction_apply_mem_kirillovFunctions σ h _
    (compactKirillovFunctions_le_kirillovFunctions σ hφ))) (zero_mem _) fun j ↦ ?_
  rw [sum_pow_apply_padicPhi_zpow_apply, ← zpow_add, Pi.zero_apply]
  by_cases hj : φ (padicPrimeUnit p ^ (hi + 1 + j)) = 0
  · rw [hj, map_zero]
  -- `lo ≤ hi + 1 + j ≤ hi`, so `1 < ‖p^j‖ ≤ p^n` and `T_n(p^j)` has vanishing character sum.
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have h1 := hlo hj
  have h2 := hhi hj
  have hnorm : ‖((padicPrimeUnit p ^ j : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ) ^ (-j) := by
    rw [Units.val_zpow_eq_zpow_val, coe_padicPrimeUnit, Padic.norm_p_zpow]
  refine AddChar.sum_kirillovTwist_pow_apply_eq_zero ht ε
    (ε.sum_range_eq_zero hε hεu ?_ ?_) (hk _)
  · rw [hnorm]
    exact one_lt_zpow₀ hp (by omega)
  · rw [hnorm, ← zpow_natCast]
    exact zpow_le_zpow_right₀ hp.le (by omega)

/-- **The functions of infinite slope in `LP(ℚ_pˣ, X)^Γ` form `LP_c(ℚ_pˣ, X)^Γ`.** Let `ε` be
trivial on `ℤ_p` with `ε(z) - 1` a unit for `‖z‖ > 1`, and let `σ_a τ(y) = τ(a y) σ_a` for
`τ(y) = ε(y) e^{t y}`. -/
theorem infiniteSlope_inf_kirillovFunctions (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεu : ∀ z : ℚ_[p], 1 < ‖z‖ → IsUnit (ε z - 1))
    (h : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
      σ a ((ε.kirillovTwist t ht).restrictScalars L (ofAdd y) v) =
        (ε.kirillovTwist t ht).restrictScalars L (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ a v)) :
    (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)).infiniteSlope ⊓
      σ.kirillovFunctions = σ.compactKirillovFunctions :=
  le_antisymm (fun _ hφ ↦ mem_compactKirillovFunctions_of_mem_infiniteSlope ht σ hε hεu
      (mem_kirillovFunctions_iff.1 hφ.2).1 hφ.1)
    (le_inf (compactKirillovFunctions_le_infiniteSlope ht hε hεu h)
      (compactKirillovFunctions_le_kirillovFunctions σ))

/-- **A function in `LP(ℚ_pˣ, X)^Γ` has infinite slope exactly when it lies in
`LP_c(ℚ_pˣ, X)^Γ`.** -/
theorem mem_infiniteSlope_iff_mem_compactKirillovFunctions (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεu : ∀ z : ℚ_[p], 1 < ‖z‖ → IsUnit (ε z - 1))
    (h : ∀ (a : ℤ_[p]ˣ) (y : ℚ_[p]) (v : X),
      σ a ((ε.kirillovTwist t ht).restrictScalars L (ofAdd y) v) =
        (ε.kirillovTwist t ht).restrictScalars L (ofAdd (((a : ℤ_[p]) : ℚ_[p]) * y)) (σ a v))
    {φ : ℚ_[p]ˣ → X} (hφ : φ ∈ σ.kirillovFunctions) :
    φ ∈ (kirillovAction ((ε.kirillovTwist t ht).restrictScalars L)).infiniteSlope ↔
      φ ∈ σ.compactKirillovFunctions := by
  rw [← infiniteSlope_inf_kirillovFunctions ht hε hεu h, Submodule.mem_inf, and_iff_left hφ]

end InfiniteSlope

end Representation
