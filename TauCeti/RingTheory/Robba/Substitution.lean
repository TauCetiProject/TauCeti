/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Robba.ClosedAnnulus
public import TauCeti.RingTheory.Robba.Map
public import TauCeti.RingTheory.Robba.OpenDisc
import TauCeti.Analysis.Normed.Ring.MulUnit
import TauCeti.Analysis.Normed.Ring.Ultra
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Substitution in the Robba ring

Let `K` be a complete ultrametric normed field and `u` an element of the Robba ring of `K`. This
file constructs the substitution `f(t) ↦ f(u)` for the series `u` that behave near the boundary
`|t| = 1` like a monomial `c t^q` with `‖c‖ = 1` and `q ≥ 1`.

A Laurent series `a` has *dominant term of degree `q`* on the circle `|t| = ρ`
(`TauCeti.HasDominantTerm ρ q a`) if it converges there and the Gauss norm of the sum of its other
terms is strictly smaller than `‖a_q‖ ρ^q`. If `u` has dominant term of degree `q ≥ 1` with
`‖u_q‖ = 1` on all circles of radius close to `1`, then `u` is a unit of the Robba ring and
`∑ₙ aₙ uⁿ` converges for every `f = ∑ₙ aₙ tⁿ` in the Robba ring. The resulting endomorphism
`TauCeti.RobbaRing.subst` changes the radius from `ρ` to `ρ^q` and is an isometry for the
corresponding Gauss norms: `|f(u)|_ρ = |f|_(ρ^q)`. Frobenius lifts are of this form, with `q` a
power of the residue characteristic, and so are the automorphisms `t ↦ (1 + t)^a - 1`, with `q = 1`.

## Main definitions

* `TauCeti.HasDominantTerm`: one term of a Laurent series is strictly larger than all others on a
  circle.
* `TauCeti.RobbaRing.IsSubstParameter q u`: near the boundary, `u` has dominant term of degree
  `q ≥ 1`, with coefficient of norm one.
* `TauCeti.RobbaRing.subst`: the substitution `f(t) ↦ f(u)`, as a homomorphism of `K`-algebras.

## Main results

* `TauCeti.RobbaRing.IsSubstParameter.isUnit`: a substitution parameter is a unit.
* `TauCeti.RobbaRing.hasSum_coe_subst`: the coefficients of `f(u)` are the sums of those of the
  series `aₙ uⁿ`.
* `TauCeti.RobbaRing.laurentGaussNorm_subst`: `|f(u)|_ρ = |f|_(ρ^q)`.
* `TauCeti.RobbaRing.subst_mem_annulus`: the change of the annulus of convergence.
* `TauCeti.RobbaRing.subst_injective`: substitution is injective.
* `TauCeti.RobbaRing.laurentGaussNorm_one_subst`, `TauCeti.RobbaRing.subst_mem_bounded`,
  `TauCeti.RobbaRing.subst_mem_integral`: substitution respects bounded and integral series.
* `TauCeti.RobbaRing.subst_comp_subst_eq_of_eq`, `TauCeti.RobbaRing.subst_comp_subst_of_eq`: a
  composite of substitutions is determined by the image of `t`.
* `TauCeti.RobbaRing.subst_ofOnOpenDisc`: on power series on the open unit disc, and for a parameter
  which is a power series without constant term, substitution is the formal substitution.

## References

* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), §2.3.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §4.3, for Frobenius lifts of this form.
-/

public section

open Filter Topology
open scoped PowerSeries

namespace TauCeti

/-! ### Dominant terms -/

section DominantTerm

variable {R : Type*} [SeminormedAddGroup R] {ρ : ℝ} {q : ℤ} {a : ℤ → R}

/-- On the circle `|t| = ρ`, the series `∑ₙ aₙ tⁿ` converges and its term of degree `q` is strictly
larger than the Gauss norm of the sum of all other terms. -/
structure HasDominantTerm (ρ : ℝ) (q : ℤ) (a : ℤ → R) : Prop where
  /-- The series converges on the circle. -/
  convergesAt : LaurentConvergesAt ρ a
  /-- The other terms are strictly smaller than the term of degree `q`. -/
  sub_lt : laurentGaussNorm ρ (a - Pi.single q (a q)) < ‖a q‖ * ρ ^ q

/-- To verify that the term of degree `q` is dominant it suffices to bound the other terms by a
constant smaller than it. -/
theorem HasDominantTerm.of_forall_le {C : ℝ} (ha : LaurentConvergesAt ρ a)
    (hC : C < ‖a q‖ * ρ ^ q) (hC₀ : 0 ≤ C) (h : ∀ n ≠ q, ‖a n‖ * ρ ^ n ≤ C) :
    HasDominantTerm ρ q a := by
  refine ⟨ha, (laurentGaussNorm_le fun n ↦ ?_).trans_lt hC⟩
  obtain rfl | hn := eq_or_ne n q
  · simpa using hC₀
  · simpa [Pi.single_eq_of_ne hn] using h n hn

/-- The coefficient of a dominant term is nonzero. -/
theorem HasDominantTerm.norm_coeff_ne_zero (h : HasDominantTerm ρ q a) : ‖a q‖ ≠ 0 := fun h0 ↦ by
  have := h.sub_lt
  rw [h0, zero_mul] at this
  exact this.not_ge (laurentGaussNorm_nonneg _ _)

end DominantTerm

/-! ### Substitution on a circle -/

section Circle

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {ρ τ : ℝ}
  [hρ : Fact (0 < ρ)] [hτ : Fact (0 < τ)] {q : ℤ}

open ClosedAnnulusRing

/-- The units `cⁿ t^(n q)` of the ring of series on a circle. -/
private noncomputable def monomialUnits (q : ℤ) (c : Kˣ) :
    Multiplicative ℤ →* (ClosedAnnulusRing K ρ ρ)ˣ :=
  MonoidHom.toHomUnits
    { toFun n := monomial (n.toAdd * q) ((c ^ n.toAdd : Kˣ) : K)
      map_one' := by simp
      map_mul' m n := by simp [add_mul, zpow_add] }

private theorem coe_monomialUnits_zpow (c : Kˣ) (n : ℤ) :
    ((monomialUnits (ρ := ρ) q c (.ofAdd 1) ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) :
      ClosedAnnulusRing K ρ ρ) = monomial (n * q) ((c : K) ^ n) := by
  rw [← map_zpow, ← ofAdd_zsmul]
  simp [monomialUnits]

/-- Multiplication by a power of a monomial scales the norm. -/
private theorem norm_monomialUnits_zpow_mul (c : Kˣ) (n : ℤ) (f : ClosedAnnulusRing K ρ ρ) :
    ‖((monomialUnits q c (.ofAdd 1) ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) :
      ClosedAnnulusRing K ρ ρ) * f‖ = (‖(c : K)‖ * ρ ^ q) ^ n * ‖f‖ := by
  have hM (n : ℤ) : ‖((monomialUnits q c (.ofAdd 1) ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) :
      ClosedAnnulusRing K ρ ρ)‖ = (‖(c : K)‖ * ρ ^ q) ^ n := by
    rw [coe_monomialUnits_zpow, norm_monomial, max_self, norm_zpow, mul_zpow, ← zpow_mul,
      mul_comm n q]
  have h : IsNormMulUnit ((monomialUnits q c (.ofAdd 1) ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) :
      ClosedAnnulusRing K ρ ρ) := by
    rw [Units.isNormMulUnit_iff_norm_inv, ← zpow_neg, hM, hM, zpow_neg]
  rw [h.norm_mul, hM]

/-- The powers of a unit with dominant term `c t^q` are uniformly close to the powers of
`c t^q`. -/
private theorem exists_norm_zpow_sub_zpow_le {w : (ClosedAnnulusRing K ρ ρ)ˣ} {c : Kˣ}
    (hc : ((w : ClosedAnnulusRing K ρ ρ) : ℤ → K) q = c)
    (h : HasDominantTerm ρ q ((w : ClosedAnnulusRing K ρ ρ) : ℤ → K)) :
    ∃ δ < 1, 0 ≤ δ ∧ ∀ n : ℤ, ‖((w ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) -
      ((monomialUnits q c (.ofAdd 1) ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) :
        ClosedAnnulusRing K ρ ρ)‖ ≤ (‖(c : K)‖ * ρ ^ q) ^ n * δ := by
  set M := monomialUnits (ρ := ρ) q c (.ofAdd 1) with hMdef
  have hM : (M : ClosedAnnulusRing K ρ ρ) = monomial q (c : K) := by
    simpa using coe_monomialUnits_zpow (ρ := ρ) (q := q) c 1
  obtain ⟨x, rfl⟩ : ∃ x, w = M * x := ⟨M⁻¹ * w, by simp⟩
  have hpos : 0 < ‖(c : K)‖ * ρ ^ q :=
    mul_pos (norm_pos_iff.2 c.ne_zero) (zpow_pos hρ.out q)
  have hx : ‖(x : ClosedAnnulusRing K ρ ρ) - 1‖ < 1 := by
    have h1 := norm_monomialUnits_zpow_mul (ρ := ρ) (q := q) c 1 ((x : ClosedAnnulusRing K ρ ρ) - 1)
    rw [zpow_one, zpow_one, ← hMdef, mul_sub, mul_one, ← Units.val_mul] at h1
    have h2 : ‖((M * x : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) - M‖ <
        ‖(c : K)‖ * ρ ^ q := by
      have := h.sub_lt
      rw [hc] at this
      rwa [norm_def, max_self, coe_sub, hM, coe_monomial]
    rw [h1] at h2
    exact (mul_lt_iff_lt_one_right hpos).1 h2
  have hx₁ : ‖(x : ClosedAnnulusRing K ρ ρ)‖ = 1 :=
    norm_eq_one_of_norm_one_sub_lt_one (by rwa [norm_sub_rev])
  have hxm : IsNormMulUnit (x : ClosedAnnulusRing K ρ ρ) := by
    simpa using isNormMulUnit_one_add hx
  have hxi : ‖((x⁻¹ : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ)‖ = 1 := by
    rw [(Units.isNormMulUnit_iff_norm_inv x).1 hxm, hx₁, inv_one]
  have hxi' : ‖((x⁻¹ : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) - 1‖ ≤
      ‖(x : ClosedAnnulusRing K ρ ρ) - 1‖ := by
    have : ((x⁻¹ : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) - 1 =
        ((x⁻¹ : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) * (1 - x) := by
      simp [mul_sub]
    rw [this, norm_sub_rev _ (1 : ClosedAnnulusRing K ρ ρ)]
    exact (norm_mul_le _ _).trans_eq (by rw [hxi, one_mul])
  refine ⟨_, hx, norm_nonneg _, fun n ↦ ?_⟩
  have hfac : (((M * x) ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) -
      ((M ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) =
      ((M ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) *
        (((x ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) - 1) := by
    rw [mul_zpow, Units.val_mul, mul_sub, mul_one]
  rw [hfac, norm_monomialUnits_zpow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_pos hpos n).le
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using norm_pow_sub_one_le_norm_sub_one hx₁.le k
  · simpa using (norm_pow_sub_one_le_norm_sub_one hxi.le k).trans hxi'

/-- The value of `f` at the monomial `c t^q` has at least the norm of `f` on the circle
`|t| = ‖c‖ ρ^q`: its coefficients are `aₙ cⁿ`. -/
private theorem norm_le_norm_lift_monomialUnits (hq : q ≠ 0) {c : Kˣ}
    (hc : ‖(c : K)‖ * ρ ^ q = τ)
    (hM : ‖(monomialUnits (ρ := ρ) q c (.ofAdd 1) : ClosedAnnulusRing K ρ ρ)‖ ≤ τ)
    (hM' : ‖(((monomialUnits (ρ := ρ) q c (.ofAdd 1))⁻¹ : (ClosedAnnulusRing K ρ ρ)ˣ) :
      ClosedAnnulusRing K ρ ρ)‖ ≤ τ⁻¹) (f : ClosedAnnulusRing K τ τ) :
    ‖f‖ ≤ ‖lift (monomialUnits (ρ := ρ) q c (.ofAdd 1)) hM hM' f‖ := by
  set M := monomialUnits (ρ := ρ) q c (.ofAdd 1)
  refine norm_le_iff.2 fun n ↦ ?_
  have hcoeff : ((lift M hM hM' f : ClosedAnnulusRing K ρ ρ) : ℤ → K) (n * q) =
      (f : ℤ → K) n * (c : K) ^ n := by
    rw [← coeffCLM_apply]
    refine ((hasSum_lift M hM hM' f).mapL (coeffCLM (n * q))).unique ?_
    convert hasSum_single (f := fun m : ℤ ↦ coeffCLM (n * q) ((f : ℤ → K) m •
      ((M ^ m : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ))) n fun m hm ↦ ?_ using 1
    · simp [M, coe_monomialUnits_zpow]
    · have : n * q ≠ m * q := fun h ↦ hm (mul_right_cancel₀ hq h).symm
      simp [M, coe_monomialUnits_zpow, Pi.single_eq_of_ne this]
  have hle := (norm_coeff_mul_zpow_le (lift M hM hM' f) (n * q)).1
  rw [hcoeff, norm_mul, norm_zpow, mul_assoc, mul_comm n q, zpow_mul, ← mul_zpow, hc] at hle
  exact ⟨hle, hle⟩

/-- **Substitution on a circle.** If `w` is a unit of the ring of series on `|t| = ρ` with dominant
term `c t^q`, `q ≠ 0`, then `f(t) ↦ f(w)` is an isometric homomorphism from the series on
`|t| = ‖c‖ ρ^q` to the series on `|t| = ρ`. -/
private theorem exists_isometric_lift (hq : q ≠ 0) {w : (ClosedAnnulusRing K ρ ρ)ˣ}
    (h : HasDominantTerm ρ q ((w : ClosedAnnulusRing K ρ ρ) : ℤ → K))
    (hτw : ‖((w : ClosedAnnulusRing K ρ ρ) : ℤ → K) q‖ * ρ ^ q = τ) :
    ∃ L : ClosedAnnulusRing K τ τ →ₐ[K] ClosedAnnulusRing K ρ ρ, (∀ f, ‖L f‖ = ‖f‖) ∧
      ∀ f : ClosedAnnulusRing K τ τ, HasSum (fun n : ℤ ↦ (f : ℤ → K) n •
        ((w ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ)) (L f) := by
  obtain ⟨c, hc⟩ : ∃ c : Kˣ, ((w : ClosedAnnulusRing K ρ ρ) : ℤ → K) q = c :=
    ⟨Units.mk0 _ (norm_ne_zero_iff.1 h.norm_coeff_ne_zero), rfl⟩
  obtain ⟨δ, hδ₁, hδ₀, hδ⟩ := exists_norm_zpow_sub_zpow_le hc h
  rw [hc] at hτw
  rw [hτw] at hδ
  set M := monomialUnits (ρ := ρ) q c (.ofAdd 1)
  have hMn (n : ℤ) : ‖((M ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ)‖ =
      τ ^ n := by
    simpa [hτw] using norm_monomialUnits_zpow_mul (ρ := ρ) (q := q) c n 1
  have hwn (n : ℤ) : ‖((w ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ)‖ ≤
      τ ^ n := by
    have := IsUltrametricDist.norm_add_le_max
      (((w ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) -
        ((M ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ))
      ((M ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ)
    rw [sub_add_cancel] at this
    exact this.trans (max_le ((hδ n).trans
      (mul_le_of_le_one_right (zpow_pos hτ.out n).le hδ₁.le)) (hMn n).le)
  have hw := by simpa using hwn 1
  have hw' := by simpa using hwn (-1)
  have hM := by simpa using (hMn 1).le
  have hM' := by simpa using (hMn (-1)).le
  refine ⟨lift w hw hw', fun f ↦ ?_, hasSum_lift w hw hw'⟩
  have hmono : ‖f‖ ≤ ‖lift M hM hM' f‖ := norm_le_norm_lift_monomialUnits hq hτw hM hM' f
  -- The two values differ by less than the norm of `f`.
  have hdiff : ‖lift w hw hw' f - lift M hM hM' f‖ ≤ δ * ‖f‖ := by
    rw [← ((hasSum_lift w hw hw' f).sub (hasSum_lift M hM hM' f)).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (mul_nonneg hδ₀ (norm_nonneg f)) fun n ↦ ?_
    rw [← smul_sub, norm_smul]
    calc ‖(f : ℤ → K) n‖ * _ ≤ ‖(f : ℤ → K) n‖ * (τ ^ n * δ) :=
          mul_le_mul_of_nonneg_left (hδ n) (norm_nonneg _)
      _ = δ * (‖(f : ℤ → K) n‖ * τ ^ n) := by ring
      _ ≤ δ * ‖f‖ := mul_le_mul_of_nonneg_left (norm_coeff_mul_zpow_le f n).1 hδ₀
  refine (norm_lift_le w hw hw' f).antisymm ?_
  obtain rfl | hf := eq_or_ne f 0
  · simp
  have hlt : δ * ‖f‖ < ‖f‖ := mul_lt_of_lt_one_left (norm_pos_iff.2 hf) hδ₁
  have hmax := IsUltrametricDist.norm_add_le_max (lift w hw hw' f)
    (lift M hM hM' f - lift w hw hw' f)
  rw [add_sub_cancel, norm_sub_rev] at hmax
  exact ((le_max_iff.1 (hmono.trans hmax)).resolve_right (hdiff.trans_lt hlt).not_ge)

end Circle

namespace RobbaRing

open IsConvolutionRing

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-! ### Units on an annulus -/

section Unit

variable {u : RobbaRing K} {q : ℤ} {s : ℝ}

/-- A series with a dominant term on every circle of the annulus `s < |t| < 1` converges there. -/
theorem mem_annulus_of_hasDominantTerm
    (h : ∀ ρ, 0 < ρ → s < ρ → ρ < 1 → HasDominantTerm ρ q (u : ℤ → K)) : u ∈ annulus K s :=
  mem_annulus.2 <| mem_annularCoeff.2 fun ρ h₀ hs h₁ ↦ (h ρ h₀ hs h₁).convergesAt

/-- If the restrictions of `y` to all circles in the annulus `s < |t| < 1` have norm less than one,
then `1 - y` is a unit on the annulus: its inverse is the geometric series. -/
private theorem isUnit_one_sub_annulus (hs : s < 1) (y : annulus K s)
    (hy : ∀ ρ, 0 < ρ → s < ρ → ρ < 1 → laurentGaussNorm ρ ((y : RobbaRing K) : ℤ → K) < 1) :
    IsUnit (1 - y) := by
  -- On each circle the geometric series has the coefficients `∑ₖ (yᵏ)ₘ`, whatever the radius.
  have key (ρ : ℝ) [Fact (0 < ρ)] (hsρ : s < ρ) (hρ₁ : ρ < 1) :
      ∃ G : ClosedAnnulusRing K ρ ρ, (1 - annulusToClosedAnnulus hsρ le_rfl hρ₁ y) * G = 1 ∧
        (G : ℤ → K) = fun m ↦ ∑' k : ℕ, (((y ^ k : annulus K s) : RobbaRing K) : ℤ → K) m := by
    have hlt : ‖annulusToClosedAnnulus hsρ le_rfl hρ₁ y‖ < 1 := by
      rw [ClosedAnnulusRing.norm_def, max_self, coe_annulusToClosedAnnulus]
      exact hy ρ Fact.out hsρ hρ₁
    obtain ⟨G, hG, hsum⟩ : ∃ G : ClosedAnnulusRing K ρ ρ,
        (1 - annulusToClosedAnnulus hsρ le_rfl hρ₁ y) * G = 1 ∧
          HasSum (fun k : ℕ ↦ annulusToClosedAnnulus hsρ le_rfl hρ₁ y ^ k) G :=
      ⟨_, mul_neg_geom_series _ hlt, (summable_geometric_of_norm_lt_one hlt).hasSum⟩
    refine ⟨G, hG, funext fun m ↦ (HasSum.tsum_eq ?_).symm⟩
    simpa only [← map_pow, ClosedAnnulusRing.coeffCLM_apply, coe_annulusToClosedAnnulus] using
      hsum.mapL (ClosedAnnulusRing.coeffCLM m)
  have hmem : (fun m ↦ ∑' k : ℕ, (((y ^ k : annulus K s) : RobbaRing K) : ℤ → K) m) ∈
      annularCoeff K s := mem_annularCoeff.2 fun ρ h₀ hsρ hρ₁ ↦ by
    have : Fact (0 < ρ) := ⟨h₀⟩
    obtain ⟨G, -, hG⟩ := key ρ hsρ hρ₁
    exact hG ▸ (mem_closedAnnulusCoeff.1 G.coeff_mem).1
  obtain ⟨ρ, hρ, hρ₁⟩ := exists_between (max_lt hs zero_lt_one)
  have : Fact (0 < ρ) := ⟨(le_max_right _ _).trans_lt hρ⟩
  have hsρ := (le_max_left _ _).trans_lt hρ
  obtain ⟨G, hG₁, hG⟩ := key ρ hsρ hρ₁
  let g : annulus K s := ⟨⟨_, annularCoeff_le_robbaCoeff hs hmem⟩, mem_annulus.2 hmem⟩
  have hg : annulusToClosedAnnulus hsρ le_rfl hρ₁ g = G :=
    ClosedAnnulusRing.ext fun m ↦ by rw [coe_annulusToClosedAnnulus, hG]
  exact .of_mul_eq_one g (annulusToClosedAnnulus_injective hsρ le_rfl hρ₁ (by
    rw [map_mul, map_sub, map_one, hg, hG₁]))

/-- **A series with a dominant term is a unit**: if `u` has dominant term of degree `q` on every
circle of the annulus `s < |t| < 1`, then it is invertible in the ring of series converging
there. -/
theorem isUnit_annulus_of_hasDominantTerm (hs : s < 1)
    (h : ∀ ρ, 0 < ρ → s < ρ → ρ < 1 → HasDominantTerm ρ q (u : ℤ → K)) :
    IsUnit (⟨u, mem_annulus_of_hasDominantTerm h⟩ : annulus K s) := by
  obtain ⟨ρ₀, hρ₀, hρ₀₁⟩ := exists_between (max_lt hs zero_lt_one)
  have hc : (u : ℤ → K) q ≠ 0 := norm_ne_zero_iff.1 (h ρ₀ ((le_max_right _ _).trans_lt hρ₀)
    ((le_max_left _ _).trans_lt hρ₀) hρ₀₁).norm_coeff_ne_zero
  set U : annulus K s := ⟨u, mem_annulus_of_hasDominantTerm h⟩
  let m : annulus K s := ⟨monomial (-q) ((u : ℤ → K) q)⁻¹, monomial_mem_annulus s _ _⟩
  suffices IsUnit (1 - (1 - m * U)) by
    rw [sub_sub_cancel] at this
    exact isUnit_of_mul_isUnit_right this
  refine isUnit_one_sub_annulus hs _ fun ρ h₀ hsρ hρ₁ ↦ ?_
  have hfac : ((1 - m * U : annulus K s) : RobbaRing K) =
      monomial (-q) 1 * -(((u : ℤ → K) q)⁻¹ • (u - monomial q ((u : ℤ → K) q))) := by
    have hm : (monomial (-q) ((u : ℤ → K) q)⁻¹ : RobbaRing K) =
        ((u : ℤ → K) q)⁻¹ • monomial (-q) 1 := by simp
    have h1 : (1 : RobbaRing K) =
        monomial (-q) 1 * (((u : ℤ → K) q)⁻¹ • monomial q ((u : ℤ → K) q)) := by simp [hc]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one, m, U, hm]
    conv_lhs => rw [h1]
    rw [smul_sub, neg_sub, mul_sub, smul_mul_assoc, mul_smul_comm (_⁻¹) (monomial (-q) 1) u]
  have hd := h ρ h₀ hsρ hρ₁
  rw [hfac, laurentGaussNorm_monomial_mul h₀, Submodule.coe_neg, laurentGaussNorm_neg,
    Submodule.coe_smul, Submodule.coe_sub, coe_monomial, zpow_neg,
    inv_mul_lt_one₀ (zpow_pos h₀ q)]
  refine (laurentGaussNorm_smul_le h₀.le (hd.convergesAt.sub
    (laurentConvergesAt_single ρ q _)).bddAbove _).trans_lt ?_
  rw [norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 hc)]
  exact hd.sub_lt

end Unit

/-! ### Substitution parameters -/

/-- An element `u` of the Robba ring is a *substitution parameter* of degree `q ≥ 1` if its
coefficient of degree `q` has norm one and gives the dominant term of `u` on every circle `|t| = ρ`
with `ρ < 1` close enough to `1`. -/
structure IsSubstParameter (q : ℕ) (u : RobbaRing K) : Prop where
  /-- The degree is positive. -/
  pos : 0 < q
  /-- The coefficient of the dominant term has norm one. -/
  norm_coeff : ‖(u : ℤ → K) q‖ = 1
  /-- The term of degree `q` is dominant near the boundary. -/
  eventually_hasDominantTerm : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), HasDominantTerm ρ q (u : ℤ → K)

variable {u v : RobbaRing K} {q q' : ℕ} {r s ρ : ℝ}

namespace IsSubstParameter

/-- A monomial `c t^q` with `‖c‖ = 1` and `q ≥ 1` is a substitution parameter. -/
theorem monomial (hq : 0 < q) {c : K} (hc : ‖c‖ = 1) :
    IsSubstParameter q (IsConvolutionRing.monomial q c : RobbaRing K) where
  pos := hq
  norm_coeff := by simpa
  eventually_hasDominantTerm := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    rw [coe_monomial]
    exact ⟨laurentConvergesAt_single _ _ _, by simpa [hc] using pow_pos hρ.1 q⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- The term of degree `q` of a substitution parameter is dominant on a whole annulus
`s < |t| < 1`. -/
theorem exists_forall_hasDominantTerm (h : IsSubstParameter q u) :
    ∃ s < 1, ∀ ρ, 0 < ρ → s < ρ → ρ < 1 → HasDominantTerm ρ q (u : ℤ → K) := by
  obtain ⟨s, hs, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h.eventually_hasDominantTerm
  exact ⟨s, hs, fun ρ _ hsρ hρ₁ ↦ hsub ⟨hsρ, hρ₁⟩⟩

/-- A substitution parameter is a unit of the Robba ring. -/
theorem isUnit (h : IsSubstParameter q u) : IsUnit u := by
  obtain ⟨s, hs, hdom⟩ := h.exists_forall_hasDominantTerm
  exact (isUnit_annulus_of_hasDominantTerm hs hdom).map (annulus K s).val

/-- Extension of coefficients along an isometry preserves substitution parameters. -/
theorem map {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] {σ : K →+* L}
    (hσ : Isometry σ) (h : IsSubstParameter q u) : IsSubstParameter q (RobbaRing.map σ hσ u) where
  pos := h.pos
  norm_coeff := by rw [coe_map_apply, hσ.norm_map_of_map_zero (map_zero σ), h.norm_coeff]
  eventually_hasDominantTerm := by
    filter_upwards [h.eventually_hasDominantTerm] with ρ hρ
    refine ⟨(laurentConvergesAt_map_iff hσ).2 hρ.convergesAt, ?_⟩
    have := hρ.sub_lt
    rw [← coe_monomial (S := robbaCoeff K), ← Submodule.coe_sub, ← laurentGaussNorm_map hσ,
      map_sub, map_monomial] at this
    simpa [hσ.norm_map_of_map_zero (map_zero σ)] using this

end IsSubstParameter

/-! ### The substitution homomorphism -/

/-- Substitution on the circle of radius `ρ`, written with the powers of `u` in the Robba ring. -/
private theorem exists_circle_subst (hq : 0 < q) (hu₁ : ‖(u : ℤ → K) q‖ = 1) (hs : s < 1)
    (hdom : ∀ ρ, 0 < ρ → s < ρ → ρ < 1 → HasDominantTerm ρ q (u : ℤ → K))
    (U : (RobbaRing K)ˣ) (hU : (U : RobbaRing K) = u) [Fact (0 < ρ)] [Fact (0 < ρ ^ q)]
    (hsρ : s < ρ) (hρ₁ : ρ < 1) :
    ∃ (L : ClosedAnnulusRing K (ρ ^ q) (ρ ^ q) →ₐ[K] ClosedAnnulusRing K ρ ρ)
      (W : ℤ → ClosedAnnulusRing K ρ ρ), (∀ f, ‖L f‖ = ‖f‖) ∧
        (∀ n, (W n : ℤ → K) = ((U ^ n : (RobbaRing K)ˣ) : RobbaRing K)) ∧
        ∀ f : ClosedAnnulusRing K (ρ ^ q) (ρ ^ q),
          HasSum (fun n : ℤ ↦ (f : ℤ → K) n • W n) (L f) := by
  obtain ⟨V, hV⟩ := isUnit_annulus_of_hasDominantTerm hs hdom
  have hVU : Units.map ((annulus K s).val : annulus K s →* RobbaRing K) V = U :=
    Units.ext (by simp [hV, hU])
  set w := Units.map (annulusToClosedAnnulus (R := K) hsρ le_rfl hρ₁ :
    annulus K s →* ClosedAnnulusRing K ρ ρ) V with hw
  have hwn (n : ℤ) : (((w ^ n : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) : ℤ → K) =
      ((U ^ n : (RobbaRing K)ˣ) : RobbaRing K) := by
    rw [hw, ← map_zpow, ← hVU, ← map_zpow, Units.coe_map, Units.coe_map]
    exact coe_annulusToClosedAnnulus hsρ le_rfl hρ₁ _
  have hw₁ : ((w : ClosedAnnulusRing K ρ ρ) : ℤ → K) = u := by simpa [hU] using hwn 1
  obtain ⟨L, hL, hsum⟩ := exists_isometric_lift (τ := ρ ^ q) (q := (q : ℤ))
    (by exact_mod_cast hq.ne') (w := w) (hw₁ ▸ hdom ρ Fact.out hsρ hρ₁)
    (by rw [hw₁, hu₁, one_mul, zpow_natCast])
  exact ⟨L, _, hL, hwn, hsum⟩

/-- The coefficients of `∑ₙ aₙ uⁿ`. -/
private noncomputable def substCoeff (U : (RobbaRing K)ˣ) (a : ℤ → K) (m : ℤ) : K :=
  ∑' n : ℤ, a n * (((U ^ n : (RobbaRing K)ˣ) : RobbaRing K) : ℤ → K) m

/-- `exists_circle_subst` in terms of `substCoeff`. -/
private theorem exists_circle_substCoeff (hq : 0 < q) (hu₁ : ‖(u : ℤ → K) q‖ = 1) (hs : s < 1)
    (hdom : ∀ ρ, 0 < ρ → s < ρ → ρ < 1 → HasDominantTerm ρ q (u : ℤ → K))
    (U : (RobbaRing K)ˣ) (hU : (U : RobbaRing K) = u) [Fact (0 < ρ)] [Fact (0 < ρ ^ q)]
    (hsρ : s < ρ) (hρ₁ : ρ < 1) :
    ∃ L : ClosedAnnulusRing K (ρ ^ q) (ρ ^ q) →ₐ[K] ClosedAnnulusRing K ρ ρ,
      (∀ f, ‖L f‖ = ‖f‖) ∧ ∀ f : ClosedAnnulusRing K (ρ ^ q) (ρ ^ q),
        (L f : ℤ → K) = substCoeff U f ∧ ∀ m, Summable fun n : ℤ ↦
          (f : ℤ → K) n * (((U ^ n : (RobbaRing K)ˣ) : RobbaRing K) : ℤ → K) m := by
  obtain ⟨L, W, hL, hW, hsum⟩ := exists_circle_subst hq hu₁ hs hdom U hU hsρ hρ₁
  have h (f : ClosedAnnulusRing K (ρ ^ q) (ρ ^ q)) (m : ℤ) : HasSum (fun n : ℤ ↦
      (f : ℤ → K) n * (((U ^ n : (RobbaRing K)ˣ) : RobbaRing K) : ℤ → K) m) ((L f : ℤ → K) m) := by
    simpa [hW] using (hsum f).mapL (ClosedAnnulusRing.coeffCLM m)
  exact ⟨L, hL, fun f ↦ ⟨funext fun m ↦ (h f m).tsum_eq.symm, fun m ↦ (h f m).summable⟩⟩

/-- Raising to a positive power preserves the approach to `1` from the left. -/
private theorem tendsto_pow_nhdsLT_one (hq : 0 < q) :
    Tendsto (fun ρ : ℝ ↦ ρ ^ q) (𝓝[<] 1) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_pow q).tendsto' 1 1 (one_pow q)).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    exact pow_lt_one₀ hρ.1.le hρ.2 hq.ne'

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem eventually_convergesAt_pow (hq : 0 < q) (f : RobbaRing K) :
    ∀ᶠ ρ in 𝓝[<] (1 : ℝ), LaurentConvergesAt (ρ ^ q) (f : ℤ → K) :=
  (tendsto_pow_nhdsLT_one hq).eventually (mem_robbaCoeff_iff_eventually.1 f.property)

/-- A family converging on the circle `|t| = ρ` as an element of the ring of series there. -/
private def toCircle {ρ : ℝ} (a : ℤ → K) (ha : LaurentConvergesAt ρ a) : ClosedAnnulusRing K ρ ρ :=
  .ofCoeffs a (mem_closedAnnulusCoeff.2 ⟨ha, ha⟩)

omit [IsUltrametricDist K] [CompleteSpace K] in
@[simp]
private theorem coe_toCircle {ρ : ℝ} (a : ℤ → K) (ha : LaurentConvergesAt ρ a) :
    (toCircle a ha : ℤ → K) = a := (rfl)

/-- The change of radius and norm of `∑ₙ aₙ uⁿ` on one circle. -/
private theorem laurentGaussNorm_substCoeff (hq : 0 < q) (hu₁ : ‖(u : ℤ → K) q‖ = 1) (hs : s < 1)
    (hdom : ∀ ρ, 0 < ρ → s < ρ → ρ < 1 → HasDominantTerm ρ q (u : ℤ → K))
    (U : (RobbaRing K)ˣ) (hU : (U : RobbaRing K) = u) (hρ : 0 < ρ) (hsρ : s < ρ) (hρ₁ : ρ < 1)
    {a : ℤ → K} (ha : LaurentConvergesAt (ρ ^ q) a) :
    LaurentConvergesAt ρ (substCoeff U a) ∧
      laurentGaussNorm ρ (substCoeff U a) = laurentGaussNorm (ρ ^ q) a := by
  have : Fact (0 < ρ) := ⟨hρ⟩
  have : Fact (0 < ρ ^ q) := ⟨pow_pos hρ q⟩
  obtain ⟨L, hL, hcoe⟩ := exists_circle_substCoeff hq hu₁ hs hdom U hU hsρ hρ₁
  have h := (hcoe (toCircle a ha)).1
  rw [coe_toCircle] at h
  refine ⟨h ▸ (mem_closedAnnulusCoeff.1 (L (toCircle a ha)).coeff_mem).1, ?_⟩
  simpa [ClosedAnnulusRing.norm_def, h] using hL (toCircle a ha)

private theorem substCoeff_mem (h : IsSubstParameter q u) (f : RobbaRing K) :
    substCoeff h.isUnit.unit (f : ℤ → K) ∈ robbaCoeff K := by
  obtain ⟨s, hs, hdom⟩ := h.exists_forall_hasDominantTerm
  refine mem_robbaCoeff_iff_eventually.2 ?_
  filter_upwards [eventually_convergesAt_pow h.pos f, Ioo_mem_nhdsLT (max_lt hs zero_lt_one)]
    with ρ hf hρ
  exact (laurentGaussNorm_substCoeff h.pos h.norm_coeff hs hdom _ rfl
    ((le_max_right _ _).trans_lt hρ.1) ((le_max_left _ _).trans_lt hρ.1) hρ.2 hf).1

/-- On circles close to the boundary, `∑ₙ aₙ tⁿ ↦ ∑ₙ aₙ uⁿ` is given by an algebra homomorphism
which evaluates finitely many given series. -/
private theorem exists_radius (h : IsSubstParameter q u) (f g : RobbaRing K) :
    ∃ (ρ : ℝ) (_ : Fact (0 < ρ)) (_ : Fact (0 < ρ ^ q))
      (L : ClosedAnnulusRing K (ρ ^ q) (ρ ^ q) →ₐ[K] ClosedAnnulusRing K ρ ρ),
      LaurentConvergesAt (ρ ^ q) (f : ℤ → K) ∧ LaurentConvergesAt (ρ ^ q) (g : ℤ → K) ∧
        ∀ F : ClosedAnnulusRing K (ρ ^ q) (ρ ^ q),
          (L F : ℤ → K) = substCoeff h.isUnit.unit F ∧ ∀ m, Summable fun n : ℤ ↦
            (F : ℤ → K) n * (((h.isUnit.unit ^ n : (RobbaRing K)ˣ) : RobbaRing K) : ℤ → K) m := by
  obtain ⟨s, hs, hdom⟩ := h.exists_forall_hasDominantTerm
  obtain ⟨ρ, hf, hg, hρ⟩ := ((eventually_convergesAt_pow h.pos f).and
    ((eventually_convergesAt_pow h.pos g).and
      (Ioo_mem_nhdsLT (max_lt hs zero_lt_one)))).exists
  have h₀ : 0 < ρ := (le_max_right _ _).trans_lt hρ.1
  have : Fact (0 < ρ) := ⟨h₀⟩
  have : Fact (0 < ρ ^ q) := ⟨pow_pos h₀ q⟩
  obtain ⟨L, -, hL⟩ := exists_circle_substCoeff h.pos h.norm_coeff hs hdom h.isUnit.unit rfl
    ((le_max_left _ _).trans_lt hρ.1) hρ.2
  exact ⟨ρ, ‹_›, ‹_›, L, hf, hg, hL⟩

/-- **Substitution in the Robba ring**: for a substitution parameter `u`, the homomorphism of
`K`-algebras `∑ₙ aₙ tⁿ ↦ ∑ₙ aₙ uⁿ`. -/
noncomputable def subst (h : IsSubstParameter q u) : RobbaRing K →ₐ[K] RobbaRing K :=
  AlgHom.ofLinearMap
    { toFun f := ⟨substCoeff h.isUnit.unit (f : ℤ → K), substCoeff_mem h f⟩
      map_add' f g := by
        obtain ⟨ρ, _, _, L, hf, hg, hL⟩ := exists_radius h f g
        refine Subtype.ext <| funext fun m ↦ ?_
        simp only [substCoeff, Submodule.coe_add, Pi.add_apply, add_mul]
        exact ((hL (toCircle f hf)).2 m).tsum_add ((hL (toCircle g hg)).2 m)
      map_smul' c f := Subtype.ext <| funext fun m ↦ by
        simp only [substCoeff, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          tsum_mul_left, RingHom.id_apply] }
    (Subtype.ext <| funext fun m ↦ by
      change substCoeff _ _ m = _
      rw [substCoeff, tsum_eq_single 0 fun n hn ↦ by simp [Pi.single_eq_of_ne hn]]
      simp)
    fun f g ↦ by
      obtain ⟨ρ, _, _, L, hf, hg, hL⟩ := exists_radius h f g
      have hfg : toCircle f hf * toCircle g hg = toCircle ((f * g : RobbaRing K) : ℤ → K)
          (by simpa using hf.addRingConvolution Fact.out hg) :=
        ClosedAnnulusRing.ext fun n ↦ by simp
      have hmul := congrArg (fun F : ClosedAnnulusRing K ρ ρ ↦ (F : ℤ → K))
        (map_mul L (toCircle f hf) (toCircle g hg))
      simp only [hfg, ClosedAnnulusRing.coe_mul, (hL _).1, coe_toCircle] at hmul
      exact Subtype.ext hmul

private theorem coe_subst (h : IsSubstParameter q u) (f : RobbaRing K) :
    (subst h f : ℤ → K) = substCoeff h.isUnit.unit (f : ℤ → K) :=
  (rfl)

/-- **The coefficients of `f(u)`** are the convergent sums of the coefficients of `aₙ uⁿ`. -/
theorem hasSum_coe_subst (h : IsSubstParameter q u) (f : RobbaRing K) (m : ℤ) :
    HasSum (fun n : ℤ ↦ (f : ℤ → K) n *
      (((h.isUnit.unit ^ n : (RobbaRing K)ˣ) : RobbaRing K) : ℤ → K) m)
      ((subst h f : ℤ → K) m) := by
  obtain ⟨_, _, _, _, hf, -, hL⟩ := exists_radius h f f
  exact ((hL (toCircle f hf)).2 m).hasSum

/-- Substitution sends `c tⁿ` to `c uⁿ`. -/
theorem subst_monomial (h : IsSubstParameter q u) (n : ℤ) (c : K) :
    subst h (monomial n c) = c • ((h.isUnit.unit ^ n : (RobbaRing K)ˣ) : RobbaRing K) :=
  IsConvolutionRing.ext fun m ↦ (hasSum_coe_subst h _ m).unique <| by
    simpa using hasSum_single (f := fun k : ℤ ↦ ((monomial n c : RobbaRing K) : ℤ → K) k *
      (((h.isUnit.unit ^ k : (RobbaRing K)ˣ) : RobbaRing K) : ℤ → K) m) n
      fun k hk ↦ by simp [Pi.single_eq_of_ne hk]

/-- Substitution sends `t` to `u`. -/
@[simp]
theorem subst_monomial_one_one (h : IsSubstParameter q u) : subst h (monomial 1 1) = u := by
  simp [subst_monomial]

/-! ### Radii and norms -/

/-- **The change of radius and norm.** If `u` has dominant term of degree `q` on the annulus
`s < |t| < 1` and `f` converges on `|t| = ρ^q` for some `ρ` in `(s, 1)`, then `f(u)` converges on
`|t| = ρ`. -/
theorem laurentConvergesAt_subst (h : IsSubstParameter q u)
    (hdom : ∀ ρ, 0 < ρ → s < ρ → ρ < 1 → HasDominantTerm ρ q (u : ℤ → K))
    (hρ : 0 < ρ) (hsρ : s < ρ) (hρ₁ : ρ < 1) {f : RobbaRing K}
    (hf : LaurentConvergesAt (ρ ^ q) (f : ℤ → K)) : LaurentConvergesAt ρ (subst h f : ℤ → K) :=
  (laurentGaussNorm_substCoeff h.pos h.norm_coeff (hsρ.trans hρ₁) hdom _ rfl hρ hsρ hρ₁ hf).1

/-- **Substitution is an isometry**: `|f(u)|_ρ = |f|_(ρ^q)` if `u` has dominant term of degree `q`
on the annulus `s < |t| < 1`, `ρ` lies in `(s, 1)` and `f` converges on `|t| = ρ^q`. -/
theorem laurentGaussNorm_subst (h : IsSubstParameter q u)
    (hdom : ∀ ρ, 0 < ρ → s < ρ → ρ < 1 → HasDominantTerm ρ q (u : ℤ → K))
    (hρ : 0 < ρ) (hsρ : s < ρ) (hρ₁ : ρ < 1) {f : RobbaRing K}
    (hf : LaurentConvergesAt (ρ ^ q) (f : ℤ → K)) :
    laurentGaussNorm ρ (subst h f : ℤ → K) = laurentGaussNorm (ρ ^ q) (f : ℤ → K) :=
  (laurentGaussNorm_substCoeff h.pos h.norm_coeff (hsρ.trans hρ₁) hdom _ rfl hρ hsρ hρ₁ hf).2

/-- Substitution maps the series on `r < |t| < 1` to the series on `s < |t| < 1` if `u` has dominant
term of degree `q` on the latter annulus and `r ≤ s^q`. -/
theorem subst_mem_annulus (h : IsSubstParameter q u)
    (hdom : ∀ ρ, 0 < ρ → s < ρ → ρ < 1 → HasDominantTerm ρ q (u : ℤ → K))
    (hs : 0 ≤ s) (hrs : r ≤ s ^ q) {f : RobbaRing K} (hf : f ∈ annulus K r) :
    subst h f ∈ annulus K s :=
  mem_annulus.2 <| mem_annularCoeff.2 fun _ hρ hsρ hρ₁ ↦
    laurentConvergesAt_subst h hdom hρ hsρ hρ₁ <| mem_annularCoeff.1 (mem_annulus.1 hf) _
      (pow_pos hρ q) (hrs.trans_lt (pow_lt_pow_left₀ hsρ hs h.pos.ne'))
      (pow_lt_one₀ hρ.le hρ₁ h.pos.ne')

/-- The identity `|f(u)|_ρ = |f|_(ρ^q)` holds for all `ρ < 1` close enough to `1`. -/
theorem eventually_laurentGaussNorm_subst (h : IsSubstParameter q u) (f : RobbaRing K) :
    ∀ᶠ ρ in 𝓝[<] (1 : ℝ),
      laurentGaussNorm ρ (subst h f : ℤ → K) = laurentGaussNorm (ρ ^ q) (f : ℤ → K) := by
  obtain ⟨s, hs, hdom⟩ := h.exists_forall_hasDominantTerm
  filter_upwards [eventually_convergesAt_pow h.pos f, Ioo_mem_nhdsLT (max_lt hs zero_lt_one)]
    with ρ hf hρ
  exact laurentGaussNorm_subst h hdom ((le_max_right _ _).trans_lt hρ.1)
    ((le_max_left _ _).trans_lt hρ.1) hρ.2 hf

/-- **Substitution is injective.** -/
theorem subst_injective (h : IsSubstParameter q u) : Function.Injective (subst h) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  obtain ⟨_, hnorm, hconv, hρ⟩ := ((eventually_laurentGaussNorm_subst h f).and
    ((eventually_convergesAt_pow h.pos f).and (Ioo_mem_nhdsLT zero_lt_one))).exists
  rw [hf, Submodule.coe_zero, laurentGaussNorm_zero] at hnorm
  exact Subtype.ext ((laurentGaussNorm_eq_zero_iff (pow_pos hρ.1 q) hconv.bddAbove).1 hnorm.symm)

/-! ### Bounded and integral series -/

/-- A coefficient bound for `f` is a coefficient bound for `f(u)`. -/
theorem norm_coe_subst_le (h : IsSubstParameter q u) {f : RobbaRing K} {C : ℝ}
    (hf : ∀ n, ‖(f : ℤ → K) n‖ ≤ C) (m : ℤ) : ‖(subst h f : ℤ → K) m‖ ≤ C := by
  have hb : BddAbove (Set.range fun n ↦ ‖(f : ℤ → K) n‖) := ⟨C, Set.forall_mem_range.2 hf⟩
  have hlim := (tendsto_laurentGaussNorm_nhdsLT_one f.property hb).comp
    (tendsto_pow_nhdsLT_one h.pos)
  have hcoeff : Tendsto (fun ρ : ℝ ↦ ‖(subst h f : ℤ → K) m‖ * ρ ^ m) (𝓝[<] 1)
      (𝓝 ‖(subst h f : ℤ → K) m‖) := by
    simpa using ((continuousAt_zpow₀ (1 : ℝ) m (.inl one_ne_zero)).tendsto.mono_left
      nhdsWithin_le_nhds).const_mul ‖(subst h f : ℤ → K) m‖
  refine (le_of_tendsto_of_tendsto hcoeff hlim ?_).trans
    (laurentGaussNorm_le fun n ↦ by simpa using hf n)
  filter_upwards [eventually_laurentGaussNorm_subst h f,
    mem_robbaCoeff_iff_eventually.1 (subst h f).property] with ρ hρ hconv
  exact (le_laurentGaussNorm hconv.bddAbove m).trans_eq hρ

/-- Substitution preserves the bounded Robba ring. -/
theorem subst_mem_bounded (h : IsSubstParameter q u) {f : RobbaRing K} (hf : f ∈ bounded K) :
    subst h f ∈ bounded K := by
  obtain ⟨C, hC⟩ := mem_bounded.1 hf
  exact mem_bounded.2 ⟨C, Set.forall_mem_range.2 <|
    norm_coe_subst_le h fun n ↦ hC (Set.mem_range_self n)⟩

/-- Substitution preserves the integral Robba ring. -/
theorem subst_mem_integral (h : IsSubstParameter q u) {f : RobbaRing K}
    (hf : f ∈ integral (robbaCoeff K)) : subst h f ∈ integral (robbaCoeff K) :=
  mem_integral.2 (norm_coe_subst_le h (mem_integral.1 hf))

/-- On bounded series, substitution preserves the supremum norm of the coefficients. -/
theorem laurentGaussNorm_one_subst (h : IsSubstParameter q u) {f : RobbaRing K}
    (hf : f ∈ bounded K) :
    laurentGaussNorm 1 (subst h f : ℤ → K) = laurentGaussNorm 1 (f : ℤ → K) :=
  tendsto_nhds_unique
    ((tendsto_laurentGaussNorm_nhdsLT_one (subst h f).property
      (mem_bounded.1 (subst_mem_bounded h hf))).congr' (eventually_laurentGaussNorm_subst h f))
    ((tendsto_laurentGaussNorm_nhdsLT_one f.property (mem_bounded.1 hf)).comp
      (tendsto_pow_nhdsLT_one h.pos))

/-! ### Composition -/

/-- The composite of two substitutions evaluates `f` at the image of the inner parameter. -/
private theorem coe_subst_subst (hu : IsSubstParameter q u) (hv : IsSubstParameter q' v)
    (f : RobbaRing K) : (subst hu (subst hv f) : ℤ → K) =
      substCoeff (Units.map (subst hu : RobbaRing K →* RobbaRing K) hv.isUnit.unit) f := by
  obtain ⟨s, hs, hdom⟩ := hu.exists_forall_hasDominantTerm
  obtain ⟨s', hs', hdom'⟩ := hv.exists_forall_hasDominantTerm
  obtain ⟨ρ, ⟨hf, hρ'⟩, hW', hρ⟩ := (((tendsto_pow_nhdsLT_one hu.pos).eventually
    ((eventually_convergesAt_pow hv.pos f).and
      (Ioo_mem_nhdsLT (max_lt hs' zero_lt_one)))).and
    (((tendsto_pow_nhdsLT_one hu.pos).eventually (Ioo_mem_nhdsLT hs')).and
      (Ioo_mem_nhdsLT (max_lt hs zero_lt_one)))).exists
  have h₀ : 0 < ρ := (le_max_right _ _).trans_lt hρ.1
  have : Fact (0 < ρ) := ⟨h₀⟩
  have : Fact (0 < ρ ^ q) := ⟨pow_pos h₀ q⟩
  have : Fact (0 < (ρ ^ q) ^ q') := ⟨pow_pos (pow_pos h₀ q) q'⟩
  obtain ⟨L, hLnorm, hL⟩ := exists_circle_substCoeff hu.pos hu.norm_coeff hs hdom hu.isUnit.unit
    rfl ((le_max_left _ _).trans_lt hρ.1) hρ.2
  obtain ⟨L', W, -, hW, hsum⟩ := exists_circle_subst hv.pos hv.norm_coeff hs' hdom' hv.isUnit.unit
    rfl hW'.1 hρ'.2
  have hLcont : Continuous L := (AddMonoidHomClass.isometry_of_norm L hLnorm).continuous
  -- Both sides are the coefficients of the image under `L` of `∑ₙ aₙ vⁿ`.
  have hinner : (L' (toCircle f hf) : ℤ → K) = (subst hv f : ℤ → K) := by
    rw [coe_subst]
    refine funext fun m ↦ (HasSum.tsum_eq ?_).symm
    simpa [hW] using (hsum (toCircle f hf)).mapL (ClosedAnnulusRing.coeffCLM m)
  rw [coe_subst, ← hinner, ← (hL _).1]
  refine funext fun m ↦ (HasSum.tsum_eq ?_).symm
  have hLW (n : ℤ) : (L (W n) : ℤ → K) =
      (((Units.map (subst hu : RobbaRing K →* RobbaRing K) hv.isUnit.unit) ^ n :
        (RobbaRing K)ˣ) : RobbaRing K) := by
    rw [(hL _).1, hW, ← coe_subst hu, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
  simpa [hLW] using ((hsum (toCircle f hf)).map L hLcont).mapL (ClosedAnnulusRing.coeffCLM m)

/-- **A composite of two substitutions is determined by the image of `t`.** -/
theorem subst_comp_subst_eq_of_eq {u' v' : RobbaRing K} {k k' : ℕ} (hu : IsSubstParameter q u)
    (hv : IsSubstParameter q' v) (hu' : IsSubstParameter k u') (hv' : IsSubstParameter k' v')
    (h : subst hu v = subst hu' v') :
    (subst hu).comp (subst hv) = (subst hu').comp (subst hv') :=
  AlgHom.ext fun f ↦ Subtype.ext <| by
    have hunits : Units.map (subst hu : RobbaRing K →* RobbaRing K) hv.isUnit.unit =
        Units.map (subst hu' : RobbaRing K →* RobbaRing K) hv'.isUnit.unit := Units.ext h
    simp only [AlgHom.comp_apply, coe_subst_subst, hunits]

/-- A composite of two substitutions with `t ↦ w` is the substitution of `w`. -/
theorem subst_comp_subst_of_eq {w : RobbaRing K} {k : ℕ} (hu : IsSubstParameter q u)
    (hv : IsSubstParameter q' v) (hw : IsSubstParameter k w) (h : subst hu v = w) :
    (subst hu).comp (subst hv) = subst hw :=
  AlgHom.ext fun f ↦ Subtype.ext <| by
    have hunits : Units.map (subst hu : RobbaRing K →* RobbaRing K) hv.isUnit.unit =
        hw.isUnit.unit := Units.ext h
    rw [AlgHom.comp_apply, coe_subst_subst, hunits, coe_subst]

/-- Substituting `t` for `t` is the identity. -/
theorem subst_eq_id (h : IsSubstParameter q u) (hu : u = monomial 1 1) :
    subst h = AlgHom.id K (RobbaRing K) := by
  subst hu
  refine AlgHom.ext fun f ↦ ?_
  have hcomp := subst_comp_subst_of_eq h h h (subst_monomial_one_one h)
  exact subst_injective h (DFunLike.congr_fun hcomp f)

/-- Extension of coefficients along an isometry `σ` commutes with substitution, when `σ` is also
applied to the parameter. -/
theorem map_subst {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] {σ : K →+* L}
    (hσ : Isometry σ) (h : IsSubstParameter q u) (f : RobbaRing K) :
    map σ hσ (subst h f) = subst (h.map hσ) (map σ hσ f) :=
  IsConvolutionRing.ext fun m ↦ by
    rw [coe_map_apply]
    refine ((hasSum_coe_subst h f m).map σ hσ.continuous).unique ?_
    have hunits : (h.map hσ).isUnit.unit =
        Units.map (map σ hσ : RobbaRing K →* RobbaRing L) h.isUnit.unit := Units.ext (by simp)
    have hsum := hasSum_coe_subst (h.map hσ) (map σ hσ f) m
    simpa only [Function.comp_def, map_mul, hunits, ← map_zpow, Units.coe_map,
      MonoidHom.coe_ofClass, coe_map_apply] using hsum

/-! ### Power series -/

/-- If the parameter is a power series, then the substitution preserves the series without terms of
negative degree. -/
private theorem subst_ofOnOpenDisc_mem_range {g : PowerSeries.OnOpenDisc.subring K 1}
    (h : IsSubstParameter q (ofOnOpenDisc K g)) (f : PowerSeries.OnOpenDisc.subring K 1) :
    subst h (ofOnOpenDisc K f) ∈ (ofOnOpenDisc K).range := by
  refine (mem_range_ofOnOpenDisc K).2 fun m hm ↦ (hasSum_coe_subst h _ m).unique ?_
  convert hasSum_zero using 2 with n
  obtain hn | hn := lt_or_ge n 0
  · rw [coe_ofOnOpenDisc_of_neg K f hn, zero_mul]
  · lift n to ℕ using hn
    rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← map_pow,
      coe_ofOnOpenDisc_of_neg K _ hm, mul_zero]

/-- The coefficients of `f(g)` for a power series `f` on the open unit disc and a parameter given by
a power series `g` without constant term. -/
private theorem coe_subst_ofOnOpenDisc_natCast {g : PowerSeries.OnOpenDisc.subring K 1}
    (h : IsSubstParameter q (ofOnOpenDisc K g)) (hg : PowerSeries.constantCoeff (g : K⟦X⟧) = 0)
    (f : PowerSeries.OnOpenDisc.subring K 1) (m : ℕ) :
    (subst h (ofOnOpenDisc K f) : ℤ → K) m =
      PowerSeries.coeff m ((f : K⟦X⟧).subst (g : K⟦X⟧)) := by
  have hs : PowerSeries.HasSubst (g : K⟦X⟧) := .of_constantCoeff_zero' hg
  have hsum := hasSum_coe_subst h (ofOnOpenDisc K f) m
  rw [← Nat.cast_injective.hasSum_iff fun n hn ↦ by
    rw [coe_ofOnOpenDisc_of_neg K f (not_le.1 fun h0 ↦ hn ⟨n.toNat, Int.toNat_of_nonneg h0⟩),
      zero_mul]] at hsum
  have hterm (n : ℕ) : (ofOnOpenDisc K f : ℤ → K) n *
      (((h.isUnit.unit ^ (n : ℤ) : (RobbaRing K)ˣ) : RobbaRing K) : ℤ → K) m =
        PowerSeries.coeff n (f : K⟦X⟧) • PowerSeries.coeff m ((g : K⟦X⟧) ^ n) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← map_pow,
      coe_ofOnOpenDisc_natCast, coe_ofOnOpenDisc_natCast, SubmonoidClass.coe_pow, smul_eq_mul]
  have hfin := PowerSeries.coeff_subst_finite' hs (f : K⟦X⟧) m
  rw [PowerSeries.coeff_subst' hs, ← hsum.tsum_eq]
  simp only [Function.comp_def, hterm]
  exact tsum_eq_finsum hfin

/-- If the parameter is a power series `g` on the open unit disc without constant term, then the
formal substitution `f(g)` of a power series `f` on the open unit disc converges there. -/
theorem onOpenDisc_subst {g : PowerSeries.OnOpenDisc.subring K 1}
    (h : IsSubstParameter q (ofOnOpenDisc K g)) (hg : PowerSeries.constantCoeff (g : K⟦X⟧) = 0)
    (f : PowerSeries.OnOpenDisc.subring K 1) :
    PowerSeries.OnOpenDisc 1 ((f : K⟦X⟧).subst (g : K⟦X⟧) : K⟦X⟧) := by
  obtain ⟨F, hF⟩ := subst_ofOnOpenDisc_mem_range h f
  have : (F : K⟦X⟧) = (f : K⟦X⟧).subst (g : K⟦X⟧) := PowerSeries.ext fun m ↦ by
    rw [← coe_subst_ofOnOpenDisc_natCast h hg, ← coe_ofOnOpenDisc_natCast]
    exact congrArg (fun G : RobbaRing K ↦ (G : ℤ → K) m) hF
  exact this ▸ PowerSeries.OnOpenDisc.mem_subring.1 F.property

/-- **Substitution on power series**: if the parameter is a power series `g` without constant term,
then on power series the substitution of the Robba ring is the formal one. -/
theorem subst_ofOnOpenDisc {g : PowerSeries.OnOpenDisc.subring K 1}
    (h : IsSubstParameter q (ofOnOpenDisc K g)) (hg : PowerSeries.constantCoeff (g : K⟦X⟧) = 0)
    (f : PowerSeries.OnOpenDisc.subring K 1) :
    subst h (ofOnOpenDisc K f) = ofOnOpenDisc K ⟨(f : K⟦X⟧).subst (g : K⟦X⟧),
      PowerSeries.OnOpenDisc.mem_subring.2 (onOpenDisc_subst h hg f)⟩ := by
  obtain ⟨F, hF⟩ := subst_ofOnOpenDisc_mem_range h f
  rw [← hF]
  refine congrArg _ (Subtype.ext (PowerSeries.ext fun m ↦ ?_))
  rw [← coe_subst_ofOnOpenDisc_natCast h hg, ← coe_ofOnOpenDisc_natCast]
  exact congrArg (fun G : RobbaRing K ↦ (G : ℤ → K) m) hF

end RobbaRing

end TauCeti
