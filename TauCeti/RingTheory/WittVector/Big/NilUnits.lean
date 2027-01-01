/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.NilUnits
public import TauCeti.RingTheory.WittVector.Big.ContinuousModule
public import TauCeti.RingTheory.WittVector.Big.PowerSeries

import Mathlib.Algebra.Module.TransferInstance
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.RingTheory.WittVector.Big.Identities

/-!
# The big Witt vectors act on the units of a polynomial ring

For a commutative ring `A`, let `NU(A) = ker(A[X]ˣ → Aˣ)` be the group of units of `A[X]` with
constant coefficient one (`TauCeti.nilUnits`). Reading such a unit as a power series identifies
`NU(A)` with a subgroup of the additive group of the full big Witt vectors `W(A)`, through the
comparison `TauCeti.BigWitt.powerSeriesEquiv`. This subgroup is an ideal, so `NU(A)`, written
additively, is a module over `W(A)`. The action is determined by the symbols `1 - ν X`, `ν`
nilpotent: a big Witt vector with characteristic series `a(t) = ∏_{d ≥ 1} (1 - a_d t ^ d)` sends
`1 - ν X` to `a(ν X)`, which is a polynomial because `ν` is nilpotent.

The module is continuous (`TauCeti.BigWittVector.IsContinuousModule`): every element is killed by
the big Witt vectors whose first `N` coordinates vanish, for some `N`. So `NU(A)` is uniquely
`p`-divisible if the prime `p` is invertible in `A`, and a `p`-primary torsion group if `p` is
nilpotent in `A`.

Since the determinant splits the inclusion of units into `K₁`, the group `NU(A)` is a direct summand
of `NK₁(A) = ker(K₁(A[X]) → K₁(A))`. The formula `a • (1 - ν X) = a(ν X)` is the one that Weibel
gives for the action of `W(A)` on the classes `[1 - ν X]` in `NK₁(A)`.

## Main definitions

* `TauCeti.nilUnitsToBigWitt`: the injective homomorphism `NU(A) → W(A)`.
* `TauCeti.nilUnitsIdeal`: its image, as an ideal of `W(A)`.
* The instance `Module (BigWittVector ⊤ A) (Additive (nilUnits A))`, for which
  `TauCeti.nilUnitsToBigWitt` is linear (`TauCeti.nilUnitsToBigWitt_smul`).

## Main results

* `TauCeti.coe_smul_of_coe_eq_one_sub`: the symbol law `a • (1 - ν X) = a(ν X)`.
* `TauCeti.coe_teichmuller_smul`: the Teichmüller representative of `r` substitutes `r X` for `X`.
* `TauCeti.nilUnitsMap_smul`: naturality in `A`.
* The instance `IsContinuousModule A (Additive (nilUnits A))`.
* `TauCeti.bijective_pow_nilUnits`, `TauCeti.exists_pow_pow_nilUnits_eq_one`: unique divisibility
  and torsion of `NU(A)`.

## References

* C. A. Weibel, *Mayer–Vietoris sequences and module structures on NK_**, in: Algebraic K-theory,
  Evanston 1980, Lecture Notes in Mathematics 854, Springer, 1981, 466–493; Theorem 2.3 and
  Corollary 3.3.
-/

public section

noncomputable section

open Polynomial Function
open scoped PowerSeries

namespace TauCeti

open BigWitt BigWittVector

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The homomorphism `NU(A) → W(A)` that sends a unit `u` of `A[X]` with constant coefficient one,
read as a power series, to the big Witt vector with coordinates `(a_d)` such that
`u = ∏_{d ≥ 1} (1 - a_d X ^ d)⁻¹`. -/
def nilUnitsToBigWitt : Additive (nilUnits A) →+ BigWittVector ⊤ A :=
  (powerSeriesEquiv A).symm.toAddMonoidHom.comp <| MonoidHom.toAdditive <|
    ((Units.map (coeToPowerSeries.ringHom (R := A)).toMonoidHom).comp
      (nilUnits A).subtype).codRestrict _ fun u ↦ by
        simpa [Units.ext_iff] using mem_nilUnits.1 u.property

/-- The power series of the big Witt vector of `u` is `u`. -/
@[simp]
theorem coe_powerSeriesEquiv_nilUnitsToBigWitt (u : Additive (nilUnits A)) :
    ((powerSeriesEquiv A (nilUnitsToBigWitt u)).toMul.val : A⟦X⟧) =
      ((u.toMul : A[X]ˣ) : A[X]) := by
  simp [nilUnitsToBigWitt]

/-- The big Witt vector of `u` is the one whose power series is `u`. -/
theorem nilUnitsToBigWitt_eq_iff {u : Additive (nilUnits A)} {x : BigWittVector ⊤ A} :
    nilUnitsToBigWitt u = x ↔
      (((u.toMul : A[X]ˣ) : A[X]) : A⟦X⟧) = (powerSeriesEquiv A x).toMul.val := by
  rw [← (powerSeriesEquiv A).injective.eq_iff, ← Additive.toMul.injective.eq_iff, Subtype.ext_iff,
    Units.ext_iff, coe_powerSeriesEquiv_nilUnitsToBigWitt]

/-- An element of `NU(A)` is determined by its big Witt vector. -/
theorem nilUnitsToBigWitt_injective : Injective (nilUnitsToBigWitt (A := A)) := fun u v h ↦ by
  have := nilUnitsToBigWitt_eq_iff.1 h
  rw [coe_powerSeriesEquiv_nilUnitsToBigWitt] at this
  exact Additive.toMul.injective (Subtype.ext (Units.ext (Polynomial.coe_injective A this)))

/-! ### The values on the generators -/

/-- For nilpotent `b`, the series `f(b Xᵐ)` is an element of `NU(A)` for every power series `f` with
constant coefficient one. -/
private theorem exists_nilUnits_coe_eq_expand_rescale {b : A} (hb : IsNilpotent b) {m : ℕ}
    (hm : m ≠ 0) {f : A⟦X⟧} (hf : f.constantCoeff = 1) :
    ∃ u : nilUnits A, (((u : A[X]ˣ) : A[X]) : A⟦X⟧) = (f.rescale b).expand m hm := by
  obtain ⟨k, hk⟩ := hb
  have hcoeff : (((f.rescale b).expand m hm).trunc (m * k) : A⟦X⟧) = (f.rescale b).expand m hm := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    rw [PowerSeries.coeff_expand]
    split_ifs with hd
    · have hk' : k ≤ n / m := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm)).2
        (by rw [mul_comm]; exact not_lt.1 hn)
      rw [PowerSeries.coeff_rescale, pow_eq_zero_of_le hk' hk, zero_mul]
    · rfl
  have hc (n : ℕ) : (((f.rescale b).expand m hm).trunc (m * k)).coeff n =
      PowerSeries.coeff n ((f.rescale b).expand m hm) := by
    rw [← Polynomial.coeff_coe, hcoeff]
  obtain ⟨u, hu, huf⟩ := exists_mem_nilUnits_coe_eq_iff
    (f := ((f.rescale b).expand m hm).trunc (m * k)).2
    ⟨by rw [hc, PowerSeries.coeff_expand]; simpa using hf, fun n hn ↦ by
      rw [hc, PowerSeries.coeff_expand]
      split_ifs with hd
      · rw [PowerSeries.coeff_rescale]
        exact (Commute.all _ _).isNilpotent_mul_right (IsNilpotent.pow_of_pos ⟨k, hk⟩
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hm)).ne')
      · exact .zero⟩
  exact ⟨⟨u, hu⟩, by rw [huf, hcoeff]⟩

/-- The unit `1 - b Xᵐ` corresponds to the big Witt vector `-V_m([b])`. -/
theorem nilUnitsToBigWitt_eq_neg_verschiebung {u : Additive (nilUnits A)} {b : A} {m : ℕ}
    (hu : ((u.toMul : A[X]ˣ) : A[X]) = 1 - C b * X ^ m) :
    nilUnitsToBigWitt u = -verschiebung m (teichmuller (⊤ / m) b) := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- the constant coefficient shows that `b = 0`, so both sides vanish
    have hb : b = 0 := by simpa [hu] using mem_nilUnits.1 u.toMul.property
    simp [nilUnitsToBigWitt_eq_iff, hu, hb]
  rw [← restrict_teichmuller (TruncationSet.top_div hm).le, nilUnitsToBigWitt_eq_iff, hu, map_neg,
    toMul_neg, Subgroup.coe_inv]
  refine Units.eq_inv_of_mul_eq_one_right ?_
  have h : ((1 - C b * X ^ m : A[X]) : A⟦X⟧) =
      (1 - PowerSeries.C b * PowerSeries.X).expand m hm := by
    simp [PowerSeries.expand_C]
  rw [h, ← expand_powerSeriesEquiv m hm, ← powerSeriesEquiv_teichmuller_inv, ← map_mul,
    Units.inv_mul, map_one]

/-- `a V_m([b])` corresponds to an element of `NU(A)` if `b` is nilpotent. -/
private theorem mul_verschiebung_teichmuller_mem_range (a : BigWittVector ⊤ A) {b : A}
    (hb : IsNilpotent b) {m : ℕ} (hm : m ≠ 0) :
    a * verschiebung m (teichmuller (⊤ / m) b) ∈ (nilUnitsToBigWitt (A := A)).range := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ+, (n : ℕ) = m := ⟨⟨m, Nat.pos_of_ne_zero hm⟩, rfl⟩
  have hF : frobenius n a = restrict (TruncationSet.top_div hm).le (frobeniusEnd n a) := by
    rw [frobeniusEnd_apply, restrict_restrict, restrict_self, RingHom.id_apply]
  obtain ⟨u, hu⟩ := exists_nilUnits_coe_eq_expand_rescale hb hm
    (f := (powerSeriesEquiv A (frobeniusEnd n a)).toMul.val)
    (Units.mem_ker_map.1 (powerSeriesEquiv A (frobeniusEnd n a)).toMul.property)
  refine ⟨.ofMul u, nilUnitsToBigWitt_eq_iff.2 ?_⟩
  rw [toMul_ofMul, hu, rescale_powerSeriesEquiv, expand_powerSeriesEquiv, map_mul,
    restrict_teichmuller, ← hF, verschiebung_frobenius_mul]

/-- If the coordinates of `a` up to `m * k` vanish and `b ^ k = 0`, then `a V_m([b]) = 0`. -/
private theorem mul_verschiebung_teichmuller_eq_zero {a : BigWittVector ⊤ A} {b : A} {k m : ℕ}
    (hb : b ^ k = 0) (ha : restrict (T := TruncationSet.Ioc (m * k)) le_top a = 0) :
    a * verschiebung m (teichmuller (⊤ / m) b) = 0 := by
  rw [← verschiebung_frobenius_mul, show frobenius m a * teichmuller (⊤ / m) b = 0 from ?_,
    map_zero]
  ext e
  rw [coeff_mul_teichmuller, BigWittVector.coeff_zero]
  by_cases he₀ : e ∈ (⊤ : TruncationSet) / m
  · rcases le_total k e with he | he
    · rw [pow_eq_zero_of_le he hb, mul_zero]
    · have hpos := TruncationSet.mem_top.1 (TruncationSet.mem_div.1 he₀)
      rw [coeff_frobenius_congr (y := 0) fun d hd ↦ ?_, map_zero, BigWittVector.coeff_zero,
        zero_mul]
      rw [BigWittVector.coeff_zero]
      exact (restrict_eq_zero_iff _).1 ha d (TruncationSet.mem_Ioc.2
        ⟨Nat.pos_of_dvd_of_pos hd hpos, (Nat.le_of_dvd hpos hd).trans (Nat.mul_le_mul_left m he)⟩)
  · rw [coeff_eq_zero_of_notMem _ _ he₀, zero_mul]

/-! ### The module structure -/

/-- The units `1 - b Xᵐ` with `b` nilpotent generate `NU(A)`, written additively. -/
private theorem closure_generators_eq_top : AddSubgroup.closure {u : Additive (nilUnits A) |
    ∃ (b : A) (m : ℕ), IsNilpotent b ∧ m ≠ 0 ∧
      ((u.toMul : A[X]ˣ) : A[X]) = 1 - C b * X ^ m} = ⊤ := by
  set K : AddSubgroup (Additive (nilUnits A)) := AddSubgroup.closure {u |
    ∃ (b : A) (m : ℕ), IsNilpotent b ∧ m ≠ 0 ∧ ((u.toMul : A[X]ˣ) : A[X]) = 1 - C b * X ^ m}
  have h : nilUnits A ≤ K.toSubgroup'.map (nilUnits A).subtype := by
    conv_lhs => rw [nilUnits_eq_closure]
    rw [Subgroup.closure_le]
    rintro v ⟨b, m, hb, hm, hv⟩
    have hvK : Additive.ofMul (⟨v, mem_nilUnits.2 (by simp [hv, hm.symm])⟩ : nilUnits A) ∈ K :=
      AddSubgroup.subset_closure ⟨b, m, hb, hm, hv⟩
    exact ⟨_, hvK, rfl⟩
  refine eq_top_iff.2 fun u _ ↦ ?_
  obtain ⟨v, hv, hvu⟩ := h u.toMul.property
  obtain rfl : Additive.ofMul v = u := Additive.toMul.injective (Subtype.ext hvu)
  exact hv

/-- The image of `NU(A)` in `W(A)` is an ideal. -/
private theorem mul_nilUnitsToBigWitt_mem_range (a : BigWittVector ⊤ A)
    (u : Additive (nilUnits A)) :
    a * nilUnitsToBigWitt u ∈ (nilUnitsToBigWitt (A := A)).range := by
  induction closure_generators_eq_top.ge (AddSubgroup.mem_top u)
    using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨b, m, hb, hm, hu⟩ := hu
    rw [nilUnitsToBigWitt_eq_neg_verschiebung hu, mul_neg]
    exact neg_mem (mul_verschiebung_teichmuller_mem_range a hb hm)
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, mul_add]; exact add_mem hu hv
  | neg u _ hu => rw [map_neg, mul_neg]; exact neg_mem hu

variable (A) in
/-- The image of `NU(A)` in the big Witt vectors `W(A)`, as an ideal. -/
def nilUnitsIdeal : Ideal (BigWittVector ⊤ A) where
  toAddSubmonoid := (nilUnitsToBigWitt (A := A)).range.toAddSubmonoid
  smul_mem' := by
    rintro a _ ⟨u, rfl⟩
    exact mul_nilUnitsToBigWitt_mem_range a u

@[simp]
theorem mem_nilUnitsIdeal {x : BigWittVector ⊤ A} :
    x ∈ nilUnitsIdeal A ↔ ∃ u, nilUnitsToBigWitt u = x :=
  Iff.rfl

variable (A) in
/-- `NU(A)` is isomorphic to its image in `W(A)`. -/
private def nilUnitsEquiv : Additive (nilUnits A) ≃+ nilUnitsIdeal A :=
  AddMonoidHom.ofInjective nilUnitsToBigWitt_injective

/-- **The action of the big Witt vectors on `NU(A)`**, for which the embedding
`nilUnitsToBigWitt` of `NU(A)` into `W(A)` is linear. -/
@[no_expose]
instance : Module (BigWittVector ⊤ A) (Additive (nilUnits A)) :=
  (nilUnitsEquiv A).module _

/-- The embedding of `NU(A)` into `W(A)` is linear. -/
@[simp]
theorem nilUnitsToBigWitt_smul (a : BigWittVector ⊤ A) (u : Additive (nilUnits A)) :
    nilUnitsToBigWitt (a • u) = a * nilUnitsToBigWitt u :=
  congrArg Subtype.val ((nilUnitsEquiv A).apply_symm_apply (a • nilUnitsEquiv A u))

/-- **Continuity.** The `W(A)`-module `NU(A)` is continuous: if `b ^ k = 0`, the unit `1 - b Xᵐ` is
killed by the big Witt vectors whose coordinates up to `m * k` vanish. -/
instance : IsContinuousModule A (Additive (nilUnits A)) := by
  refine isContinuousModule_of_closure_eq_top closure_generators_eq_top ?_
  rintro u ⟨b, m, ⟨k, hk⟩, -, hu⟩
  refine ⟨m * k, fun a ha ↦ nilUnitsToBigWitt_injective ?_⟩
  rw [nilUnitsToBigWitt_smul, nilUnitsToBigWitt_eq_neg_verschiebung hu, mul_neg,
    mul_verschiebung_teichmuller_eq_zero hk ha, neg_zero, map_zero]

/-! ### Formulas for the action -/

/-- **The action on the symbols `1 - ν X`.** The big Witt vector `a` with characteristic series
`a(t) = ∏_{d ≥ 1} (1 - a_d t ^ d)` sends the unit `1 - ν X` to `a(ν X)`. -/
theorem coe_smul_of_coe_eq_one_sub (a : BigWittVector ⊤ A) {u : Additive (nilUnits A)} {ν : A}
    (hu : ((u.toMul : A[X]ˣ) : A[X]) = 1 - C ν * X) :
    ((((a • u).toMul : A[X]ˣ) : A[X]) : A⟦X⟧) =
      PowerSeries.rescale ν (PowerSeries.tprodOneSubCMulXPow a.coeff) := by
  have hu' : nilUnitsToBigWitt u = -teichmuller ⊤ ν := by
    rw [nilUnitsToBigWitt_eq_iff, hu, map_neg, toMul_neg, Subgroup.coe_inv,
      powerSeriesEquiv_teichmuller_inv]
    simp
  have ha : ((powerSeriesEquiv A (-a)).toMul.val : A⟦X⟧) =
      PowerSeries.tprodOneSubCMulXPow a.coeff := by
    rw [map_neg, toMul_neg, Subgroup.coe_inv, coe_powerSeriesEquiv_inv]
  rw [← coe_powerSeriesEquiv_nilUnitsToBigWitt, nilUnitsToBigWitt_smul, hu', mul_neg, ← neg_mul,
    ← rescale_powerSeriesEquiv, ha]

/-- The Teichmüller representative of `r` acts on `NU(A)` by the substitution of `r X` for `X`. In
particular it sends `1 - ν X` to `1 - r ν X`. -/
theorem coe_teichmuller_smul (r : A) (u : Additive (nilUnits A)) :
    (((teichmuller ⊤ r • u).toMul : A[X]ˣ) : A[X]) = ((u.toMul : A[X]ˣ) : A[X]).comp (C r * X) := by
  refine Polynomial.coe_injective A ?_
  rw [← coe_powerSeriesEquiv_nilUnitsToBigWitt, nilUnitsToBigWitt_smul, mul_comm,
    ← rescale_powerSeriesEquiv, coe_powerSeriesEquiv_nilUnitsToBigWitt]
  ext n
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.comp_C_mul_X_coeff, mul_comm]

/-- The comparison of `NU(A)` with big Witt vectors is natural in `A`. -/
@[simp]
theorem nilUnitsToBigWitt_nilUnitsMap (f : A →+* B) (u : Additive (nilUnits A)) :
    nilUnitsToBigWitt (.ofMul (nilUnitsMap f u.toMul)) = map f (nilUnitsToBigWitt u) := by
  rw [nilUnitsToBigWitt_eq_iff, ← map_powerSeriesEquiv, coe_powerSeriesEquiv_nilUnitsToBigWitt]
  simp

/-- The action of the big Witt vectors on `NU(A)` is natural in `A`. -/
theorem nilUnitsMap_smul (f : A →+* B) (a : BigWittVector ⊤ A) (u : Additive (nilUnits A)) :
    .ofMul (nilUnitsMap f (a • u).toMul) = map f a • Additive.ofMul (nilUnitsMap f u.toMul) :=
  nilUnitsToBigWitt_injective <| by
    rw [nilUnitsToBigWitt_nilUnitsMap, nilUnitsToBigWitt_smul, map_mul, nilUnitsToBigWitt_smul,
      nilUnitsToBigWitt_nilUnitsMap]

/-! ### Divisibility and torsion -/

/-- **Unique divisibility of `NU(A)`.** If `n` is invertible in `A`, every unit of `A[X]` with
constant coefficient one has exactly one `n`-th root with constant coefficient one. -/
theorem bijective_pow_nilUnits {n : ℕ} (hn : IsUnit (n : A)) :
    Bijective fun u : nilUnits A ↦ u ^ n := by
  simpa [Function.comp_def] using Additive.toMul.bijective.comp
    ((bijective_natCast_nsmul A (Additive (nilUnits A)) hn).comp Additive.ofMul.bijective)

/-- **Torsion in `NU(A)`.** If `n` is nilpotent in `A`, every unit of `A[X]` with constant
coefficient one is killed by a power of `n`. For a prime `n = p`, the group `NU(A)` is a `p`-primary
torsion group. -/
theorem exists_pow_pow_nilUnits_eq_one {n : ℕ} (hn : IsNilpotent (n : A)) (u : nilUnits A) :
    ∃ k : ℕ, u ^ n ^ k = 1 := by
  obtain ⟨k, hk⟩ := IsContinuousModule.exists_pow_nsmul_eq_zero A hn (Additive.ofMul u)
  exact ⟨k, Additive.ofMul.injective (by rw [ofMul_pow, hk, ofMul_one])⟩

end TauCeti
