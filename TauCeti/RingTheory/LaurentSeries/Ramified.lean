/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Data.PNat.Prime
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.Data.Int.MulOrderEmbedding
public import TauCeti.Data.Rat.NumDenDvd
public import TauCeti.RingTheory.HahnSeries.EmbDomain
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Convergence

/-!
# Ramified levels of Laurent series

For a positive integer `n`, the Laurent series ring `R⸨X⸩` in a variable `u` embeds into the
Hahn series `HahnSeries ℚ R` with rational exponents by `u ↦ t ^ (1 / n)`: the coefficient of
`u ^ k` becomes the coefficient of `t ^ (k / n)`. Its image, the level-`n` copy of `R⸨X⸩`, consists
of the Hahn series all of whose exponents have denominator dividing `n`. For `n ∣ m` the levels
are related by the substitution `u_n ↦ u_m ^ (m / n)`, which is the exponent expansion
`X ↦ X ^ d` of Laurent series. Over a field, the Puiseux series field is the union of these
levels.

Both maps are `HahnSeries.embDomain` along an additive order embedding of exponent groups,
`k ↦ k / n` from `ℤ` to `ℚ` and `k ↦ d * k` from `ℤ` to `ℤ`. They are algebra homomorphisms for
the default `R`-algebra structures on `R⸨X⸩` and `HahnSeries ℚ R`, those inherited from `R⟦X⟧`
through `HahnSeries.powerSeriesAlgebra`. Mathlib's `HahnSeries.embDomainAlgHom` is stated for
the coefficientwise structure `HahnSeries.instAlgebra` instead, which is propositionally but not
definitionally equal to it, so the algebra maps here are assembled from the ring-level
`embDomain` lemmas.

## Main definitions

* `LaurentSeries.expand R d`: the `R`-algebra map `R⸨X⸩ → R⸨X⸩` substituting `X ↦ X ^ d`, the
  exponent embedding along `Int.mulOrderEmbedding d` (`LaurentSeries.expand_apply`).
* `LaurentSeries.expandMonoidHom R`: these substitutions as an action of `ℕ+` by ring endomorphisms.
* `LaurentSeries.contract`: the exponent-congruence component of a Laurent series.
* `LaurentSeries.ramifiedEmbedding R n`: the `R`-algebra map `R⸨X⸩ → HahnSeries ℚ R` substituting
  `X ↦ t ^ (1 / n)`.

## Main results

* `LaurentSeries.coeff_single_mul_expand` and `_mul_add`: exact coefficients after expansion
  and multiplication by an integer monomial.
* `LaurentSeries.support_single_mul_expand`: the image of the support under the index change.
* `LaurentSeries.coeff_single_mul_expand_eq_zero_of_lt`: the transported Laurent lower bound.
* `LaurentSeries.single_mul_expand_injective`: supported coefficients recover the input.

* `LaurentSeries.coeff_expand_mul`, `LaurentSeries.coeff_expand_of_not_dvd`,
  `LaurentSeries.coeff_expand_of_lt_mul_order`: the coefficients of `expand R d f`.
* `LaurentSeries.orderTop_expand`, `LaurentSeries.order_expand` and
  `LaurentSeries.leadingCoeff_expand`: expansion multiplies the order by `d` and preserves the
  leading coefficient.
* `LaurentSeries.mem_range_expand_iff`: a Laurent series is in the image of `X ↦ X ^ d` exactly
  when all its exponents are divisible by `d`.
* `LaurentSeries.expand_coe`: `expand` extends `PowerSeries.expand`.
* `LaurentSeries.valuation_expand`: over a field, expansion `X ↦ X ^ d` raises the valuation to
  the `d`-th power.
* `LaurentSeries.continuous_expand`: expansion `X ↦ X ^ d` is continuous for the valuation
  topology.
* `FiniteField.LaurentSeries.expand_card`: over a finite field with `q` elements, the expansion
  `X ↦ X ^ q` of a Laurent series is its `q`-th power.
* `LaurentSeries.mapRingHom_frobenius_expand`: over a commutative semiring of exponential
  characteristic `d`, applying `frobenius R d` to the coefficients of `expand R d f` gives
  `f ^ (d : ℕ)`.
* `LaurentSeries.coeff_pow_expChar_mul` computes the coefficient of `f ^ p` at each multiple
  of the exponential characteristic `p`, including negative exponents.
  `LaurentSeries.coeff_zero_pow_expChar` specializes this to the constant term.
* `LaurentSeries.sum_single_mul_expand_contract`: reconstruction from congruence components.
* `LaurentSeries.contract_eq_of_sum_eq`: uniqueness of the congruence components.
* `LaurentSeries.contract_expand_mul`: `contract d (expand d g * h) r = g * contract d h r`.
* `LaurentSeries.coeff_ramifiedEmbedding_intCast_div`,
  `LaurentSeries.coeff_ramifiedEmbedding_coe_natCast_div`,
  `LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd`: the coefficients of the level-`n`
  embedding.
* `LaurentSeries.mem_range_ramifiedEmbedding_iff`: the level-`n` image consists of the Hahn
  series whose exponents all have denominator dividing `n`.
* `LaurentSeries.ramifiedEmbedding_comp_expand`: for `m = n * d`, the transition map
  `X ↦ X ^ d` from level `n` to level `m` commutes with the embeddings.
* `LaurentSeries.range_ramifiedEmbedding_le_iff`: level `n` is contained in level `m` exactly
  when `n ∣ m`.
* `LaurentSeries.range_ramifiedEmbedding_inf`: the intersection of levels `n` and `m` is level
  `gcd n m`.

The signature `LaurentSeries.expand (d : ℕ+)` follows the one proposed for Mathlib in
mathlib4 PR #42313.
-/

public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace LaurentSeries

variable (R : Type*) [CommSemiring R]

/-! ### Expansion `X ↦ X ^ d` -/

/-- The substitution `X ↦ X ^ d` in Laurent series, sending the coefficient of `X ^ k` to the
coefficient of `X ^ (d * k)`. -/
noncomputable def expand (d : ℕ+) : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  toFun := embDomain (Int.mulOrderEmbedding d)
  map_one' := embDomain_one _ (by simp)
  map_mul' := embDomain_mul _ fun _ _ ↦ by simp [mul_add]
  map_zero' := embDomain_zero
  map_add' := embDomain_add _
  commutes' r := by simp [algebraMap_apply']

variable {R}

/-- The substitution `X ↦ X ^ d` is the exponent embedding along multiplication by `d`. -/
theorem expand_apply (d : ℕ+) (f : R⸨X⸩) :
    expand R d f = embDomain (Int.mulOrderEmbedding d) f :=
  (rfl)

/-- The coefficient of `X ^ (d * k)` in `expand R d f` is the coefficient of `X ^ k` in `f`. -/
@[simp]
theorem coeff_expand_mul (d : ℕ+) (f : R⸨X⸩) (k : ℤ) :
    (expand R d f).coeff ((d : ℤ) * k) = f.coeff k := by
  rw [expand_apply, ← Int.mulOrderEmbedding_apply, embDomain_coeff]

/-- The coefficients of `expand R d f` at exponents not divisible by `d` vanish. -/
theorem coeff_expand_of_not_dvd (d : ℕ+) (f : R⸨X⸩) {k : ℤ} (hk : ¬ (d : ℤ) ∣ k) :
    (expand R d f).coeff k = 0 :=
  embDomain_of_notMem_range fun ⟨j, hj⟩ ↦ hk ⟨j, by simp [← hj]⟩

/-- The coefficients of `expand R d f` below `d` times the order of `f` vanish. -/
theorem coeff_expand_of_lt_mul_order (d : ℕ+) {f : R⸨X⸩} {k : ℤ} (hk : k < d * f.order) :
    (expand R d f).coeff k = 0 := by
  by_cases hd : (d : ℤ) ∣ k
  · obtain ⟨j, rfl⟩ := hd
    rw [coeff_expand_mul]
    exact coeff_eq_zero_of_lt_order (lt_of_mul_lt_mul_left hk (by exact_mod_cast d.pos.le))
  · exact coeff_expand_of_not_dvd d f hd

/-- Expansion sends the monomial `r X ^ k` to `r X ^ (d * k)`. -/
@[simp]
theorem expand_single (d : ℕ+) (k : ℤ) (r : R) :
    expand R d (single k r) = single ((d : ℤ) * k) r := by
  rw [expand_apply, embDomain_single, Int.mulOrderEmbedding_apply]

/-- Expansion sends the unit `X` to `X ^ d`. -/
@[simp]
theorem map_expand_unitX (d : ℕ+) :
    Units.map (expand R d : R⸨X⸩ →* R⸨X⸩) TauCeti.LaurentSeries.unitX =
      TauCeti.LaurentSeries.unitX ^ (d : ℕ) :=
  Units.ext (by simp)

/-- The support of `expand R d f` is the support of `f` multiplied by `d`. -/
theorem support_expand (d : ℕ+) (f : R⸨X⸩) :
    (expand R d f).support = (fun k : ℤ ↦ (d : ℤ) * k) '' f.support := by
  rw [expand_apply, support_embDomain, ← funext (Int.mulOrderEmbedding_apply d)]

/-- Expansion multiplies the order by `d`. -/
@[simp]
theorem orderTop_expand (d : ℕ+) (f : R⸨X⸩) :
    (expand R d f).orderTop = (d : ℕ) • f.orderTop := by
  rw [expand_apply, orderTop_embDomain]
  cases f.orderTop with
  | top =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero d.ne_zero
    simp [hk, succ_nsmul]
  | coe k => simp [← WithTop.coe_nsmul]

/-- Expansion is injective. -/
theorem expand_injective (d : ℕ+) : Function.Injective (expand R d) :=
  embDomain_injective

/-- Expansion multiplies the order by `d`; the zero series has order zero on both sides. -/
@[simp]
theorem order_expand (d : ℕ+) (f : R⸨X⸩) : (expand R d f).order = d * f.order := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hf' : expand R d f ≠ 0 := (map_ne_zero_iff _ (expand_injective d)).mpr hf
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero hf', orderTop_expand, ← order_eq_orderTop_of_ne_zero hf,
    ← WithTop.coe_nsmul, nsmul_eq_mul]

/-- Expansion preserves the leading coefficient. -/
@[simp]
theorem leadingCoeff_expand (d : ℕ+) (f : R⸨X⸩) :
    (expand R d f).leadingCoeff = f.leadingCoeff := by
  rw [leadingCoeff_eq, leadingCoeff_eq, order_expand, coeff_expand_mul]

/-- A Laurent series is in the image of `X ↦ X ^ d` exactly when all its exponents are divisible
by `d`. -/
theorem mem_range_expand_iff (d : ℕ+) {f : R⸨X⸩} :
    f ∈ (expand R d).range ↔ ∀ k ∈ f.support, (d : ℤ) ∣ k := by
  rw [AlgHom.mem_range, ← Set.mem_range, funext (expand_apply d), mem_range_embDomain_iff]
  refine forall₂_congr fun k _ ↦ ?_
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, by simp [← hj]⟩, fun ⟨j, hj⟩ ↦ ⟨j, by simp [hj]⟩⟩

variable (R) in
/-- Expansion by `1` is the identity. -/
@[simp]
theorem expand_one : expand R 1 = AlgHom.id R R⸨X⸩ := by
  ext f k
  simpa using coeff_expand_mul 1 f k

/-- Expanding by `e` and then by `d` is expanding by `d * e`. -/
theorem expand_expand (d e : ℕ+) (f : R⸨X⸩) :
    expand R d (expand R e f) = expand R (d * e) f := by
  rw [expand_apply, expand_apply, expand_apply, embDomain_embDomain]
  congr 1
  ext k
  simp [mul_assoc]

variable (R) in
/-- The substitutions `X ↦ X ^ d` as an action of the multiplicative monoid of positive integers on
`R⸨X⸩` by ring endomorphisms. -/
noncomputable def expandMonoidHom : ℕ+ →* (R⸨X⸩ →+* R⸨X⸩) where
  toFun d := expand R d
  map_one' := RingHom.ext fun f ↦ by simp
  map_mul' d e := RingHom.ext fun f ↦ (expand_expand d e f).symm

@[simp]
theorem expandMonoidHom_apply (d : ℕ+) (f : R⸨X⸩) : expandMonoidHom R d f = expand R d f :=
  (rfl)

/-- Coefficientwise ring homomorphisms commute with `LaurentSeries.expand`. -/
@[simp]
theorem mapRingHom_expand {S : Type*} [CommSemiring S] (φ : R →+* S) (d : ℕ+) (f : R⸨X⸩) :
    HahnSeries.mapRingHom φ (expand R d f) = expand S d (HahnSeries.mapRingHom φ f) := by
  rw [HahnSeries.mapRingHom_apply, HahnSeries.mapRingHom_apply, expand_apply, expand_apply]
  exact HahnSeries.map_embDomain (Int.mulOrderEmbedding d) f (φ : ZeroHom R S)

/-- The coefficientwise action of a monoid acting on `R` by ring homomorphisms commutes with
`LaurentSeries.expand`. -/
@[simp]
theorem smul_expand {G : Type*} [Monoid G] [MulSemiringAction G R] (g : G) (d : ℕ+) (f : R⸨X⸩) :
    g • expand R d f = expand R d (g • f) := by
  simp only [← HahnSeries.mapRingHom_toRingHom_apply, mapRingHom_expand]

/-- On power series, expansion of Laurent series is Mathlib's `PowerSeries.expand`. -/
theorem expand_coe {R : Type*} [CommRing R] (d : ℕ+) (f : R⟦X⟧) :
    expand R d (f : R⸨X⸩) = (PowerSeries.expand (d : ℕ) d.ne_zero f : R⸨X⸩) := by
  ext k
  rw [PowerSeries.coeff_coe]
  by_cases hk : (d : ℤ) ∣ k
  · obtain ⟨j, rfl⟩ := hk
    rw [coeff_expand_mul, PowerSeries.coeff_coe, Int.natAbs_mul, Int.natAbs_natCast,
      PowerSeries.coeff_expand_mul]
    have hd : (0 : ℤ) < d := by exact_mod_cast d.pos
    simp [mul_neg_iff, hd.not_gt]
  · rw [coeff_expand_of_not_dvd d _ hk]
    split_ifs with h
    · rfl
    rw [PowerSeries.coeff_expand_of_not_dvd]
    rintro ⟨c, hc⟩
    exact hk ⟨c, by omega⟩

/-- Expansion `X ↦ X ^ d` raises the `X`-adic valuation of a Laurent series to the `d`-th power:
it multiplies the order by `d`. -/
@[simp]
theorem valuation_expand {K : Type*} [Field K] (d : ℕ+) (f : K⸨X⸩) :
    Valued.v (expand K d f) = Valued.v f ^ (d : ℕ) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hf' : expand K d f ≠ 0 := (map_ne_zero_iff _ (expand_injective d)).mpr hf
  have h := orderTop_expand d f
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, ← HahnSeries.order_eq_orderTop_of_ne_zero hf',
    ← WithTop.coe_nsmul, WithTop.coe_eq_coe] at h
  rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hf,
    TauCeti.LaurentSeries.valuation_eq_exp_neg_order hf', h, ← WithZero.exp_nsmul, smul_neg]

/-- Expansion `X ↦ X ^ d` is continuous for the valuation topology. -/
theorem continuous_expand {K : Type*} [Field K] (d : ℕ+) : Continuous (expand K d) := by
  refine continuous_of_continuousAt_zero (expand K d) ?_
  rw [ContinuousAt, map_zero, TauCeti.tendsto_laurentSeries_iff_orderTop_sub]
  intro a
  filter_upwards [(TauCeti.tendsto_laurentSeries_iff_orderTop_sub id 0).mp Filter.tendsto_id
    (max a 0)] with f hf
  rw [id, sub_zero] at hf
  rw [sub_zero, orderTop_expand]
  calc (a : WithTop ℤ) ≤ ((max a 0 : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.mpr (le_max_left a 0)
    _ ≤ (d : ℕ) • ((max a 0 : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
      have : (1 : ℤ) ≤ d := by exact_mod_cast d.pos
      nlinarith [le_max_right a 0]
    _ ≤ (d : ℕ) • f.orderTop := nsmul_le_nsmul_right hf d

/-- Over a finite field with `q` elements, the expansion `X ↦ X ^ q` of a Laurent series is its
`q`-th power. The modulus is given as a positive natural number `d` with `d = q`. -/
theorem _root_.FiniteField.LaurentSeries.expand_card {K : Type*} [Field K] [Fintype K] (d : ℕ+)
    (hd : (d : ℕ) = Fintype.card K) (f : K⸨X⸩) : expand K d f = f ^ Fintype.card K := by
  rw [← single_order_mul_powerSeriesPart f]
  simp [-single_order_mul_powerSeriesPart, expand_coe, FiniteField.PowerSeries.expand_card,
    mul_pow, single_pow, hd]

/-- Over a commutative semiring `R` of exponential characteristic `d`, applying `frobenius R d` to
the coefficients of `expand R d f` produces `f ^ (d : ℕ)`. -/
theorem mapRingHom_frobenius_expand (d : ℕ+) [ExpChar R d] (f : R⸨X⸩) :
    mapRingHom (frobenius R d) (expand R d f) = f ^ (d : ℕ) := by
  rcases (expChar_iff R d).mp ‹ExpChar R d› with ⟨_, hd1⟩ | ⟨hp, hchar⟩
  · obtain rfl : d = 1 := PNat.eq hd1
    ext k
    simp [frobenius_def]
  · have : CharP R d := hchar
    let : Neg R := ⟨fun x ↦ ((d - 1 : ℕ) : R) * x⟩
    let : CommRing R :=
      { ‹CommSemiring R› with
        zsmul := zsmulRec
        neg_add_cancel x := by
          calc ((d - 1 : ℕ) : R) * x + x
              = (((d - 1 : ℕ) + 1 : ℕ) : R) * x := by
                rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            _ = (d : R) * x := by rw [Nat.sub_add_cancel hp.one_le]
            _ = 0 := by rw [CharP.cast_eq_zero, zero_mul] }
    conv_lhs => rw [← single_order_mul_powerSeriesPart f]
    conv_rhs => rw [← single_order_mul_powerSeriesPart f]
    have hsingle : mapRingHom (frobenius R d) (single ((d : ℤ) * f.order) (1 : R)) =
        single ((d : ℤ) * f.order) 1 := by
      ext k
      by_cases hk : k = (d : ℤ) * f.order <;> simp [hk]
    rw [map_mul, map_mul, expand_single, hsingle, expand_coe, mapRingHom_apply, map_ofPowerSeries,
      PowerSeries.map_frobenius_expand, map_pow, mul_pow, single_pow, one_pow, nsmul_eq_mul]

/-- In exponential characteristic `p`, the coefficient of `X ^ (p * j)` in `f ^ p` is the
`p`-th power of the coefficient of `X ^ j` in `f`. -/
@[simp↓] -- Match the product before multiplication by 1 or -1 simplifies.
theorem coeff_pow_expChar_mul (p : ℕ) [ExpChar R p] (f : R⸨X⸩) (j : ℤ) :
    (f ^ p).coeff ((p : ℤ) * j) = f.coeff j ^ p := by
  let d : ℕ+ := ⟨p, expChar_pos R p⟩
  have hd : (d : ℕ) = p := by simp [d]
  have : ExpChar R d := ExpChar.congr R p hd.symm
  rw [← hd, ← mapRingHom_frobenius_expand d, coeff_mapRingHom, coeff_expand_mul, frobenius_def]

/-- In exponential characteristic `p`, taking the constant coefficient of a Laurent series
commutes with raising it to the `p`-th power. -/
@[simp]
theorem coeff_zero_pow_expChar (p : ℕ) [ExpChar R p] (f : R⸨X⸩) :
    (f ^ p).coeff 0 = f.coeff 0 ^ p := by
  simpa only [mul_zero] using coeff_pow_expChar_mul p f 0

/-! ### Contraction by exponent congruence classes -/

/-- The `r`-th exponent-congruence component of a Laurent series. Its coefficient at `k` is the
coefficient of the original series at `d * k + r`. -/
noncomputable def contract {S : Type*} [Zero S] (d : ℕ+) (f : S⸨X⸩) (r : Fin d) : S⸨X⸩ :=
  ofSuppBddBelow (fun k : ℤ ↦ f.coeff ((d : ℤ) * k + r)) <| by
    refine ⟨min 0 f.order, ?_⟩
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hle
    have hklt : k < min 0 f.order := lt_of_not_ge hle
    have hkneg : k < 0 := hklt.trans_le (min_le_left _ _)
    have hrlt : (r : ℤ) < d := by exact_mod_cast r.isLt
    have hindex : (d : ℤ) * k + r < f.order := by
      have : (d : ℤ) * k + r ≤ k := by nlinarith
      exact this.trans_lt (hklt.trans_le (min_le_right _ _))
    exact hk (coeff_eq_zero_of_lt_order hindex)

/-- The coefficient formula for an exponent-congruence component. -/
@[simp]
theorem coeff_contract {S : Type*} [Zero S] (d : ℕ+) (f : S⸨X⸩) (r : Fin d) (k : ℤ) :
    (contract d f r).coeff k = f.coeff ((d : ℤ) * k + r) := (rfl)

/-- Extracting an exponent-congruence component is continuous for the valuation topology. -/
theorem continuous_contract {K : Type*} [Field K] (d : ℕ+) (r : Fin d) :
    Continuous (fun f : K⸨X⸩ ↦ contract d f r) := by
  refine continuous_iff_continuousAt.mpr fun f ↦
    (TauCeti.tendsto_laurentSeries_iff_orderTop_sub _ _).mpr fun a ↦ ?_
  filter_upwards [(TauCeti.tendsto_laurentSeries_iff_orderTop_sub id f).mp
    Filter.tendsto_id ((d : ℤ) * a + r)] with g hg
  rw [le_orderTop_iff_forall] at hg ⊢
  intro k hk
  rw [coeff_sub, coeff_contract, coeff_contract]
  have hd : (0 : ℤ) < d := by exact_mod_cast d.pos
  have hk' : k < a := WithTop.coe_lt_coe.mp hk
  have hi : (d : ℤ) * k + r < (d : ℤ) * a + r := by nlinarith
  exact hg _ (WithTop.coe_lt_coe.mpr hi)

/-- Contraction is additive. -/
@[simp]
theorem contract_add {S : Type*} [AddMonoid S] (d : ℕ+) (f g : S⸨X⸩) (r : Fin d) :
    contract d (f + g) r = contract d f r + contract d g r := by
  ext k
  simp

/-- Every congruence component of the zero series is zero. -/
@[simp]
theorem contract_zero {S : Type*} [Zero S] (d : ℕ+) (r : Fin d) :
    contract d (0 : S⸨X⸩) r = 0 := by
  ext k
  simp

/-- Contraction commutes with scalar multiplication. -/
@[simp]
theorem contract_smul {M S : Type*} [Zero S] [SMulZeroClass M S] (d : ℕ+) (c : M) (f : S⸨X⸩)
    (r : Fin d) : contract d (c • f) r = c • contract d f r := by
  ext k
  simp

/-- Contraction commutes with finite sums. -/
@[simp]
theorem contract_sum {ι S : Type*} [AddCommMonoid S] (d : ℕ+) (s : Finset ι) (f : ι → S⸨X⸩)
    (r : Fin d) : contract d (∑ i ∈ s, f i) r = ∑ i ∈ s, contract d (f i) r := by
  ext k
  simp

/-- The congruence components of a monomial: `X ^ m` contributes to component `r` exactly when
`m ≡ r` modulo `d`, and then as the monomial of exponent `(m - r) / d`. -/
@[simp]
theorem contract_single {S : Type*} [Zero S] (d : ℕ+) (m : ℤ) (a : S) (r : Fin d) :
    contract d (single m a) r = if (d : ℤ) ∣ m - r then single ((m - r) / d) a else 0 := by
  ext k
  have hd : (d : ℤ) ≠ 0 := by exact_mod_cast d.ne_zero
  rw [coeff_contract, coeff_single]
  by_cases hdvd : (d : ℤ) ∣ m - r
  · rw [ite_eq_left hdvd, coeff_single]
    obtain ⟨j, hj⟩ := hdvd
    rw [hj, Int.mul_ediv_cancel_left _ hd]
    by_cases hk : k = j
    · rw [ite_eq_left (by rw [hk]; linear_combination -hj), ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right]
      exact fun h ↦ hk (mul_left_cancel₀ hd (by linear_combination h + hj))
  · rw [ite_eq_right hdvd, coeff_zero, ite_eq_right]
    intro h
    exact hdvd ⟨k, by linear_combination -h⟩

/-- The congruence components of `1` vanish except at residue zero. -/
@[simp]
theorem contract_one {S : Type*} [Zero S] [One S] (d : ℕ+) (r : Fin d) :
    contract d (1 : S⸨X⸩) r = if r = 0 then 1 else 0 := by
  rw [← single_zero_one, contract_single]
  by_cases hr : r = 0
  · subst hr
    simp
  · have hr0 : (0 : ℤ) < r := by
      have : (r : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hr
      omega
    have hrd : (r : ℤ) < d := by exact_mod_cast r.isLt
    have hdvd : ¬ (d : ℤ) ∣ 0 - r := by
      rw [zero_sub, dvd_neg]
      exact fun h ↦ hr0.ne' (Int.eq_zero_of_dvd_of_nonneg_of_lt hr0.le hrd h)
    rw [ite_eq_right hdvd, ite_eq_right hr]

/-- At exponent `d * k + r`, a sum of expanded congruence components recovers coefficient `k`
of component `r`. -/
theorem coeff_sum_single_mul_expand {A : Type*} [CommSemiring A] (d : ℕ+)
    (g : Fin d → A⸨X⸩) (r : Fin d) (k : ℤ) :
    (∑ s : Fin d, single (s : ℤ) 1 * expand A d (g s)).coeff ((d : ℤ) * k + r) =
      (g r).coeff k := by
  simp only [coeff_sum, coeff_single_mul, one_mul]
  rw [Finset.sum_eq_single r]
  · convert coeff_expand_mul d (g r) k using 1
    simp
  · intro s _ hsr
    apply coeff_expand_of_not_dvd
    intro hdiv
    have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd hdiv)
    simp only [Int.mul_add_emod_self_left] at hmod
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.isLt),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast s.isLt)] at hmod
    exact hsr (Fin.ext (by exact_mod_cast hmod.symm))
  · simp

/-- A Laurent series is the sum of its expanded exponent-congruence components. -/
theorem sum_single_mul_expand_contract {A : Type*} [CommSemiring A] (d : ℕ+) (f : A⸨X⸩) :
    ∑ r : Fin d, single (r : ℤ) 1 * expand A d (contract d f r) = f := by
  ext z
  let r : Fin d := ⟨z.natMod d, Int.natMod_lt d.ne_zero⟩
  have hr : (r : ℤ) = z % d := by
    simp only [r, Int.natMod]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast d.ne_zero))
  have hz : (d : ℤ) * (z / d) + r = z := by
    rw [hr, add_comm, Int.emod_add_mul_ediv]
  rw [← hz, coeff_sum_single_mul_expand, coeff_contract, hz]

/-- The components in an expansion by exponent congruence classes are unique. -/
theorem contract_eq_of_sum_eq {A : Type*} [CommSemiring A] (d : ℕ+) (g : Fin d → A⸨X⸩)
    (f : A⸨X⸩) (h : ∑ r : Fin d, single (r : ℤ) 1 * expand A d (g r) = f) (r : Fin d) :
    contract d f r = g r := by
  ext k
  rw [coeff_contract, ← h, coeff_sum_single_mul_expand]

/-- Multiplication by an expanded series passes through the exponent-congruence components. -/
@[simp]
theorem contract_expand_mul {A : Type*} [CommSemiring A] (d : ℕ+) (g h : A⸨X⸩) (r : Fin d) :
    contract d (expand A d g * h) r = g * contract d h r := by
  refine contract_eq_of_sum_eq d (fun s ↦ g * contract d h s) _ ?_ r
  conv_rhs => rw [← sum_single_mul_expand_contract d h]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, mul_left_comm]

/-- The congruence components of an expanded series: `expand A d g` lies in the residue-zero
component, where it contracts back to `g`. -/
@[simp]
theorem contract_expand {A : Type*} [CommSemiring A] (d : ℕ+) (g : A⸨X⸩) (r : Fin d) :
    contract d (expand A d g) r = if r = 0 then g else 0 := by
  simpa using contract_expand_mul d g 1 r

/-- Multiplication by `X ^ r`, for `r < d`, moves the residue-zero component to component `r`. -/
@[simp]
theorem contract_single_mul_self {A : Type*} [Semiring A] (d : ℕ+) (f : A⸨X⸩) (r : Fin d) :
    contract d (single (r : ℤ) 1 * f) r = contract d f 0 := by
  ext k
  simp [coeff_single_mul]



/-! ### Expansion and integer monomial shifts -/

section SingleMulExpand

variable {R : Type*} [CommSemiring R]

/-- Exact coefficient conversion.  Unsupported residue classes are zero, while supported
indices retain the coefficient at `(ell - z) / t`, including negative and zero indices. -/
theorem coeff_single_mul_expand (t : ℕ+) (z ell : ℤ) (a : LaurentSeries R) :
    (HahnSeries.single z 1 * LaurentSeries.expand R t a).coeff ell =
      if (t : ℤ) ∣ ell - z then a.coeff ((ell - z) / t) else 0 := by
  rw [HahnSeries.coeff_single_mul, one_mul]
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    rw [hn, Int.mul_ediv_cancel_left _ (by exact_mod_cast t.ne_zero),
      LaurentSeries.coeff_expand_mul]
  · exact LaurentSeries.coeff_expand_of_not_dvd t a h

/-- A supported scalar coefficient is exactly the original coefficient. -/
@[simp]
theorem coeff_single_mul_expand_mul_add (t : ℕ+) (z n : ℤ) (a : LaurentSeries R) :
    (HahnSeries.single z 1 * LaurentSeries.expand R t a).coeff ((t : ℤ) * n + z) = a.coeff n := by
  rw [HahnSeries.coeff_single_mul, add_sub_cancel_right, one_mul,
    LaurentSeries.coeff_expand_mul]

/-- Expansion followed by a monomial shift sends the support through `n ↦ t * n + z`. -/
theorem support_single_mul_expand (t : ℕ+) (z : ℤ) (a : LaurentSeries R) :
    (HahnSeries.single z 1 * LaurentSeries.expand R t a).support =
      (fun n : ℤ ↦ (t : ℤ) * n + z) '' a.support := by
  ext l
  rw [HahnSeries.mem_support, HahnSeries.coeff_single_mul, one_mul,
    ← HahnSeries.mem_support, LaurentSeries.support_expand]
  simp only [Set.mem_image, eq_sub_iff_add_eq]

/-- Reindexing transports the Laurent lower bound from `a.order` to `t * a.order + z`. -/
theorem coeff_single_mul_expand_eq_zero_of_lt (t : ℕ+) (z ell : ℤ) (a : LaurentSeries R)
    (hell : ell < (t : ℤ) * a.order + z) :
    (HahnSeries.single z 1 * LaurentSeries.expand R t a).coeff ell = 0 := by
  rw [HahnSeries.coeff_single_mul, one_mul]
  exact LaurentSeries.coeff_expand_of_lt_mul_order t (by omega)

/-- The reindexing loses no coefficient information: coefficients in the supported residue class
recover every coefficient of the original Laurent series. -/
theorem single_mul_expand_injective (t : ℕ+) (z : ℤ) :
    Function.Injective (fun a : LaurentSeries R ↦
      HahnSeries.single z 1 * LaurentSeries.expand R t a) := by
  intro a b hab
  ext n
  have h := congrArg (fun s : LaurentSeries R ↦ s.coeff ((t : ℤ) * n + z)) hab
  simpa only [coeff_single_mul_expand_mul_add] using h

end SingleMulExpand

/-! ### Ramified levels in rational exponents -/

/-- Division by a positive integer as an order embedding `ℤ ↪o ℚ`. -/
private def divOrderEmbedding (n : ℕ+) : ℤ ↪o ℚ :=
  OrderEmbedding.ofStrictMono (fun k ↦ (k : ℚ) / n)
    fun _ _ h ↦ div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast n.pos)

private theorem divOrderEmbedding_apply (n : ℕ+) (k : ℤ) : divOrderEmbedding n k = k / n :=
  rfl

variable (R) in
/-- The level-`n` embedding of Laurent series into Hahn series with rational exponents,
substituting `X ↦ t ^ (1 / n)`: the coefficient of `X ^ k` becomes the coefficient of
`t ^ (k / n)`. -/
noncomputable def ramifiedEmbedding (n : ℕ+) : R⸨X⸩ →ₐ[R] HahnSeries ℚ R where
  toFun := embDomain (divOrderEmbedding n)
  map_one' := embDomain_one _ (by simp [divOrderEmbedding_apply])
  map_mul' := embDomain_mul _ fun _ _ ↦ by simp [divOrderEmbedding_apply, add_div]
  map_zero' := embDomain_zero
  map_add' := embDomain_add _
  commutes' r := by simp [algebraMap_apply', divOrderEmbedding_apply]

private theorem ramifiedEmbedding_apply (n : ℕ+) (f : R⸨X⸩) :
    ramifiedEmbedding R n f = embDomain (divOrderEmbedding n) f :=
  rfl

/-- The coefficient of `t ^ (k / n)` in the level-`n` image of `f` is the coefficient of `X ^ k`
in `f`. -/
@[simp]
theorem coeff_ramifiedEmbedding_intCast_div (n : ℕ+) (f : R⸨X⸩) (k : ℤ) :
    (ramifiedEmbedding R n f).coeff ((k : ℚ) / n) = f.coeff k :=
  embDomain_coeff (f := divOrderEmbedding n)

/-- The `(m / n)`-th coefficient of the level-`n` image of a power series `f` is `coeff m f`. -/
@[simp]
theorem coeff_ramifiedEmbedding_coe_natCast_div (n : ℕ+) (f : R⟦X⟧) (m : ℕ) :
    (ramifiedEmbedding R n (f : R⸨X⸩)).coeff ((m : ℚ) / n) = PowerSeries.coeff m f := by
  rw [← Int.cast_natCast (R := ℚ), coeff_ramifiedEmbedding_intCast_div, PowerSeries.coeff_coe]
  have hm : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  simp [not_lt.mpr hm]

/-- The coefficients of the level-`n` image of `f` vanish at exponents whose denominator does not
divide `n`. -/
theorem coeff_ramifiedEmbedding_of_not_den_dvd (n : ℕ+) (f : R⸨X⸩) {q : ℚ}
    (hq : ¬ q.den ∣ n) : (ramifiedEmbedding R n f).coeff q = 0 := by
  refine embDomain_of_notMem_range fun ⟨k, hk⟩ ↦ hq ?_
  exact (Rat.den_dvd_iff_exists_eq_intCast_div n.ne_zero).mpr ⟨k, hk.symm⟩

/-- The level-`n` embedding sends the monomial `r X ^ k` to `r t ^ (k / n)`. -/
@[simp]
theorem ramifiedEmbedding_single (n : ℕ+) (k : ℤ) (r : R) :
    ramifiedEmbedding R n (single k r) = single ((k : ℚ) / n) r :=
  embDomain_single

/-- The support of the level-`n` image of `f` is the support of `f` divided by `n`. -/
theorem support_ramifiedEmbedding (n : ℕ+) (f : R⸨X⸩) :
    (ramifiedEmbedding R n f).support = (fun k : ℤ ↦ (k : ℚ) / n) '' f.support :=
  support_embDomain _ f

/-- The order of the level-`n` image of `f` is the order of `f` divided by `n`. -/
@[simp]
theorem orderTop_ramifiedEmbedding (n : ℕ+) (f : R⸨X⸩) :
    (ramifiedEmbedding R n f).orderTop = f.orderTop.map fun k : ℤ ↦ (k : ℚ) / n :=
  orderTop_embDomain

/-- The level-`n` embedding is injective. -/
theorem ramifiedEmbedding_injective (n : ℕ+) : Function.Injective (ramifiedEmbedding R n) :=
  embDomain_injective

/-- The order of the level-`n` image of `f` is the order of `f` divided by `n`. -/
@[simp]
theorem order_ramifiedEmbedding (n : ℕ+) (f : R⸨X⸩) :
    (ramifiedEmbedding R n f).order = (f.order : ℚ) / n := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hι : ramifiedEmbedding R n f ≠ 0 :=
    (map_ne_zero_iff _ (ramifiedEmbedding_injective n)).mpr hf
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero hι, orderTop_ramifiedEmbedding,
    ← order_eq_orderTop_of_ne_zero hf, WithTop.map_coe]

/-- The level-`n` image consists of the Hahn series all of whose exponents have denominator
dividing `n`. -/
theorem mem_range_ramifiedEmbedding_iff (n : ℕ+) {x : HahnSeries ℚ R} :
    x ∈ (ramifiedEmbedding R n).range ↔ ∀ q ∈ x.support, q.den ∣ n := by
  rw [AlgHom.mem_range, ← Set.mem_range, funext (ramifiedEmbedding_apply n),
    mem_range_embDomain_iff]
  refine forall₂_congr fun q _ ↦ ?_
  rw [Rat.den_dvd_iff_exists_eq_intCast_div n.ne_zero]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

/-- The transition map `X ↦ X ^ d` from level `n` to level `n * d` commutes with the embeddings
into rational exponents. -/
@[simp]
theorem ramifiedEmbedding_expand (n d : ℕ+) (f : R⸨X⸩) :
    ramifiedEmbedding R (n * d) (expand R d f) = ramifiedEmbedding R n f := by
  rw [ramifiedEmbedding_apply, ramifiedEmbedding_apply, expand_apply, embDomain_embDomain]
  congr 1
  ext k
  have hd : ((d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast d.ne_zero
  simp only [RelEmbedding.trans_apply, Int.mulOrderEmbedding_apply, divOrderEmbedding_apply,
    PNat.mul_coe, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp

/-- `ramifiedEmbedding_expand` as an equality of algebra maps. -/
theorem ramifiedEmbedding_comp_expand (n d : ℕ+) :
    (ramifiedEmbedding R (n * d)).comp (expand R d) = ramifiedEmbedding R n :=
  AlgHom.ext (ramifiedEmbedding_expand n d)

/-- For `n ∣ m`, level `n` is contained in level `m`. -/
theorem range_ramifiedEmbedding_le_of_dvd {n m : ℕ+} (h : n ∣ m) :
    (ramifiedEmbedding R n).range ≤ (ramifiedEmbedding R m).range := fun _ hx ↦
  (mem_range_ramifiedEmbedding_iff m).mpr fun q hq ↦
    ((mem_range_ramifiedEmbedding_iff n).mp hx q hq).trans (PNat.dvd_iff.mp h)

/-- Over a nontrivial ring, level `n` is contained in level `m` exactly when `n ∣ m`. -/
theorem range_ramifiedEmbedding_le_iff [Nontrivial R] {n m : ℕ+} :
    (ramifiedEmbedding R n).range ≤ (ramifiedEmbedding R m).range ↔ n ∣ m := by
  refine ⟨fun h ↦ ?_, range_ramifiedEmbedding_le_of_dvd⟩
  have hmem : single ((n : ℚ)⁻¹) (1 : R) ∈ (ramifiedEmbedding R m).range :=
    h ⟨single 1 1, by simp⟩
  have := (mem_range_ramifiedEmbedding_iff m).mp hmem ((n : ℚ)⁻¹) (by simp)
  rw [Rat.inv_natCast_den_of_pos n.pos] at this
  exact PNat.dvd_iff.mpr this

/-- The intersection of levels `n` and `m` is level `gcd n m`. -/
theorem range_ramifiedEmbedding_inf (n m : ℕ+) :
    (ramifiedEmbedding R n).range ⊓ (ramifiedEmbedding R m).range =
      (ramifiedEmbedding R (n.gcd m)).range := by
  ext x
  simp only [Algebra.mem_inf, mem_range_ramifiedEmbedding_iff, PNat.gcd_coe, Nat.dvd_gcd_iff]
  exact forall₂_and.symm

end LaurentSeries
