/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Valuation.Dominates
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Localization.Integer
import TauCeti.RingTheory.LocalRing.HilbertSamuel
import TauCeti.RingTheory.LocalRing.SystemOfParameters

/-!
# The rational rank of a real valuation dominating a Noetherian local ring

Let `V` be a valuation subring of a field `K` dominating a Noetherian local ring `(R, 𝔪)` mapping
to `K`. Write `v` for the valuation of `V`, additively in this description (`v(f) ≥ 0` for
`f ∈ R`, `v(f) > 0` for `f ∈ 𝔪`). If `V` has archimedean value group (height at most one, so that
its value group embeds in `ℝ`) and `K` is the fraction field of `R`, then the rational rank of the
value group is at most the Krull dimension of `R`. This is the bound on the rational rank in the
Abhyankar inequality `rr(Γ_V) + trdeg(κ_V / κ_R) ≤ dim R` for real valuations, the case to which
Huneke and Swanson reduce the general inequality by induction on the dimension.

The proof counts values, and only uses the valuation `r ↦ v(r)` of `R`, which is nonnegative. Let
`x₁, …, x_r, y ∈ R` be such that the differences `v(x_i) - v(y)` are linearly independent over
`ℤ`, and such that every power of `𝔪` beyond some point has values at least `v(x_i)` and `v(y)`.
Let `μ` be the greatest of these values, and `N` be such that `𝔪 ^ N` has values at least `μ`.
For `k ≥ 1`, the `k ^ r` elements `x^β y^(rk - |β|)` with `0 ≤ β_i < k` have pairwise distinct
values, all at most `rk·μ`, so their valuation ideals `{f ∈ R : v(f) ≥ γ}` form a strict chain of
`k ^ r` ideals containing `𝔪 ^ (Nrk)`. Hence `k ^ r ≤ ℓ(R ⧸ 𝔪 ^ (Nrk)) + 1`. The length is bounded
for large `k` by a polynomial in `k` of degree at most `dim R`, so `r ≤ dim R`
(`TauCeti.natCast_le_ringKrullDim_of_eventually_pow_le_mul_length_add_one`).

For a valuation with archimedean value group, every element of `R` with finite value (nonzero
image in `K`) bounds the values of some power of `𝔪`. If `R` has fraction field `K`, every finite
family of elements of the value group, after clearing denominators, has the form `v(x_i) - v(y)`
with `x_i, y ∈ R`, which gives the bound on the rational rank.

## Main results

* `Valuation.card_le_length_add_one`: for a valuation `v` of `R` bounded by `1`, if an ideal `J`
  lies in the valuation ideals of the members of a finite set `T` of values, then
  `#T ≤ ℓ(R ⧸ J) + 1`.
* `Valuation.card_le_ringKrullDim`: if `v` is a valuation of a Noetherian local ring `R` bounded
  by `1`, and `x : ι → R`, `y : R` have values bounding those of powers of `𝔪`, with the
  `v(x_i) - v(y)` independent over `ℤ`, then the cardinality of `ι` is at most `dim R`.
* `Valuation.exists_maximalIdeal_pow_le_leIdealOfLeOne`: for such a valuation with archimedean
  value group that is below `1` on `𝔪`, every nonzero value bounds the values of some power
  of `𝔪`.
* `ValuationSubring.Dominates.rank_valueGroup_le_ringKrullDim`: a valuation subring with
  archimedean value group dominating a Noetherian local ring `R` with fraction field `K` has
  rational rank at most `dim R`.

## References

* C. Huneke and I. Swanson, *Integral Closure of Ideals, Rings, and Modules*, London Mathematical
  Society Lecture Note Series 336, Cambridge University Press, 2006, Theorem 6.6.7.
* S. Abhyankar, *On the valuations centered in a local domain*, Amer. J. Math. 78 (1956),
  321–348.
-/

public section

open IsLocalRing

namespace Valuation

variable {R : Type*} [CommRing R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation R Γ₀)

/-- **Distinct values give a chain of ideals.** Let `v` be a valuation of `R` bounded by `1`. If
an ideal `J` of `R` lies in the valuation ideals of the members of a finite set `T` of values of
elements of `R`, then `#T ≤ ℓ(R ⧸ J) + 1`: these valuation ideals form a strict chain of `#T`
ideals containing `J`. -/
theorem card_le_length_add_one (hv : ∀ r, v r ≤ 1) (T : Finset Γ₀) (hT : ∀ γ ∈ T, ∃ r, v r = γ)
    {J : Ideal R} (hJ : ∀ γ ∈ T, J ≤ v.leIdealOfLeOne hv γ) :
    (T.card : ℕ∞) ≤ Module.length R (R ⧸ J) + 1 := by
  cases hc : T.card with
  | zero => simp
  | succ n =>
    let e := T.orderEmbOfFin hc
    have hmem (i : Fin (n + 1)) : e i ∈ T := T.orderEmbOfFin_mem hc i
    have hF : StrictMono fun i ↦ v.leIdealOfLeOne hv (e i) := by
      intro i j hij
      have hlt : e i < e j := e.strictMono hij
      obtain ⟨r, hr⟩ := hT _ (hmem j)
      refine lt_of_le_of_ne (leIdealOfLeOne_mono hv hlt.le) fun heq ↦ ?_
      have hrj : r ∈ v.leIdealOfLeOne hv (e j) := mem_leIdealOfLeOne.mpr hr.le
      have heq' : v.leIdealOfLeOne hv (e i) = v.leIdealOfLeOne hv (e j) := heq
      rw [← heq', mem_leIdealOfLeOne] at hrj
      exact (hr ▸ hlt).not_ge hrj
    have h : (n : ℕ∞) ≤ Module.length R (R ⧸ J) := by
      rw [Module.length_quotient]
      exact Order.length_le_coheight (p := LTSeries.mk n _ hF) (hJ _ (hmem 0))
    push_cast
    exact add_le_add_left h 1

variable [IsLocalRing R]

/-- The counting step, in Mathlib's multiplicative convention for a valuation `v` of `R` bounded
by `1`. Suppose that the values `v(x_i) / v(y)` are independent over `ℤ`, that `μ` is a lower
bound of the values of the `x_i` and `y`, and that `𝔪 ^ L` has values at most `μ`. Then for every
`k` the `k ^ r` elements `x^β y^(rk - |β|)` with `β_i < k` have distinct values, at least
`μ ^ (rk)`, so that `k ^ r ≤ ℓ(R ⧸ 𝔪 ^ (Lrk)) + 1`, where `r` is the cardinality of `ι`.
Additively: `μ` is an upper bound of the values of the `x_i` and `y`, `𝔪 ^ L` has values at least
`μ`, and the monomials have values at most `rk·μ`. -/
private theorem pow_card_le_length_add_one (hv : ∀ r, v r ≤ 1) {ι : Type*} [Fintype ι]
    (x : ι → R) (y : R)
    (hxy : ∀ β β' : ι → ℕ, β ≠ β' →
      v ((∏ i, x i ^ β i) * y ^ ∑ i, β' i) ≠ v ((∏ i, x i ^ β' i) * y ^ ∑ i, β i))
    (hy0 : v y ≠ 0) {μ : Γ₀} (hμx : ∀ i, μ ≤ v (x i)) (hμy : μ ≤ v y)
    {L : ℕ} (hL : maximalIdeal R ^ L ≤ v.leIdealOfLeOne hv μ) (k : ℕ) :
    ((k ^ Fintype.card ι : ℕ) : ℕ∞) ≤
      Module.length R (R ⧸ maximalIdeal R ^ (L * (Fintype.card ι * k))) + 1 := by
  classical
  set D := Fintype.card ι * k
  set c := v y
  let z : (ι → ℕ) → R := fun β ↦ (∏ i, x i ^ β i) * y ^ (D - ∑ i, β i)
  let B := Fintype.piFinset fun _ : ι ↦ Finset.range k
  have hvz (β : ι → ℕ) (n : ℕ) :
      v ((∏ i, x i ^ β i) * y ^ n) = (∏ i, v (x i) ^ β i) * c ^ n := by
    simp [c]
  have hsum (β : ι → ℕ) (hβ : β ∈ B) : ∑ i, β i ≤ D := by
    have hle : ∀ i ∈ Finset.univ, β i ≤ k := fun i _ ↦
      (Finset.mem_range.mp (Fintype.mem_piFinset.mp hβ i)).le
    simpa [D] using Finset.sum_le_card_nsmul _ _ _ hle
  -- Distinct exponents give distinct values: multiply both values by `c ^ (|β| + |β'|)`.
  have hinj : Set.InjOn (fun β ↦ v (z β)) B := by
    intro β hβ β' hβ' h
    by_contra hne
    refine hxy β β' hne ?_
    simp only [z, hvz] at h ⊢
    generalize ∏ i, v (x i) ^ β i = A at h ⊢
    generalize ∏ i, v (x i) ^ β' i = A' at h ⊢
    have hD : D - ∑ i, β i + (∑ i, β i + ∑ i, β' i) = ∑ i, β' i + D := by
      have := hsum β hβ; omega
    have hD' : D - ∑ i, β' i + (∑ i, β i + ∑ i, β' i) = ∑ i, β i + D := by
      have := hsum β' hβ'; omega
    refine mul_right_cancel₀ (pow_ne_zero D hy0) ?_
    calc A * c ^ (∑ i, β' i) * c ^ D = A * c ^ (D - ∑ i, β i) * c ^ (∑ i, β i + ∑ i, β' i) := by
          rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, hD]
      _ = A' * c ^ (D - ∑ i, β' i) * c ^ (∑ i, β i + ∑ i, β' i) := by rw [h]
      _ = A' * c ^ (∑ i, β i) * c ^ D := by rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, hD']
  have hval (β : ι → ℕ) (hβ : β ∈ B) : μ ^ D ≤ v (z β) := by
    calc μ ^ D = (∏ i, μ ^ β i) * μ ^ (D - ∑ i, β i) := by
          rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.add_sub_cancel' (hsum β hβ)]
      _ ≤ (∏ i, v (x i) ^ β i) * c ^ (D - ∑ i, β i) :=
          mul_le_mul' (Finset.prod_le_prod fun i _ ↦ pow_le_pow_left₀ zero_le (hμx i) _)
            (pow_le_pow_left₀ zero_le hμy _)
      _ = v (z β) := (hvz β _).symm
  have h := v.card_le_length_add_one hv (B.image fun β ↦ v (z β))
    (fun γ hγ ↦ by
      obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hγ
      exact ⟨z β, rfl⟩)
    (J := maximalIdeal R ^ (L * D)) (fun γ hγ ↦ by
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
      rw [pow_mul]
      exact (Ideal.pow_right_mono hL D).trans
        ((leIdealOfLeOne_pow_le hv μ D).trans (leIdealOfLeOne_mono hv (hval β hβ))))
  rwa [Finset.card_image_of_injOn hinj, Fintype.card_piFinset, Finset.card_range,
    Finset.prod_const, Finset.card_univ] at h

/-- **Values independent over `ℤ` are at most `dim R` in number.** Let `v` be a valuation of a
Noetherian local ring `(R, 𝔪)` bounded by `1`, and let `x : ι → R` and `y : R` be such that the
values `v(x_i) - v(y)` (additively) are linearly independent over `ℤ`: for exponents `β ≠ β'`, the
elements `x^β y^|β'|` and `x^β' y^|β|` have different values. Suppose that for each `i` some power
of `𝔪` has all its values at least `v(x_i)`, and likewise for `y`; by
`Valuation.exists_maximalIdeal_pow_le_leIdealOfLeOne` this holds when the value group is
archimedean, `v` is below `1` on `𝔪`, and the `x_i` and `y` have finite value, i.e. nonzero value
in the multiplicative convention. Then `ι` has at most `dim R` elements. -/
theorem card_le_ringKrullDim [IsNoetherianRing R] (hv : ∀ r, v r ≤ 1) {ι : Type*} [Fintype ι]
    (x : ι → R) (y : R)
    (hxy : ∀ β β' : ι → ℕ, β ≠ β' →
      v ((∏ i, x i ^ β i) * y ^ ∑ i, β' i) ≠ v ((∏ i, x i ^ β' i) * y ^ ∑ i, β i))
    (hx : ∀ i, ∃ n, ∀ f ∈ maximalIdeal R ^ n, v f ≤ v (x i))
    (hy : ∃ n, ∀ f ∈ maximalIdeal R ^ n, v f ≤ v y) :
    (Fintype.card ι : WithBot ℕ∞) ≤ ringKrullDim R := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simpa using ringKrullDim_nonneg_of_nontrivial
  -- The value of `y` is nonzero: otherwise `x_{i₀} y²` and `x_{i₀}² y` both have value zero.
  have hy0 : v y ≠ 0 := fun h0 ↦
    hxy (Pi.single i₀ 1) (Pi.single i₀ 2) (fun h ↦ by simpa using congrFun h i₀) (by simp [h0])
  -- The least value `μ` in the multiplicative order (additively, the greatest) among those of the
  -- `x_i` and `y` bounds the values of a power of `𝔪`.
  let w : Option ι → Γ₀ := fun o ↦ v (o.elim y x)
  obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
  obtain ⟨N, hN⟩ : ∃ N, ∀ f ∈ maximalIdeal R ^ N, v f ≤ w o := by
    cases o with
    | none => exact hy
    | some i => exact hx i
  refine TauCeti.natCast_le_ringKrullDim_of_eventually_pow_le_mul_length_add_one
    (M := N * Fintype.card ι) (C := 1) (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Nat.cast_one, one_mul, mul_assoc]
  refine v.pow_card_le_length_add_one hv x y hxy hy0 (μ := Finset.univ.inf' Finset.univ_nonempty w)
    (fun i ↦ Finset.inf'_le w (Finset.mem_univ (some i))) (Finset.inf'_le w (Finset.mem_univ none))
    (fun f hf ↦ ?_) k
  rw [mem_leIdealOfLeOne, ho]
  exact hN f hf

/-- **Nonzero values bound the values of a power of the maximal ideal.** Let `v` be a valuation of
a Noetherian local ring `(R, 𝔪)` with archimedean value group, bounded by `1` and below `1` on `𝔪`.
Then every nonzero `γ` in the value group with zero (multiplicative convention) bounds the values
of some power of `𝔪`. -/
theorem exists_maximalIdeal_pow_le_leIdealOfLeOne [IsNoetherianRing R] [MulArchimedean Γ₀]
    (hv : ∀ r, v r ≤ 1) (hm : ∀ r ∈ maximalIdeal R, v r < 1) {γ : Γ₀} (hγ : γ ≠ 0) :
    ∃ n, maximalIdeal R ^ n ≤ v.leIdealOfLeOne hv γ := by
  classical
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (maximalIdeal R) : (maximalIdeal R).FG)
  set a := (insert 0 G).sup' (Finset.insert_nonempty _ _) fun g ↦ v g
  have hmem (g : R) (hg : g ∈ insert 0 G) : g ∈ maximalIdeal R := by
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact (maximalIdeal R).zero_mem
    · exact hG ▸ Ideal.subset_span hg
  have ha1 : a < 1 := (Finset.sup'_lt_iff _).mpr fun g hg ↦ hm g (hmem g hg)
  have hle : maximalIdeal R ≤ v.leIdealOfLeOne hv a := hG ▸ Ideal.span_le.mpr fun g hg ↦
    mem_leIdealOfLeOne.mpr (Finset.le_sup' (fun g ↦ v g) (Finset.mem_insert_of_mem hg))
  obtain ⟨n, hn⟩ := exists_pow_lt₀ ha1 (Units.mk0 γ hγ)
  exact ⟨n, (Ideal.pow_right_mono hle n).trans ((leIdealOfLeOne_pow_le hv a n).trans
    (leIdealOfLeOne_mono hv hn.le))⟩

end Valuation

namespace ValuationSubring

variable {K : Type*} [Field K] {V : ValuationSubring K} {R : Type*} [CommRing R] [IsLocalRing R]
  [Algebra R K]

namespace Dominates

/-- **The rational rank of a real valuation is at most the dimension.** If a valuation subring `V`
of the fraction field `K` of a Noetherian local ring `R` dominates `R` and has archimedean value
group, then the rational rank of `V`, the rank over `ℤ` of its value group, is at most the Krull
dimension of `R`. The valuation subrings with archimedean value group are those of height at most
one, whose value groups embed in `ℝ`. -/
theorem rank_valueGroup_le_ringKrullDim [IsNoetherianRing R] [IsFractionRing R K]
    [MulArchimedean V.ValueGroupˣ] (hV : V.Dominates R) :
    (Module.rank ℤ (Additive V.ValueGroupˣ)).toENat ≤ ringKrullDim R := by
  classical
  have : MulArchimedean V.ValueGroup := Units.mulArchimedean_iff.mp inferInstance
  obtain ⟨xs, hxs⟩ := TauCeti.exists_isSystemOfParameters R
  have hrank : Module.rank ℤ (Additive V.ValueGroupˣ) ≤ xs.length := by
    refine rank_le fun s hs ↦ ?_
    -- Write each member of `s` as a value `v(z_q)` and clear denominators: `b z_q = a_q`.
    choose z hz using fun q : s ↦ V.valuation_surjective ((Additive.toMul q.val : V.ValueGroupˣ) :
      V.ValueGroup)
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ z
    choose a ha using fun q ↦ hb q (Finset.mem_univ q)
    have hb0 : V.valuation (algebraMap R K b) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
    have hva (q : s) : V.valuation (algebraMap R K (a q)) = V.valuation (algebraMap R K b) *
        ((Additive.toMul q.val : V.ValueGroupˣ) : V.ValueGroup) := by
      rw [ha, Algebra.smul_def, map_mul, hz]
    have hvx (β : s → ℕ) (n : ℕ) : V.valuation (algebraMap R K ((∏ q, a q ^ β q) * (b : R) ^ n)) =
        V.valuation (algebraMap R K b) ^ (∑ q, β q + n) *
          ((∏ q, Additive.toMul q.val ^ β q : V.ValueGroupˣ) : V.ValueGroup) := by
      simp only [map_mul, map_prod, map_pow, hva, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, Units.coe_prod, Units.val_pow_eq_pow_val, pow_add]
      exact mul_right_comm _ _ _
    -- Count values with the valuation `r ↦ v(r)` of `R`, which is bounded by `1` and below `1`
    -- on the maximal ideal.
    have hv := hV.isCenteredAt.valuation_algebraMap_le_one
    have hm (r : R) (hr : r ∈ maximalIdeal R) : V.valuation.comap (algebraMap R K) r < 1 :=
      (hV.isCenteredAt.valuation_algebraMap_lt_one_iff r).mpr hr
    have hcard := (V.valuation.comap (algebraMap R K)).card_le_ringKrullDim hv a (b : R)
      (fun β β' hne heq ↦ hne ?_) (fun q ↦ ?_) ?_
    · rw [← hxs.length_eq, Fintype.card_coe] at hcard
      exact_mod_cast hcard
    · -- Equal values force equal exponents, by independence of the members of `s`.
      rw [Valuation.comap_apply, Valuation.comap_apply, hvx, hvx, add_comm (∑ q, β q)] at heq
      have hprod := Units.val_injective (mul_left_cancel₀ (pow_ne_zero _ hb0) heq)
      have hsum : ∑ q, ((β q : ℤ) - β' q) • (q : Additive V.ValueGroupˣ) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul, sub_eq_zero]
        apply_fun Additive.ofMul at hprod
        simpa [ofMul_prod, ofMul_pow] using hprod
      funext q
      exact_mod_cast sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hs _ hsum q)
    · obtain ⟨n, hn⟩ := Valuation.exists_maximalIdeal_pow_le_leIdealOfLeOne _ hv hm
        (γ := V.valuation (algebraMap R K (a q)))
        (by rw [hva]; exact mul_ne_zero hb0 (Units.ne_zero _))
      exact ⟨n, fun f hf ↦ Valuation.mem_leIdealOfLeOne.mp (hn hf)⟩
    · obtain ⟨n, hn⟩ := Valuation.exists_maximalIdeal_pow_le_leIdealOfLeOne _ hv hm hb0
      exact ⟨n, fun f hf ↦ Valuation.mem_leIdealOfLeOne.mp (hn hf)⟩
  rw [← hxs.length_eq]
  exact_mod_cast Cardinal.toENat.monotone' hrank |>.trans_eq (by simp)

end Dominates

end ValuationSubring
