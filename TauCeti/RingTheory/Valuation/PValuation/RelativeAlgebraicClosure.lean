/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import TauCeti.Algebra.Order.Group.Presburger
public import TauCeti.RingTheory.Valuation.PValuation.PadicallyClosed
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.PValuation.Characterization
import TauCeti.RingTheory.Valuation.PValuation.Comap
import TauCeti.RingTheory.Valuation.PValuation.Eisenstein
import TauCeti.RingTheory.Valuation.PValuation.Invariants
import TauCeti.RingTheory.Valuation.PValuation.SameRank
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuationSubring.Presburger

/-!
# Algebraically closed subfields of p-adically closed fields

Let `(L, W)` be a p-adically closed field of p-rank `d` and `K` a subfield of `L`, carrying the
induced valuation `V = W.comap (algebraMap K L)`. Then `K` is algebraically closed in `L` if and
only if `(K, V)` is p-adically closed of p-rank `d` (Prestel–Roquette, Theorem 3.4). This is the
p-adic analogue of the fact that a subfield of a real closed field which is algebraically closed in
it is real closed.

For the forward implication, let `K` be algebraically closed in a henselian p-valued field
`(L, W)`. The three steps of Prestel–Roquette's Lemma 3.5 give the three conditions of the
characterization `TauCeti.isPadicallyClosed_iff`:

* *p-rank.* The Teichmüller representatives are algebraic over `K`, so they lie in `K`, and `K`
  contains a prime element `π` of `W`
  (`TauCeti.IsPValuation.exists_span_eq_maximalIdeal_mem_range_algebraMap`). With `|p| = |π| ^ e`,
  the `π`-adic expansion to `e` digits writes every `y ∈ W` as `x + p z` with `x ∈ V` and `z ∈ W`,
  so `V` has the p-rank of `W`.
* *henselianity.* A root in `W` of a monic polynomial over `V` is algebraic over `K`, so it lies in
  `K`; hence `V` inherits the henselian property of `W`
  (`ValuationSubring.henselianLocalRing_comap_of_algebraicClosure_eq_bot`).
* *the `ℤ`-group condition.* If `|r π ^ k| = |t ^ n|` with `r ∈ K` and `t ∈ L`, then, `K` and `L`
  having the same p-rank, `t` may be replaced by an element of the same value whose `n`-th power
  lies in `K` (`TauCeti.IsPValuation.exists_valuation_eq_and_pow_eq_algebraMap_of_comap_eq`); that
  element is algebraic over `K`, so it lies in `K`. Since `|π⁻¹|` is the least value above `1` in
  both value groups, the `ℤ`-group condition descends from `L` to `K`.

Conversely, if `(K, V)` is p-adically closed of the p-rank `d` of a p-valuation `W` of `L`, the
relative algebraic closure of `K` in `L` is an algebraic extension of `K` of the same p-rank, so it
is `K` itself.

## Main results

* `TauCeti.IsPValuation.comap_of_algebraicClosure_eq_bot`: an algebraically closed subfield of a
  henselian p-valued field has the same p-rank.
* `TauCeti.IsPValuation.isPresburgerGroup_comap_of_algebraicClosure_eq_bot`: if moreover the value
  group of `L` is a `ℤ`-group, so is that of `K`.
* `TauCeti.IsPadicallyClosed.comap_of_algebraicClosure_eq_bot`: **an algebraically closed subfield
  of a p-adically closed field is p-adically closed of the same p-rank** (Theorem 3.4).
* `TauCeti.IsPadicallyClosed.algebraicClosure_eq_bot`: conversely, a subfield whose induced
  valuation is p-adically closed of the p-rank of `L` is algebraically closed in `L`.
* `TauCeti.IsPadicallyClosed.isPadicallyClosed_comap_iff`: the two combined, for `L` p-adically
  closed.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, Theorem 3.4 (p.38) and Lemma 3.5 (pp.39–44).
-/

public section

open IsLocalRing Polynomial

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p d : ℕ} {W : ValuationSubring L}

namespace IsPValuation

/-- **An algebraically closed subfield keeps the p-rank** (Prestel–Roquette, Lemma 3.5). If `W` is
a henselian p-valuation of p-rank `d` on `L` and `K` is algebraically closed in `L`, then the
induced valuation `W.comap (algebraMap K L)` of `K` is a p-valuation of p-rank `d`. -/
theorem comap_of_algebraicClosure_eq_bot (hW : IsPValuation p d W) [HenselianLocalRing W]
    (halg : algebraicClosure K L = ⊥) : IsPValuation p d (W.comap (algebraMap K L)) := by
  have := hW.finite_residueField
  have := hW.charZero
  -- `K` contains a prime element `π = c` of `W`, and `|p| = |π| ^ e`.
  obtain ⟨π, hπ, c, hc⟩ := hW.exists_span_eq_maximalIdeal_mem_range_algebraMap halg
  have hpe := hW.valuation_natCast_eq_pow_ncard hπ
  set e := (Set.Ico (W.valuation p) 1).ncard
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hW.prime.ne_zero
  have hp0' : W.valuation (p : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
  have he : e ≠ 0 := fun he ↦ hW.valuation_natCast_lt_one.ne (by rw [hpe, he, pow_zero])
  have hπ0 : (π : L) ≠ 0 := fun h ↦ hp0' (by rw [hpe, h, map_zero, zero_pow he])
  -- `K` has some p-rank `d'`; it is `d` once every `y ∈ W` is `x + p z` with `x ∈ K`.
  obtain ⟨d', -, hV⟩ := hW.exists_dvd_and_isPValuation_comap (algebraMap K L)
  refine (hW.rank_eq (hV.of_comap_eq_of_forall_exists_eq_algebraMap_add_mul rfl
    fun y hy ↦ ?_)) ▸ hV
  -- The `π`-adic expansion of `y` to `e` digits from `K`.
  obtain ⟨a, ha, z, hz, hyz⟩ := W.exists_eq_sum_add_pow_mul
    (fun _ ↦ W.exists_valuation_sub_algebraMap_lt_one_of_algebraicClosure_eq_bot halg) hπ0
    (fun _ ↦ W.valuation_le_of_span_eq_maximalIdeal hπ) e ((W.valuation_le_one_iff y).mpr hy)
  have hx : algebraMap K L (∑ i ∈ Finset.range e, a i * c ^ i) =
      ∑ i ∈ Finset.range e, algebraMap K L (a i) * (π : L) ^ i := by
    simp [hc]
  refine ⟨∑ i ∈ Finset.range e, a i * c ^ i, ?_, (π : L) ^ e * z / p, ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, hx, ← W.valuation_le_one_iff]
    refine W.valuation.map_sum_le fun i _ ↦ ?_
    rw [map_mul, map_pow]
    refine mul_le_one ?_ (pow_le_one₀ zero_le (W.valuation_le_one π))
    rcases ha i with h | h <;> simp [h]
  · rw [← W.valuation_le_one_iff, map_div₀, map_mul, map_pow, ← hpe,
      mul_div_cancel_left₀ _ hp0']
    exact hz
  · rw [hyz, hx, mul_div_cancel₀ _ hp0]

/-- **The `ℤ`-group condition descends to algebraically closed subfields.** If `W` is a henselian
p-valuation on `L` whose value group is a `ℤ`-group and `K` is algebraically closed in `L`, then
the value group of the induced valuation `W.comap (algebraMap K L)` of `K` is a `ℤ`-group. -/
theorem isPresburgerGroup_comap_of_algebraicClosure_eq_bot (hW : IsPValuation p d W)
    [HenselianLocalRing W] (hΓ : IsPresburgerGroup W.ValueGroupˣ)
    (halg : algebraicClosure K L = ⊥) :
    IsPresburgerGroup (W.comap (algebraMap K L)).ValueGroupˣ := by
  set V := W.comap (algebraMap K L)
  have hV : IsPValuation p d V := hW.comap_of_algebraicClosure_eq_bot halg
  -- Values of elements of `K` compare in `W` as they do in `V`.
  have hE : (W.valuation.comap (algebraMap K L)).IsEquiv V.valuation :=
    ValuationSubring.valuation_algebraMap_le_iff rfl
  -- `K` contains a prime element `c` of `W`; it has the largest value below `1` in `W` and `V`.
  obtain ⟨π, hπ, c, hc⟩ := hW.exists_span_eq_maximalIdeal_mem_range_algebraMap halg
  have hc1 : W.valuation (algebraMap K L c) < 1 :=
    hc ▸ W.valuation_lt_one_of_span_eq_maximalIdeal hπ
  have hgap (y : L) (hy : W.valuation y < 1) : W.valuation y ≤ W.valuation (algebraMap K L c) :=
    hc ▸ W.valuation_le_of_span_eq_maximalIdeal hπ hy
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := hW.charZero
    simpa [hW.prime.ne_zero] using hgap _ hW.valuation_natCast_lt_one
  rw [ValuationSubring.isPresburgerGroup_valueGroup_units_iff ((_root_.map_ne_zero _).mpr hc0)
    hc1 hgap] at hΓ
  rw [ValuationSubring.isPresburgerGroup_valueGroup_units_iff hc0 (hE.lt_one_iff_lt_one.mp hc1)
    fun a ha ↦ hE.le_iff_le.mp (hgap _ (hE.lt_one_iff_lt_one.mpr ha))]
  intro n hn r hr
  -- `|r c ^ k| = |t ^ n|` in `L`; replace `t` by `u ∈ K` of the same value.
  obtain ⟨k, hk, t, ht⟩ := hΓ n hn (algebraMap K L r) ((_root_.map_ne_zero _).mpr hr)
  obtain ⟨t', ht', c', hc'⟩ := hV.exists_valuation_eq_and_pow_eq_algebraMap_of_comap_eq hW rfl
    hn.ne' (s := t) (c := r * c ^ k) (by rw [← ht]; simp)
  have ht'K : t' ∈ algebraicClosure K L :=
    mem_algebraicClosure_iff.mpr ⟨X ^ n - C c', X_pow_sub_C_ne_zero hn c', by simp [hc']⟩
  rw [halg, IntermediateField.mem_bot] at ht'K
  obtain ⟨u, rfl⟩ := ht'K
  refine ⟨k, hk, u, hE.eq_iff.mp ?_⟩
  simp only [Valuation.comap_apply, map_mul, map_pow] at ht ⊢
  rw [ht, ht']

end IsPValuation

namespace IsPadicallyClosed

/-- **Algebraically closed subfields of p-adically closed fields are p-adically closed**
(Prestel–Roquette, Theorem 3.4). If `W` is p-adically closed of p-rank `d` on `L` and `K` is
algebraically closed in `L`, then the induced valuation `W.comap (algebraMap K L)` of `K` is
p-adically closed of p-rank `d`. -/
theorem comap_of_algebraicClosure_eq_bot (h : IsPadicallyClosed p d W)
    (halg : algebraicClosure K L = ⊥) : IsPadicallyClosed p d (W.comap (algebraMap K L)) := by
  obtain ⟨hW, _, hΓ⟩ := isPadicallyClosed_iff.mp h
  exact isPadicallyClosed_iff.mpr ⟨hW.comap_of_algebraicClosure_eq_bot halg,
    W.henselianLocalRing_comap_of_algebraicClosure_eq_bot halg,
    hW.isPresburgerGroup_comap_of_algebraicClosure_eq_bot hΓ halg⟩

/-- **p-adically closed subfields are algebraically closed** (Prestel–Roquette, Theorem 3.4, the
converse). Let `W` be a p-valuation of p-rank `d` on `L`, and `K` a subfield whose induced
valuation `V` is p-adically closed of the same p-rank `d`. Then `K` is algebraically closed in
`L`. -/
theorem algebraicClosure_eq_bot {V : ValuationSubring K} (h : IsPadicallyClosed p d V)
    (hW : IsPValuation p d W) (hVW : W.comap (algebraMap K L) = V) :
    algebraicClosure K L = ⊥ := by
  obtain ⟨hV, _, hΓ⟩ := isPadicallyClosed_iff.mp h
  -- The relative algebraic closure `M` of `K` in `L`, with the valuation induced by `W`, has the
  -- p-rank `d` of both `K` and `L`.
  set M := algebraicClosure K L
  have hMV : (W.comap (algebraMap M L)).comap (algebraMap K M) = V := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hVW]
  obtain ⟨d', hd', hWM⟩ := hW.exists_dvd_and_isPValuation_comap (algebraMap M L)
  obtain rfl : d' = d :=
    le_antisymm (Nat.le_of_dvd hW.rank_pos hd') (hV.rank_le_of_comap_eq hWM hMV)
  -- So `M` is an algebraic extension of `K` of the same p-rank, hence `M = K`.
  have hsurj := hV.algebraMap_surjective_of_forall_exists_valuation_eq hWM hMV fun y ↦
    hV.exists_valuation_eq_algebraMap_of_isPresburgerGroup hWM hMV hΓ
      (Algebra.IsAlgebraic.isAlgebraic y)
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hsurj ⟨x, hx⟩
  exact IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩

/-- **The relative algebraic closure theorem** (Prestel–Roquette, Theorem 3.4). If `W` is
p-adically closed of p-rank `d` on `L`, a subfield `K` of `L` is algebraically closed in `L` if and
only if the induced valuation `W.comap (algebraMap K L)` is p-adically closed of p-rank `d`. -/
theorem isPadicallyClosed_comap_iff (h : IsPadicallyClosed p d W) :
    IsPadicallyClosed p d (W.comap (algebraMap K L)) ↔ algebraicClosure K L = ⊥ :=
  ⟨fun hK ↦ hK.algebraicClosure_eq_bot h.isPValuation rfl, h.comap_of_algebraicClosure_eq_bot⟩

end IsPadicallyClosed

end TauCeti
