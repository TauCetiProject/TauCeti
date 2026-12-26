/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PValuation.Characterization
public import TauCeti.RingTheory.Valuation.RelativeAlgebraicClosure
import TauCeti.RingTheory.Valuation.PValuation.Comap
import TauCeti.RingTheory.Valuation.PValuation.Eisenstein
import TauCeti.RingTheory.Valuation.PValuation.Invariants
import TauCeti.RingTheory.Valuation.PValuation.SameRank
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuationSubring.Presburger
import TauCeti.RingTheory.Valuation.ValuesBelowOne

/-!
# Relatively algebraically closed subfields of p-adically closed fields

A subfield of a p-adically closed field is relatively algebraically closed exactly when
the induced valuation is p-adically closed of the same p-rank
(`TauCeti.IsPadicallyClosed.isPadicallyClosed_iff_algebraicClosure_eq_bot`). This applies
in particular to the relative algebraic closure of the rationals.

For the descent direction, let `K` be relatively algebraically closed in `L`. Henselianity
descends along the embedding of the henselization into `L`. The Teichmüller representatives
and a prime element of `L` lie in `K`, so expansion in that prime element gives representatives
modulo `p` and the p-ranks agree. Now a value whose power comes from `K` is itself the value
of a radical over `K`, hence comes from `K`. This lets us descend the division algorithm
for the value group.

In the other direction, `TauCeti.IsPadicallyClosed.algebraicClosure_eq_bot` only requires
the extension to be p-valued of the same rank. This form applies to embeddings into
arbitrary p-valued fields when testing model completeness.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, Theorem 3.4 and Lemmas 3.5–3.7.
-/

public section

namespace TauCeti

open IsLocalRing ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p d : ℕ}
  {V : ValuationSubring K} {W : ValuationSubring L}

namespace IsPValuation

/-- The prime element supplied by the Eisenstein polynomial, expressed in terms of values. -/
private theorem exists_valuation_algebraMap_maximal [HenselianLocalRing W]
    (hW : IsPValuation p d W) (halg : algebraicClosure K L = ⊥) :
    ∃ a : K, a ≠ 0 ∧ W.valuation (algebraMap K L a) < 1 ∧
      ∀ y : L, W.valuation y < 1 → W.valuation y ≤ W.valuation (algebraMap K L a) := by
  obtain ⟨π, hπ, a, ha⟩ := hW.exists_span_eq_maximalIdeal_mem_range_algebraMap halg
  have hgap (y : L) (hy : W.valuation y < 1) :
      W.valuation y ≤ W.valuation (algebraMap K L a) :=
    ha ▸ W.valuation_le_of_span_eq_maximalIdeal hπ hy
  refine ⟨a, ?_, ha ▸ W.valuation_lt_one_of_span_eq_maximalIdeal hπ, hgap⟩
  have := hW.charZero
  have hp := hgap p hW.valuation_natCast_lt_one
  rintro rfl
  simp [hW.prime.ne_zero] at hp

/-- A relatively algebraically closed subfield of a henselian p-valued field has the
same p-rank. -/
theorem comap_of_algebraicClosure_eq_bot [HenselianLocalRing W]
    (hW : IsPValuation p d W) (halg : algebraicClosure K L = ⊥) :
    IsPValuation p d (W.comap (algebraMap K L)) := by
  obtain ⟨d', -, hV⟩ := hW.exists_dvd_and_isPValuation_comap (algebraMap K L)
  suffices h : IsPValuation p d' W by rwa [hW.rank_eq h]
  have := hW.finite_residueField
  obtain ⟨a, ha, ha1, hgap⟩ := hW.exists_valuation_algebraMap_maximal halg
  -- The ramification index is at most d, so the tail after d digits is divisible by p.
  have hpow : W.valuation (algebraMap K L a) ^ d ≤ W.valuation p := by
    apply (W.valuation.encard_range_inter_Ico_le_iff.mp ?_) _ ha1
    rw [W.valuation_surjective.range_eq, Set.univ_inter]
    exact hW.isPValuationOfType.encard_Ico_le
  apply hV.of_comap_eq_of_forall_exists_eq_algebraMap_add_mul rfl
  intro y hy
  obtain ⟨b, -, z, hz, hyz⟩ := W.exists_eq_sum_add_pow_mul
    (exists_valuation_sub_algebraMap_lt_one_of_algebraicClosure_eq_bot halg)
    (by simpa using ha) hgap d ((W.valuation_le_one_iff _).mpr hy)
  have htail : W.valuation (algebraMap K L a ^ d * z) ≤ W.valuation p := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right' hz).trans hpow
  obtain ⟨t, ht⟩ := (W.valuation_le_iff _ _).mp htail
  let x := ∑ i ∈ Finset.range d, b i * a ^ i
  have h : y = algebraMap K L x + p * (t : L) := by
    rw [mul_comm, ht]
    simpa [x, map_sum, map_mul, map_pow] using hyz
  refine ⟨x, mem_comap.mpr ?_, t, t.property, h⟩
  rw [eq_sub_of_add_eq h.symm]
  exact sub_mem hy (mul_mem (natCast_mem _ _) t.property)

/-- In a henselian p-valued field, a value whose `n`th power (`n > 0`) comes from a
relatively algebraically closed subfield already comes from that subfield. -/
theorem exists_valuation_eq_algebraMap_of_pow [HenselianLocalRing W]
    (hW : IsPValuation p d W) (halg : algebraicClosure K L = ⊥)
    {n : ℕ} (hn : n ≠ 0) {s : L} {c : K}
    (hsc : W.valuation (s ^ n) = W.valuation (algebraMap K L c)) :
    ∃ x : K, W.valuation s = W.valuation (algebraMap K L x) := by
  have hV := hW.comap_of_algebraicClosure_eq_bot halg
  obtain ⟨t, ht, b, hb⟩ :=
    hV.exists_valuation_eq_and_pow_eq_algebraMap_of_comap_eq hW rfl hn hsc
  have htK : t ∈ algebraicClosure K L := mem_algebraicClosure_iff.mpr
    (.of_pow (Nat.pos_of_ne_zero hn) (hb.symm ▸ isAlgebraic_algebraMap b))
  rw [halg, IntermediateField.mem_bot] at htK
  obtain ⟨x, rfl⟩ := htK
  exact ⟨x, ht.symm⟩

/-- **The `ℤ`-group condition descends to relatively algebraically closed subfields.** The value
group of a relatively algebraically closed subfield of a henselian p-valued field with a `ℤ`-group
as value group is itself a `ℤ`-group. -/
theorem isPresburgerGroup_of_algebraicClosure_eq_bot [HenselianLocalRing W]
    (hW : IsPValuation p d W) (hVW : W.comap (algebraMap K L) = V)
    (halg : algebraicClosure K L = ⊥) (hΓ : IsPresburgerGroup W.ValueGroupˣ) :
    IsPresburgerGroup V.ValueGroupˣ := by
  have he : (W.valuation.comap (algebraMap K L)).IsEquiv V.valuation :=
    valuation_algebraMap_le_iff hVW
  -- `K` contains a prime element `a` of `W`; it has the largest value below `1` in `W` and `V`.
  obtain ⟨a, ha, ha1, hgap⟩ := hW.exists_valuation_algebraMap_maximal halg
  rw [isPresburgerGroup_valueGroup_units_iff ((_root_.map_ne_zero _).mpr ha) ha1 hgap] at hΓ
  rw [isPresburgerGroup_valueGroup_units_iff ha (he.lt_one_iff_lt_one.mp ha1)
    fun b hb ↦ he.le_iff_le.mp (hgap _ (he.lt_one_iff_lt_one.mpr hb))]
  intro n hn r hr
  -- `|r a ^ k| = |t ^ n|` in `L`, and the value of `t` descends to `K`.
  obtain ⟨k, hk, t, ht⟩ := hΓ n hn (algebraMap K L r) ((_root_.map_ne_zero _).mpr hr)
  obtain ⟨x, hx⟩ := hW.exists_valuation_eq_algebraMap_of_pow halg hn.ne' (s := t)
    (c := r * a ^ k) (by rw [← ht]; simp)
  refine ⟨k, hk, x, he.eq_iff.mp ?_⟩
  simp only [Valuation.comap_apply, map_mul, map_pow] at ht ⊢
  rw [ht, hx]

end IsPValuation

namespace IsPadicallyClosed

/-- A p-adically closed field is relatively algebraically closed in every p-valued extension
of the same p-rank, even when the extension lives in a larger universe. -/
theorem algebraicClosure_eq_bot (hV : IsPadicallyClosed p d V) (hW : IsPValuation p d W)
    (hVW : W.comap (algebraMap K L) = V) : algebraicClosure K L = ⊥ := by
  obtain ⟨h, hhen, hΓ⟩ := isPadicallyClosed_iff.mp hV
  let M := algebraicClosure K L
  let U := W.comap (algebraMap M L)
  have hU : U.comap (algebraMap K M) = V := W.comap_comap_algebraMap.trans hVW
  -- The relative algebraic closure has p-rank between those of the endpoints.
  obtain ⟨d', hd', hM⟩ := hW.exists_dvd_and_isPValuation_comap (algebraMap M L)
  obtain rfl : d' = d :=
    le_antisymm (Nat.le_of_dvd h.rank_pos hd') (h.rank_le_of_comap_eq hM hU)
  have hsurj := h.algebraMap_surjective_of_forall_exists_valuation_eq hM hU
    fun y ↦ h.exists_valuation_eq_algebraMap_of_isPresburgerGroup hM hU hΓ
      (Algebra.IsAlgebraic.isAlgebraic y)
  refine eq_bot_iff.mpr fun y hy ↦ IntermediateField.mem_bot.mpr ?_
  obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
  exact ⟨x, by simpa using congrArg (algebraMap M L) hx⟩

/-- **Relatively algebraically closed subfields of p-adically closed fields**
(Prestel–Roquette, Theorem 3.4). With the induced valuation, a subfield is p-adically
closed of the ambient p-rank exactly when it is relatively algebraically closed. -/
theorem isPadicallyClosed_iff_algebraicClosure_eq_bot (hW : IsPadicallyClosed p d W)
    (hVW : W.comap (algebraMap K L) = V) :
    IsPadicallyClosed p d V ↔ algebraicClosure K L = ⊥ := by
  refine ⟨fun hV ↦ hV.algebraicClosure_eq_bot hW.isPValuation hVW, fun halg ↦ ?_⟩
  obtain ⟨h, hhen, hΓ⟩ := isPadicallyClosed_iff.mp hW
  exact isPadicallyClosed_iff.mpr
    ⟨hVW ▸ h.comap_of_algebraicClosure_eq_bot halg,
      henselianLocalRing_of_algebraicClosure_eq_bot hVW halg,
      h.isPresburgerGroup_of_algebraicClosure_eq_bot hVW halg hΓ⟩

/-- **Relatively algebraically closed subfields of p-adically closed fields are p-adically
closed** (Prestel–Roquette, Theorem 3.4). The induced valuation on a relatively algebraically
closed subfield of a p-adically closed field of p-rank `d` is p-adically closed of p-rank `d`. -/
theorem comap_of_algebraicClosure_eq_bot (hW : IsPadicallyClosed p d W)
    (halg : algebraicClosure K L = ⊥) : IsPadicallyClosed p d (W.comap (algebraMap K L)) :=
  (hW.isPadicallyClosed_iff_algebraicClosure_eq_bot rfl).mpr halg

end IsPadicallyClosed

end TauCeti
