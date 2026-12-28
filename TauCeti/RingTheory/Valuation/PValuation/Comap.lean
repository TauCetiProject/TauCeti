/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Composite.Basic
public import TauCeti.RingTheory.Valuation.PValuation.Basic
import Mathlib.FieldTheory.Finiteness
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal
import TauCeti.RingTheory.Valuation.PValuation.Core
import TauCeti.RingTheory.Valuation.QuotientCard
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Restricting p-valuations to subfields and along places

Let `W` be a p-valuation of p-rank `d` on a field `L`. Its pullback along any field homomorphism
`f : K →+* L` is again a p-valuation, of a p-rank `d'` dividing `d`. Indeed, by the formula
`d = i · r · d'` for the p-rank of an extension
(`Valuation.natCard_quotient_span_singleton_eq_natCard_comap_pow`), where `r` is the residue
degree and `i` the number of values of `W` in `[|ϖ|, 1)` for a prime element `ϖ` of the pullback,
`#(W / pW)` is a power of `#(V / pV)` with positive exponent `i · r`.

Composing this with the passage between a valuation subring and its residue field gives the
p-valuation of a place. A valuation subring `A` of `K` together with a field homomorphism
`φ : κ(A) →+* L` is a place of `K` with values in `L`. When `W` is a p-valuation of p-rank `d`,
the composite of `A` with the pullback of `W` to `κ(A)` is a p-valuation of `K` of p-rank dividing
`d`. For `L` a finite extension of `ℚ_p` of degree `d`, with `W` the valuation subring prolonging
`ℤ_p`, `W` is a p-valuation of p-rank `d` (`TauCeti.Padic.isPValuation_of_comap_eq`), so a place
of `K` with values in such an extension gives a p-valuation of p-rank dividing `d`.

## Main results

* `TauCeti.IsPValuation.exists_dvd_and_isPValuation_comap`: the pullback of a p-valuation of
  p-rank `d` along a field homomorphism is a p-valuation of p-rank dividing `d`.
* `TauCeti.IsPValuation.exists_dvd_and_isPValuation_comapResidue`: for a valuation subring `A` of
  `K` and a field homomorphism `φ` from its residue field to a field with a p-valuation `W` of
  p-rank `d`, the composite of `A` with the pullback of `W` along `φ` is a p-valuation of p-rank
  dividing `d`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, Lemma 2.7 for the p-rank of an extension, and pp. 31–32 for places with values
  in finite extensions of `ℚ_p`.
-/

public section

open IsLocalRing ValuationSubring

namespace TauCeti.IsPValuation

variable {K L : Type*} [Field K] [Field L] {p d : ℕ}

/-- **Restricting a p-valuation to a subfield.** If `W` is a p-valuation of p-rank `d` on `L` and
`f : K →+* L` is a field homomorphism, then `W.comap f` is a p-valuation of some p-rank `d'`
dividing `d`. -/
theorem exists_dvd_and_isPValuation_comap {W : ValuationSubring L} (h : IsPValuation p d W)
    (f : K →+* L) : ∃ d', d' ∣ d ∧ IsPValuation p d' (W.comap f) := by
  have := h.charZero
  have hK : CharZero K := f.charZero
  -- Work with the valuation `w = W.valuation` and its pullback `v = w.comap f`.
  rw [← W.valuationSubring_valuation] at h ⊢
  rw [← Valuation.valuationSubring_comap]
  generalize W.valuation = w at h
  set v := w.comap f
  have := h.finite_quotient
  have := h.finite_residueField
  have hSw : (Set.range w ∩ Set.Ico (w p) 1).Finite := by
    simpa using w.finite_range_inter_Ico_of_finite_quotient (a := (p : w.valuationSubring))
  have hpv : v p < 1 := by
    simpa [v] using (Valuation.mem_maximalIdeal_iff (v := w)).1 h.natCast_mem_maximalIdeal
  have hpO : ¬IsUnit (p : v.valuationSubring) := by
    rw [(Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one]
    simpa using hpv.ne
  have hSv : (Set.range v ∩ Set.Ico (v ((p : v.valuationSubring) : K)) 1).Finite := by
    simpa using hSw.subset (by simpa only [map_natCast] using w.range_comap_inter_Ico_subset f p)
  -- A prime element `ϖ` of `v`; `w` has finitely many values in `[w ϖ, 1) ⊆ [w p, 1)`.
  obtain ⟨ϖ, hϖ⟩ := v.exists_maximalIdeal_eq_span_of_finite_range_inter_Ico hpO hSv
  have hSϖ : (Set.range w ∩ Set.Ico (w (f ϖ)) 1).Finite :=
    hSw.subset (Set.inter_subset_inter_right _ (Set.Ico_subset_Ico_left (by
      simpa [v] using v.map_le_of_maximalIdeal_eq_span hϖ hpv)))
  have hp0 : (p : v.valuationSubring) ≠ 0 := by exact_mod_cast h.prime.ne_zero
  -- `#(W / pW) = #(V / pV) ^ (i * r)` with `i` the number of values in `[w ϖ, 1)` and `r` the
  -- residue degree.
  have := w.valuationSubring.isLocalHom_restrict f (B := v.valuationSubring) rfl
  let : Algebra (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) :=
    (ResidueField.map (f.restrict v.valuationSubring w.valuationSubring
      fun _ hx ↦ hx)).toAlgebra
  have hcard := Valuation.natCard_quotient_span_singleton_eq_natCard_comap_pow hϖ hSϖ hp0 hSv
    (b := (p : w.valuationSubring)) (by simp) Module.natCard_eq_pow_finrank
  have hi : 0 < (Set.range w ∩ Set.Ico (w (f ϖ)) 1).ncard :=
    (Set.ncard_pos hSϖ).mpr ⟨_, ⟨_, rfl⟩, le_rfl, by
      simpa [v] using v.map_lt_one_of_maximalIdeal_eq_span hϖ⟩
  have hn := Nat.mul_pos hi (Module.finrank_pos (R := ResidueField v.valuationSubring)
    (M := ResidueField w.valuationSubring))
  -- So `#(V / pV)` divides `p ^ d`, hence is `p ^ j` with `j * (i * r) = d`.
  rw [h.card_quotient] at hcard
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow h.prime).mp (hcard ▸ dvd_pow_self _ hn.ne')
  rw [hj, ← pow_mul] at hcard
  have hd := Nat.pow_right_injective h.prime.two_le hcard
  refine ⟨j, Dvd.intro _ hd.symm, h.prime, hK, Nat.pos_of_ne_zero ?_, hj⟩
  rintro rfl
  exact h.rank_pos.ne' (by simpa using hd)

/-- In a tower of fields `L / M / K`, suppose the p-valuation `W` on `L` prolongs the
p-valuation `V` on `K` and both have p-rank `d`. Then the pullback of `W` to `M` is a
p-valuation of p-rank `d`. -/
theorem isPValuation_comap_of_comap_eq {V : ValuationSubring K} {W : ValuationSubring L}
    (hV : IsPValuation p d V) (hW : IsPValuation p d W)
    {M : Type*} [Field M] [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    (hVW : W.comap (algebraMap K L) = V) : IsPValuation p d (W.comap (algebraMap M L)) := by
  have hUV : (W.comap (algebraMap M L)).comap (algebraMap K M) = V :=
    W.comap_comap_algebraMap.trans hVW
  obtain ⟨e, he, hU⟩ := hW.exists_dvd_and_isPValuation_comap (algebraMap M L)
  have heq : e = d :=
    le_antisymm (Nat.le_of_dvd hV.rank_pos he) (hV.rank_le_of_comap_eq hU hUV)
  exact heq ▸ hU

/-- **The p-valuation of a place.** Let `A` be a valuation subring of `K` and `φ : κ(A) →+* L` a
field homomorphism from its residue field, so that `A` and `φ` form a place of `K` with values in
`L`. If `W` is a p-valuation of p-rank `d` on `L`, then the composite of `A` with the pullback of
`W` along `φ` is a p-valuation of `K` of some p-rank `d'` dividing `d`. -/
theorem exists_dvd_and_isPValuation_comapResidue {A : ValuationSubring K}
    {W : ValuationSubring L} (h : IsPValuation p d W) (φ : ResidueField A →+* L) :
    ∃ d', d' ∣ d ∧ IsPValuation p d' (A.comapResidue (W.comap φ)) := by
  obtain ⟨d', hd', hU⟩ := h.exists_dvd_and_isPValuation_comap φ
  rw [← A.mapResidue_comapResidue (W.comap φ), isPValuation_mapResidue_iff] at hU
  exact ⟨d', hd', hU.1⟩

end TauCeti.IsPValuation
