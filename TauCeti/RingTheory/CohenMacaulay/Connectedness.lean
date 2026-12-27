/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.Ideal.ArithmeticRank
public import TauCeti.RingTheory.KrullDimension.Connectedness
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.Depth.Connectedness
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Spectrum.Prime.Basic

/-!
# Components of closed subsets of a Cohen–Macaulay scheme meet in large dimension

Let `R` be a Noetherian local Cohen–Macaulay ring of dimension `d` and `I` a proper ideal cut out,
up to radical, by `r` elements. However the irreducible components of `Spec (R ⧸ I)` are split
into two nonempty families, some component of the first family meets some component of the second
in a set containing a prime `Q` with `dim (R ⧸ Q) = d - r - 1`. No regularity of the `r` elements
is assumed, so `V(I)` may have components of different dimensions. For `r ≤ d - 2` the prime `Q` is
not the maximal ideal, which strengthens the connectedness of `V(I) ∖ {𝔪}`
(`Ideal.isConnected_zeroLocus_sdiff_closedPoint_of_isCohenMacaulay`).

The local form is a bound on heights in an arbitrary Cohen–Macaulay ring: if `V(I)` is covered by
two closed subsets, then an irreducible component `V(Q)` of their intersection, near whose generic
point neither subset is all of `V(I)`, has `ht Q ≤ r + 1`. Indeed `R_Q` has depth `ht Q`, and if
this were at least `r + 2`, then `V(I)` without the closed point would be connected in `Spec R_Q`,
whereas the two closed subsets meet there only in the closed point.

In terms of the connectedness dimension `c` of a ring the result is
`dim R ≤ c(R ⧸ I) + ara I + 1`. Grothendieck's connectedness theorem gives this inequality for
complete `R`; here `R` need not be complete.

## Main results

* `Ideal.height_le_arithmeticRank_add_one_of_mem_minimalPrimes_sup`: the bound on heights.
* `Ideal.isConnected_zeroLocus_sdiff_closedPoint_of_isCohenMacaulay`: `V(I) ∖ {𝔪}` is connected if
  `ara I + 2 ≤ dim R`.
* `Ideal.exists_sup_le_ringKrullDim_quotient_eq_of_minimalPrimes_eq_union`: two families of
  components of `V(I)` meet in dimension `d - r - 1`.
* `TauCeti.ringKrullDim_le_ringConnectednessDim_quotient_add`: `dim R ≤ c(R ⧸ I) + ara I + 1`.

## References

* C. M. Skinner and A. J. Wiles, *Residually reducible representations and modular forms*, Publ.
  Math. IHÉS 89 (1999), Appendix A, Proposition A.1 and Corollary A.2.
* A. Grothendieck, *Cohomologie locale des faisceaux cohérents et théorèmes de Lefschetz locaux
  et globaux* (SGA 2), Exposé XIII, §2.
-/

public section

universe u

open IsLocalRing PrimeSpectrum TauCeti

namespace Ideal

variable {R : Type u} [CommRing R] [Ring.IsCohenMacaulay R]

/-- Let `V(I)` be the union of the closed subsets `V(I) ∩ V(a)` and `V(I) ∩ V(b)` in a
Cohen–Macaulay ring, and let `Q` be the generic point of an irreducible component of
`V(a) ∩ V(b)`. If `Q` lies on irreducible subsets `V(P₁)` and `V(P₂)` of `V(I)` with
`V(P₁) ⊄ V(a)` and `V(P₂) ⊄ V(b)`, then the height of `Q` is at most `ara I + 1`. -/
theorem height_le_arithmeticRank_add_one_of_mem_minimalPrimes_sup {I a b Q P₁ P₂ : Ideal R}
    (hab : a ⊓ b ≤ I.radical) (hQ : Q ∈ (a ⊔ b).minimalPrimes)
    [P₁.IsPrime] (hIP₁ : I ≤ P₁) (hP₁Q : P₁ ≤ Q) (haP₁ : ¬a ≤ P₁)
    [P₂.IsPrime] (hIP₂ : I ≤ P₂) (hP₂Q : P₂ ≤ Q) (hbP₂ : ¬b ≤ P₂) :
    Q.height ≤ I.arithmeticRank + 1 := by
  have := hQ.isPrime
  let S := Localization.AtPrime Q
  let f := algebraMap R S
  by_contra! hlt
  -- The depth of `R_Q` is `ht Q ≥ ara I + 2 ≥ ara (I R_Q) + 2`.
  have hdepth : (I.map f).arithmeticRank + 2 ≤ IsLocalRing.depth (ModuleCat.of S S) := by
    have hQd : IsLocalRing.depth (ModuleCat.of S S) = Q.height := by
      rw [← WithBot.coe_inj, (Ring.IsCohenMacaulay.isCohenMacaulay_localization Q).depth_eq,
        Module.supportDim_self_eq_ringKrullDim, IsLocalization.AtPrime.ringKrullDim_eq_height Q]
    rw [hQd]
    calc (I.map f).arithmeticRank + 2 ≤ I.arithmeticRank + 1 + 1 := by
          rw [add_assoc, one_add_one_eq_two]
          exact add_le_add_left (arithmeticRank_map_le f I) 2
      _ ≤ Q.height := Order.add_one_le_of_lt hlt
  have hab' : a.map f ⊓ b.map f ≤ (I.map f).radical := by
    rw [← IsLocalization.map_inf Q.primeCompl]
    exact (map_mono hab).trans (map_radical_le f)
  have hm : maximalIdeal S ≤ (a.map f ⊔ b.map f).radical := by
    rw [← map_sup, IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes S Q _ hQ,
      IsLocalization.AtPrime.map_eq_maximalIdeal Q S]
  -- A prime between `I` and `Q` survives in `R_Q`, so it contains `a` if `a R_Q ≤ √(I R_Q)`.
  have key {c P : Ideal R} [P.IsPrime] (hIP : I ≤ P) (hPQ : P ≤ Q)
      (h : c.map f ≤ (I.map f).radical) : c ≤ P := by
    have hdisj : Disjoint (Q.primeCompl : Set R) P :=
      Set.disjoint_compl_left_iff_subset.mpr hPQ
    have := IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl S P ‹_› hdisj
    rw [← IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl S ‹P.IsPrime› hdisj,
      ← map_le_iff_le_comap]
    exact h.trans ((IsPrime.radical_le_iff this).mpr (map_mono hIP))
  exact (le_radical_or_le_radical_of_inf_le_radical hdepth hab' hm).elim
    (fun h ↦ haP₁ (key hIP₁ hP₁Q h)) fun h ↦ hbP₂ (key hIP₂ hP₂Q h)

/-- **Connectedness of a punctured closed subset of a Cohen–Macaulay local scheme.** If `R` is a
Cohen–Macaulay local ring and `I` a proper ideal with `ara I + 2 ≤ dim R`, for instance an ideal
generated by at most `dim R - 2` elements, then `V(I)` without the closed point is connected. This
is `Ideal.isConnected_zeroLocus_sdiff_closedPoint` with the depth replaced by the dimension.
Skinner–Wiles, Proposition A.1. -/
theorem isConnected_zeroLocus_sdiff_closedPoint_of_isCohenMacaulay [IsLocalRing R] {I : Ideal R}
    (hI : I ≠ ⊤) (hdim : (I.arithmeticRank + 2 : ℕ∞) ≤ ringKrullDim R) :
    IsConnected (zeroLocus (I : Set R) \ {closedPoint R}) := by
  refine isConnected_zeroLocus_sdiff_closedPoint hI (WithBot.coe_le_coe.mp ?_)
  rwa [(Ring.isCohenMacaulay_iff_of_isLocalRing.mp ‹_›).depth_eq,
    Module.supportDim_self_eq_ringKrullDim]

/-- **Components meet in large dimension.** Let `R` be a Cohen–Macaulay local ring of dimension
`d` and `I` an ideal of arithmetic rank at most `r`, for instance an ideal generated by `r`
elements. If the set of minimal primes of `I` is the union of two disjoint nonempty sets `C₁` and
`C₂`, there are `P₁ ∈ C₁` and `P₂ ∈ C₂` contained in a common prime `Q` with
`dim (R ⧸ Q) = d - r - 1`. (For `r ≥ d` the truncated difference is zero, and the maximal ideal
is such a prime.) Skinner–Wiles, Corollary A.2. -/
theorem exists_sup_le_ringKrullDim_quotient_eq_of_minimalPrimes_eq_union [IsLocalRing R]
    {I : Ideal R} {d r : ℕ} (hd : ringKrullDim R = d) (hr : I.arithmeticRank ≤ r)
    {C₁ C₂ : Set (Ideal R)} (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty)
    (hC : I.minimalPrimes = C₁ ∪ C₂) (hdisj : Disjoint C₁ C₂) :
    ∃ P₁ ∈ C₁, ∃ P₂ ∈ C₂, ∃ Q : Ideal R, Q.IsPrime ∧ P₁ ⊔ P₂ ≤ Q ∧
      ringKrullDim (R ⧸ Q) = (d - r - 1 : ℕ) := by
  have hmin₁ {P : Ideal R} (hP : P ∈ C₁) : P ∈ I.minimalPrimes := hC ▸ .inl hP
  have hmin₂ {P : Ideal R} (hP : P ∈ C₂) : P ∈ I.minimalPrimes := hC ▸ .inr hP
  have hfin : (C₁ ∪ C₂).Finite := hC ▸ I.finite_minimalPrimes_of_isNoetherianRing R
  -- A minimal prime `Q` of the ideal defining the intersection of the two unions of components.
  obtain ⟨M₁, hM₁⟩ := h₁
  obtain ⟨M₂, hM₂⟩ := h₂
  obtain ⟨Q, hQ, -⟩ := exists_minimalPrimes_le (J := maximalIdeal R) (I := sInf C₁ ⊔ sInf C₂)
    (sup_le ((sInf_le hM₁).trans (le_maximalIdeal (hmin₁ hM₁).isPrime.ne_top))
      ((sInf_le hM₂).trans (le_maximalIdeal (hmin₂ hM₂).isPrime.ne_top)))
  have := hQ.isPrime
  -- It contains a component of each family.
  obtain ⟨P₁, hP₁, hP₁Q⟩ := (mem_zeroLocus_sInf_iff_of_finite
    (hfin.subset Set.subset_union_left) ⟨Q, this⟩).mp (le_sup_left.trans hQ.le)
  obtain ⟨P₂, hP₂, hP₂Q⟩ := (mem_zeroLocus_sInf_iff_of_finite
    (hfin.subset Set.subset_union_right) ⟨Q, this⟩).mp (le_sup_right.trans hQ.le)
  have := (hmin₁ hP₁).isPrime
  have := (hmin₂ hP₂).isPrime
  have hnotle {C : Set (Ideal R)} (hfin : C.Finite) (hC : ∀ P ∈ C, P ∈ I.minimalPrimes)
      {P : Ideal R} (hP : P ∈ I.minimalPrimes) (hPC : P ∉ C) : ¬sInf C ≤ P := fun hle ↦ by
    obtain ⟨P', hP', hle⟩ := (mem_zeroLocus_sInf_iff_of_finite hfin ⟨P, hP.isPrime⟩).mp hle
    obtain rfl : P' = P := le_antisymm hle (hP.2 (hC P' hP').1 hle)
    exact hPC hP'
  -- Neither of these components lies in the other family, so `ht Q ≤ r + 1`.
  have hheight : Q.height ≤ I.arithmeticRank + 1 := by
    refine height_le_arithmeticRank_add_one_of_mem_minimalPrimes_sup (a := sInf C₂) (b := sInf C₁)
      ?_ (sup_comm (sInf C₁) _ ▸ hQ) (hmin₁ hP₁).le hP₁Q ?_ (hmin₂ hP₂).le hP₂Q ?_
    · rw [← sInf_union, Set.union_comm, ← hC, sInf_minimalPrimes]
    · exact hnotle (hfin.subset Set.subset_union_right) (fun _ ↦ hmin₂) (hmin₁ hP₁)
        fun h ↦ hdisj.notMem_of_mem_left hP₁ h
    · exact hnotle (hfin.subset Set.subset_union_left) (fun _ ↦ hmin₁) (hmin₂ hP₂)
        fun h ↦ hdisj.notMem_of_mem_left h hP₂
  -- So `d - r - 1 ≤ dim (R ⧸ Q) ≤ d`, and some prime above `Q` has exactly the required dimension.
  have hsum := (Ring.isCohenMacaulay_iff_of_isLocalRing.mp ‹_›).height_add_ringKrullDim_quotient Q
  let q : PrimeSpectrum R := ⟨Q, inferInstance⟩
  rw [hd, ← coheight_eq_ringKrullDim_quotient q] at hsum
  replace hsum : Q.height + Order.coheight q = d := by exact_mod_cast hsum
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top d) (le_add_self.trans hsum.le))
  have hQn : ringKrullDim (R ⧸ Q) = n := by
    rw [← coheight_eq_ringKrullDim_quotient q, ← hn]
    rfl
  have hle : (d : ℕ∞) ≤ r + 1 + n := by
    rw [← hsum, ← hn]
    gcongr
    exact hheight.trans (by gcongr)
  obtain ⟨Q', hQQ', hQ'⟩ := exists_le_and_ringKrullDim_quotient_eq (I := Q) (n := d - r - 1)
    (hQn ▸ WithBot.coe_injective.ne (ENat.natCast_ne_top n))
    (hQn ▸ Nat.cast_le.mpr (by norm_cast at hle; lia))
  exact ⟨P₁, hP₁, P₂, hP₂, Q'.asIdeal, Q'.isPrime, (sup_le hP₁Q hP₂Q).trans hQQ', hQ'⟩

end Ideal

namespace TauCeti

/-- For a proper ideal `I` of a Cohen–Macaulay local ring `R`, the connectedness dimension of
`R ⧸ I` is at least `dim R - ara I - 1`. Grothendieck's connectedness theorem gives this for
complete `R`; completeness is not needed here. -/
theorem ringKrullDim_le_ringConnectednessDim_quotient_add {R : Type u} [CommRing R]
    [Ring.IsCohenMacaulay R] [IsLocalRing R] {I : Ideal R} (hI : I ≠ ⊤) :
    ringKrullDim R ≤ ringConnectednessDim (R ⧸ I) + I.arithmeticRank + 1 := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp
    (Ideal.height_ne_top_of_isPrime (I := maximalIdeal R))
  replace hd : ringKrullDim R = d := by rw [← maximalIdeal_height_eq_ringKrullDim, ← hd]; rfl
  obtain ⟨s, hs, hcard⟩ := Ideal.exists_card_eq_arithmeticRank I.arithmeticRank_ne_top
  have hdim : ringKrullDim R ≤ ringKrullDim (R ⧸ I) + s.card := by
    refine (ringKrullDim_le_ringKrullDim_quotient_add_card s fun x hx ↦ ?_).trans ?_
    · rw [ringJacobson_eq_maximalIdeal]
      exact (maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr (le_maximalIdeal hI)
        (hs ▸ Ideal.le_radical (Ideal.subset_span hx))
    · gcongr
      exact ringKrullDim_quotient_le_of_le_radical (hs ▸ Ideal.le_radical)
  suffices h : ((d - s.card - 1 : ℕ) : WithBot ℕ∞) ≤ ringConnectednessDim (R ⧸ I) by
    rw [hd, ← hcard]
    calc (d : WithBot ℕ∞) ≤ (d - s.card - 1 : ℕ) + (s.card : WithBot ℕ∞) + 1 := by
          norm_cast; lia
      _ ≤ _ := by gcongr; rfl
  refine le_ringConnectednessDim_iff.mpr ⟨?_, fun C hC h₁ h₂ ↦ ?_⟩
  · rw [hd] at hdim
    cases h : ringKrullDim (R ⧸ I) with
    | bot => simp [h] at hdim
    | coe n =>
      cases n with
      | top => exact le_top
      | coe n =>
        rw [h] at hdim
        norm_cast at hdim
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by lia))
  · obtain ⟨_, ⟨P₁, hP₁, rfl⟩, _, ⟨P₂, hP₂, rfl⟩, Q, -, hle, hQd⟩ :=
      Ideal.exists_sup_le_ringKrullDim_quotient_eq_of_minimalPrimes_eq_union hd hcard.ge
        (h₁.image (Ideal.comap (Ideal.Quotient.mk I)))
        (h₂.image (Ideal.comap (Ideal.Quotient.mk I)))
        (by rw [Ideal.minimalPrimes_eq_comap, ← Set.image_union, Set.union_sdiff_cancel hC])
        ((Set.disjoint_image_iff (Ideal.comap_injective_of_surjective _
          Ideal.Quotient.mk_surjective)).mpr Set.disjoint_sdiff_right)
    rw [← hQd]
    -- `R ⧸ Q` is a quotient of the coordinate ring of the intersection of the two unions.
    have hIQ : I ≤ Q := by
      refine le_trans ?_ (le_sup_left.trans hle)
      exact Ideal.mk_ker.ge.trans (Ideal.comap_mono bot_le)
    have hker {P : Ideal (R ⧸ I)} (h : P.comap (Ideal.Quotient.mk I) ≤ Q) :
        P ≤ RingHom.ker (Ideal.Quotient.factor hIQ) := fun x hx ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      simpa [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] using h hx
    exact ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift _ (Ideal.Quotient.factor hIQ) (sup_le
        ((sInf_le hP₁).trans (hker (le_sup_left.trans hle)))
        ((sInf_le hP₂).trans (hker (le_sup_right.trans hle)))))
      (Ideal.Quotient.lift_surjective_of_surjective _ _ (Ideal.Quotient.factor_surjective hIQ))

end TauCeti
