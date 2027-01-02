/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Irreducible
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Irreducible unitary representations modulo a central subgroup of finite covolume

Let `π` be a strongly continuous, topologically irreducible unitary representation of `G` on a
complex Hilbert space `V`, and let `Z` be a normal subgroup of `G` which acts through a unitary
character. Let `μ` be a left-invariant measure on `G ⧸ Z`. If `μ` is finite and positive on nonempty
open sets, then `V` is finite-dimensional. If `V` is finite-dimensional, then

`∫ |⟪π(g) v, w⟫|² dμ(gZ) = μ(G ⧸ Z) ‖v‖² ‖w‖² / dim V`.

So the formal degree of `π` is `dim V / μ(G ⧸ Z)`. This applies to a group which is compact modulo a
central subgroup, such as the unit group of a division algebra over a local field.

For the proof, fix `v ≠ 0`. By Schur's lemma the integral of `|⟪π(g) v, w⟫|²` is `C ‖w‖²` with a
constant `C`, which is positive. By Parseval's identity the sum of these integrals over an
orthonormal basis `w = eᵢ` is `μ(G ⧸ Z) ‖v‖²`. So the basis is finite if `μ` is, and comparing the
two values of the sum gives `C`.

## Main statements

* `ContRepresentation.IsTopologicallyIrreducible.finiteDimensional_of_isFiniteMeasure`: finiteness
  of the dimension for a finite measure on `G ⧸ Z`.
* `ContRepresentation.IsTopologicallyIrreducible.finiteDimensional_of_compactSpace_quotient`: the
  same if `G ⧸ Z` is compact and `Z` is central.
* `ContRepresentation.IsTopologicallyIrreducible.lintegral_normCoeffMod_sq_eq_div_finrank`: the
  value of the formal degree.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, Proc. Sympos. Pure Math. 55,
  Part 2 (1994), pp. 393–410, §§1–2, pp. 395–401.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, second edition, CRC Press, 2016, §5.1,
  for the case of a compact group.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ContRepresentation

namespace IsTopologicallyIrreducible

variable {G V : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} {Z : Subgroup G} [Z.Normal]

section Measure

variable [MeasurableSpace G] [MeasurableMul G] [OpensMeasurableSpace (G ⧸ Z)]

/-- **Irreducible unitary representations modulo a subgroup of finite covolume are
finite-dimensional.** Let `π` be a strongly continuous, topologically irreducible unitary
representation in which the normal subgroup `Z` acts through a unitary character. If `G ⧸ Z` has a
finite left-invariant measure that is positive on nonempty open sets, then `π` is
finite-dimensional. -/
theorem finiteDimensional_of_isFiniteMeasure [CompleteSpace V] (μ : Measure (G ⧸ Z))
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasure μ]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (h : π.HasUnitaryCentralCharacter Z) :
    FiniteDimensional ℂ V := by
  have := hirr.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hcont (w : V) : Continuous fun x ↦ ‖h.normCoeffMod v w x‖ₑ ^ 2 :=
    (ENNReal.continuous_pow 2).comp (h.continuous_normCoeffMod hπ v w).eNorm
  obtain ⟨C, -, hint⟩ := hirr.exists_lintegral_normCoeffMod_sq_eq_right hu hπ h hv
    ((h.memLp_normCoeffMod_iff hπ v v).1 ((hu.isSquareIntegrableMod (μ := μ) hπ h).memLp v v))
  -- The constant is not zero, since the coefficient of `v` with itself is not zero at `1`.
  have hC : ENNReal.ofReal C ≠ 0 := fun h0 ↦ by
    have hpos : 0 < ∫⁻ x, ‖h.normCoeffMod v v x‖ₑ ^ 2 ∂μ :=
      (lintegral_pos_iff_support (hcont v).measurable).2 <|
        ((hcont v).isOpen_support).measure_pos μ
          ⟨((1 : G) : G ⧸ Z), by rw [Function.mem_support, h.normCoeffMod_mk]; simpa using hv⟩
    rw [hint, ENNReal.ofReal_mul' (by positivity), h0, zero_mul] at hpos
    exact hpos.false
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ V
  by_contra hV
  have := b.infinite_iff_not_finiteDimensional.2 hV
  let e := Infinite.natEmbedding ι
  -- The integrals for the vectors `b (e n)` have the same positive value, and a finite sum.
  refine (?_ : ∑' n, ∫⁻ x, ‖h.normCoeffMod v (b (e n)) x‖ₑ ^ 2 ∂μ < ∞).ne ?_
  · rw [← lintegral_tsum fun n ↦ (hcont _).measurable.aemeasurable]
    refine (lintegral_mono (g := fun _ ↦ ‖v‖ₑ ^ 2) fun x ↦ ?_).trans_lt
      (by simpa using ENNReal.mul_lt_top (by simp) (measure_lt_top μ _))
    induction x using QuotientGroup.induction_on with
    | H g =>
      simpa [← ofReal_norm, hu.norm_map, norm_inner_symm] using
        (tsum_comp_le_tsum_of_injective e.injective
          fun i ↦ ‖⟪b i, π g v⟫_ℂ‖ₑ ^ 2).trans_eq (b.tsum_eNorm_inner_sq (π g v))
  · simpa [hint, b.orthonormal.norm_eq_one] using ENNReal.top_mul hC

/-- **The formal degree of a finite-dimensional representation modulo `Z`.** Let `π` be a strongly
continuous, irreducible unitary representation on a finite-dimensional space `V` in which the normal
subgroup `Z` acts through a unitary character, and let `μ` be a left-invariant measure on `G ⧸ Z`.
Then `∫ |⟪π(g) v, w⟫|² dμ(gZ) = μ(G ⧸ Z) ‖v‖² ‖w‖² / dim V`. If `μ` is not finite, then both sides
are infinite for `v, w ≠ 0`. -/
theorem lintegral_normCoeffMod_sq_eq_div_finrank [FiniteDimensional ℂ V] (μ : Measure (G ⧸ Z))
    [μ.IsMulLeftInvariant] (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (h : π.HasUnitaryCentralCharacter Z) (v w : V) :
    ∫⁻ x, ‖h.normCoeffMod v w x‖ₑ ^ 2 ∂μ =
      μ Set.univ * ‖v‖ₑ ^ 2 * ‖w‖ₑ ^ 2 / Module.finrank ℂ V := by
  have := FiniteDimensional.completeSpace ℂ V
  have := hirr.nontrivial
  have hn : (Module.finrank ℂ V : ℝ≥0∞) ≠ 0 := by simpa using Module.finrank_pos.ne'
  let b := stdOrthonormalBasis ℂ V
  have hmeas (i) : Measurable fun x ↦ ‖h.normCoeffMod v (b i) x‖ₑ ^ 2 :=
    ((ENNReal.continuous_pow 2).comp (h.continuous_normCoeffMod hπ v _).eNorm).measurable
  -- Parseval's identity for the vectors `π(g) v`.
  have hsum : ∑ i, ∫⁻ x, ‖h.normCoeffMod v (b i) x‖ₑ ^ 2 ∂μ = μ Set.univ * ‖v‖ₑ ^ 2 := by
    rw [← lintegral_finsetSum _ fun i _ ↦ hmeas i, mul_comm, ← lintegral_const]
    refine lintegral_congr fun x ↦ ?_
    induction x using QuotientGroup.induction_on with
    | H g =>
      have hp := b.toHilbertBasis.tsum_eNorm_inner_sq (π g v)
      rw [tsum_fintype] at hp
      simpa [← ofReal_norm, hu.norm_map, norm_inner_symm] using hp
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 (x) : h.normCoeffMod v 0 x = 0 := by
      induction x using QuotientGroup.induction_on with
      | H g => simp
    simp [h0]
  by_cases hfin : ∫⁻ x, ‖h.normCoeffMod v w x‖ₑ ^ 2 ∂μ < ∞
  · obtain ⟨C, hC, hint⟩ := hirr.exists_lintegral_normCoeffMod_sq_eq_right hu hπ h hw hfin
    rw [hint, ← hsum, ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp only [hint, b.orthonormal.norm_eq_one, one_pow, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (ENNReal.eq_div_iff hn (by simp)).2 (mul_assoc _ _ _).symm
  · -- No coefficient of `v` with a nonzero vector is square integrable, and both sides are `∞`.
    have htop (i) : ∫⁻ x, ‖h.normCoeffMod v (b i) x‖ₑ ^ 2 ∂μ = ∞ := by
      by_contra hi
      obtain ⟨C, -, hint⟩ := hirr.exists_lintegral_normCoeffMod_sq_eq_right hu hπ h
        (b.orthonormal.ne_zero i) (lt_top_iff_ne_top.2 hi)
      exact hfin (hint w ▸ ENNReal.ofReal_lt_top)
    have hinf : μ Set.univ * ‖v‖ₑ ^ 2 = ∞ := by
      rw [← hsum]
      exact ENNReal.sum_eq_top.2 ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _, htop _⟩
    rw [not_lt_top_iff.1 hfin, hinf, ENNReal.top_mul (by simpa using hw),
      ENNReal.top_div_of_ne_top (by simp)]

end Measure

omit [Z.Normal] in
/-- **Irreducible unitary representations of a group that is compact modulo a central subgroup are
finite-dimensional.** -/
theorem finiteDimensional_of_compactSpace_quotient [IsTopologicalGroup G] [CompleteSpace V]
    (hZ : Z ≤ Subgroup.center G) [CompactSpace (G ⧸ Z)] (hirr : π.IsTopologicallyIrreducible)
    (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v) : FiniteDimensional ℂ V := by
  have := Subgroup.normal_of_le_center hZ
  -- Pull the Borel structure of `G ⧸ Z` back to `G`; its quotient structure is again Borel.
  let _ : MeasurableSpace G := (borel (G ⧸ Z)).comap QuotientGroup.mk
  have hmk : @Measurable G (G ⧸ Z) _ (borel (G ⧸ Z)) QuotientGroup.mk := comap_measurable _
  have : BorelSpace (G ⧸ Z) := ⟨MeasurableSpace.ext fun s ↦ by
    refine ⟨fun hs ↦ ?_, fun hs ↦ hmk hs⟩
    obtain ⟨t, ht, hts⟩ := measurableSet_quotient.1 hs
    rwa [← QuotientGroup.mk_surjective.preimage_injective hts]⟩
  have hmk' : Measurable (QuotientGroup.mk : G → G ⧸ Z) := measurable_quotient_mk''
  have hG {f : G → G} (hf : Measurable fun g ↦ (f g : G ⧸ Z)) : Measurable f := by
    rintro _ ⟨t, ht, rfl⟩
    exact hf (by rwa [BorelSpace.measurable_eq (X := G ⧸ Z)])
  have : MeasurableMul G :=
    ⟨fun g ↦ hG ((measurable_const_mul (g : G ⧸ Z)).comp hmk'),
      fun g ↦ hG ((measurable_mul_const (g : G ⧸ Z)).comp hmk')⟩
  exact hirr.finiteDimensional_of_isFiniteMeasure (TauCeti.haarProb (G ⧸ Z)) hu hπ
    (hirr.hasUnitaryCentralCharacter hu hZ)

end IsTopologicallyIrreducible

end ContRepresentation
