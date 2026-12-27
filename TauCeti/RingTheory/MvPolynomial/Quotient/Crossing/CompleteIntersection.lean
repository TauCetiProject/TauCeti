/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.MvPolynomial.Quotient.Crossing.Basic
public import TauCeti.RingTheory.Syntomic.StandardSyntomic
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.Quotient.Crossing.MinimalPrimes
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.Syntomic.CohenMacaulay

/-!
# The crossing algebra is a complete intersection

Let `J` be a finite type and `A = R[X_i, Y_i : i ∈ J] / (X_i Y_i : i ∈ J)` the crossing algebra
`TauCeti.CrossingAlgebra R J`. The `|J|` relations `X_i Y_i` form a regular sequence in the
polynomial ring in `2 |J|` variables, and `A` has Krull dimension `dim R + |J|` over a noetherian
ring `R`. So `A` is a relative global complete intersection over `R` of relative dimension `|J|`,
and it is Cohen–Macaulay when `R` is.

## Main results

* `TauCeti.isWeaklyRegular_map_X_inl_mul_X_inr`, `TauCeti.isRegular_map_X_inl_mul_X_inr`: the
  products `X_i Y_i`, for distinct indices, form a regular sequence.
* `TauCeti.CrossingAlgebra.ringKrullDim_eq_add`: the Krull dimension is `dim R + |J|`, and
  `TauCeti.CrossingAlgebra.ringKrullDim_eq_of_field`: over a field it is `|J|`.
* `TauCeti.CrossingAlgebra.isStandardSyntomicOfRelativeDimension`: the crossing algebra is a
  relative global complete intersection of relative dimension `|J|`.
* `TauCeti.CrossingAlgebra.isCohenMacaulay`: the crossing algebra over a Cohen–Macaulay ring is
  Cohen–Macaulay.

## References

* C. Breuil, F. Herzig, Y. Hu, S. Morra and B. Schraen, *Gelfand–Kirillov dimension and mod `p`
  cohomology for `GL₂`*, Invent. Math. **234** (2023), §5.3.
-/

public section

namespace TauCeti

open _root_.MvPolynomial RingTheory.Sequence

variable {R J : Type*} [CommRing R]

/-! ### The regular sequence of relations -/

/-- A product `X_i Y_i` is regular modulo any set of products `X_j Y_j` with `j ≠ i`. -/
theorem isSMulRegular_X_inl_mul_X_inr {s : Set J} {i : J} (hi : i ∉ s) :
    IsSMulRegular (MvPolynomial (J ⊕ J) R ⧸
        Ideal.span ((fun j : J ↦ (X (Sum.inl j) * X (Sum.inr j) : MvPolynomial (J ⊕ J) R)) '' s))
      (X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (J ⊕ J) R) := by
  classical
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro f hf
  rw [mem_span_image_X_inl_mul_X_inr_iff] at hf ⊢
  intro m hm
  -- The monomial `m` of `f` gives the monomial `m X_i Y_i` of `X_i Y_i f`.
  obtain ⟨j, hj, hj'⟩ := hf (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 + m) <| by
    rw [mem_support_iff, smul_eq_mul, X, X, monomial_mul_monomial, coeff_monomial_mul, one_mul,
      one_mul]
    exact mem_support_iff.1 hm
  have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
  exact ⟨j, hj, by simpa [Finsupp.single_apply, hij] using hj'⟩

/-- The products `X_i Y_i`, for `i` in a list of distinct indices, form a weakly regular
sequence. -/
theorem isWeaklyRegular_map_X_inl_mul_X_inr {l : List J} (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial (J ⊕ J) R)
      (l.map fun i ↦ (X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (J ⊕ J) R)) := by
  refine ⟨fun j hj ↦ ?_⟩
  have hj' : j < l.length := by simpa using hj
  have hnot : l[j] ∉ l.take j := by
    have h := hl.take (i := j + 1)
    rw [List.take_succ_eq_append_getElem hj', List.pairwise_append] at h
    exact fun hm ↦ h.2.2 _ hm _ (by simp) rfl
  have hI : Ideal.ofList ((l.map fun i ↦
        (X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (J ⊕ J) R)).take j) =
      Ideal.span ((fun i : J ↦ X (Sum.inl i) * X (Sum.inr i)) '' {i | i ∈ l.take j}) := by
    rw [Ideal.ofList, ← List.map_take]
    congr 1
    ext p
    simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  rw [hI, Ideal.smul_eq_mul, Ideal.mul_top, List.getElem_map]
  exact isSMulRegular_X_inl_mul_X_inr hnot

/-- **The relations of the crossing algebra form a regular sequence.** Over a nontrivial ring the
products `X_i Y_i`, for `i` in a list of distinct indices, form a regular sequence. -/
theorem isRegular_map_X_inl_mul_X_inr [Nontrivial R] {l : List J} (hl : l.Nodup) :
    RingTheory.Sequence.IsRegular (MvPolynomial (J ⊕ J) R)
      (l.map fun i ↦ (X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (J ⊕ J) R)) := by
  refine ⟨isWeaklyRegular_map_X_inl_mul_X_inr hl, ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hle : Ideal.ofList (l.map fun i ↦
      (X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (J ⊕ J) R)) ≤ crossingIdeal R J := by
    rw [Ideal.ofList, Ideal.span_le, crossingIdeal_def]
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
    exact Ideal.subset_span ⟨i, rfl⟩
  exact (ne_top_of_le_ne_top (Ideal.Quotient.nontrivial_iff.1 inferInstance) hle).symm

namespace CrossingAlgebra

/-! ### The Krull dimension -/

variable (R J)

/-- **The Krull dimension of the crossing algebra** over a noetherian ring `R` is `dim R + |J|`. -/
theorem ringKrullDim_eq_add [IsNoetherianRing R] [Finite J] :
    ringKrullDim (CrossingAlgebra R J) = ringKrullDim R + Nat.card J := by
  rw [← ringKrullDim_of_isNoetherianRing_of_finite]
  refine le_antisymm (ringKrullDim_le_of_forall_ringKrullDim_quotient_le fun p _ ↦ ?_)
    (ringKrullDim_le_of_surjective _ (toComponent_surjective R (∅ : Set J)))
  obtain ⟨s, hs⟩ := exists_componentIdeal_le p
  exact ringKrullDim_le_of_surjective
    ((Ideal.Quotient.factor hs).comp (quotientComponentIdealEquiv R s).symm.toRingHom)
    ((Ideal.Quotient.factor_surjective hs).comp (quotientComponentIdealEquiv R s).symm.surjective)

/-- **The Krull dimension of the crossing algebra over a field** is `|J|`. -/
@[simp]
theorem ringKrullDim_eq_of_field (k : Type*) [Field k] [Finite J] :
    ringKrullDim (CrossingAlgebra k J) = Nat.card J := by
  rw [ringKrullDim_eq_add, ringKrullDim_eq_zero_of_field, zero_add]

/-! ### Complete intersection and Cohen–Macaulay properties -/

/-- **The crossing algebra is a relative global complete intersection.** It is flat over `R`,
presented by `2 |J|` generators and `|J|` relations, and all its fibres have dimension `|J|`. -/
theorem isStandardSyntomicOfRelativeDimension [Finite J] :
    Algebra.IsStandardSyntomicOfRelativeDimension (Nat.card J) R (CrossingAlgebra R J) := by
  let P := (_root_.Algebra.Presentation.naive
      (v := fun i : J ↦ (X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (J ⊕ J) R))).ofAlgEquiv
    (Ideal.quotientEquivAlgOfEq R (crossingIdeal_def R J).symm)
  refine P.isStandardSyntomicOfRelativeDimension Nat.card_sum fun p _ _ ↦ ?_
  rw [ringKrullDim_eq_of_ringEquiv (baseChangeEquiv R J p.ResidueField).toRingEquiv,
    ringKrullDim_eq_of_field]

/-- **The crossing algebra over a Cohen–Macaulay ring is Cohen–Macaulay.** -/
instance isCohenMacaulay [Ring.IsCohenMacaulay R] [Finite J] :
    Ring.IsCohenMacaulay (CrossingAlgebra R J) := by
  -- Reindex by `Fin n`, so that the crossing algebra lies in the universe of `R`.
  have : Ring.IsCohenMacaulay (CrossingAlgebra R (Fin (Nat.card J))) :=
    (isStandardSyntomicOfRelativeDimension R (Fin (Nat.card J))).isCohenMacaulay
  exact (congr R (Finite.equivFin J).symm).toRingEquiv.isCohenMacaulay

end CrossingAlgebra
end TauCeti
