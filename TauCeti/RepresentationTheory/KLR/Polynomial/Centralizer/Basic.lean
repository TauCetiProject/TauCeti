/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.CentralScalars
public import TauCeti.RingTheory.MvPolynomial.End

/-!
# The commutant of coloured polynomial operators

An endomorphism of polynomial families commuting with the sequence projections and dots
is multiplication by its value at one. Requiring it also to commute with each coloured
crossing component makes that family invariant under simultaneous permutation of variables
and sequence labels. Thus the commutant is exactly multiplication by invariant polynomial
families. This supplies the operator calculation used to identify the centre of a faithful
quiver Hecke polynomial representation.

A crossing component acts on one source sequence and inserts the result in its swapped
target sequence. These are the components obtained by multiplying a full crossing by a
sequence projection. The calculation holds over arbitrary commutative rings, including
rings with zero divisors. Colours need not be finite: for infinite colour sets the ambient
module is a product of polynomial modules.

The indices may be any type injectively labelled by colour sequences and closed under
adjacent swaps. The invariant subalgebra is supplied with its adjacent-swap membership
criterion. The all-sequence specializations use the identity labelling, precomposition by
each adjacent swap, and `TauCeti.KLR.mem_invariantPolynomialFamilies_iff_adjacent`;
fixed-content indices use their subtype inclusion and `TauCeti.KLR.Seq.swap`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, for the polynomial
  representation and its centre.
* The uncoloured calculation is `TauCeti.centralizer_mulLeft_X_union_adjDemazure`.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [CommRing k] {n : ℕ}

variable [LinearOrder I] {A : SymmetrizableDatum I} (P : Parameters A k)
variable {J : Type*} [DecidableEq J]
    (ι : J → Fin n → I) (hι : Function.Injective ι)
    (s : Fin (n - 1) → J → J)
    (hs : ∀ r i, ι (s r i) = ι i ∘ Equiv.swap (strand r) (strandSucc r))
    (B : Subalgebra k (J → MvPolynomial (Fin n) k))
    (hB : ∀ f, f ∈ B ↔ ∀ r i,
      f (s r i) = rename (Equiv.swap (strand r) (strandSucc r)) (f i))

include hι hs hB

/-- An endomorphism commutes with all sequence projections, dots and coloured crossing
components exactly when it is multiplication by an invariant polynomial family.
The multiplying family is uniquely its value at one. The injective labelling and the
swap criterion for `B` allow both all-sequence and fixed-content indices. -/
theorem Parameters.commute_mulLeft_single_one_and_const_X_and_polynomialCrossingComponent_iff
    (T : Module.End k (J → MvPolynomial (Fin n) k)) :
    ((∀ i, Commute T (LinearMap.mulLeft k (Pi.single i (1 : MvPolynomial (Fin n) k)))) ∧
      (∀ a, Commute T (LinearMap.mulLeft k
        (fun _ : J => (X a : MvPolynomial (Fin n) k)))) ∧
      ∀ r i, Commute T (polynomialCrossingComponent P.crossingFactor
        (strand_ne_strandSucc r) i (s r i) (ι i (strand r)) (ι i (strandSucc r)))) ↔
    T = LinearMap.mulLeft k (T 1) ∧ T 1 ∈ B := by
  constructor
  · rintro ⟨hE, hX, hC⟩
    have hT := (LinearMap.commute_mulLeft_single_one_and_const_X_iff T).mp ⟨hE, hX⟩
    refine ⟨hT, (hB _).mpr fun r i => ?_⟩
    exact (P.commute_mulLeft_polynomialCrossingComponent_iff ι hι _
      (strand_ne_strandSucc r) i (s r i) (hs r i)).mp (hT ▸ hC r i)
  · rintro ⟨hT, hf⟩
    obtain ⟨hE, hX⟩ := (LinearMap.commute_mulLeft_single_one_and_const_X_iff T).mpr hT
    refine ⟨hE, hX, fun r i => ?_⟩
    rw [hT, P.commute_mulLeft_polynomialCrossingComponent_iff ι hι _ _ _ _ (hs r i)]
    exact (hB _).mp hf r i

/-- The centralizer of the sequence projections, uniform dots and coloured crossing
components consists precisely of multiplication by invariant polynomial families. -/
theorem Parameters.centralizer_mulLeft_single_one_union_const_X_union_polynomialCrossingComponent :
    Subalgebra.centralizer k
      (Set.range (fun i : J =>
          LinearMap.mulLeft k (Pi.single i (1 : MvPolynomial (Fin n) k))) ∪
        Set.range (fun a : Fin n => LinearMap.mulLeft k
          (fun _ : J => (X a : MvPolynomial (Fin n) k))) ∪
        Set.range (fun ri : Fin (n - 1) × J =>
          polynomialCrossingComponent P.crossingFactor (strand_ne_strandSucc ri.1)
            ri.2 (s ri.1 ri.2) (ι ri.2 (strand ri.1)) (ι ri.2 (strandSucc ri.1)))) =
      B.map
        (Algebra.lsmul k k (J → MvPolynomial (Fin n) k)) := by
  ext T
  rw [Subalgebra.mem_map, Subalgebra.mem_centralizer_iff]
  simp only [Set.forall_mem_union, Set.forall_mem_range, Prod.forall, and_assoc,
    ← commute_iff_eq]
  constructor
  · intro hT
    have hg := (P.commute_mulLeft_single_one_and_const_X_and_polynomialCrossingComponent_iff
      ι hι s hs B hB T).mp
      ⟨fun i => (hT.1 i).symm, fun a => (hT.2.1 a).symm, fun r i => (hT.2.2 r i).symm⟩
    exact ⟨T 1, hg.2, (TauCeti.Algebra.lsmul_eq_mulLeft _).trans hg.1.symm⟩
  · rintro ⟨f, hf, rfl⟩
    rw [TauCeti.Algebra.lsmul_eq_mulLeft]
    have hg := (P.commute_mulLeft_single_one_and_const_X_and_polynomialCrossingComponent_iff
      ι hι s hs B hB (LinearMap.mulLeft k f)).mpr
      (by simpa only [LinearMap.mulLeft_apply, mul_one] using
        And.intro (Eq.refl (LinearMap.mulLeft k f)) hf)
    exact ⟨fun i => (hg.1 i).symm, fun a => (hg.2.1 a).symm, fun r i => (hg.2.2 r i).symm⟩

omit hι hs hB

namespace Parameters

/-- An endomorphism of all colour-sequence polynomial families commutes with projections,
dots and adjacent crossing components exactly when it is multiplication by an invariant
family. The multiplying family is uniquely its value at one. -/
theorem commute_mulLeft_single_one_and_const_X_and_polynomialCrossingComponent_all_iff
    (T : Module.End k ((Fin n → I) → MvPolynomial (Fin n) k)) :
    ((∀ i, Commute T (LinearMap.mulLeft k (Pi.single i (1 : MvPolynomial (Fin n) k)))) ∧
      (∀ a, Commute T (LinearMap.mulLeft k
        (fun _ : Fin n → I => (X a : MvPolynomial (Fin n) k)))) ∧
      ∀ r i, Commute T (polynomialCrossingComponent P.crossingFactor
        (strand_ne_strandSucc r) i (i ∘ Equiv.swap (strand r) (strandSucc r))
          (i (strand r)) (i (strandSucc r)))) ↔
    T = LinearMap.mulLeft k (T 1) ∧ T 1 ∈ invariantPolynomialFamilies I (Fin n) k := by
  apply P.commute_mulLeft_single_one_and_const_X_and_polynomialCrossingComponent_iff
    id Function.injective_id (fun r i => i ∘ Equiv.swap (strand r) (strandSucc r))
    (fun _ _ => rfl) (invariantPolynomialFamilies I (Fin n) k)
  intro f
  simpa only [transposition_eq_swap] using
    (mem_invariantPolynomialFamilies_iff_adjacent (f := f))

/-- The centralizer of all colour-sequence projections, uniform dots and adjacent crossing
components is the algebra of multiplication by invariant polynomial families. -/
theorem centralizer_mulLeft_single_one_union_const_X_union_polynomialCrossingComponent_all :
    Subalgebra.centralizer k
      (Set.range (fun i : Fin n → I =>
          LinearMap.mulLeft k (Pi.single i (1 : MvPolynomial (Fin n) k))) ∪
        Set.range (fun a : Fin n => LinearMap.mulLeft k
          (fun _ : Fin n → I => (X a : MvPolynomial (Fin n) k))) ∪
        Set.range (fun ri : Fin (n - 1) × (Fin n → I) =>
          polynomialCrossingComponent P.crossingFactor (strand_ne_strandSucc ri.1)
            ri.2 (ri.2 ∘ Equiv.swap (strand ri.1) (strandSucc ri.1))
              (ri.2 (strand ri.1)) (ri.2 (strandSucc ri.1)))) =
      (invariantPolynomialFamilies I (Fin n) k).map
        (Algebra.lsmul k k ((Fin n → I) → MvPolynomial (Fin n) k)) := by
  apply P.centralizer_mulLeft_single_one_union_const_X_union_polynomialCrossingComponent
    id Function.injective_id (fun r i => i ∘ Equiv.swap (strand r) (strandSucc r))
    (fun _ _ => rfl) (invariantPolynomialFamilies I (Fin n) k)
  intro f
  simpa only [transposition_eq_swap] using
    (mem_invariantPolynomialFamilies_iff_adjacent (f := f))

end Parameters

end TauCeti.KLR
