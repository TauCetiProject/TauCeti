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

section Components

variable [DecidableEq I]

/-- The matrix component of a polynomial crossing with a specified source sequence.
It reads only that source and has support on the sequence with the adjacent colours swapped. -/
def polynomialCrossingComponent (F : I → I → MvPolynomial (Fin 2) k)
    (r : Fin (n - 1)) (i : Fin n → I) :
    Module.End k ((Fin n → I) → MvPolynomial (Fin n) k) :=
  LinearMap.single k (fun _ : Fin n → I => MvPolynomial (Fin n) k)
    (i ∘ transposition r) ∘ₗ
      polynomialCrossing F (i (strand r)) (i (strandSucc r)) (strand_ne_strandSucc r) ∘ₗ
        LinearMap.proj i

/-- A crossing component inserts the local polynomial crossing in its target summand. -/
@[simp]
theorem polynomialCrossingComponent_apply (F : I → I → MvPolynomial (Fin 2) k)
    (r : Fin (n - 1)) (i : Fin n → I) (q : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialCrossingComponent F r i q = Pi.single (i ∘ transposition r)
      (polynomialCrossing F (i (strand r)) (i (strandSucc r))
        (strand_ne_strandSucc r) (q i)) := (rfl)

end Components

variable [LinearOrder I] {A : SymmetrizableDatum I} (P : Parameters A k)

/-- A diagonal multiplication commutes with a crossing component exactly when its source
and target coefficients are related by the corresponding variable transposition. -/
theorem Parameters.commute_mulLeft_polynomialCrossingComponent_iff
    (f : (Fin n → I) → MvPolynomial (Fin n) k) (r : Fin (n - 1)) (i : Fin n → I) :
    Commute (LinearMap.mulLeft k f) (polynomialCrossingComponent P.crossingFactor r i) ↔
      f (i ∘ transposition r) = rename (transposition r) (f i) := by
  have hiff := P.polynomialCrossing_mul_family_iff f i (strand_ne_strandSucc r)
  simp only [← transposition_eq_swap] at hiff
  rw [← hiff]
  constructor
  · intro h p
    have he := congrArg (fun T : Module.End k ((Fin n → I) → MvPolynomial (Fin n) k) =>
      T (Pi.single i p) (i ∘ transposition r)) h.eq
    simpa [mul_apply_eq_comp, ← Pi.single_mul_right, ← Pi.single_mul_left] using he.symm
  · intro h
    apply LinearMap.ext
    intro q
    simpa only [mul_apply_eq_comp, polynomialCrossingComponent_apply,
      LinearMap.mulLeft_apply, ← Pi.single_mul_right, Pi.mul_apply] using
      congrArg (Pi.single (i ∘ transposition r)) (h (q i)).symm

/-- An endomorphism commutes with all sequence projections, dots and coloured crossing
components exactly when it is multiplication by an invariant polynomial family.
The multiplying family is uniquely its value at one. -/
theorem Parameters.commute_polynomial_generators_iff
    (T : Module.End k ((Fin n → I) → MvPolynomial (Fin n) k)) :
    ((∀ i, Commute T (LinearMap.mulLeft k (Pi.single i (1 : MvPolynomial (Fin n) k)))) ∧
      (∀ a, Commute T (LinearMap.mulLeft k
        (fun _ : Fin n → I => (X a : MvPolynomial (Fin n) k)))) ∧
      ∀ r i, Commute T (polynomialCrossingComponent P.crossingFactor r i)) ↔
    T = LinearMap.mulLeft k (T 1) ∧ T 1 ∈ invariantPolynomialFamilies I (Fin n) k := by
  constructor
  · rintro ⟨hE, hX, hC⟩
    have hT := (LinearMap.commute_mulLeft_single_one_and_const_X_iff T).mp ⟨hE, hX⟩
    refine ⟨hT, mem_invariantPolynomialFamilies_iff_adjacent.mpr fun r i => ?_⟩
    exact (P.commute_mulLeft_polynomialCrossingComponent_iff _ r i).mp (hT ▸ hC r i)
  · rintro ⟨hT, hf⟩
    obtain ⟨hE, hX⟩ := (LinearMap.commute_mulLeft_single_one_and_const_X_iff T).mpr hT
    refine ⟨hE, hX, fun r i => ?_⟩
    rw [hT, P.commute_mulLeft_polynomialCrossingComponent_iff]
    exact mem_invariantPolynomialFamilies_iff_adjacent.mp hf r i

/-- The centralizer of the sequence projections, uniform dots and coloured crossing
components consists precisely of multiplication by invariant polynomial families. -/
theorem Parameters.centralizer_polynomial_generators :
    Subalgebra.centralizer k
      (Set.range (fun i : Fin n → I =>
          LinearMap.mulLeft k (Pi.single i (1 : MvPolynomial (Fin n) k))) ∪
        Set.range (fun a : Fin n => LinearMap.mulLeft k
          (fun _ : Fin n → I => (X a : MvPolynomial (Fin n) k))) ∪
        Set.range (fun ri : Fin (n - 1) × (Fin n → I) =>
          polynomialCrossingComponent P.crossingFactor ri.1 ri.2)) =
      (invariantPolynomialFamilies I (Fin n) k).map
        (Algebra.lsmul k k ((Fin n → I) → MvPolynomial (Fin n) k)) := by
  ext T
  rw [Subalgebra.mem_map]
  constructor
  · intro hT
    have h := (Subalgebra.mem_centralizer_iff k).mp hT
    have hg := (P.commute_polynomial_generators_iff T).mp
      ⟨fun i => ((commute_iff_eq _ _).mpr (h _ (Or.inl (Or.inl ⟨i, rfl⟩)))).symm,
        fun a => ((commute_iff_eq _ _).mpr (h _ (Or.inl (Or.inr ⟨a, rfl⟩)))).symm,
        fun r i => ((commute_iff_eq _ _).mpr (h _ (Or.inr ⟨(r, i), rfl⟩))).symm⟩
    exact ⟨T 1, hg.2, (TauCeti.Algebra.lsmul_eq_mulLeft _).trans hg.1.symm⟩
  · rintro ⟨f, hf, rfl⟩
    rw [TauCeti.Algebra.lsmul_eq_mulLeft]
    have hg := (P.commute_polynomial_generators_iff (LinearMap.mulLeft k f)).mpr
      (by simpa only [LinearMap.mulLeft_apply, mul_one] using
        And.intro (Eq.refl (LinearMap.mulLeft k f)) hf)
    apply (Subalgebra.mem_centralizer_iff k).mpr
    rintro g ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨⟨r, i⟩, rfl⟩)
    · exact (hg.1 i).symm.eq
    · exact (hg.2.1 a).symm.eq
    · exact (hg.2.2 r i).symm.eq

end TauCeti.KLR
