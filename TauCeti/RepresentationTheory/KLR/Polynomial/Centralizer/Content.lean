/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Content
public import TauCeti.RingTheory.MvPolynomial.End

/-!
# The commutant on fixed-content polynomial families

On the polynomial module indexed by `TauCeti.KLR.Seq ν`, the commutant of sequence
projections, dots and coloured crossing components consists exactly of multiplication by
`TauCeti.KLR.contentPolynomialInvariants ν k`. This is the operator calculation for the
centre of the fixed-content quiver Hecke algebra, without assuming faithfulness of its
polynomial representation. The colour set may be infinite and the coefficient ring may
have zero divisors.

The projection and dot calculation reuses
`LinearMap.commute_mulLeft_single_one_and_const_X_iff`. The crossing calculation reuses
`TauCeti.KLR.Parameters.polynomialCrossing_mul_family_iff`, so cancellation of crossing
factors and the equal-colour Demazure case need not be reproved.
The commutant argument follows the all-sequence calculation in
`TauCeti/RepresentationTheory/KLR/Polynomial/Centralizer/Basic.lean`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} {ν : I →₀ ℕ}

/-- Invariance of fixed-content families can be tested on adjacent strand exchanges. -/
theorem mem_contentPolynomialInvariants_iff_adjacent [CommSemiring k]
    {f : Seq ν → MvPolynomial (Fin ν.degree) k} :
    f ∈ contentPolynomialInvariants ν k ↔
      ∀ (r : Fin (ν.degree - 1)) (i : Seq ν),
        f (transposition r • i) = rename (transposition r) (f i) := by
  constructor
  · intro hf r i
    exact mem_contentPolynomialInvariants.mp hf (transposition r) i
  · intro hf
    rw [mem_contentPolynomialInvariants]
    intro w
    induction w using (permCoxeterSystem ν.degree).simple_induction with
    | simple r => simpa only [permCoxeterSystem_simple] using hf r
    | one => intro i; simp
    | mul u v hu hv =>
      intro i
      rw [mul_smul, hu, hv, rename_rename, Equiv.Perm.coe_mul]

variable [CommRing k]

section Components

variable [DecidableEq I]

/-- The matrix component reading a sequence of content `ν` and inserting its crossing in
the strand-swapped sequence of the same content. -/
def contentPolynomialCrossingComponent (F : I → I → MvPolynomial (Fin 2) k)
    {a b : Fin ν.degree} (hab : a ≠ b) (i : Seq ν) :
    Module.End k (Seq ν → MvPolynomial (Fin ν.degree) k) :=
  LinearMap.single k (fun _ : Seq ν => MvPolynomial (Fin ν.degree) k)
    (Seq.swap a b i) ∘ₗ polynomialCrossing F (i a) (i b) hab ∘ₗ LinearMap.proj i

/-- A fixed-content crossing component has just its strand-swapped target coordinate. -/
@[simp]
theorem contentPolynomialCrossingComponent_apply (F : I → I → MvPolynomial (Fin 2) k)
    {a b : Fin ν.degree} (hab : a ≠ b) (i : Seq ν)
    (q : Seq ν → MvPolynomial (Fin ν.degree) k) :
    contentPolynomialCrossingComponent F hab i q =
      Pi.single (Seq.swap a b i) (polynomialCrossing F (i a) (i b) hab (q i)) := (rfl)

end Components

variable [LinearOrder I] {A : SymmetrizableDatum I} (P : Parameters A k)

/-- Multiplication by a fixed-content family commutes with one crossing component exactly
when its two coefficients are related by the strand transposition. -/
theorem Parameters.commute_mulLeft_contentPolynomialCrossingComponent_iff
    (f : Seq ν → MvPolynomial (Fin ν.degree) k)
    {a b : Fin ν.degree} (hab : a ≠ b) (i : Seq ν) :
    Commute (LinearMap.mulLeft k f)
        (contentPolynomialCrossingComponent P.crossingFactor hab i) ↔
      f (Seq.swap a b i) = rename (Equiv.swap a b) (f i) := by
  let g := Function.extend (fun j : Seq ν => (j : Fin ν.degree → I)) f 0
  have hg (j : Seq ν) : g j = f j := Subtype.val_injective.extend_apply f 0 j
  have hs : (Seq.swap a b i : Fin ν.degree → I) = i ∘ Equiv.swap a b := by
    funext r
    exact Seq.swap_apply a b i r
  have hlocal := P.polynomialCrossing_mul_family_iff g (i : Fin ν.degree → I) hab
  rw [← hs, hg, hg] at hlocal
  rw [← hlocal]
  constructor
  · intro h p
    have he := congrArg (fun T : Module.End k (Seq ν → MvPolynomial (Fin ν.degree) k) =>
      T (Pi.single i p) (Seq.swap a b i)) h.eq
    simpa [mul_apply_eq_comp, ← Pi.single_mul_right, ← Pi.single_mul_left] using he.symm
  · intro h
    rw [commute_iff_eq]
    apply LinearMap.ext
    intro q
    simpa only [mul_apply_eq_comp, contentPolynomialCrossingComponent_apply,
      LinearMap.mulLeft_apply, ← Pi.single_mul_right, Pi.mul_apply] using
      congrArg (Pi.single (Seq.swap a b i)) (h (q i)).symm

/-- The endomorphisms commuting with the projections, dots and adjacent crossing components
on fixed-content polynomial families are multiplication by invariant families. The multiplying
family is uniquely the value at one. -/
theorem Parameters.commute_contentPolynomialOperators_iff
    (T : Module.End k (Seq ν → MvPolynomial (Fin ν.degree) k)) :
    ((∀ i, Commute T (LinearMap.mulLeft k
        (Pi.single i (1 : MvPolynomial (Fin ν.degree) k)))) ∧
      (∀ a, Commute T (LinearMap.mulLeft k
        (fun _ : Seq ν => (X a : MvPolynomial (Fin ν.degree) k)))) ∧
      ∀ r i, Commute T
        (contentPolynomialCrossingComponent P.crossingFactor (strand_ne_strandSucc r) i)) ↔
    T = LinearMap.mulLeft k (T 1) ∧ T 1 ∈ contentPolynomialInvariants ν k := by
  constructor
  · rintro ⟨hE, hX, hC⟩
    have hT := (LinearMap.commute_mulLeft_single_one_and_const_X_iff T).mp ⟨hE, hX⟩
    refine ⟨hT, mem_contentPolynomialInvariants_iff_adjacent.mpr fun r i => ?_⟩
    simpa only [transposition_eq_swap, ← Seq.swap_def] using
      (P.commute_mulLeft_contentPolynomialCrossingComponent_iff _
        (strand_ne_strandSucc r) i).mp (hT ▸ hC r i)
  · rintro ⟨hT, hf⟩
    obtain ⟨hE, hX⟩ := (LinearMap.commute_mulLeft_single_one_and_const_X_iff T).mpr hT
    refine ⟨hE, hX, fun r i => ?_⟩
    rw [hT, P.commute_mulLeft_contentPolynomialCrossingComponent_iff]
    simpa only [transposition_eq_swap, ← Seq.swap_def] using
      mem_contentPolynomialInvariants_iff_adjacent.mp hf r i

/-- The centralizer of fixed-content sequence projections, uniform dots and adjacent coloured
crossing components is the algebra of multiplication by invariant polynomial families. -/
theorem Parameters.centralizer_contentPolynomialOperators :
    Subalgebra.centralizer k
      (Set.range (fun i : Seq ν => LinearMap.mulLeft k
          (Pi.single i (1 : MvPolynomial (Fin ν.degree) k))) ∪
        Set.range (fun a : Fin ν.degree => LinearMap.mulLeft k
          (fun _ : Seq ν => (X a : MvPolynomial (Fin ν.degree) k))) ∪
        Set.range (fun ri : Fin (ν.degree - 1) × Seq ν =>
          contentPolynomialCrossingComponent P.crossingFactor
            (strand_ne_strandSucc ri.1) ri.2)) =
      (contentPolynomialInvariants ν k).map
        (Algebra.lsmul k k (Seq ν → MvPolynomial (Fin ν.degree) k)) := by
  ext T
  rw [Subalgebra.mem_map, Subalgebra.mem_centralizer_iff]
  simp only [Set.forall_mem_union, Set.forall_mem_range, Prod.forall, and_assoc,
    ← commute_iff_eq]
  constructor
  · intro hT
    have hg := (P.commute_contentPolynomialOperators_iff T).mp
      ⟨fun i => (hT.1 i).symm, fun a => (hT.2.1 a).symm, fun r i => (hT.2.2 r i).symm⟩
    exact ⟨T 1, hg.2, (TauCeti.Algebra.lsmul_eq_mulLeft _).trans hg.1.symm⟩
  · rintro ⟨f, hf, rfl⟩
    rw [TauCeti.Algebra.lsmul_eq_mulLeft]
    have hg := (P.commute_contentPolynomialOperators_iff (LinearMap.mulLeft k f)).mpr
      (by simpa only [LinearMap.mulLeft_apply, mul_one] using
        And.intro (Eq.refl (LinearMap.mulLeft k f)) hf)
    exact ⟨fun i => (hg.1 i).symm, fun a => (hg.2.1 a).symm, fun r i => (hg.2.2 r i).symm⟩

end TauCeti.KLR
