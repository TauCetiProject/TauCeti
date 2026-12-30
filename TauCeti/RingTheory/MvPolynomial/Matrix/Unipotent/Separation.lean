/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Matrix.Unipotent.Character
public import TauCeti.RingTheory.MvPolynomial.Matrix.SeparatingDeterminant
public import TauCeti.RingTheory.MvPolynomial.Noetherian
public import TauCeti.RingTheory.MvPolynomial.Evaluation.BoundedDegree
import TauCeti.LinearAlgebra.Dual.Interpolation
import TauCeti.RepresentationTheory.FunLeft
import TauCeti.RepresentationTheory.Invariants

/-!
# Polynomial separation for an algebraic unipotent subgroup

A polynomial whose right translates are scalar multiples of itself is
invariant under the subgroup because its character is trivial. Translate
the polynomial on the left to distinguish two different cosets. A finite
family of invariant polynomials suffices for all pairs of points.
Interpolation at finitely many points gives tests that recover every invariant
polynomial function of degree at most `d`. The interpolation formula also holds
after right translation by an element of the normalizer.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open TauCeti MvPolynomial Set

namespace TauCeti

variable {G ι K : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* Matrix.GeneralLinearGroup ι K} {U : Subgroup G}
  (hU : IsAlgebraicSet (matrixCoordinates ρ) (U : Set G))
  (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))

include hU hn

/-- Separate a point from an algebraic unipotent subgroup. The polynomial
equals one at the identity, vanishes at the point and is invariant under
right multiplication by the subgroup. -/
theorem exists_separating_invariant_polynomial {g : G} (hg : g ∉ U) :
    ∃ p : MvPolynomial (ι × ι) K,
      eval (matrixCoordinates ρ 1) p = 1 ∧ eval (matrixCoordinates ρ g) p = 0 ∧
      ∀ x : G, ∀ u ∈ U, eval (matrixCoordinates ρ (x * u)) p = eval (matrixCoordinates ρ x) p := by
  obtain ⟨p, h1, hg', hp⟩ := exists_separating_semiInvariant hU hg
  refine ⟨p, h1, hg', fun x u hu ↦ ?_⟩
  rw [hp _ _ hu, eval_eq_one_of_unipotent_character hn h1 (fun z _ ↦ hp z) hu, mul_one]

/-- Separate two cosets by a polynomial invariant under right translation
by the subgroup. -/
theorem exists_separating_invariant_polynomial_of_inv_mul_notMem
    {x y : G} (hxy : x⁻¹ * y ∉ U) :
    ∃ p : MvPolynomial (ι × ι) K,
      eval (matrixCoordinates ρ x) p = 1 ∧ eval (matrixCoordinates ρ y) p = 0 ∧
      ∀ z : G, ∀ u ∈ U, eval (matrixCoordinates ρ (z * u)) p = eval (matrixCoordinates ρ z) p := by
  obtain ⟨p, h1, h0, hp⟩ := exists_separating_invariant_polynomial hU hn hxy
  obtain ⟨q, -, hq⟩ := mem_polynomialsDegLEVia_iff.mp
    (translate_mem_polynomialsDegLEVia (p.eval_mem_polynomialsDegLEVia (matrixCoordinates ρ)) x⁻¹ 1)
  simp only [mul_one] at hq
  exact ⟨q, by rw [hq, inv_mul_cancel, h1], by rw [hq, h0],
    fun z u hu ↦ by rw [hq, hq, ← mul_assoc, hp _ _ hu]⟩

/-- A finite family of invariant polynomials distinguishes all cosets
of the algebraic unipotent subgroup. -/
theorem exists_finite_separating_invariant_polynomials :
    ∃ s : Finset (MvPolynomial (ι × ι) K),
      (∀ p ∈ s, ∀ x : G, ∀ u ∈ U, eval (matrixCoordinates ρ (x * u)) p =
        eval (matrixCoordinates ρ x) p) ∧
      ∀ x y : G, (∀ p ∈ s, eval (matrixCoordinates ρ x) p =
        eval (matrixCoordinates ρ y) p) ↔ x⁻¹ * y ∈ U := by
  classical
  let A := {p : MvPolynomial (ι × ι) K | ∀ x : G, ∀ u ∈ U,
    eval (matrixCoordinates ρ (x * u)) p = eval (matrixCoordinates ρ x) p}
  obtain ⟨s, hs⟩ := TauCeti.MvPolynomial.exists_finite_separating_subfamily (Subtype.val : A → _)
  refine ⟨s.image Subtype.val, ?_, fun x y ↦ ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  constructor
  · intro he
    have he' := (hs (matrixCoordinates ρ x) (matrixCoordinates ρ y)).mp
      (fun q hq ↦ he _ (Finset.mem_image_of_mem Subtype.val hq))
    by_contra hxy
    obtain ⟨q, hx, hy, hq⟩ :=
      exists_separating_invariant_polynomial_of_inv_mul_notMem hU hn hxy
    exact one_ne_zero (hx.symm.trans ((he' ⟨q, hq⟩).trans hy))
  · intro hxy p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    simpa only [mul_inv_cancel_left] using (q.property x _ hxy).symm

end TauCeti

open Matrix

namespace TauCeti

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] {U : Subgroup G}

section

variable {K : Type*} [Field K] {ρ : G →* GeneralLinearGroup ι K} {d : ℕ}

/-- A family of polynomial tests on cosets of U with k interpolation points.
The number d bounds the degrees for which interpolation is required. -/
@[ext] structure InvariantTests (ρ : G →* GeneralLinearGroup ι K) (U : Subgroup G) (d k : ℕ) where
  /-- Interpolation points. -/
  x : Fin k → G
  /-- Functions dual to the point evaluations. -/
  b : Fin k → G → K
  /-- One interpolation point is the identity. -/
  one_mem_range : 1 ∈ range x
  /-- The matrix of test values at the interpolation points is the identity. -/
  b_apply_x : ∀ i j, b j (x i) = if i = j then 1 else 0
  /-- Each test function is polynomial in the matrix entries. -/
  exists_eval_eq : ∀ j, ∃ p : MvPolynomial (ι × ι) K, ∀ g, b j g = eval (matrixCoordinates ρ g) p
  /-- Each test function is constant on each coset of U. -/
  b_mul_of_mem : ∀ j g, ∀ u ∈ U, b j (g * u) = b j g
  /-- The test functions distinguish the cosets gU. -/
  inv_mul_mem_of_forall_b_eq : ∀ g h, (∀ j, b j g = b j h) → g⁻¹ * h ∈ U
  /-- The tests recover each invariant polynomial function of degree at most d. -/
  eq_sum_b_mul : ∀ {f}, f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d →
    (∀ g, ∀ u ∈ U, f (g * u) = f g) → ∀ z, f z = ∑ i, b i z * f (x i)
  /-- The interpolation formula holds after right translation by a normalizer element. -/
  b_mul_normalizer_eq_sum : ∀ j, ∀ h ∈ Subgroup.normalizer (U : Set G), ∀ z,
    b j (z * h) = ∑ i, b i z * b j (x i * h)

attribute [simp] InvariantTests.b_apply_x InvariantTests.b_mul_of_mem

/-- Equality of all tests is equivalent to membership in the same coset. -/
theorem InvariantTests.forall_eq_iff {k : ℕ} (T : InvariantTests ρ U d k) (g h : G) :
    (∀ j, T.b j g = T.b j h) ↔ g⁻¹ * h ∈ U := by
  refine ⟨T.inv_mul_mem_of_forall_b_eq g h, fun hg j ↦ ?_⟩
  simpa only [mul_inv_cancel_left] using (T.b_mul_of_mem j g _ hg).symm

/-- For an algebraic subgroup with unipotent image, a finite family of invariant
tests separates its cosets and recovers all invariant polynomial functions up
to degree `d`. Interpolation commutes with right translation by the normalizer. -/
theorem exists_invariantTests (hU : IsAlgebraicSet (matrixCoordinates ρ) (U : Set G))
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) (d : ℕ) :
    ∃ k : ℕ, Nonempty (InvariantTests ρ U d k) := by
  classical
  obtain ⟨s, hi, hs⟩ := exists_finite_separating_invariant_polynomials hU hn
  let D := fun p : MvPolynomial (ι × ι) K ↦ p.totalDegree
  have hD (p : MvPolynomial (ι × ι) K) := p.eval_mem_polynomialsDegLEVia (matrixCoordinates ρ)
  let e := max d (s.sup D)
  let π := Representation.rightRegular K G K
  have hright (u : G) (f : G → K) : π u f = fun g ↦ f (g * u) :=
    funext (Representation.rightRegular_apply (k := K) u f)
  have hinv (f : G → K) : f ∈ Representation.invariants (π.comp U.subtype) ↔
      ∀ g, ∀ u ∈ U, f (g * u) = f g := by
    simp only [Representation.mem_invariants, MonoidHom.comp_apply, Subgroup.subtype_apply,
      hright, funext_iff]
    rw [forall_comm]
    simp only [Subtype.forall]
  let V := polynomialsDegLEVia (matrixCoordinates ρ) e ⊓
    Representation.invariants (π.comp U.subtype)
  have hle : V ≤ polynomialsDegLEVia (matrixCoordinates ρ) e := inf_le_left
  have : Module.Finite K V := Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective _)
  have h1 : (fun _ ↦ (1 : K)) ∈ V :=
    ⟨const_mem_polynomialsDegLEVia 1, (hinv _).mpr fun _ _ _ ↦ rfl⟩
  obtain ⟨k, x, b, hx, hb, he⟩ :=
    V.exists_interpolation_at (y := 1) ⟨⟨_, h1⟩, one_ne_zero⟩
  refine ⟨k, ⟨x, fun j ↦ (b j).val, hx, hb, ?_, fun j ↦ (hinv _).mp (b j).property.2,
    ?_, ?_, ?_⟩⟩
  · intro j
    obtain ⟨p, -, hp⟩ := mem_polynomialsDegLEVia_iff.mp (b j).property.1
    exact ⟨p, fun g ↦ (hp g).symm⟩
  · intro g h hgh
    apply (hs g h).mp
    intro p hp
    have hmem : (fun x ↦ eval (matrixCoordinates ρ x) p) ∈ V :=
      ⟨polynomialsDegLEVia_mono (matrixCoordinates ρ)
        ((Finset.le_sup (f := D) hp).trans (le_max_right _ _)) (hD p), (hinv _).mpr (hi p hp)⟩
    exact (he ⟨_, hmem⟩ g).trans ((Finset.sum_congr rfl fun i _ ↦
      congrArg (· * _) (hgh i)).trans (he ⟨_, hmem⟩ h).symm)
  · intro f hf hfi
    exact he ⟨f, polynomialsDegLEVia_mono _ (le_max_left _ _) hf, (hinv f).mpr hfi⟩
  · intro j h hh
    have hf : (fun g ↦ (b j).val (g * h)) ∈ V := by
      refine ⟨rightTranslate_mem_polynomialsDegLEVia (b j).property.1 h, ?_⟩
      rw [← hright h (b j).val]
      exact Representation.apply_mem_invariants_of_mem_normalizer hh (b j).property.2
    exact he ⟨_, hf⟩

end

end TauCeti
