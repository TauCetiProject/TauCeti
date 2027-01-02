/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Coordinates

/-!
# Coordinates modulo the square of the arrow ideal

For a quiver with finitely many vertices, the surviving paths are stationary
paths and arrows. In the basis `TauCeti.arrowIdealQuotientBasis`, the right
ideal at a vertex is spanned by the surviving paths ending there. Multiplication
uses the convention that the later arrow occurs on the left.

For path bases of bound quivers see Assem, Simson and Skowroński, *Elements
of the Representation Theory of Associative Algebras I*, Chapter II.
Adapted from the unpublished drafts `BoundThreeVertexCoordinates`,
`BoundThreeVertexCorners` and `BoundThreeVertexProjectives` by the Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation.Two

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q]

/-- The stationary path indexing a vertex coefficient. -/
abbrev vertexIndex (i : Q) : ShortPath Q 2 := shortPathTwoEquiv (.inl i)

/-- The path indexing the coefficient of an arrow. -/
abbrev arrowIndex {i j : Q} (a : i ⟶ j) : ShortPath Q 2 :=
  shortPathTwoEquiv (.inr ⟨i, j, a⟩)

variable [Finite Q]

local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k Q 2)

-- Give both basis-vector formulas priority over `arrowIdealQuotientBasis_repr_mk`.
/-- The stationary path at a vertex gives the corresponding basis vector. -/
@[simp high] theorem repr_vertexClass (i : Q) :
    C (vertexClass k 2 i) = Finsupp.single (vertexIndex i) 1 := by
  have h : arrowIdealQuotientBasis k Q 2 (vertexIndex i) = vertexClass k 2 i := by
    rw [arrowIdealQuotientBasis_apply, vertexIndex, coe_shortPathTwoEquiv_inl,
      vertexClass, vertexIdempotent_eq_ofPath]
  rw [← h, Module.Basis.repr_self]

/-- Each arrow gives its own basis vector. -/
@[simp high] theorem repr_arrowClass {i j : Q} (a : i ⟶ j) :
    C (arrowClass k 2 a) = Finsupp.single (arrowIndex a) 1 := by
  have h : arrowIdealQuotientBasis k Q 2 (arrowIndex a) = arrowClass k 2 a := by
    rw [arrowIdealQuotientBasis_apply, arrowIndex, coe_shortPathTwoEquiv_inr,
      arrowClass, ofArrow_eq_ofPath]
  rw [← h, Module.Basis.repr_self]

/-- At a vertex without incoming arrows, left multiplication keeps just its vertex term. -/
theorem vertexClass_mul_of_isEmpty (i : Q) [IsEmpty ((s : Q) × (s ⟶ i))]
    (z : algebra k Q 2) :
    vertexClass k 2 i * z = C z (vertexIndex i) • vertexClass k 2 i := by
  classical
  apply (C).injective
  ext p
  rw [repr_vertexClass_mul, map_smul, repr_vertexClass]
  obtain ⟨p, rfl⟩ := shortPathTwoEquiv.surjective p
  rcases p with s | ⟨s, t, e⟩
  · rw [coe_shortPathTwoEquiv_inl]
    by_cases h : s = i <;> simp [vertexIndex, h]
  · have h : t ≠ i := by
      intro ht
      subst t
      exact isEmptyElim (α := (s : Q) × (s ⟶ i)) ⟨s, e⟩
    rw [coe_shortPathTwoEquiv_inr, ite_eq_right h]
    simp [vertexIndex]

/-- At a vertex with one incoming arrow, left multiplication keeps its vertex and arrow terms. -/
theorem vertexClass_mul_of_subsingleton {i j : Q} (a : i ⟶ j)
    [Subsingleton ((s : Q) × (s ⟶ j))] (z : algebra k Q 2) :
    vertexClass k 2 j * z =
      C z (vertexIndex j) • vertexClass k 2 j + C z (arrowIndex a) • arrowClass k 2 a := by
  classical
  apply (C).injective
  ext p
  simp only [repr_vertexClass_mul, map_add, map_smul, repr_vertexClass, repr_arrowClass]
  obtain ⟨p, rfl⟩ := shortPathTwoEquiv.surjective p
  rcases p with s | ⟨s, t, e⟩
  · rw [coe_shortPathTwoEquiv_inl]
    by_cases h : s = j <;> simp [vertexIndex, arrowIndex, h]
  · rw [coe_shortPathTwoEquiv_inr]
    by_cases h : t = j
    · subst t
      have he : shortPathTwoEquiv (.inr ⟨s, j, e⟩) = arrowIndex a :=
        congrArg (fun b : (r : Q) × (r ⟶ j) => arrowIndex b.2)
          (Subsingleton.elim ⟨s, e⟩ ⟨i, a⟩)
      rw [ite_eq_left (Eq.refl j), he]
      simp [vertexIndex, arrowIndex]
    · have hne : shortPathTwoEquiv (.inr ⟨s, t, e⟩) ≠ arrowIndex a := by
        intro he
        exact h (congrArg (fun b : Σ r u : Q, r ⟶ u => b.2.1)
          (Sum.inr.inj (shortPathTwoEquiv.injective he)))
      rw [ite_eq_right h]
      simp [vertexIndex, Finsupp.single_eq_of_ne hne]

/-- All products of two arrow classes vanish in the square-zero quotient. -/
@[simp] theorem arrowClass_mul_arrowClass {i j s t : Q} (b : s ⟶ t) (a : i ⟶ j) :
    arrowClass k 2 b * arrowClass k 2 a = 0 := by
  unfold arrowClass
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_succ, Submodule.pow_one]
  exact Submodule.mul_mem_mul (ofArrow_mem_arrowIdeal b) (ofArrow_mem_arrowIdeal a)

/-- The arrow coordinates detect scalar annihilators even over rings with zero divisors. -/
@[simp] theorem smul_arrowClass_eq_zero_iff {i j : Q} (arr : i ⟶ j) (c : k) :
    c • arrowClass k 2 arr = 0 ↔ c = 0 := by
  constructor
  · intro hc
    have hC := congrArg (fun z => C z (arrowIndex arr)) hc
    simpa only [map_smul, smul_apply, repr_arrowClass, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, map_zero, zero_apply] using hC
  · rintro rfl
    exact zero_smul _ _

/-- Every arrow survives in the square-zero quotient over a nontrivial ring. -/
@[simp] theorem arrowClass_ne_zero [Nontrivial k] {i j : Q} (arr : i ⟶ j) :
    arrowClass k 2 arr ≠ 0 := by
  intro h
  exact one_ne_zero ((smul_arrowClass_eq_zero_iff k arr 1).mp ((one_smul _ _).trans h))

private theorem apply_eq_vertexCoeff_smul (j : Q) (f : algebra k Q 2 →ₗ[k] algebra k Q 2)
    (hv : ∀ i, i ≠ j → f (vertexClass k 2 i) = 0)
    (ha : ∀ {i l : Q} (a : i ⟶ l), f (arrowClass k 2 a) = 0) (z : algebra k Q 2) :
    f z = C z (vertexIndex j) • f (vertexClass k 2 j) := by
  classical
  let B := arrowIdealQuotientBasis k Q 2
  have he : f = (B.coord (vertexIndex j)).smulRight (f (vertexClass k 2 j)) := by
    apply B.ext
    intro p
    rw [LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    obtain ⟨p, rfl⟩ := shortPathTwoEquiv.surjective p
    rcases p with i | ⟨i, l, a⟩
    · have h : B (shortPathTwoEquiv (.inl i)) = vertexClass k 2 i :=
        (C).injective ((Module.Basis.repr_self _ _).trans (repr_vertexClass k i).symm)
      rw [h]
      by_cases hi : i = j
      · subst i
        simp [vertexIndex]
      · simp [vertexIndex, hi, hv i hi]
    · have h : B (shortPathTwoEquiv (.inr ⟨i, l, a⟩)) = arrowClass k 2 a :=
        (C).injective ((Module.Basis.repr_self _ _).trans (repr_arrowClass k a).symm)
      rw [h, ha]
      simp [vertexIndex]
  simpa only [LinearMap.smulRight_apply, Module.Basis.coord_apply] using LinearMap.congr_fun he z

/-- Left multiplication by an arrow reads the coefficient of its source vertex. -/
theorem arrowClass_mul {j l : Q} (b : j ⟶ l) (z : algebra k Q 2) :
    arrowClass k 2 b * z = C z (vertexIndex j) • arrowClass k 2 b := by
  simpa only [LinearMap.mulLeft_apply, arrowClass_mul_vertexClass] using
    apply_eq_vertexCoeff_smul k j (LinearMap.mulLeft k (arrowClass k 2 b))
      (fun _ hi => arrowClass_mul_vertexClass_of_ne k 2 b hi)
      (fun a => arrowClass_mul_arrowClass k b a) z

/-- Right multiplication by an arrow reads the coefficient of its target vertex. -/
theorem mul_arrowClass {i j : Q} (z : algebra k Q 2) (a : i ⟶ j) :
    z * arrowClass k 2 a = C z (vertexIndex j) • arrowClass k 2 a := by
  simpa only [LinearMap.mulRight_apply, vertexClass_mul_arrowClass] using
    apply_eq_vertexCoeff_smul k j (LinearMap.mulRight k (arrowClass k 2 a))
      (fun _ hi => vertexClass_mul_arrowClass_of_ne k 2 a hi)
      (fun b => arrowClass_mul_arrowClass k b a) z

/-- An element fixing an outgoing arrow on the right fixes every incoming arrow on the left. -/
theorem mul_arrowClass_eq_self_of_arrowClass_mul_eq_self {i j l : Q} (a : i ⟶ j) (b : j ⟶ l)
    (z : algebra k Q 2) (h : arrowClass k 2 b * z = arrowClass k 2 b) :
    z * arrowClass k 2 a = arrowClass k 2 a := by
  rw [arrowClass_mul] at h
  have hc : C z (vertexIndex j) = 1 := by
    rw [← sub_eq_zero, ← smul_arrowClass_eq_zero_iff k b, sub_smul, one_smul, h, sub_self]
  rw [mul_arrowClass, hc, one_smul]

end TauCeti.PathAlgebra.Truncation.Two
