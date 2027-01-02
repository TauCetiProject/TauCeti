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

local notation "vertexIndex₂" => vertexIndex (Nat.zero_lt_succ 1)
local notation "arrowIndex₂" => arrowIndex (Nat.lt_succ_self 1)

/-- At cutoff two the vertex indices form the first summand of the path decomposition. -/
theorem vertexIndex_eq_shortPathTwoEquiv (i : Q) :
    vertexIndex₂ i = shortPathTwoEquiv (.inl i) :=
  Subtype.ext (coe_shortPathTwoEquiv_inl i).symm

/-- At cutoff two the arrow indices form the second summand of the path decomposition. -/
theorem _root_.Quiver.Hom.arrowIndex_eq_shortPathTwoEquiv {i j : Q} (a : i ⟶ j) :
    arrowIndex₂ a = shortPathTwoEquiv (.inr ⟨i, j, a⟩) :=
  Subtype.ext (coe_shortPathTwoEquiv_inr ⟨i, j, a⟩).symm

variable [Finite Q]

local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k Q 2)

/-- At a vertex with one incoming arrow, left multiplication keeps its vertex and arrow terms. -/
theorem vertexClass_mul_of_subsingleton {i j : Q} (a : i ⟶ j)
    [Subsingleton ((s : Q) × (s ⟶ j))] (z : algebra k Q 2) :
    vertexClass k 2 j * z =
      C z (vertexIndex₂ j) • vertexClass k 2 j + C z (arrowIndex₂ a) • arrowClass k 2 a := by
  classical
  apply (C).injective
  ext p
  simp only [repr_vertexClass_mul, map_add, map_smul,
    repr_vertexClass k 2 (Nat.zero_lt_succ 1), repr_arrowClass k 2 (Nat.lt_succ_self 1),
    vertexIndex_eq_shortPathTwoEquiv, a.arrowIndex_eq_shortPathTwoEquiv]
  obtain ⟨p, rfl⟩ := shortPathTwoEquiv.surjective p
  rcases p with s | ⟨s, t, e⟩
  · rw [coe_shortPathTwoEquiv_inl]
    by_cases h : s = j <;> simp [h]
  · rw [coe_shortPathTwoEquiv_inr]
    by_cases h : t = j
    · subst t
      have he : shortPathTwoEquiv (.inr ⟨s, j, e⟩) = shortPathTwoEquiv (.inr ⟨i, j, a⟩) :=
        congrArg (fun b : (r : Q) × (r ⟶ j) => shortPathTwoEquiv (.inr ⟨b.1, j, b.2⟩))
          (Subsingleton.elim ⟨s, e⟩ ⟨i, a⟩)
      rw [ite_eq_left (Eq.refl j), he]
      simp
    · have hne : shortPathTwoEquiv (.inr ⟨s, t, e⟩) ≠
          shortPathTwoEquiv (.inr ⟨i, j, a⟩) := by
        intro he
        exact h (congrArg (fun b : Σ r u : Q, r ⟶ u => b.2.1)
          (Sum.inr.inj (shortPathTwoEquiv.injective he)))
      rw [ite_eq_right h]
      simp [Finsupp.single_eq_of_ne hne]

/-- Products of two arrow classes vanish modulo the square of the arrow ideal. -/
@[simp] theorem arrowClass_mul_arrowClass {i j s t : Q} (b : s ⟶ t) (a : i ⟶ j) :
    arrowClass k 2 b * arrowClass k 2 a = 0 := by
  unfold arrowClass
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_succ, Submodule.pow_one]
  exact Submodule.mul_mem_mul (ofArrow_mem_arrowIdeal b) (ofArrow_mem_arrowIdeal a)

private theorem apply_eq_vertexCoeff_smul (j : Q) (f : algebra k Q 2 →ₗ[k] algebra k Q 2)
    (hv : ∀ i, i ≠ j → f (vertexClass k 2 i) = 0)
    (ha : ∀ {i l : Q} (a : i ⟶ l), f (arrowClass k 2 a) = 0) (z : algebra k Q 2) :
    f z = C z (vertexIndex₂ j) • f (vertexClass k 2 j) := by
  classical
  have he : f = ((arrowIdealQuotientBasis k Q 2).coord (vertexIndex₂ j)).smulRight
      (f (vertexClass k 2 j)) := by
    apply (arrowIdealQuotientBasis k Q 2).ext
    intro p
    rw [LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    obtain ⟨p, rfl⟩ := shortPathTwoEquiv.surjective p
    rcases p with i | ⟨i, l, a⟩
    · rw [← vertexIndex_eq_shortPathTwoEquiv,
        arrowIdealQuotientBasis_vertexIndex k 2 (Nat.zero_lt_succ 1)]
      by_cases hi : i = j
      · subst i
        simp
      · simp [vertexIndex_eq_shortPathTwoEquiv, hi, hv i hi]
    · rw [← a.arrowIndex_eq_shortPathTwoEquiv,
        arrowIdealQuotientBasis_arrowIndex k 2 (Nat.lt_succ_self 1), ha]
      simp [vertexIndex_eq_shortPathTwoEquiv, a.arrowIndex_eq_shortPathTwoEquiv]
  simpa only [LinearMap.smulRight_apply, Module.Basis.coord_apply] using LinearMap.congr_fun he z

/-- Left multiplication by an arrow reads the coefficient of its source vertex. -/
theorem arrowClass_mul {j l : Q} (b : j ⟶ l) (z : algebra k Q 2) :
    arrowClass k 2 b * z = C z (vertexIndex₂ j) • arrowClass k 2 b := by
  simpa only [LinearMap.mulLeft_apply, arrowClass_mul_vertexClass] using
    apply_eq_vertexCoeff_smul k j (LinearMap.mulLeft k (arrowClass k 2 b))
      (fun _ hi => arrowClass_mul_vertexClass_of_ne k 2 b hi)
      (fun a => arrowClass_mul_arrowClass k b a) z

/-- Right multiplication by an arrow reads the coefficient of its target vertex. -/
theorem mul_arrowClass {i j : Q} (z : algebra k Q 2) (a : i ⟶ j) :
    z * arrowClass k 2 a = C z (vertexIndex₂ j) • arrowClass k 2 a := by
  simpa only [LinearMap.mulRight_apply, vertexClass_mul_arrowClass] using
    apply_eq_vertexCoeff_smul k j (LinearMap.mulRight k (arrowClass k 2 a))
      (fun _ hi => vertexClass_mul_arrowClass_of_ne k 2 a hi)
      (fun b => arrowClass_mul_arrowClass k b a) z

/-- An element fixing an outgoing arrow on the right fixes every incoming arrow on the left. -/
theorem mul_arrowClass_eq_self_of_arrowClass_mul_eq_self {i j l : Q} (a : i ⟶ j) (b : j ⟶ l)
    (z : algebra k Q 2) (h : arrowClass k 2 b * z = arrowClass k 2 b) :
    z * arrowClass k 2 a = arrowClass k 2 a := by
  rw [arrowClass_mul] at h
  have hc : C z (vertexIndex₂ j) = 1 := by
    rw [← sub_eq_zero, ← smul_arrowClass_eq_zero_iff k 2 (Nat.lt_succ_self 1) b,
      sub_smul, one_smul, h, sub_self]
  rw [mul_arrowClass, hc, one_smul]

end TauCeti.PathAlgebra.Truncation.Two
