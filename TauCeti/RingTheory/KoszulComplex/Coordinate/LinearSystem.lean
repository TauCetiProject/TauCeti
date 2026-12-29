/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Hyperplane
public import TauCeti.RingTheory.KoszulComplex.Coordinate.Homology

/-!
# The smooth Koszul complex of a split system of linear coordinates

Choose directions biorthogonal to the linear equations. Hadamard division along
the chosen directions contracts the Koszul complex in every positive degree.
A smooth function is in the equation ideal precisely when it vanishes on the
common zero set. The ambient real normed space need not be finite-dimensional.

## References

* G. Barnich, F. Brandt and M. Henneaux, *Local BRST cohomology in gauge
  theories*, §5.2, Theorem 5.1, arXiv:hep-th/0002245. The equation and its
  odd generator form one of the two kinds of contractible pairs there.
  Here we implement the contraction for linear equations using
  `ContDiff.sub_eq_hadamardFactor_apply` one coordinate at a time.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth

open ContMDiffMap.Hyperplane CoordinateDivision CoordinateProjection

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  (L : ι → E →L[ℝ] ℝ) (v : ι → E) (hv : ∀ i, L i (v i) = 1)
  (hoff : ∀ i j, j ≠ i → L j (v i) = 0)

local notation "A" => C^∞⟮𝓘(ℝ, E), E; ℝ⟯

/-- The Koszul functional with smooth linear coordinate functions as its entries. -/
def equations : Module.Dual A (ι → A) :=
  Fintype.linearCombination A (fun i ↦ coordinate (L i))

theorem equations_apply (w : ι → A) :
    equations L w = ∑ i, w i * coordinate (L i) := by
  rw [equations, Fintype.linearCombination_apply]
  rfl

@[simp] theorem equations_basis (i : ι) :
    equations L (Pi.basisFun A ι i) = coordinate (L i) := by
  classical
  rw [equations, Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]

/-- The single-coordinate contraction data from smooth division. -/
def division (i : ι) : CoordinateDivision (Pi.basisFun A ι) (equations L) i where
  subst := (restrict (L i) (v i)).toRingHom
  subst_self := by
    rw [equations_basis]
    ext x
    simp [AlgHom.toRingHom_eq_coe, hv]
  subst_of_ne j h := by
    rw [equations_basis]
    ext x
    simp [AlgHom.toRingHom_eq_coe, hoff i j h]
  isRegular := by
    rw [equations_basis]
    apply isRegular_coordinate
    intro he
    have hi := hv i
    simp [he] at hi
  dvd_sub f := by
    rw [equations_basis]
    exact ⟨_, sub_restrict (L i) (v i) f⟩

@[simp] theorem division_subst (i : ι) (f : A) :
    (division L v hv hoff i).subst f = restrict (L i) (v i) f :=
  (rfl)

/-- On a smooth basis coefficient the abstract homotopy is the segment-averaged
directional derivative times the corresponding wedge. -/
theorem homotopy_smul_basis [LinearOrder ι] (i : ι) {n : ℕ} (s : Set.powersetCard ι n) (f : A) :
    (division L v hv hoff i).homotopy n (f • (Pi.basisFun A ι).exteriorPower n s) =
      dividedDifference (L i) (v i) f • ExteriorAlgebra.wedgeLeft (Pi.basisFun A ι i) n
        ((Pi.basisFun A ι).exteriorPower n s) := by
  apply CoordinateDivision.homotopy_smul_basis
  rw [division_subst, equations_basis, sub_restrict]

include hv hoff in
/-- All positive homology groups vanish for a finite split family. -/
theorem exactAt_succ (n : ℕ) : (koszulComplex (equations L)).ExactAt (n + 1) :=
  CoordinateDivision.exactAt_succ (division L v hv hoff) n

local notation "P" => projections (division L v hv hoff)

theorem restrictList_apply_of_zero (l : List ι) (f : A) {x : E} (hx : ∀ i, L i x = 0) :
    restrictList P l f x = f x := by
  induction l generalizing f with
  | nil => rw [restrictList_nil]
  | cons i l ih => rw [restrictList_cons, ih, division_subst, restrict_apply, hx, zero_smul,
      sub_zero]

private theorem exists_restrictList_apply (l : List ι) (x : E) :
    ∃ y, ∀ f : A, restrictList P l f x = f y := by
  induction l with
  | nil => exact ⟨x, fun f ↦ by rw [restrictList_nil]⟩
  | cons i l ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y - L i y • v i, fun f ↦ ?_⟩
    rw [restrictList_cons, hy, division_subst, restrict_apply]

include hv hoff in
/-- Smooth vanishing on the simultaneous kernel is equivalent to membership
in the ideal of equations. -/
theorem mem_range_iff (f : A) :
    f ∈ LinearMap.range (equations L) ↔ ∀ x, (∀ i, L i x = 0) → f x = 0 := by
  let l := (Finset.univ : Finset ι).toList
  have he := range_eq_ker_restrictList P (fun i ↦ (division L v hv hoff i).dvd_sub)
    l (by simp [l])
  rw [he, RingHom.mem_ker]
  constructor
  · intro hf x hx
    rw [← restrictList_apply_of_zero L v hv hoff l f hx]
    rw [hf, ContMDiffMap.coe_zero, Pi.zero_apply]
  · intro hf
    ext x
    obtain ⟨y, hy⟩ := exists_restrictList_apply L v hv hoff l x
    rw [hy]
    apply hf
    intro i
    have h : restrictList P l (coordinate (L i)) = 0 := by
      rw [← RingHom.mem_ker, ← he]
      exact ⟨_, equations_basis L i⟩
    rw [← coordinate_apply, ← hy]
    rw [h, ContMDiffMap.coe_zero, Pi.zero_apply]

end TauCeti.koszulComplex.Smooth
