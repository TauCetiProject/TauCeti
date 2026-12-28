/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.Space
public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.Nullstellensatz
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Equations of the nilpotent locus of a quiver

In linear coordinates on the representation space, the matrix coefficients of the action of a
path are homogeneous polynomials of degree its length. We use a vector at the source and a
covector at the target, so no bases of the individual vertex spaces enter the equations.

For a finite quiver with finite-dimensional vertex spaces, take the paths of length the total
dimension. Their coefficients cut out the nilpotent representations. The radical of the ideal
they generate defines the reduced closed cone used in the construction of Lusztig's sheaves.

## References

* G. Lusztig, *Quivers, perverse sheaves, and quantized enveloping algebras*, §1.
* O. Schiffmann, *Lectures on canonical and crystal bases of Hall algebras*, §1.1.
-/

public section

noncomputable section

namespace TauCeti.RepresentationSpace

open CategoryTheory Module MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {Q : Type*} [Quiver Q] {ι : Type*} [Fintype ι]

section Equations

variable {k : Type*} [CommRing k] {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (B : Basis ι k (RepresentationSpace k V)) {a b c : Q}

/-- The polynomial giving the coefficient of the path action tested against a vector at
the source and a covector at the target, in the coordinates of the basis `B`. -/
def pathPolynomial : ∀ {b : Q}, Quiver.Path a b → V a → Dual k (V b) →ₗ[k] MvPolynomial ι k
  | _, .nil, v => (Algebra.linearMap k _).comp (Module.Dual.eval k (V a) v)
  | _, .cons p e, v => ∑ i, (X i : MvPolynomial ι k) • (pathPolynomial p v).comp (B i _ _ e).dualMap

@[simp]
theorem pathPolynomial_nil (v : V a) (ℓ : Dual k (V a)) :
    pathPolynomial B Quiver.Path.nil v ℓ = C (ℓ v) := (rfl)

theorem pathPolynomial_cons (p : Quiver.Path a b) (e : b ⟶ c) (v : V a) (ℓ : Dual k (V c)) :
    pathPolynomial B (p.cons e) v ℓ =
      ∑ i, X i * pathPolynomial B p v (ℓ.comp (B i b c e)) := by
  rw [pathPolynomial, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, LinearMap.dualMap_apply']

/-- Each arrow contributes one to the degree, including repeated occurrences of an arrow. -/
theorem isHomogeneous_pathPolynomial (p : Quiver.Path a b) (v : V a) (ℓ : Dual k (V b)) :
    (pathPolynomial B p v ℓ).IsHomogeneous p.length := by
  induction p with
  | nil => simpa using isHomogeneous_C ι (ℓ v)
  | cons p e ih =>
    rw [pathPolynomial_cons, Quiver.Path.length_cons, add_comm]
    exact IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X k i).mul (ih _)

private def arrowDual (e : a ⟶ b) (ℓ : Dual k (V b)) :
    RepresentationSpace k V →ₗ[k] Dual k (V a) where
  toFun x := ℓ.comp (x a b e)
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

private theorem sum_arrowDual (e : a ⟶ b) (ℓ : Dual k (V b)) (x : RepresentationSpace k V) :
    ∑ i, B.repr x i • ℓ.comp (B i a b e) = ℓ.comp (x a b e) := by
  simpa only [map_sum, map_smul, arrowDual, LinearMap.coe_mk, AddHom.coe_mk] using
    congrArg (arrowDual e ℓ) (B.sum_repr x)

/-- Specializing the polynomial at a representation gives the corresponding path coefficient. -/
@[simp]
theorem eval_pathPolynomial (x : RepresentationSpace k V) (p : Quiver.Path a b) (v : V a)
    (ℓ : Dual k (V b)) :
    eval (B.repr x) (pathPolynomial B p v ℓ) = ℓ (x.pathMap p v) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [pathPolynomial_cons]
    simp only [map_sum, map_mul, eval_X, ih]
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, pathMap_cons,
      LinearMap.comp_apply] using
      congrArg (fun f ↦ f (x.pathMap p v)) (sum_arrowDual B e ℓ x)

/-- The ideal of the equations imposing zero action along every path of length `n`. -/
def pathIdeal (n : ℕ) : Ideal (MvPolynomial ι k) :=
  Ideal.span {f | ∃ (a b : Q) (p : Quiver.Path a b) (_ : p.length = n)
    (v : V a) (ℓ : Dual k (V b)), f = pathPolynomial B p v ℓ}

/-- The criterion for the path equations to vanish modulo an ideal. -/
theorem pathIdeal_le_iff {n : ℕ} {I : Ideal (MvPolynomial ι k)} :
    pathIdeal B n ≤ I ↔ ∀ (a b : Q) (p : Quiver.Path a b), p.length = n →
      ∀ (v : V a) (ℓ : Dual k (V b)), pathPolynomial B p v ℓ ∈ I := by
  rw [pathIdeal, Ideal.span_le]
  exact ⟨fun h a b p hp v ℓ ↦ h ⟨a, b, p, hp, v, ℓ, rfl⟩, by
    rintro h _ ⟨a, b, p, hp, v, ℓ, rfl⟩
    exact h a b p hp v ℓ⟩

/-- Every coefficient of a path belongs to the ideal in its length. -/
@[simp]
theorem pathPolynomial_mem_pathIdeal (p : Quiver.Path a b) (v : V a) (ℓ : Dual k (V b)) :
    pathPolynomial B p v ℓ ∈ pathIdeal B p.length :=
  (pathIdeal_le_iff B).mp le_rfl a b p rfl v ℓ

theorem isHomogeneous_pathIdeal (n : ℕ) :
    (pathIdeal B n).IsHomogeneous (homogeneousSubmodule ι k) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨a, b, p, _, v, ℓ, rfl⟩
  exact ⟨p.length, isHomogeneous_pathPolynomial B p v ℓ⟩

variable {κ : Type*} [Fintype κ] {W : Q → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  (D : Basis κ k (RepresentationSpace k W)) (φ : ∀ i, V i ≃ₗ[k] W i)

private theorem sum_arrowDual_congr (e : b ⟶ c) (ℓ : Dual k (W c)) (x : RepresentationSpace k V) :
    ∑ j, D.repr (congr φ x) j • (φ b).dualMap (ℓ.comp (D j b c e)) =
      ((φ c).dualMap ℓ).comp (x b c e) := by
  simp_rw [← map_smul]
  rw [← map_sum, sum_arrowDual]
  ext
  simp

variable [DecidableEq ι]

/-- Pullback along a vertex isomorphism acts on a path coefficient at the two endpoints.
This is an identity of polynomials over the base ring. -/
theorem aeval_pathPolynomial_congr (p : Quiver.Path a b) (v : V a) (ℓ : Dual k (W b)) :
    aeval ((congr φ).toLinearMap.toMvPolynomial B D) (pathPolynomial D p (φ a v) ℓ) =
      pathPolynomial B p v ((φ b).dualMap ℓ) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [pathPolynomial_cons, pathPolynomial_cons]
    simp only [map_sum, map_mul, aeval_X, ih, LinearMap.toMvPolynomial,
      Matrix.toMvPolynomial_eq_sum_smul_X, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sum_arrowDual_congr D φ e ℓ (B i), map_sum, Finset.mul_sum]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm]

private theorem pathIdeal_le_comap_congr (n : ℕ) :
    pathIdeal D n ≤ (pathIdeal B n).comap
      (aeval (R := k) ((congr φ).toLinearMap.toMvPolynomial B D)) := by
  rw [pathIdeal_le_iff]
  intro a b p hp w ℓ
  obtain ⟨v, rfl⟩ := (φ a).surjective w
  rw [Ideal.mem_comap, AlgHom.coe_toRingHom, aeval_pathPolynomial_congr, ← hp]
  exact pathPolynomial_mem_pathIdeal B _ _ _

/-- Transport of vertex spaces identifies the ideals of path equations in any two bases.
Taking the same vertex spaces and basis gives invariance under the base change group. -/
theorem comap_pathIdeal_congr (n : ℕ) :
    (pathIdeal B n).comap (aeval (R := k) ((congr φ).toLinearMap.toMvPolynomial B D)) =
      pathIdeal D n := by
  classical
  refine le_antisymm ?_ (pathIdeal_le_comap_congr B D φ n)
  let ψ := fun i ↦ (φ i).symm
  let f := aeval (R := k) ((congr φ).toLinearMap.toMvPolynomial B D)
  let g := aeval (R := k) ((congr ψ).toLinearMap.toMvPolynomial D B)
  have h : g.comp f = AlgHom.id k _ := by
    ext i
    simp only [g, f, AlgHom.comp_apply, aeval_X, AlgHom.id_apply,
      ← LinearMap.toMvPolynomial_comp D B D]
    have hcomp : (congr φ).toLinearMap ∘ₗ (congr ψ).toLinearMap = LinearMap.id := by
      rw [← congr_symm]
      exact LinearEquiv.comp_symm _
    rw [hcomp, LinearMap.toMvPolynomial_id]
  refine (Ideal.comap_le_map_of_inverse f.toRingHom g.toRingHom _ ?_).trans
    (Ideal.map_le_iff_le_comap.mpr (pathIdeal_le_comap_congr D B ψ n))
  exact fun p ↦ DFunLike.congr_fun h p

end Equations

section Field

variable {k : Type*} [Field k] {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (B : Basis ι k (RepresentationSpace k V))

-- Give the two membership criteria priority over the generic MvPolynomial.mem_zeroLocus_iff.
/-- The zero set of the path ideal consists exactly of representations on which all paths
of the given length act by zero. -/
@[simp high]
theorem mem_zeroLocus_pathIdeal_iff {x : RepresentationSpace k V} {n : ℕ} :
    ⇑(B.repr x) ∈ zeroLocus k (pathIdeal B n) ↔
      ∀ (a b : Q) (p : Quiver.Path a b), p.length = n → x.pathMap p = 0 := by
  rw [← Set.singleton_subset_iff, le_zeroLocus_iff_le_vanishingIdeal, pathIdeal_le_iff]
  simp only [mem_vanishingIdeal_singleton_iff, aeval_eq_eval, eval_pathPolynomial,
    Module.forall_dual_apply_eq_zero_iff, LinearMap.ext_iff, LinearMap.zero_apply]

variable [Fintype Q]

/-- The defining ideal of the reduced nilpotent cone, obtained by taking the radical of
the path equations at the sum of the vertex finranks. It describes nilpotence when the
vertex spaces are finite-dimensional. -/
def nilpotentIdeal : Ideal (MvPolynomial ι k) :=
  (pathIdeal B (∑ i, finrank k (V i))).radical

theorem nilpotentIdeal_eq_radical :
    nilpotentIdeal B = (pathIdeal B (∑ i, finrank k (V i))).radical := (rfl)

theorem isHomogeneous_nilpotentIdeal :
    (nilpotentIdeal B).IsHomogeneous (homogeneousSubmodule ι k) :=
  (isHomogeneous_pathIdeal B _).radical

theorem isRadical_nilpotentIdeal : (nilpotentIdeal B).IsRadical :=
  Ideal.radical_isRadical _

instance : IsReduced (MvPolynomial ι k ⧸ nilpotentIdeal B) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_nilpotentIdeal B)

/-- The reduced equations are preserved by changes of vertex spaces, in particular by
every element of the product of general linear groups acting on the representation space. -/
theorem comap_nilpotentIdeal_congr [DecidableEq ι] {κ : Type*} [Fintype κ] {W : Q → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] (D : Basis κ k (RepresentationSpace k W))
    (φ : ∀ i, V i ≃ₗ[k] W i) :
    (nilpotentIdeal B).comap (aeval (R := k) ((congr φ).toLinearMap.toMvPolynomial B D)) =
      nilpotentIdeal D := by
  simp only [nilpotentIdeal_eq_radical, Ideal.comap_radical, comap_pathIdeal_congr,
    fun i ↦ (φ i).finrank_eq]

variable [∀ i, FiniteDimensional k (V i)]

/-- A point satisfies the reduced equations precisely when the representation is nilpotent. -/
@[simp high]
theorem mem_zeroLocus_nilpotentIdeal_iff {x : RepresentationSpace k V} :
    ⇑(B.repr x) ∈ zeroLocus k (nilpotentIdeal B) ↔ x ∈ nilpotentLocus k V := by
  rw [nilpotentIdeal_eq_radical, zeroLocus_radical, mem_zeroLocus_pathIdeal_iff,
    mem_nilpotentLocus_iff_forall_length_eq]

omit [Fintype Q] [Fintype ι] in
/-- In any linear coordinates the nilpotent locus is Zariski closed. -/
theorem isAlgebraicSet_nilpotentLocus [Finite Q] [Finite ι] :
    IsAlgebraicSet B.equivFun (nilpotentLocus k V) := by
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite ι
  refine isAlgebraicSet_iff_exists.mpr ⟨nilpotentIdeal B, ?_⟩
  ext x
  rw [← mem_zeroLocus_nilpotentIdeal_iff B]
  simp only [mem_zeroLocus_iff, aeval_eq_eval, Set.mem_preimage, mem_affineZeroLocus,
    Basis.equivFun_apply, Subtype.forall, SetLike.mem_coe]

/-- The reduced nilpotent cone has exactly the nilpotent representations as rational points. -/
theorem zeroLocus_nilpotentIdeal :
    zeroLocus k (nilpotentIdeal B) = B.equivFun '' nilpotentLocus k V := by
  ext x
  obtain ⟨y, rfl⟩ := B.equivFun.surjective x
  rw [Basis.equivFun_apply, mem_zeroLocus_nilpotentIdeal_iff]
  simp [Set.mem_image]

/-- Over an algebraically closed field the reduced equations give the full vanishing ideal. -/
theorem coordVanishingIdeal_nilpotentLocus [IsAlgClosed k] :
    coordVanishingIdeal B.equivFun (nilpotentLocus k V) = nilpotentIdeal B := by
  rw [coordVanishingIdeal_eq_mvPolynomial_vanishingIdeal_image, ← zeroLocus_nilpotentIdeal,
    vanishingIdeal_zeroLocus_eq_radical, (isRadical_nilpotentIdeal B).radical]

end Field

end TauCeti.RepresentationSpace
