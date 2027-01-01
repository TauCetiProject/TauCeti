/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Representation.IntertwiningMap` occurs in the statements below, and this module supplies
-- `Representation` itself together with `Representation.tprod`.
public import Mathlib.RepresentationTheory.Intertwining
-- `TensorProduct.dualDistrib` occurs in the statement about tensor products.
public import Mathlib.LinearAlgebra.Dual.Lemmas
-- `LinearMap.toMatrix` and `Module.Basis.tensorProduct` occur in the statements below, and
-- `TensorProduct.toMatrix_map` is what computes the entries of a tensor product.
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
-- `Basis.piTensorProduct`, the basis of pure tensors the tensor-power entries are read
-- against.
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
-- `Representation.IntertwiningMap.dualMap` occurs in the statements below.
public import TauCeti.RepresentationTheory.Intertwining
-- `Representation.tensorPower` occurs in the statements below.
public import TauCeti.RepresentationTheory.Tensor.Power
-- `PiTensorProduct.toMatrix_map` computes the entries of a tensor power.
import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import TauCeti.RepresentationTheory.Irreducible

/-!
# Matrix coefficients of a representation

The **matrix coefficient** of a representation `ρ` at a linear form `ξ` and a vector `x` is the
function `g ↦ ξ (ρ g x)` on the group. If `ξ` and `x` are invariant under an element `k`, then it
does not change when `g` is conjugated by `k`. For a representation of a power `I → G` and a
diagonal element this is invariance under simultaneous conjugation. So, if `ξ` and `x` are fixed by
every diagonal element, the coefficient is a function on tuples up to simultaneous conjugation.

The matrix coefficients of a representation `ρ` against a basis `b` of its carrier are the
functions `g ↦ LinearMap.toMatrix b b (ρ g) i j` on the group.  A property of a representation is
often expressed by asking that all of them lie in some fixed space `A` of functions on the group:
that they are polynomial in the entries of `g`, say, or bounded, or continuous.

This file also collects the closure properties of such a condition, for finite bases. The first
four hold for *every* submodule `A` of the functions on the group, so that a proof of the condition
never has to be repeated for each choice; the last two express entries as products, so they give
closure properties when `A` is a subalgebra:

* a surjective intertwining map carries the condition from source to target, because a basis vector
  of the target lifts to a vector of the source, and the entries against the target basis are then
  fixed linear combinations of the entries against the source basis, with coefficients read off the
  lift and independent of `g`;
* an intertwining map with a linear left inverse carries the condition from target to source: over a
  field, it passes to subrepresentations;
* changing the basis of a single representation is the special case of the identity map, so the
  condition is basis independent;
* against the product of two bases, the matrix of a direct sum of two representations is block
  diagonal, so the condition passes to the direct sum;
* against the basis of pure tensors of basis vectors, the matrix coefficients of a tensor power of a
  representation are the products of matrix coefficients of the representation;
* against a tensor product of bases, the matrix coefficients of a tensor product of representations
  are the products of matrix coefficients of the two factors.

All but the last need only a commutative semiring of scalars; the tensor-product entries are read
off `TensorProduct.toMatrix_map`, which Mathlib states over a commutative ring.

## Main results

* `Representation.matrixCoefficient`: the function `g ↦ ξ (ρ g x)`.
* `Representation.matrixCoefficient_conj_of_eq_smul`: invariance under conjugation by an element
  `k` with `ξ ∘ ρ k = c • ξ` and `ρ k x = c • x` for a scalar `c`.
* `Representation.matrixCoefficient_conj`: the special case of an element that fixes the linear
  form and the vector.
* `Representation.matrixCoefficient_conj_const`: the same for simultaneous conjugation of tuples.
* `Representation.IntertwiningMap.matrixCoefficient_dualMap`: the matrix coefficients of the
  transpose of an intertwining map.
* `Representation.IsIrreducible.eq_zero_of_matrixCoefficient_eq_zero`: matrix coefficients of an
  irreducible representation at nonzero vectors and linear forms are not zero.
* `Representation.matrixCoefficient_prod`: the coefficient of a direct sum is the sum of the
  coefficients of the two summands.
* `Representation.matrixCoefficient_tprod`: the coefficient of a tensor product of representations
  at pure tensors is the product of the coefficients.
* `Representation.toMatrix_apply_eq_matrixCoefficient`: the entries of the matrix of `ρ g` against
  a basis are the matrix coefficients at the coordinate forms and the basis vectors.
* `Representation.matrixCoefficient_mem_of_toMatrix_mem`: all matrix coefficients lie in any
  submodule of functions containing the matrix entries against one finite basis.
* `Representation.toMatrix_mem_of_toMatrix_mem_of_surjective`: the matrix coefficients of a
  quotient representation, against finite bases, stay inside any submodule of functions containing
  those of the source.
* `Representation.toMatrix_mem_of_toMatrix_mem_of_leftInverse`: the matrix coefficients of a
  representation embedded with a linear left inverse, against finite bases, stay inside any
  submodule of functions containing those of the ambient representation.
* `Representation.toMatrix_mem_of_toMatrix_mem`: changing the finite basis keeps the
  matrix coefficients inside any submodule of functions.
* `Representation.toMatrix_tensorPower` and
  `Representation.toMatrix_tensorPower_mem`: the matrix coefficients of a tensor power are
  products of matrix coefficients, hence stay inside any subalgebra containing those of the
  representation.
* `Representation.toMatrix_prod_mem`: the matrix coefficients of a direct sum of two
  representations, against the product of two finite bases, stay inside any submodule of functions
  containing those of the two summands.
* `Representation.toMatrix_tprod` and `Representation.toMatrix_tprod_mem`: the
  matrix coefficients of a tensor product are products of matrix coefficients, hence stay inside
  any subalgebra containing those of the two factors.
* `Representation.exists_finiteDimensional_matrixCoefficient_mem`: the matrix coefficients on a
  finite-dimensional invariant subspace lie in a finite-dimensional space of functions.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.3, for coefficients of representations of `I → G`.
-/

public section

universe u v w x y z

namespace Representation

section Coefficient

variable {R G V U : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid U] [Module R U]

section Monoid

variable [Monoid G] (ρ : Representation R G V) (ξ ξ' : Module.Dual R V) (x x' : V)

/-- The matrix coefficient of a representation at a linear form `ξ` and a vector `x`: the function
`g ↦ ξ (ρ g x)`. -/
def matrixCoefficient (g : G) : R := ξ (ρ g x)

/-- The value of a matrix coefficient. -/
theorem matrixCoefficient_apply (g : G) : ρ.matrixCoefficient ξ x g = ξ (ρ g x) := (rfl)

/-- The value of a matrix coefficient at the identity. -/
@[simp]
theorem matrixCoefficient_one : ρ.matrixCoefficient ξ x 1 = ξ x := by
  simp [matrixCoefficient_apply]

/-- A matrix coefficient is additive in the linear form. -/
@[simp]
theorem matrixCoefficient_add_left (g : G) :
    ρ.matrixCoefficient (ξ + ξ') x g = ρ.matrixCoefficient ξ x g + ρ.matrixCoefficient ξ' x g := by
  simp [matrixCoefficient_apply]

/-- A matrix coefficient is additive in the vector. -/
@[simp]
theorem matrixCoefficient_add_right (g : G) :
    ρ.matrixCoefficient ξ (x + x') g = ρ.matrixCoefficient ξ x g + ρ.matrixCoefficient ξ x' g := by
  simp [matrixCoefficient_apply]

/-- A matrix coefficient is homogeneous in the linear form. -/
@[simp]
theorem matrixCoefficient_smul_left (c : R) (g : G) :
    ρ.matrixCoefficient (c • ξ) x g = c * ρ.matrixCoefficient ξ x g := by
  simp [matrixCoefficient_apply]

/-- A matrix coefficient is homogeneous in the vector. -/
@[simp]
theorem matrixCoefficient_smul_right (c : R) (g : G) :
    ρ.matrixCoefficient ξ (c • x) g = c * ρ.matrixCoefficient ξ x g := by
  simp [matrixCoefficient_apply]

/-- The matrix coefficient at the zero linear form is zero. -/
@[simp]
theorem matrixCoefficient_zero_left (g : G) : ρ.matrixCoefficient 0 x g = 0 := by
  simp [matrixCoefficient_apply]

/-- The matrix coefficient at the zero vector is zero. -/
@[simp]
theorem matrixCoefficient_zero_right (g : G) : ρ.matrixCoefficient ξ 0 g = 0 := by
  simp [matrixCoefficient_apply]

/-- A matrix coefficient of the trivial representation is constant. -/
@[simp]
theorem matrixCoefficient_trivial (g : G) :
    (Representation.trivial R G V).matrixCoefficient ξ x g = ξ x := by
  simp [matrixCoefficient_apply]

/-- If `k` fixes the vector, then right multiplication by `k` does not change the coefficient. -/
theorem matrixCoefficient_mul_right {k : G} (hx : ρ k x = x) (g : G) :
    ρ.matrixCoefficient ξ x (g * k) = ρ.matrixCoefficient ξ x g := by
  simp [matrixCoefficient_apply, hx]

/-- If `k` fixes the linear form, then left multiplication by `k` does not change the
coefficient. -/
theorem matrixCoefficient_mul_left {k : G} (hξ : ξ ∘ₗ ρ k = ξ) (g : G) :
    ρ.matrixCoefficient ξ x (k * g) = ρ.matrixCoefficient ξ x g := by
  simpa [matrixCoefficient_apply] using LinearMap.congr_fun hξ (ρ g x)

/-- The matrix coefficient of a tensor product of representations at pure tensors is the product
of the matrix coefficients. -/
@[simp]
theorem matrixCoefficient_tprod (σ : Representation R G U) (η : Module.Dual R U) (y : U) (g : G) :
    (ρ.tprod σ).matrixCoefficient (TensorProduct.dualDistrib R V U (ξ ⊗ₜ η)) (x ⊗ₜ y) g =
      ρ.matrixCoefficient ξ x g * σ.matrixCoefficient η y g := by
  simp [matrixCoefficient_apply]

/-- The entries of the matrix of `ρ g` against a basis are the matrix coefficients at the
coordinate forms and the basis vectors. -/
theorem toMatrix_apply_eq_matrixCoefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R V) (g : G) (i j : ι) :
    LinearMap.toMatrix b b (ρ g) i j = ρ.matrixCoefficient (b.coord i) (b j) g := by
  rw [LinearMap.toMatrix_apply, matrixCoefficient_apply, Module.Basis.coord_apply]

end Monoid

section Group

variable [Group G]

/-- The matrix coefficients of the transpose of an intertwining map `f`: the coefficient at
`f.dualMap ξ` and `x` is the coefficient of the target at `ξ` and `f x`. -/
@[simp]
theorem IntertwiningMap.matrixCoefficient_dualMap {ρ : Representation R G V}
    {σ : Representation R G U} (f : ρ.IntertwiningMap σ) (ξ : Module.Dual R U) (x : V) :
    ρ.matrixCoefficient (f.dualMap ξ) x = σ.matrixCoefficient ξ (f x) :=
  funext fun g ↦ by
    rw [matrixCoefficient_apply, matrixCoefficient_apply, f.dualMap_apply_apply, f.isIntertwining]

/-- A matrix coefficient of a direct sum is the sum of the matrix coefficients of the two summands
at the restrictions of the linear form. -/
theorem matrixCoefficient_prod {ρ : Representation R G V} {σ : Representation R G U}
    (ξ : Module.Dual R (V × U)) (x : V × U) :
    (ρ.prod σ).matrixCoefficient ξ x =
      ρ.matrixCoefficient ((IntertwiningMap.inl R ρ σ).dualMap ξ) x.1 +
        σ.matrixCoefficient ((IntertwiningMap.inr R ρ σ).dualMap ξ) x.2 := by
  -- `inl` and `inr` are the maps `v ↦ (v, 0)` and `u ↦ (0, u)`.
  have hx : x = IntertwiningMap.inl R ρ σ x.1 + IntertwiningMap.inr R ρ σ x.2 :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  funext g
  rw [Pi.add_apply, IntertwiningMap.matrixCoefficient_dualMap,
    IntertwiningMap.matrixCoefficient_dualMap, ← matrixCoefficient_add_right, ← hx]

/-- If `ξ ∘ ρ k = c • ξ` and `ρ k x = c • x` for the same scalar `c`, then conjugation by `k` does
not change the matrix coefficient. -/
theorem matrixCoefficient_conj_of_eq_smul (ρ : Representation R G V) {ξ : Module.Dual R V} {x : V}
    {k : G} {c : R} (hξ : ξ ∘ₗ ρ k = c • ξ) (hx : ρ k x = c • x) (g : G) :
    ρ.matrixCoefficient ξ x (k * g * k⁻¹) = ρ.matrixCoefficient ξ x g := by
  have hx' : x = c • ρ k⁻¹ x := by
    rw [← map_smul, ← hx, inv_self_apply]
  have h := LinearMap.congr_fun hξ (ρ g (ρ k⁻¹ x))
  conv_rhs => rw [matrixCoefficient_apply, hx']
  simpa [matrixCoefficient_apply] using h

/-- If `k` fixes the linear form and the vector, then conjugation by `k` does not change the
matrix coefficient. -/
theorem matrixCoefficient_conj (ρ : Representation R G V) {ξ : Module.Dual R V} {x : V} {k : G}
    (hξ : ξ ∘ₗ ρ k = ξ) (hx : ρ k x = x) (g : G) :
    ρ.matrixCoefficient ξ x (k * g * k⁻¹) = ρ.matrixCoefficient ξ x g :=
  ρ.matrixCoefficient_conj_of_eq_smul (c := 1) (by rwa [one_smul]) (by rwa [one_smul]) g

/-- If the diagonal element of `h` fixes the linear form and the vector, then simultaneous
conjugation of a tuple by `h` does not change the matrix coefficient. -/
theorem matrixCoefficient_conj_const {I : Type*} (ρ : Representation R (I → G) V)
    {ξ : Module.Dual R V} {x : V} {h : G} (hξ : ξ ∘ₗ ρ (Function.const I h) = ξ)
    (hx : ρ (Function.const I h) x = x) (g : I → G) :
    ρ.matrixCoefficient ξ x (fun i ↦ h * g i * h⁻¹) = ρ.matrixCoefficient ξ x g := by
  have e : (fun i ↦ h * g i * h⁻¹) = Function.const I h * g * (Function.const I h)⁻¹ := by
    ext i
    simp
  rw [e, matrixCoefficient_conj ρ hξ hx]

end Group

end Coefficient

section CommSemiring

variable {k : Type u} [CommSemiring k] {G : Type z} [Monoid G] {W : Type v} [AddCommMonoid W]
  [Module k W]
variable {V : Type y} [AddCommMonoid V] [Module k V]

/-- **Every matrix coefficient lies in any linear space of functions containing the matrix entries
against one finite basis**: the coefficient at a linear form `ξ` and a vector `x` is a linear
combination of the entries, with coefficients read off `ξ` and `x`. -/
theorem matrixCoefficient_mem_of_toMatrix_mem (ρ : Representation k G W) (A : Submodule k (G → k))
    {ι : Type w} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k W)
    (h : ∀ p l, (fun g => LinearMap.toMatrix b b (ρ g) p l) ∈ A) (ξ : Module.Dual k W) (x : W) :
    ρ.matrixCoefficient ξ x ∈ A := by
  have key : ρ.matrixCoefficient ξ x
      = ∑ p : ι, ∑ l : ι, (ξ (b p) * b.repr x l) •
          fun g => LinearMap.toMatrix b b (ρ g) p l := by
    funext g
    conv_lhs => rw [matrixCoefficient_apply, ← b.sum_repr (ρ g x),
      ← LinearMap.toMatrix_mulVec_repr b b]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.smul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => by ring
  rw [key]
  exact A.sum_mem fun p _ => A.sum_mem fun l _ => A.smul_mem _ (h p l)

/-- **The matrix coefficients of a quotient representation stay inside any linear space of
functions.**  If `σ` is the image of `ρ` under a surjective intertwining map, and every matrix
coefficient of `ρ` against a finite basis of the source lies in a submodule `A` of the functions on
the group, then so does every matrix coefficient of `σ` against a finite basis of the target. -/
theorem toMatrix_mem_of_toMatrix_mem_of_surjective (ρ : Representation k G W)
    (A : Submodule k (G → k))
    {ι : Type w} [Fintype ι] [DecidableEq ι] {κ : Type x} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι k W) (c : Module.Basis κ k V) {σ : Representation k G V}
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Surjective f)
    (h : ∀ p l, (fun g => LinearMap.toMatrix b b (ρ g) p l) ∈ A) (i j : κ) :
    (fun g => LinearMap.toMatrix c c (σ g) i j) ∈ A := by
  obtain ⟨w, hw⟩ := hf (c j)
  convert ρ.matrixCoefficient_mem_of_toMatrix_mem A b h (c.coord i ∘ₗ f.toLinearMap) w with g
  rw [toMatrix_apply_eq_matrixCoefficient, matrixCoefficient_apply, matrixCoefficient_apply, ← hw,
    LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.isIntertwining]

/-- **The matrix coefficients of a linearly split subrepresentation stay inside any linear space of
functions.** If an intertwining map from `σ` to `ρ` has a linear left inverse, not assumed
equivariant, and every matrix coefficient of `ρ` against a finite basis lies in a submodule `A` of
the functions on the group, then so does every matrix coefficient of `σ` against a finite basis. -/
theorem toMatrix_mem_of_toMatrix_mem_of_leftInverse (ρ : Representation k G W)
    (A : Submodule k (G → k))
    {ι : Type w} [Fintype ι] [DecidableEq ι] {κ : Type x} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι k W) (c : Module.Basis κ k V) {σ : Representation k G V}
    (f : Representation.IntertwiningMap σ ρ) {q : W →ₗ[k] V} (hq : Function.LeftInverse q f)
    (h : ∀ p l, (fun g => LinearMap.toMatrix b b (ρ g) p l) ∈ A) (i j : κ) :
    (fun g => LinearMap.toMatrix c c (σ g) i j) ∈ A := by
  convert ρ.matrixCoefficient_mem_of_toMatrix_mem A b h (c.coord i ∘ₗ q) (f (c j)) with g
  rw [toMatrix_apply_eq_matrixCoefficient, matrixCoefficient_apply, matrixCoefficient_apply,
    LinearMap.comp_apply, ← Representation.IntertwiningMap.isIntertwining, hq]

/-- **Changing basis keeps the matrix coefficients inside any linear space of functions**: if every
matrix coefficient of `ρ` against one finite basis lies in a submodule `A` of the functions on the
group, so does every matrix coefficient against any other finite basis. -/
theorem toMatrix_mem_of_toMatrix_mem (ρ : Representation k G W) (A : Submodule k (G → k))
    {ι : Type w} [Fintype ι] [DecidableEq ι] {κ : Type x} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι k W) (c : Module.Basis κ k W)
    (h : ∀ p l, (fun g => LinearMap.toMatrix b b (ρ g) p l) ∈ A) (i j : κ) :
    (fun g => LinearMap.toMatrix c c (ρ g) i j) ∈ A :=
  ρ.toMatrix_mem_of_toMatrix_mem_of_surjective A b c (.id ρ) (fun v => ⟨v, rfl⟩) h i j

/-- Against the basis of pure tensors of basis vectors, a matrix coefficient of the `d`-fold tensor
power of `ρ` is the product of the `d` matrix coefficients of `ρ` listed by the two indices. -/
theorem toMatrix_tensorPower {ι : Type w} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k W)
    (ρ : Representation k G W) (d : ℕ) (g : G) (i j : Fin d → ι) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin d => b)
        (Basis.piTensorProduct fun _ : Fin d => b) (ρ.tensorPower d g) i j
      = ∏ l : Fin d, LinearMap.toMatrix b b (ρ g) (i l) (j l) := by
  rw [_root_.Representation.tensorPower_apply, PiTensorProduct.toMatrix_map,
    Matrix.kroneckerPi_apply]

/-- **The matrix coefficients of a tensor power stay inside any subalgebra of functions**
containing those of the representation. -/
theorem toMatrix_tensorPower_mem (A : Subalgebra k (G → k))
    {ι : Type w} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k W)
    {ρ : Representation k G W} {d : ℕ}
    (h : ∀ p l, (fun g => LinearMap.toMatrix b b (ρ g) p l) ∈ A) (i j : Fin d → ι) :
    (fun g => LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin d => b)
        (Basis.piTensorProduct fun _ : Fin d => b) (ρ.tensorPower d g) i j) ∈ A := by
  have hentry : (fun g => LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin d => b)
        (Basis.piTensorProduct fun _ : Fin d => b) (ρ.tensorPower d g) i j)
      = ∏ l : Fin d, fun g => LinearMap.toMatrix b b (ρ g) (i l) (j l) := by
    funext g
    simpa using toMatrix_tensorPower b ρ d g i j
  rw [hentry]
  exact prod_mem fun l _ => h (i l) (j l)

/-- **The matrix coefficients of a direct sum of two representations stay inside any linear
space of functions** containing those of the two summands: against the product of two bases, the
matrix is block diagonal. -/
theorem toMatrix_prod_mem (A : Submodule k (G → k))
    {V : Type y} [AddCommMonoid V] [Module k V]
    {ι : Type w} [Fintype ι] [DecidableEq ι] {κ : Type x} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι k W) (c : Module.Basis κ k V)
    {ρ : Representation k G W} {σ : Representation k G V}
    (hb : ∀ p l, (fun g => LinearMap.toMatrix b b (ρ g) p l) ∈ A)
    (hc : ∀ p l, (fun g => LinearMap.toMatrix c c (σ g) p l) ∈ A) (i j : ι ⊕ κ) :
    (fun g => LinearMap.toMatrix (b.prod c) (b.prod c) ((ρ.prod σ) g) i j) ∈ A := by
  simp only [prod_apply, LinearMap.toMatrix_prodMap]
  rcases i with i | i <;> rcases j with j | j
  · simpa using hb i j
  · exact A.zero_mem
  · exact A.zero_mem
  · simpa using hc i j

end CommSemiring

section CommRing

variable {k : Type u} [CommRing k] {G : Type z} [Monoid G] {W : Type v} [AddCommGroup W]
  [Module k W]
variable {V : Type y} [AddCommGroup V] [Module k V]

/-- Against a tensor product of bases, the matrix coefficients of a tensor product of
representations are the products of the matrix coefficients of the two factors: the Kronecker
product, read entrywise. -/
theorem toMatrix_tprod {ι : Type w} [Fintype ι] [DecidableEq ι]
    {κ : Type x} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι k W) (c : Module.Basis κ k V)
    {ρ : Representation k G W} {σ : Representation k G V} (g : G) (i j : ι × κ) :
    LinearMap.toMatrix (b.tensorProduct c) (b.tensorProduct c) ((ρ.tprod σ) g) i j
      = LinearMap.toMatrix b b (ρ g) i.1 j.1 * LinearMap.toMatrix c c (σ g) i.2 j.2 := by
  rw [Representation.tprod_apply, TensorProduct.toMatrix_map]
  simp [Matrix.kroneckerMap_apply]

/-- **The matrix coefficients of a tensor product stay inside any subalgebra of functions**
containing those of the two factors. -/
theorem toMatrix_tprod_mem (A : Subalgebra k (G → k))
    {ι : Type w} [Fintype ι] [DecidableEq ι] {κ : Type x} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι k W) (c : Module.Basis κ k V)
    {ρ : Representation k G W} {σ : Representation k G V}
    (hb : ∀ p l, (fun g => LinearMap.toMatrix b b (ρ g) p l) ∈ A)
    (hc : ∀ p l, (fun g => LinearMap.toMatrix c c (σ g) p l) ∈ A) (i j : ι × κ) :
    (fun g => LinearMap.toMatrix (b.tensorProduct c) (b.tensorProduct c) ((ρ.tprod σ) g) i j)
      ∈ A := by
  have hentry : (fun g => LinearMap.toMatrix (b.tensorProduct c) (b.tensorProduct c)
        ((ρ.tprod σ) g) i j)
      = (fun g => LinearMap.toMatrix b b (ρ g) i.1 j.1) *
        fun g => LinearMap.toMatrix c c (σ g) i.2 j.2 :=
    funext fun g => toMatrix_tprod b c g i j
  rw [hentry]
  exact mul_mem (hb i.1 j.1) (hc i.2 j.2)

end CommRing

/-- The matrix coefficients of a representation at the vectors of a finite-dimensional invariant
subspace lie in a finite-dimensional space of functions. -/
theorem exists_finiteDimensional_matrixCoefficient_mem {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} {S : Submodule k V}
    [FiniteDimensional k S] (hρ : ∀ g, ∀ v ∈ S, ρ g v ∈ S) :
    ∃ M : Submodule k (G → k), FiniteDimensional k M ∧
      ∀ v ∈ S, ∀ l : Module.Dual k V, ρ.matrixCoefficient l v ∈ M :=
  ⟨LinearMap.range (LinearMap.pi fun g ↦ LinearMap.applyₗ ((ρ g).restrict (hρ g)) :
      (Module.End k S →ₗ[k] k) →ₗ[k] G → k), inferInstance, fun v hv l ↦
    ⟨l ∘ₗ S.subtype ∘ₗ LinearMap.applyₗ ⟨v, hv⟩, funext fun g ↦ by
      simp [matrixCoefficient_apply]⟩⟩

/-- If the matrix coefficient of an irreducible representation at a nonzero linear form `l` and a
vector `v` is zero, that is, if `l` vanishes on all translates of `v`, then `v = 0`. -/
theorem IsIrreducible.eq_zero_of_matrixCoefficient_eq_zero {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.IsIrreducible]
    {l : Module.Dual k V} (hl : l ≠ 0) {v : V} (hv : ρ.matrixCoefficient l v = 0) : v = 0 := by
  by_contra hv0
  refine hl (LinearMap.ext_on_range (IsIrreducible.span_range_apply_eq_top (ρ := ρ) hv0) fun g ↦ ?_)
  simpa [matrixCoefficient_apply] using congrFun hv g

end Representation
