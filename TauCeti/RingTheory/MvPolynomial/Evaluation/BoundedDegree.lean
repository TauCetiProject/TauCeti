/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.Algebra.MvPolynomial.Degrees
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Polynomial tests with a degree bound

A polynomial test on `G` is a scalar function given by a polynomial in the coordinates `c`.
For example, one can test whether a polynomial in the entries of a matrix vanishes.
The submodule `TauCeti.polynomialsDegLEVia c d` consists of tests of total degree at most `d`.
The coordinates need not separate points. With finitely many coordinates, the submodule
is finitely generated over any commutative semiring.

Substitution of coordinates of degree at most `e` gives a bound of `d * e`.
In particular, linear changes of coordinates preserve the degree bound.
Over a commutative ring, a square matrix of size `n` with entries of degree at most `d`
has determinant of degree at most `n * d`.
-/

public section

open MvPolynomial

namespace TauCeti

variable {G H I J 𝕜 : Type*} [CommSemiring 𝕜]

/-- The image of formal polynomials of total degree at most `d` under evaluation
at the coordinates `c`. -/
noncomputable def polynomialsDegLEVia (c : G → I → 𝕜) (d : ℕ) :
    Submodule 𝕜 (G → 𝕜) :=
  (restrictTotalDegree I 𝕜 d).map ((LinearMap.funLeft 𝕜 𝕜 c).comp (evalₗ 𝕜 I))

/-- The submodule is the image of evaluation on polynomials of degree at most `d`. -/
theorem polynomialsDegLEVia_def (c : G → I → 𝕜) (d : ℕ) :
    polynomialsDegLEVia c d =
      (restrictTotalDegree I 𝕜 d).map ((LinearMap.funLeft 𝕜 𝕜 c).comp (evalₗ 𝕜 I)) := (rfl)

/-- Increasing the degree bound enlarges the submodule of polynomial functions. -/
theorem polynomialsDegLEVia_mono (c : G → I → 𝕜) : Monotone (polynomialsDegLEVia c) :=
  fun _ _ h ↦ Submodule.map_mono (restrictTotalDegree_mono I 𝕜 h)

instance [Finite I] (c : G → I → 𝕜) (d : ℕ) : Module.Finite 𝕜 (polynomialsDegLEVia c d) := by
  rw [polynomialsDegLEVia_def]
  infer_instance

variable {c : G → I → 𝕜} {d e : ℕ} {f : G → 𝕜}

/-- A function belongs to the submodule if and only if it has a polynomial representative
of total degree at most `d`. -/
theorem mem_polynomialsDegLEVia_iff : f ∈ polynomialsDegLEVia c d ↔
    ∃ p : MvPolynomial I 𝕜, p.totalDegree ≤ d ∧ ∀ g, eval (c g) p = f g := by
  simp only [polynomialsDegLEVia_def, Submodule.mem_map, mem_restrictTotalDegree,
    _root_.funext_iff, LinearMap.comp_apply, LinearMap.funLeft_apply, evalₗ_apply]

/-- The total degree of a formal polynomial bounds the degree of its evaluation. -/
theorem _root_.MvPolynomial.eval_mem_polynomialsDegLEVia (p : MvPolynomial I 𝕜) (c : G → I → 𝕜) :
    (fun g ↦ eval (c g) p) ∈ polynomialsDegLEVia c p.totalDegree :=
  mem_polynomialsDegLEVia_iff.mpr ⟨p, le_rfl, fun _ ↦ rfl⟩

/-- Every constant function satisfies every degree bound. -/
@[simp]
theorem const_mem_polynomialsDegLEVia (r : 𝕜) : (fun _ ↦ r) ∈ polynomialsDegLEVia c d :=
  mem_polynomialsDegLEVia_iff.mpr ⟨C r, by simp, fun _ ↦ eval_C _⟩

/-- Over the zero semiring every function satisfies every degree bound. -/
theorem mem_polynomialsDegLEVia_of_subsingleton [Subsingleton 𝕜] (f : G → 𝕜) :
    f ∈ polynomialsDegLEVia c d :=
  mem_polynomialsDegLEVia_iff.mpr ⟨0, by simp, fun _ ↦ Subsingleton.elim _ _⟩

/-- A finite sum preserves a common degree bound. -/
theorem sum_mem_polynomialsDegLEVia {a : J → G → 𝕜} (s : Finset J)
    (h : ∀ i ∈ s, a i ∈ polynomialsDegLEVia c d) :
    (fun g ↦ ∑ i ∈ s, a i g) ∈ polynomialsDegLEVia c d := by
  rw [← Finset.sum_fn]
  exact Submodule.sum_mem _ h

/-- Every coordinate function has degree at most one. -/
theorem coord_mem_polynomialsDegLEVia (i : I) : (fun g ↦ c g i) ∈ polynomialsDegLEVia c 1 :=
  mem_polynomialsDegLEVia_iff.mpr ⟨X i, totalDegree_X_le _, fun _ ↦ eval_X _⟩

/-- The degree bound for a product is the sum of the bounds for the two factors. -/
theorem mul_mem_polynomialsDegLEVia {h : G → 𝕜} (hf : f ∈ polynomialsDegLEVia c d)
    (hh : h ∈ polynomialsDegLEVia c e) : f * h ∈ polynomialsDegLEVia c (d + e) := by
  rw [polynomialsDegLEVia_def, Submodule.mem_map] at hf hh ⊢
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hh
  refine ⟨p * q, mul_mem_restrictTotalDegree hp hq, ?_⟩
  ext x
  simp

/-- The sum of the degree bounds of the factors bounds the degree of a finite product. -/
theorem prod_mem_polynomialsDegLEVia {a : J → G → 𝕜} {b : J → ℕ} (s : Finset J)
    (h : ∀ i ∈ s, a i ∈ polynomialsDegLEVia c (b i)) :
    (∏ i ∈ s, a i) ∈ polynomialsDegLEVia c (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact const_mem_polynomialsDegLEVia 1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul_mem_polynomialsDegLEVia (h i (Finset.mem_insert_self ..))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The `n`-th power of a test of degree at most `d` has degree at most `n * d`. -/
theorem pow_mem_polynomialsDegLEVia (hf : f ∈ polynomialsDegLEVia c d) (n : ℕ) :
    f ^ n ∈ polynomialsDegLEVia c (n * d) := by
  simpa using prod_mem_polynomialsDegLEVia (Finset.range n) fun _ _ ↦ hf

/-- Substitution multiplies the degree bounds of the test and of its coordinates. -/
theorem comp_mem_polynomialsDegLEVia {b : H → J → 𝕜} (hf : f ∈ polynomialsDegLEVia c d)
    (a : H → G) (ha : ∀ i, (fun x ↦ c (a x) i) ∈ polynomialsDegLEVia b e) :
    f ∘ a ∈ polynomialsDegLEVia b (d * e) := by
  obtain ⟨p, hp, he⟩ := mem_polynomialsDegLEVia_iff.mp hf
  choose q hq hv using fun i ↦ mem_polynomialsDegLEVia_iff.mp (ha i)
  refine mem_polynomialsDegLEVia_iff.mpr ⟨aeval q p,
    (totalDegree_aeval_le p fun i _ ↦ hq i).trans (Nat.mul_le_mul_right e hp), ?_⟩
  intro x
  rw [← aeval_eq_eval, comp_aeval_apply]
  simp only [aeval_eq_eval, hv, he, Function.comp_apply]

/-- If each matrix entry has a representative of degree at most `d`,
the determinant has a representative of degree at most the matrix size times `d`. -/
theorem det_mem_polynomialsDegLEVia {K : Type*} [CommRing K] {c : G → I → K}
    [Fintype J] [DecidableEq J] {A : G → Matrix J J K}
    (h : ∀ i j, (fun g ↦ A g i j) ∈ polynomialsDegLEVia c d) :
    (fun g ↦ (A g).det) ∈ polynomialsDegLEVia c (Fintype.card J * d) := by
  choose p hp he using fun i j ↦ mem_polynomialsDegLEVia_iff.mp (h i j)
  refine mem_polynomialsDegLEVia_iff.mpr ⟨(Matrix.of p).det, totalDegree_det_le hp, ?_⟩
  intro g
  rw [RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, he]

section Adjugate

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- Each adjugate entry of `g` is a polynomial of degree at most `Fintype.card ι` in the
entries of `g`. -/
theorem adjugate_apply_mem_polynomialsDegLEVia
    (M : G → Matrix ι ι K) (i j : ι) :
    (fun g ↦ (M g).adjugate i j) ∈
      polynomialsDegLEVia (fun g ↦ Function.uncurry (M g)) (Fintype.card ι) := by
  simp only [Matrix.adjugate_apply]
  rw [← Nat.mul_one (Fintype.card ι)]
  apply det_mem_polynomialsDegLEVia
  intro a b
  by_cases ha : a = j
  · simp only [Matrix.updateRow_apply, ha]
    exact const_mem_polynomialsDegLEVia _
  · simp only [Matrix.updateRow_apply, ha]
    exact coord_mem_polynomialsDegLEVia (c := (fun g ↦ Function.uncurry (M g))) (a, b)

/-- The entries of `M A adjugate(M)` have degree at most the matrix size plus one
in the entries of `M`, even when `M` is singular. -/
theorem mul_mul_adjugate_apply_mem_polynomialsDegLEVia
    (M : G → Matrix ι ι K) (A : Matrix ι ι K) (i j : ι) :
    (fun g ↦ (M g * A * (M g).adjugate) i j) ∈
      polynomialsDegLEVia (fun g ↦ Function.uncurry (M g)) (1 + Fintype.card ι) := by
  simp only [Matrix.mul_apply]
  refine sum_mem_polynomialsDegLEVia _ fun k _ ↦ ?_
  rw [← Pi.mul_def]
  refine mul_mem_polynomialsDegLEVia ?_ (adjugate_apply_mem_polynomialsDegLEVia M k j)
  refine sum_mem_polynomialsDegLEVia _ fun l _ ↦ ?_
  simp_rw [mul_comm _ (A l k)]
  exact Submodule.smul_mem _ (A l k)
    (coord_mem_polynomialsDegLEVia (c := fun g ↦ Function.uncurry (M g)) (i, l))

end Adjugate

/-- A linear functional preserves a common degree bound on the basis coordinates. -/
theorem linearMap_apply_mem_polynomialsDegLEVia_of_basis {M : Type*} [AddCommMonoid M]
    [Module 𝕜 M] [Finite J] (b : Module.Basis J 𝕜 M) {F : G → M}
    (h : ∀ i, (fun g ↦ b.repr (F g) i) ∈ polynomialsDegLEVia c d) (l : M →ₗ[𝕜] 𝕜) :
    (fun g ↦ l (F g)) ∈ polynomialsDegLEVia c d := by
  let _ := Fintype.ofFinite J
  have he (g : G) : l (F g) = ∑ i, l (b i) * b.repr (F g) i := by
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg l (b.sum_repr (F g)).symm
  simp only [he]
  exact sum_mem_polynomialsDegLEVia _ fun i _ ↦ Submodule.smul_mem _ (l (b i)) (h i)

end TauCeti
