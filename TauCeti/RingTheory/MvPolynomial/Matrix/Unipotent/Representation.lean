/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Matrix.Unipotent.Separation

/-!
# Matrices of right translation

The evaluation matrix is polynomial on the ambient group. On the
normalizer of `U` it gives a representation with kernel `U`. This lets
us continue an arc of tests as a path in a matrix group. If a `U`-invariant
polynomial of degree at most `d` transforms by a character, its evaluation
vector is an eigenvector whenever this vector is nonzero.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open Matrix Set MvPolynomial

namespace TauCeti.InvariantTests

variable {G ι 𝕜 : Type*} [Field 𝕜] [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* GeneralLinearGroup ι 𝕜} {U K : Subgroup G} {d k : ℕ}
  (T : InvariantTests ρ U d k)

/-- Values of the translated tests at the interpolation points. -/
noncomputable def evalMatrix (g : G) : Matrix (Fin k) (Fin k) 𝕜 :=
  Matrix.of fun i j ↦ T.b j (T.x i * g)

@[simp] theorem evalMatrix_apply (g : G) (i j : Fin k) :
    T.evalMatrix g i j = T.b j (T.x i * g) := (rfl)

/-- Entries of the evaluation matrix, indexed by pairs for polynomial evaluation. -/
noncomputable def coordinates (g : G) : Fin k × Fin k → 𝕜 := Function.uncurry (T.evalMatrix g)

theorem coordinates_def (g : G) : T.coordinates g = Function.uncurry (T.evalMatrix g) := (rfl)

@[simp] theorem coordinates_apply (g : G) (i j : Fin k) :
    T.coordinates g (i, j) = T.evalMatrix g i j := (rfl)

/-- Each coordinate is a polynomial in the entries of the original representation. -/
theorem exists_coordinates_eq_eval (ij : Fin k × Fin k) :
    ∃ p : MvPolynomial (ι × ι) 𝕜, ∀ g, T.coordinates g ij = eval (matrixCoordinates ρ g) p := by
  obtain ⟨p, hp⟩ := T.exists_eval_eq ij.2
  obtain ⟨p', -, hp'⟩ := mem_polynomialsDegLEVia_iff.mp
    (leftTranslate_mem_polynomialsDegLEVia
      (p.eval_mem_polynomialsDegLEVia (matrixCoordinates ρ)) (T.x ij.1))
  exact ⟨p', fun g ↦ by
    simp only [coordinates_def, Function.uncurry, evalMatrix_apply, hp', hp]⟩

/-- Two evaluation matrices agree exactly when the arguments lie in the same left coset. -/
theorem evalMatrix_eq_iff (g h : G) : T.evalMatrix g = T.evalMatrix h ↔ g⁻¹ * h ∈ U := by
  constructor
  · intro he
    obtain ⟨i, hi⟩ := T.one_mem_range
    apply (T.forall_eq_iff g h).mp
    intro j
    simpa only [evalMatrix_apply, hi, one_mul] using congrFun (congrFun he i) j
  · intro hgh
    ext i j
    simpa only [evalMatrix_apply, mul_assoc, mul_inv_cancel_left] using
      (T.b_mul_of_mem j (T.x i * g) _ hgh).symm

/-- The coordinates distinguish left cosets of the subgroup of invariance. -/
theorem coordinates_eq_iff (g h : G) :
    T.coordinates g = T.coordinates h ↔ g⁻¹ * h ∈ U := by
  rw [coordinates_def, coordinates_def, ← T.evalMatrix_eq_iff]
  exact Function.uncurry_injective.eq_iff

@[simp] theorem evalMatrix_one : T.evalMatrix 1 = 1 := by
  ext i j
  simp only [evalMatrix_apply, mul_one, T.b_apply_x, Matrix.one_apply]

/-- Right multiplication by a normalizer element acts by matrix multiplication. -/
theorem evalMatrix_mul (g : G) {h : G} (hh : h ∈ Subgroup.normalizer (U : Set G)) :
    T.evalMatrix (g * h) = T.evalMatrix g * T.evalMatrix h := by
  ext i j
  simp only [evalMatrix_apply, Matrix.mul_apply, ← mul_assoc]
  exact T.b_mul_normalizer_eq_sum j h hh (T.x i * g)

@[simp] theorem evalMatrix_eq_one_iff (g : G) : T.evalMatrix g = 1 ↔ g ∈ U := by
  simpa only [T.evalMatrix_one, inv_one, one_mul] using eq_comm.trans (T.evalMatrix_eq_iff 1 g)

/-- Right translation on a subgroup of the normalizer. -/
noncomputable def rep (hk : K ≤ Subgroup.normalizer (U : Set G)) :
    K →* GeneralLinearGroup (Fin k) 𝕜 :=
  MonoidHom.toHomUnits {
    toFun := fun g : K ↦ T.evalMatrix g.val
    map_one' := T.evalMatrix_one
    map_mul' := fun g h ↦ T.evalMatrix_mul g.val (hk h.property) }

@[simp] theorem rep_val (hk : K ≤ Subgroup.normalizer (U : Set G)) (g : K) :
    (T.rep hk g).val = T.evalMatrix g.val := (rfl)

/-- The kernel of the restricted representation is the intersection with `U`. -/
@[simp] theorem rep_eq_one_iff (hk : K ≤ Subgroup.normalizer (U : Set G)) (g : K) :
    T.rep hk g = 1 ↔ g.val ∈ U := by
  rw [← T.evalMatrix_eq_one_iff, ← T.rep_val hk g]
  exact Units.val_injective.eq_iff.symm

/-- Evaluation of a test at all interpolation points. -/
def evalVector (f : G → 𝕜) : Fin k → 𝕜 := fun i ↦ f (T.x i)

@[simp] theorem evalVector_apply (f : G → 𝕜) (i : Fin k) :
    T.evalVector f i = f (T.x i) := (rfl)

variable {f : G → 𝕜} (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d)
  (hi : ∀ g, ∀ u ∈ U, f (g * u) = f g)

include hf hi

/-- For a `U`-invariant polynomial of degree at most `d`, the evaluation matrix sends
the evaluation vector to that of the right translate. -/
theorem evalMatrix_mulVec_evalVector_apply (g : G) (i : Fin k) :
    (T.evalMatrix g *ᵥ T.evalVector f) i = f (T.x i * g) := by
  simpa only [Matrix.mulVec_apply_eq_sum, evalMatrix_apply, evalVector_apply] using
    (T.eq_sum_b_mul hf hi (T.x i * g)).symm

/-- For an invariant polynomial of degree at most `d`, the evaluation vector
vanishes exactly when the polynomial function vanishes. -/
theorem evalVector_eq_zero_iff : T.evalVector f = 0 ↔ f = 0 := by
  constructor
  · intro hv
    obtain ⟨i, he⟩ := T.one_mem_range
    funext g
    simpa only [hv, Matrix.mulVec_zero, Pi.zero_apply, he, one_mul] using
      (T.evalMatrix_mulVec_evalVector_apply hf hi g i).symm
  · rintro rfl
    funext i
    simp only [evalVector_apply, Pi.zero_apply]

omit hf hi in
/-- A function that is nonzero at the identity has a nonzero evaluation vector. -/
theorem evalVector_ne_zero_of_apply_one_ne_zero (h : f 1 ≠ 0) : T.evalVector f ≠ 0 := by
  intro hv
  obtain ⟨i, he⟩ := T.one_mem_range
  apply h
  simpa only [evalVector_apply, he, Pi.zero_apply] using congrFun hv i

/-- Suppose that right translation by `g` multiplies a `U`-invariant polynomial of degree
at most `d` by `r`. Then the evaluation matrix of `g` multiplies its evaluation vector by `r`. -/
theorem evalMatrix_mulVec_evalVector_eq_smul {g : G} {r : 𝕜}
    (h : ∀ x, f (x * g) = r * f x) :
    T.evalMatrix g *ᵥ T.evalVector f = r • T.evalVector f := by
  ext i
  rw [T.evalMatrix_mulVec_evalVector_apply hf hi, Pi.smul_apply, evalVector_apply,
    smul_eq_mul, h]

end TauCeti.InvariantTests
