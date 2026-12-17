/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Differential
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.ReverseMap
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Polynomial scalars on the cyclotomic induction resolution

The partial cyclotomic quotient for a block of strands has a right action of the cyclotomic
algebra of that block. A disjoint strand supplies a commuting dot, so these actions extend to
the polynomial ring over the opposite cyclotomic algebra. The variable acts by right
multiplication by the extra dot. This construction uses noncommutative polynomial evaluation;
no commutativity of the cyclotomic algebra is assumed.

On the presenting modules `K₁` and `K₀`, the extra strand is respectively the first and last
strand. Both the resolution differential and its reverse map intertwine these polynomial
scalar actions. They are bundled as linear maps over this polynomial ring, so their kernels
and images can be used as polynomial submodules when studying the resolution.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.11) and Propositions 4.13–4.14.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra Polynomial

section Block

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)
  (a n m : ℕ) (h : a + n ≤ m) {b : ℕ} (hb : b + 1 ≤ m)
  (hab : a + n ≤ b ∨ b + 1 ≤ a)

/-- Polynomial scalars on a partial cyclotomic quotient: coefficients act on the right
through the cyclotomic block, and `X` acts by the dot on a disjoint strand `b`. -/
def polynomialRightAction :
    Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ →+*
      Module.End (QuiverHeckeAlgebra P m) (BlockCyclotomicModule P Λ a n m h) :=
  eval₂RingHom' (rightAction P Λ a n m h)
    (disjointBlockRight P Λ a n m h hb hab (y 0))
    (fun c => (commute_disjointBlockRight_rightAction P Λ a n m h hb hab (y 0) c).symm)

/-- Constant polynomial scalars recover the right cyclotomic action. -/
@[simp]
theorem polynomialRightAction_C (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) :
    polynomialRightAction P Λ a n m h hb hab (C z) = rightAction P Λ a n m h z := by
  simp [polynomialRightAction]

/-- The polynomial variable is the extra disjoint dot. -/
@[simp]
theorem polynomialRightAction_X :
    polynomialRightAction P Λ a n m h hb hab X =
      disjointBlockRight P Λ a n m h hb hab (y 0) := by
  simp [polynomialRightAction]

/-- A monomial acts by a power of the extra dot followed by its cyclotomic coefficient. -/
@[simp]
theorem polynomialRightAction_monomial (d : ℕ)
    (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ) :
    polynomialRightAction P Λ a n m h hb hab (monomial d z) =
      rightAction P Λ a n m h z *
        disjointBlockRight P Λ a n m h hb hab (y 0) ^ d := by
  simp [polynomialRightAction, eval₂_monomial]

/-- The polynomial module structure associated to the right cyclotomic action and a disjoint
extra dot. It is explicit in the strand, so different disjoint strands can be used locally. -/
@[instance_reducible]
def polynomialModule :
    Module (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (BlockCyclotomicModule P Λ a n m h) :=
  Module.compHom _ (polynomialRightAction P Λ a n m h hb hab)

/-- The scalar action of `polynomialModule` is the polynomial right-action operator. -/
theorem polynomialModule_smul
    (p : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (v : BlockCyclotomicModule P Λ a n m h) :
    letI := polynomialModule P Λ a n m h hb hab
    p • v = polynomialRightAction P Λ a n m h hb hab p v := (rfl)

/-- Polynomial scalars extend the right cyclotomic action: `polynomialModule` forms a scalar
tower over the opposite cyclotomic algebra, so polynomial submodules restrict to it. -/
theorem polynomialModule_isScalarTower :
    letI := polynomialModule P Λ a n m h hb hab
    IsScalarTower (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
      (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (BlockCyclotomicModule P Λ a n m h) := by
  let _ := polynomialModule P Λ a n m h hb hab
  refine ⟨fun z p v => ?_⟩
  rw [smul_eq_C_mul, polynomialModule_smul, polynomialModule_smul, map_mul,
    mul_apply_eq_comp, polynomialRightAction_C, rightAction_apply]

end Block

section ScalarEvaluation

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- A scalar polynomial acts on a partial cyclotomic class by multiplication on the right
by its value at the extra dot. The block and the disjoint strand may be placed anywhere. -/
@[simp]
theorem polynomialRightAction_map_algebraMap_mk
    (a n m : ℕ) (h : a + n ≤ m) {b : ℕ} (hb : b + 1 ≤ m)
    (hab : a + n ≤ b ∨ b + 1 ≤ a) (p : k[X]) (x : QuiverHeckeAlgebra P m) :
    polynomialRightAction P Λ a n m h hb hab
        (p.map (algebraMap k (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ))
        (mk P Λ a n m h x) =
      mk P Λ a n m h (x * aeval (y ⟨b, by omega⟩) p) := by
  induction p using Polynomial.induction_on generalizing x with
  | C c =>
    rw [map_C, polynomialRightAction_C, MulOpposite.algebraMap_apply, aeval_C]
    simpa only [AlgHom.commutes] using
      rightAction_mkAlgHom_mk P Λ a n m h (algebraMap k _ c) x
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq, mul_add]
  | monomial d c hp =>
    conv_lhs => rw [pow_succ, ← mul_assoc, ← X_mul]
    rw [Polynomial.map_mul, map_X, map_mul, mul_apply_eq_comp, polynomialRightAction_X, hp]
    simp [disjointBlockRight_mk, blockMap_y, pow_succ, mul_assoc]

/-- Under projection to the full cyclotomic algebra, a scalar polynomial is evaluated at
the extra dot. In particular, a dot relation kills the projected polynomial action. -/
@[simp]
theorem toCyclotomic_polynomialRightAction_map_algebraMap
    {n m : ℕ} (h : 0 + n ≤ m) {b : ℕ} (hb : b + 1 ≤ m) (hab : n ≤ b)
    (p : k[X]) (v : BlockCyclotomicModule P Λ 0 n m h) :
    toCyclotomic P Λ h
        (polynomialRightAction P Λ 0 n m h hb (.inl (by omega))
          (p.map (algebraMap k (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)) v) =
      toCyclotomic P Λ h v *
        aeval (CyclotomicQuiverHeckeAlgebra.mkAlgHom (Λ := Λ)
          (y (P := P) ⟨b, by omega⟩)) p := by
  obtain ⟨x, rfl⟩ := mk_surjective P Λ 0 n m h v
  rw [polynomialRightAction_map_algebraMap_mk, toCyclotomic_mk, toCyclotomic_mk, map_mul,
    ← Polynomial.aeval_algHom_apply]

end ScalarEvaluation

section Resolution

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

/-- The differential of the cyclotomic resolution is linear for polynomial scalars, with the
variable acting on the first strand of `K₁` and on the last strand of `K₀`. -/
theorem resolutionDifferential_polynomialRightAction
    (p : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (v : BlockCyclotomicModule P Λ 1 n (n + 1) (by omega)) :
    resolutionDifferential P Λ n
        (polynomialRightAction P Λ 1 n (n + 1) (by omega) (b := 0) (by omega)
          (.inr (by omega)) p v) =
      polynomialRightAction P Λ 0 n (n + 1) (by omega) (b := n) (by omega)
        (.inl (by omega)) p (resolutionDifferential P Λ n v) := by
  simpa only [polynomialRightAction, eval₂RingHom'_apply, Polynomial.map_id,
    LinearMap.comp_apply] using LinearMap.congr_fun
      ((resolutionDifferential P Λ n).comp_eval₂_eq_eval₂_map_comp (φ := RingHom.id _)
        (LinearMap.ext (resolutionDifferential_disjointBlockRight P Λ n (y 0)))
        (fun z => LinearMap.ext (resolutionDifferential_op_smul P Λ n z)) p) v

/-- The reverse resolution map is linear for the same polynomial scalars, transporting the
extra dot from the last strand of `K₀` to the first strand of `K₁`. -/
theorem resolutionIntertwinerMap_polynomialRightAction
    (p : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (v : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) :
    resolutionIntertwinerMap P Λ n
        (polynomialRightAction P Λ 0 n (n + 1) (by omega) (b := n) (by omega)
          (.inl (by omega)) p v) =
      polynomialRightAction P Λ 1 n (n + 1) (by omega) (b := 0) (by omega)
        (.inr (by omega)) p (resolutionIntertwinerMap P Λ n v) := by
  simpa only [polynomialRightAction, eval₂RingHom'_apply, Polynomial.map_id,
    LinearMap.comp_apply] using LinearMap.congr_fun
      ((resolutionIntertwinerMap P Λ n).comp_eval₂_eq_eval₂_map_comp (φ := RingHom.id _)
        (LinearMap.ext (resolutionIntertwinerMap_disjointBlockRight P Λ n (y 0)))
        (fun z => LinearMap.ext (resolutionIntertwinerMap_op_smul P Λ n z)) p) v

/-- The resolution differential bundled as a map over polynomial scalars. -/
def resolutionDifferentialPolynomial :
    letI := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
    letI := polynomialModule P Λ 0 n (n + 1) (by omega) (b := n) (by omega) (.inl (by omega))
    BlockCyclotomicModule P Λ 1 n (n + 1) (by omega) →ₗ[
      Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ]
        BlockCyclotomicModule P Λ 0 n (n + 1) (by omega) := by
  letI := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
  letI := polynomialModule P Λ 0 n (n + 1) (by omega) (b := n) (by omega) (.inl (by omega))
  exact
    { toFun := resolutionDifferential P Λ n
      map_add' := map_add _
      map_smul' := resolutionDifferential_polynomialRightAction P Λ n }

/-- Bundling over polynomial scalars preserves the underlying differential. -/
@[simp]
theorem resolutionDifferentialPolynomial_apply
    (v : BlockCyclotomicModule P Λ 1 n (n + 1) (by omega)) :
    resolutionDifferentialPolynomial P Λ n v = resolutionDifferential P Λ n v := (rfl)

/-- The reverse resolution map bundled as a map over polynomial scalars. -/
def resolutionIntertwinerMapPolynomial :
    letI := polynomialModule P Λ 0 n (n + 1) (by omega) (b := n) (by omega) (.inl (by omega))
    letI := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
    BlockCyclotomicModule P Λ 0 n (n + 1) (by omega) →ₗ[
      Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ]
        BlockCyclotomicModule P Λ 1 n (n + 1) (by omega) := by
  letI := polynomialModule P Λ 0 n (n + 1) (by omega) (b := n) (by omega) (.inl (by omega))
  letI := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
  exact
    { toFun := resolutionIntertwinerMap P Λ n
      map_add' := map_add _
      map_smul' := resolutionIntertwinerMap_polynomialRightAction P Λ n }

/-- Bundling over polynomial scalars preserves the underlying reverse map. -/
@[simp]
theorem resolutionIntertwinerMapPolynomial_apply
    (v : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega)) :
    resolutionIntertwinerMapPolynomial P Λ n v = resolutionIntertwinerMap P Λ n v := (rfl)

end Resolution

end TauCeti.KLR.BlockCyclotomicModule
