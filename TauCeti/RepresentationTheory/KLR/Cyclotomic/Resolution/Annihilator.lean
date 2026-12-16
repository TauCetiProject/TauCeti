/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Polynomial
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Integral
import TauCeti.Algebra.Polynomial.Center

/-!
# A monic annihilator for the cyclotomic induction presentation

The extra dot on the initial-block partial cyclotomic quotient acts as the polynomial
variable. After projection to the full cyclotomic algebra, a polynomial over the coefficient
ring acts by right multiplication by its value at that dot. Dot integrality therefore gives
a central monic polynomial whose action lands in the image of the resolution differential.
Equivalently, it annihilates the polynomial-module cokernel of the differential.

This supplies the monic-annihilator input to projectivity descent from polynomial scalars
to the smaller cyclotomic algebra. It requires neither projectivity of the presenting modules
nor injectivity of the differential, and holds over every commutative coefficient ring and
for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Lemmas 4.18–4.19.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open QuiverHeckeAlgebra Polynomial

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
    rw [map_C, polynomialRightAction_C, MulOpposite.algebraMap_apply,
      ← AlgHom.commutes (CyclotomicQuiverHeckeAlgebra.mkAlgHom (P := P) (n := n) (Λ := Λ)),
      rightAction_mkAlgHom_mk, AlgHom.commutes, aeval_C]
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq, mul_add]
  | monomial d c hp =>
    rw [pow_succ, ← mul_assoc, ← X_mul, Polynomial.map_mul, map_X, map_mul,
      mul_apply_eq_comp, polynomialRightAction_X, hp, disjointBlockRight_mk, blockMap_y,
      X_mul]
    simp only [map_mul, map_pow, aeval_C, aeval_X, Fin.val_zero, Nat.add_zero, mul_assoc]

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

/-- The cyclotomic induction differential has a central monic annihilator on its cokernel.
The annihilator has coefficients in the original coefficient ring, so no commutativity of
the smaller cyclotomic algebra, homogeneity or field hypothesis is needed. -/
theorem exists_monic_polynomialRightAction_mem_range_resolutionDifferential (n : ℕ) :
    ∃ p : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ,
      p.Monic ∧ (∀ q, Commute p q) ∧
        ∀ v : BlockCyclotomicModule P Λ 0 n (n + 1) (by omega),
          polynomialRightAction P Λ 0 n (n + 1) (by omega) (b := n) (by omega)
            (.inl (by omega)) p v ∈ LinearMap.range (resolutionDifferential P Λ n) := by
  obtain ⟨p, hp, hpy⟩ :=
    CyclotomicQuiverHeckeAlgebra.exists_monic_forall_aeval_mkAlgHom_y_eq_zero P Λ n
  refine ⟨p.map (algebraMap k _), hp.map _, ?_, ?_⟩
  · intro q
    apply Commute.symm
    apply (Subalgebra.mem_center_iff (R := k)).mp
    apply (Polynomial.mem_center_iff _).mpr
    intro d
    rw [coeff_map]
    exact Subalgebra.algebraMap_mem _ _
  · intro v
    rw [range_resolutionDifferential, LinearMap.mem_ker,
      toCyclotomic_polynomialRightAction_map_algebraMap P Λ _ _ le_rfl, hpy (n + 1) (by omega),
      mul_zero]

end TauCeti.KLR.BlockCyclotomicModule
