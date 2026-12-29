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

/-- The cyclotomic induction differential has a central monic annihilator on its cokernel.
Its action sends every element of the target into the range of the differential. -/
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
