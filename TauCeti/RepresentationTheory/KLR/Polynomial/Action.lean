/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Filtration
public import TauCeti.RepresentationTheory.KLR.Polynomial.Representation
public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# The filtered polynomial representation

For filtered parameters, an algebra element of degree at most `d` sends a polynomial family
of shifted degree at most `e` to one of shifted degree at most `d + e`. This concerns the
entire presented quiver Hecke algebra, including sums and products of coloured generators.
It equips the polynomial representation with a module filtration, the input for passing its
action to associated graded modules. Equal-colour crossings have negative filtered degree.

The coefficients may be any commutative ring, including rings with zero divisors. The colour
type is finite, as required for the all-sequence presentation; zero strands are allowed.
The crossing factors are those supplied by a linear order on the colours.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3, for the polynomial representation and its coloured degrees.
-/

public section

noncomputable section

open _root_.MvPolynomial TauCeti.BraidGroup

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [LinearOrder I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

private abbrev ρ :=
  polynomialRepresentation P n P.crossingFactor
    (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)

/-- Bounds on the actual algebra action, used to apply the universal property of its filtration. -/
private def actionBounds (d : ℤ) : Submodule k (QuiverHeckeAlgebra P n) :=
  (LinearMap.homogeneousSubmodule (R := k) (S := k)
    (polynomialFamilyFiltration A) (polynomialFamilyFiltration A) d).comap (ρ P n).toLinearMap

private instance : SetLike.GradedMonoid (actionBounds P n) where
  one_mem := by
    simpa only [actionBounds, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_one,
      Module.End.one_eq_id, LinearMap.mem_homogeneousSubmodule] using
      LinearMap.isHomogeneous_id (R := k) (polynomialFamilyFiltration (σ := Fin n) A)
  mul_mem := by
    intro d e a b ha hb
    simp only [actionBounds, Submodule.mem_comap, AlgHom.toLinearMap_apply,
      LinearMap.mem_homogeneousSubmodule] at ha hb ⊢
    simpa only [map_mul, Module.End.mul_eq_comp, add_comm e d] using ha.comp hb

private theorem actionBounds_mono : Monotone (actionBounds P n) := by
  intro d e h a ha
  simp only [actionBounds, Submodule.mem_comap, AlgHom.toLinearMap_apply,
    LinearMap.mem_homogeneousSubmodule, LinearMap.isHomogeneous_def] at ha ⊢
  intro t f hf
  apply polynomialFamilyFiltration_mono A (show t + d ≤ t + e by omega)
  exact ha t f hf

private theorem e_mem_actionBounds (i : Fin n → I) : e (P := P) i ∈ actionBounds P n 0 := by
  simp only [actionBounds, Submodule.mem_comap, AlgHom.toLinearMap_apply,
    LinearMap.mem_homogeneousSubmodule, LinearMap.isHomogeneous_def]
  intro d f hf
  simpa only [ρ, polynomialRepresentation_e_apply, add_zero,
    single_mem_polynomialFamilyFiltration] using (mem_polynomialFamilyFiltration A).mp hf i

private theorem y_mul_e_mem_actionBounds (r : Fin n) (i : Fin n → I) :
    y r * e (P := P) i ∈ actionBounds P n (2 * A.symmetrizer (i r)) := by
  simp only [actionBounds, Submodule.mem_comap, AlgHom.toLinearMap_apply,
    LinearMap.mem_homogeneousSubmodule, LinearMap.isHomogeneous_def]
  intro d f hf
  have h := X_mul_mem_polynomialFiltration A i r
    ((mem_polynomialFamilyFiltration A).mp hf i)
  simpa only [ρ, map_mul, mul_apply_eq_comp, polynomialRepresentation_y_apply,
    polynomialRepresentation_e_apply, ← Pi.single_smul, smul_eq_mul,
    single_mem_polynomialFamilyFiltration] using h

private theorem psi_mul_e_mem_actionBounds (hP : P.IsFiltered)
    (r : Fin (n - 1)) (i : Fin n → I) :
    psi r * e (P := P) i ∈ actionBounds P n
      (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) := by
  simp only [actionBounds, Submodule.mem_comap, AlgHom.toLinearMap_apply,
    LinearMap.mem_homogeneousSubmodule, LinearMap.isHomogeneous_def]
  intro d f hf
  have h := hP.polynomialCrossing_mem_polynomialFiltration i
    (Fin.covBy_of_val_add_one_eq (a := strand r) (b := strandSucc r) (by simp))
    ((mem_polynomialFamilyFiltration A).mp hf i)
  have hdeg : d - (A.symmetrizer (i (strand r)) : ℤ) *
      A.cartan (i (strand r)) (i (strandSucc r)) =
      d + A.crossingDegree (i (strand r)) (i (strandSucc r)) := by
    rw [A.crossingDegree_eq_neg_symmetrizer_mul_cartan]
    ring
  rw [hdeg] at h
  simpa only [ρ, map_mul, mul_apply_eq_comp, polynomialRepresentation_e_apply,
    polynomialRepresentation_psi_single, single_mem_polynomialFamilyFiltration,
    transposition_eq_swap, mk_eq_strand, mk_eq_strandSucc] using h

/-- The polynomial representation is filtered: an algebra element of degree at most `d`
raises the shifted degree of every polynomial family by at most `d`. -/
theorem polynomialRepresentation_mem_polynomialFamilyFiltration (hP : P.IsFiltered)
    {d e : ℤ} {a : QuiverHeckeAlgebra P n}
    (ha : a ∈ degreeFiltration P n d)
    {f : (Fin n → I) → MvPolynomial (Fin n) k}
    (hf : f ∈ polynomialFamilyFiltration A e) :
    polynomialRepresentation P n P.crossingFactor
        (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j) a f ∈
      polynomialFamilyFiltration A (d + e) := by
  have h := ((degreeFiltration_le_iff (actionBounds P n) (actionBounds_mono P n)).mpr
    ⟨e_mem_actionBounds P n, y_mul_e_mem_actionBounds P n,
      psi_mul_e_mem_actionBounds P n hP⟩ d ha)
  rw [actionBounds, Submodule.mem_comap, LinearMap.mem_homogeneousSubmodule,
    LinearMap.isHomogeneous_def] at h
  simpa only [AlgHom.toLinearMap_apply, add_comm e d] using h e f hf

/-- With the ordered-factor polynomial action, the shifted polynomial filtration is a
module filtration over the coloured degree filtration of the quiver Hecke algebra. -/
theorem polynomialRepresentation_isModuleFiltration (hP : P.IsFiltered) :
    letI := Module.compHom ((Fin n → I) → MvPolynomial (Fin n) k)
      (polynomialRepresentation P n P.crossingFactor
        (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)).toRingHom
    IsModuleFiltration (degreeFiltration P n) (fun d ↦ degreeFiltration P n (d - 1))
      (polynomialFamilyFiltration (σ := Fin n) (k := k) A)
      (fun d ↦ polynomialFamilyFiltration A (d - 1)) := by
  let := Module.compHom ((Fin n → I) → MvPolynomial (Fin n) k)
    (polynomialRepresentation P n P.crossingFactor
        (fun i j _ ↦ P.crossingFactor_mul_rename_swap i j)).toRingHom
  let : SetLike.GradedSMul (degreeFiltration P n)
      (polynomialFamilyFiltration (σ := Fin n) (k := k) A) :=
    ⟨by
      intro d e a f ha hf
      exact polynomialRepresentation_mem_polynomialFamilyFiltration P n hP ha hf⟩
  exact IsModuleFiltration.mk_int _ (degreeFiltration_mono P n) _
    (polynomialFamilyFiltration_mono A)

end TauCeti.KLR.QuiverHeckeAlgebra
