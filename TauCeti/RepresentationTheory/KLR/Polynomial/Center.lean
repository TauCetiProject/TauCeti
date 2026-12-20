/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Scalars
public import TauCeti.RepresentationTheory.KLR.Polynomial.Representation

/-!
# Centrality of polynomial families in the quiver Hecke algebra

Evaluation embeds the product of polynomial rings indexed by colour sequences into the
quiver Hecke algebra. Its inverse image of the centre consists exactly of the families
invariant under simultaneous permutation of variables and sequence labels. Thus no
additional polynomial families become central after imposing the quiver Hecke relations.

The converse centrality criterion uses the polynomial representation only to test
commutation with crossings. It does not require faithfulness of that representation,
homogeneous parameters, or a domain as coefficient ring.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3, for the description of the centre by invariant polynomial families.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [Fintype I] [decI : DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

/-- Polynomial families embed in the quiver Hecke algebra by evaluation at the dots. -/
theorem polynomialFamilyMap_injective : Function.Injective (polynomialFamilyMap P n) := by
  intro f g h
  funext i
  apply orderedProdEval_y_mul_e_injective P n i
  simpa only [polynomialFamilyMap_mul_e] using congrArg (fun a => a * e i) h

/-- A polynomial family commutes with all crossings exactly when it is invariant under
simultaneous permutation of variables and sequence labels. -/
theorem commute_polynomialFamilyMap_psi_iff
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    (∀ r, Commute (polynomialFamilyMap P n f) (psi r)) ↔
      f ∈ invariantPolynomialFamilies I (Fin n) k := by
  classical
  constructor
  · intro h
    let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
    rw [mem_invariantPolynomialFamilies_iff_adjacent]
    intro r i
    rw [transposition_eq_swap]
    apply (P.polynomialCrossing_mul_family_iff f i (strand_ne_strandSucc r)).mp
    intro p
    have heq := congrArg
      (fun a => polynomialRepresentation P n P.crossingFactor
        (fun a b _ => P.crossingFactor_mul_rename_swap a b)
        a (Pi.single i p) (i ∘ transposition r)) (h r).eq
    -- The temporary order supplies regular crossing factors; its equality decision
    -- must agree with the one already used by the presented algebra.
    have hdec : (fun a b : I => LinearOrder.toDecidableEq a b) = decI :=
      Subsingleton.elim _ _
    rw [hdec]
    simpa [polynomialFamilyMap_apply, map_sum, map_mul, mul_apply_eq_comp,
      Finset.sum_apply, LinearMap.sum_apply, Pi.single_apply, Function.comp_assoc,
      ← Equiv.Perm.coe_mul, transposition_mul_self, transposition_eq_swap] using heq.symm
  · intro hf r
    exact commute_polynomialFamilyMap_psi hf r

/-- A polynomial family evaluates to a central element exactly when it is invariant. -/
@[simp]
theorem polynomialFamilyMap_mem_center_iff
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialFamilyMap P n f ∈ Subalgebra.center k (QuiverHeckeAlgebra P n) ↔
      f ∈ invariantPolynomialFamilies I (Fin n) k := by
  refine ⟨fun h => (commute_polynomialFamilyMap_psi_iff P n f).mp fun r => ?_,
    polynomialFamilyMap_mem_center⟩
  exact (Subalgebra.mem_center_iff.mp h (psi r)).symm

/-- The polynomial part of the centre is precisely the invariant-family algebra. -/
@[simp]
theorem comap_center_polynomialFamilyMap :
    (Subalgebra.center k (QuiverHeckeAlgebra P n)).comap (polynomialFamilyMap P n) =
      invariantPolynomialFamilies I (Fin n) k := by
  ext f
  exact polynomialFamilyMap_mem_center_iff P n f

end TauCeti.KLR.QuiverHeckeAlgebra
