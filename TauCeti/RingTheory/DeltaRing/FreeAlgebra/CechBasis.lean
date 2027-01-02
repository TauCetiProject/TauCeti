/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra.CechReduction
public import TauCeti.RingTheory.RingHom.TransportBasis

/-!
# Basis over relative Frobenius for the reduced Čech algebra

The basis is indexed by exponents strictly below p, with finite support
across all vertices and all delta iterates. Under a simplex map the exponent
vectors are pushed forward. This allows collisions of vertices, so the
result need not be a basis vector for a codegeneracy.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.FreeDeltaAlgebra

variable (p : ℕ) (A S : Type*) [CommRing A]

local notation "D" => reducedCech p A S
local notation "R" => A ⧸ Ideal.span {(p : A)}
local notation "V" i:max => Fin (SimplexCategory.len i + 1) × (S × ℕ)
local notation "E" i:max => reducedCechEquiv p A S i
local notation "φ" i:max => AlgHom.toRingHom
  (CommAlgCat.Hom.hom (NatTrans.app (reducedCechSubst p A S) i))

theorem reducedCechEquiv_symm_expand (i : SimplexCategory) (x : MvPolynomial (V i) R) :
    (E i).symm (MvPolynomial.expand p x) = (φ i) ((E i).symm x) := by
  apply (E i).injective
  change (E i) ((E i).symm _) = (E i) (((reducedCechSubst p A S).app i).hom _)
  rw [AlgEquiv.apply_symm_apply, reducedCechEquiv_subst, AlgEquiv.apply_symm_apply]

variable [NeZero p]

/-- A basis in vertex coordinates for restriction by the relative Frobenius. -/
def reducedCechBasis (i : SimplexCategory) :
    @Module.Basis (V i →₀ Fin p) ((D).obj i) ((D).obj i) _ _ (φ i).toAlgebra.toModule :=
  RingHom.transportBasis (E i).symm.toRingEquiv (E i).symm.toRingEquiv
    (f := (MvPolynomial.expand p : MvPolynomial (V i) R →ₐ[R] _).toRingHom)
    (g := φ i) (reducedCechEquiv_symm_expand p A S i)
    (TauCeti.MvPolynomial.basisExpand (V i) R p)

/-- Formula for the basis in polynomial coordinates. -/
theorem reducedCechEquiv_basis (i : SimplexCategory) (a : V i →₀ Fin p) :
    (E i) (reducedCechBasis p A S i a) =
      MvPolynomial.monomial (a.mapRange Fin.val (Fin.val_zero p)) 1 := by
  rw [reducedCechBasis, RingHom.transportBasis_apply, TauCeti.MvPolynomial.basisExpand_apply]
  exact (E i).apply_symm_apply _

theorem reducedCechBasis_zero (i : SimplexCategory) : reducedCechBasis p A S i 0 = 1 := by
  apply (E i).injective
  rw [reducedCechEquiv_basis, map_one (E i), Finsupp.mapRange_zero, ← MvPolynomial.C_apply,
    MvPolynomial.C_1]

/-- All simplex maps, including codegeneracies, act by summing exponents
over fibres before any further decomposition in the basis. -/
theorem reducedCechEquiv_map_basis {i j : SimplexCategory} (f : i ⟶ j) (a : V i →₀ Fin p) :
    (E j) (((D).map f).hom (reducedCechBasis p A S i a)) =
      MvPolynomial.monomial ((a.mapRange Fin.val (Fin.val_zero p)).mapDomain
        (Prod.map f.toOrderHom id)) 1 := by
  rw [reducedCechEquiv_map, reducedCechEquiv_basis, MvPolynomial.rename_monomial]

end TauCeti.FreeDeltaAlgebra
