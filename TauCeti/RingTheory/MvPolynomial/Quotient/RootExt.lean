/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Frobenius.Hypersurface
public import TauCeti.RingTheory.MvPolynomial.Quotient.RootTrace
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Higher Ext of the root stages of a normal-crossing hypersurface

Let `A = 𝔽_p[tᵢ : i ∈ σ] / (∏ᵢ tᵢ)` for a finite nonempty coordinate type `σ`. The root stage
`MonomialRootAlgebra.rootModule m` is `A` with scalars restricted along the `m`-fold Frobenius.
This file identifies it with the module restricted along `iterateFrobenius`
(`MonomialRootAlgebra.rootModuleIso`). Hence it is Gorenstein-projective over `A`, and its
positive Ext groups into any projective `A`-module vanish
(`MonomialRootAlgebra.subsingleton_ext_rootModule`).

With target `A` itself, this vanishing and the perfect projection pairing
`MonomialRootAlgebra.projectionPairing` say that the projection trace identifies the root stage
with its derived `A`-linear dual `RHom_A(A_m, A)`.

## Reference

* B. Zavyalov, *Mod-p Poincaré Duality in p-adic Analytic Geometry*,
  [Theorem 4.3.2](https://arxiv.org/abs/2111.01830v3).
-/

public section

open CategoryTheory _root_.MvPolynomial

namespace TauCeti

namespace MonomialRootAlgebra

variable {p : ℕ} {σ : Type*} [Fintype σ] [Nonempty σ] [Fact p.Prime]

local notation "A" => MonomialRootAlgebra (ZMod p) σ

/-- The `m`-th root stage is the hypersurface ring with scalars restricted along the `m`-fold
Frobenius, as an object of `ModuleCat`. -/
noncomputable def rootModuleIso (m : ℕ) :
    rootModule (p := p) (σ := σ) m ≅
      (ModuleCat.restrictScalars (iterateFrobenius A p m)).obj (ModuleCat.of A A) where
  hom := ModuleCat.ofHom (X := rootModule (p := p) (σ := σ) m)
    (Y := (ModuleCat.restrictScalars (iterateFrobenius A p m)).obj (ModuleCat.of A A))
    { toFun := (toRoot m).symm
      map_add' := map_add (toRoot m).symm
      map_smul' := fun a x ↦ by
        obtain ⟨b, rfl⟩ := (toRoot m).surjective x
        rw [smul_toRoot, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, RingHom.id_apply]
        exact ((ModuleCat.restrictScalars.smul_def (M := ModuleCat.of A A) _ a b).trans
          (by rw [iterateFrobenius_def, smul_eq_mul])).symm }
  inv := ModuleCat.ofHom (X := (ModuleCat.restrictScalars (iterateFrobenius A p m)).obj
      (ModuleCat.of A A)) (Y := rootModule (p := p) (σ := σ) m)
    { toFun := toRoot m
      map_add' := map_add (toRoot m)
      map_smul' := fun a (b : A) ↦ by
        -- The restricted action on `A` multiplies by the Frobenius power of the scalar.
        change toRoot m (iterateFrobenius A p m a * b) = a • toRoot m b
        rw [smul_toRoot, iterateFrobenius_def] }
  hom_inv_id := by ext x; exact (toRoot m).apply_symm_apply x
  inv_hom_id := by ext a; exact (toRoot m).symm_apply_apply a

/-- The isomorphism `rootModuleIso` sends a root-stage element to its underlying quotient
class. -/
@[simp]
theorem rootModuleIso_hom_toRoot (m : ℕ) (a : A) :
    (rootModuleIso (p := p) (σ := σ) m).hom (toRoot m a) = a :=
  (toRoot m).symm_apply_apply a

/-- The inverse of `rootModuleIso` regards a quotient class as a root-stage element. -/
@[simp]
theorem rootModuleIso_inv_apply (m : ℕ) (a : A) :
    (rootModuleIso (p := p) (σ := σ) m).inv a = toRoot m a :=
  (rfl)

/-- All positive Ext groups from a root stage of the normal-crossing hypersurface into a
projective module vanish. With target the hypersurface ring itself, this is the vanishing of
`Extᵏ_A(A_m, A)` for `k > 0`. -/
theorem subsingleton_ext_rootModule (m : ℕ) (Q : ModuleCat A) [Module.Projective A Q]
    {k : ℕ} (hk : 0 < k) :
    Subsingleton (Abelian.Ext (rootModule (p := p) (σ := σ) m) Q k) := by
  have hw : (∏ i : σ, (X i : MvPolynomial σ (ZMod p))) ∈ nonZeroDivisors _ :=
    isRegular_iff_mem_nonZeroDivisors.mp (isRegular_prod_X Finset.univ)
  have := subsingleton_ext_restrictScalars_iterateFrobenius_quotient p (ZMod p) hw m Q hk
  exact (extAddEquivOfIso (rootModuleIso m) (Iso.refl Q) k).toEquiv.subsingleton

end MonomialRootAlgebra

end TauCeti
