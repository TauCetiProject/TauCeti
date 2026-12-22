/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Frobenius.Hypersurface
public import TauCeti.RingTheory.MvPolynomial.Quotient.Root.Trace
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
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
with its derived `A`-linear dual `RHom_A(A_m, A)`. The theorem
`MonomialRootAlgebra.monomial_root_duality` states this derived duality: an `A`-linear map
`τ : A_m → A`, given on coordinate monomials by dividing exponents by `p ^ m` when all are
divisible and by zero otherwise, whose multiplication adjoint `x ↦ (y ↦ τ (x y))` is bijective,
together with the vanishing of `Extᵏ_A(A_m, A)` for `k > 0`.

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
local notation "π" => Ideal.Quotient.mk (Ideal.span {∏ i : σ, (X i : MvPolynomial σ (ZMod p))})

/-- The `m`-th root stage is the hypersurface ring with scalars restricted along the `m`-fold
Frobenius, as an object of `ModuleCat`. -/
noncomputable def rootModuleIso (m : ℕ) :
    rootModule (p := p) (σ := σ) m ≅
      (ModuleCat.restrictScalars (iterateFrobenius A p m)).obj (ModuleCat.of A A) :=
  (RingHom.restrictScalarsIsoOfAddEquiv (iterateFrobenius A p m) (Z := ModuleCat.of A A)
    (toRoot m) fun b z ↦ by rw [smul_toRoot, iterateFrobenius_def, smul_eq_mul]).symm

/-- The isomorphism `rootModuleIso` sends a root-stage element to its underlying quotient
class. -/
@[simp]
theorem rootModuleIso_hom_toRoot (m : ℕ) (a : A) :
    (rootModuleIso (p := p) (σ := σ) m).hom (toRoot m a) = a :=
  (RingHom.restrictScalarsIsoOfAddEquiv_inv_apply _ _ _ _).trans ((toRoot m).symm_apply_apply a)

/-- The inverse of `rootModuleIso` regards a quotient class as a root-stage element. -/
@[simp]
theorem rootModuleIso_inv_apply (m : ℕ) (a : A) :
    (rootModuleIso (p := p) (σ := σ) m).inv a = toRoot m a :=
  RingHom.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _ _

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

/-- **Derived duality of the root stages** of `A = 𝔽_p[tᵢ : i ∈ σ] / (∏ᵢ tᵢ)`. For every `m`
there is an `A`-linear map `τ : A_m → A` sending `t ^ e` to `t ^ (e / p ^ m)` when `p ^ m`
divides every exponent and to zero otherwise, whose multiplication adjoint
`x ↦ (y ↦ τ (x y))` is bijective, and `Extᵏ_A(A_m, A) = 0` for every `k > 0`. Thus
multiplication followed by `τ` identifies `A_m` with `RHom_A(A_m, A)`. The map `τ` is
`MonomialRootAlgebra.projectionTrace` and the adjoint is `MonomialRootAlgebra.projectionPairing`.
-/
theorem monomial_root_duality (m : ℕ) :
    ∃ τ : rootStage (p := p) (σ := σ) m →ₗ[A] A,
      (∀ e : σ → ℕ, τ (toRoot m (∏ i, π (X i) ^ e i)) =
          if ∀ i, p ^ m ∣ e i then ∏ i, π (X i) ^ (e i / p ^ m) else 0) ∧
      (∃ adj : rootStage (p := p) (σ := σ) m →ₗ[A] rootStage m →ₗ[A] A,
        (∀ x y, adj x y = τ (toRoot m ((toRoot m).symm x * (toRoot m).symm y))) ∧
          Function.Bijective adj) ∧
      ∀ k : ℕ, 0 < k → Subsingleton (Abelian.Ext (rootModule (p := p) (σ := σ) m)
        (ModuleCat.of A A) k) := by
  refine ⟨projectionTrace m, projectionTrace_toRoot_prod_mk_X_pow m,
    ⟨projectionPairing m, fun x y ↦ ?_, LinearMap.IsPerfPair.bijective_left _⟩,
    fun k hk ↦ subsingleton_ext_rootModule m _ hk⟩
  obtain ⟨a, rfl⟩ := (toRoot m).surjective x
  obtain ⟨b, rfl⟩ := (toRoot m).surjective y
  rw [projectionPairing_toRoot, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

end MonomialRootAlgebra

end TauCeti
