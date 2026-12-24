/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.RingTheory.JetAlgebra.Truncation

/-!
# The arc algebra of a polynomial ring

An arc in the affine space with coordinates `Xᵢ`, `i : σ`, is a family of power series, so the arc
space is again an affine space, with coordinates the coefficients `Xᵢ⁽ᵏ⁾` for `i : σ` and `k : ℕ`:
the arc algebra of `MvPolynomial σ R` is the polynomial ring on `σ × ℕ`. In particular it is a
domain when `R` is. In the same way, the arc algebra of the symmetric algebra of a free module `M`
is a polynomial ring in the coordinates `(ι bᵢ)⁽ᵏ⁾` for a basis `b` of `M`.

## Main definitions

* `TauCeti.ArcAlgebra.mvPolynomialEquiv`: the arc algebra of `MvPolynomial σ R` is
  `MvPolynomial (σ × ℕ) R`.
* `TauCeti.ArcAlgebra.symmetricAlgebraEquiv`: the arc algebra of `SymmetricAlgebra R M` is
  `MvPolynomial (κ × ℕ) R`, for a basis of `M` indexed by `κ`.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, 335–361, 2007.
-/

public section

noncomputable section

namespace TauCeti

variable {R : Type*} [CommRing R]

namespace ArcAlgebra

open HasseSchmidtAlgebra MvPolynomial

variable {σ : Type*}

variable (R σ) in
/-- **The arc algebra of a polynomial ring** is the polynomial ring on the coefficients of the
coordinates of the arc: the jet coordinate `Xᵢ⁽ᵏ⁾` corresponds to the variable `X (i, k)`. -/
def mvPolynomialEquiv : ArcAlgebra R (MvPolynomial σ R) ≃ₐ[R] MvPolynomial (σ × ℕ) R :=
  AlgEquiv.ofAlgHom
    ((homEquiv R _ _).symm (aeval fun i ↦ PowerSeries.mk fun k ↦ X (i, k)))
    (aeval fun p ↦ jetCoord R ⊤ (X p.1) p.2)
    (by ext p; simp)
    (by
      apply (homEquiv R _ _).injective
      ext i k
      simp)

@[simp]
theorem mvPolynomialEquiv_jetCoord_X (i : σ) (k : ℕ) :
    mvPolynomialEquiv R σ (jetCoord R ⊤ (X i) k) = X (i, k) := by
  simp [mvPolynomialEquiv]

@[simp]
theorem mvPolynomialEquiv_symm_X (p : σ × ℕ) :
    (mvPolynomialEquiv R σ).symm (X p) = jetCoord R ⊤ (X p.1) p.2 := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquiv_jetCoord_X]

/-- The inverse of `TauCeti.ArcAlgebra.mvPolynomialEquiv` evaluates polynomials at the jet
coordinates of the variables. -/
theorem mvPolynomialEquiv_symm_apply (P : MvPolynomial (σ × ℕ) R) :
    (mvPolynomialEquiv R σ).symm P = aeval (fun p : σ × ℕ ↦ jetCoord R ⊤ (X p.1) p.2) P :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (mvPolynomialEquiv R σ).symm.toAlgHom)
    (g := aeval fun p : σ × ℕ ↦ jetCoord R ⊤ (X p.1) p.2) fun p ↦ by simp) P

instance [NoZeroDivisors R] : NoZeroDivisors (ArcAlgebra R (MvPolynomial σ R)) :=
  (mvPolynomialEquiv R σ).injective.noZeroDivisors _ (map_zero _) (map_mul _)

instance [IsDomain R] : IsDomain (ArcAlgebra R (MvPolynomial σ R)) :=
  (mvPolynomialEquiv R σ).toMulEquiv.isDomain _

/-! ### The arc algebra of a symmetric algebra -/

section SymmetricAlgebra

variable {M κ : Type*} [AddCommGroup M] [Module R M]

/-- **The arc algebra of the symmetric algebra of a free module** with basis `b` is the polynomial
ring on the jet coordinates `(ι bᵢ)⁽ᵏ⁾`. -/
def symmetricAlgebraEquiv (b : Module.Basis κ R M) :
    ArcAlgebra R (SymmetricAlgebra R M) ≃ₐ[R] MvPolynomial (κ × ℕ) R :=
  (mapEquiv ⊤ (SymmetricAlgebra.equivMvPolynomial b)).trans (mvPolynomialEquiv R κ)

@[simp]
theorem symmetricAlgebraEquiv_jetCoord_ι (b : Module.Basis κ R M) (i : κ) (k : ℕ) :
    symmetricAlgebraEquiv b (jetCoord R ⊤ (SymmetricAlgebra.ι R M (b i)) k) = X (i, k) := by
  simp [symmetricAlgebraEquiv]

@[simp]
theorem symmetricAlgebraEquiv_symm_X (b : Module.Basis κ R M) (p : κ × ℕ) :
    (symmetricAlgebraEquiv b).symm (X p) =
      jetCoord R ⊤ (SymmetricAlgebra.ι R M (b p.1)) p.2 := by
  rw [AlgEquiv.symm_apply_eq, symmetricAlgebraEquiv_jetCoord_ι]

/-- The inverse of `TauCeti.ArcAlgebra.symmetricAlgebraEquiv` evaluates polynomials at the jet
coordinates of the generators. -/
theorem symmetricAlgebraEquiv_symm_apply (b : Module.Basis κ R M) (P : MvPolynomial (κ × ℕ) R) :
    (symmetricAlgebraEquiv b).symm P =
      aeval (fun p : κ × ℕ ↦ jetCoord R ⊤ (SymmetricAlgebra.ι R M (b p.1)) p.2) P :=
  DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (symmetricAlgebraEquiv b).symm.toAlgHom)
    (g := aeval _) fun p ↦ by simp) P

instance [NoZeroDivisors R] [Module.Free R M] :
    NoZeroDivisors (ArcAlgebra R (SymmetricAlgebra R M)) :=
  (symmetricAlgebraEquiv (Module.Free.chooseBasis R M)).injective.noZeroDivisors _
    (map_zero _) (map_mul _)

instance [IsDomain R] [Module.Free R M] : IsDomain (ArcAlgebra R (SymmetricAlgebra R M)) :=
  (symmetricAlgebraEquiv (Module.Free.chooseBasis R M)).toMulEquiv.isDomain _

end SymmetricAlgebra

end ArcAlgebra

end TauCeti
