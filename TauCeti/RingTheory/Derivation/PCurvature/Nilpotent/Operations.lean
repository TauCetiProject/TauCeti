/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PCurvature.Hom
public import TauCeti.RingTheory.Derivation.PCurvature.Nilpotent
public import TauCeti.RingTheory.Connection.Quotient
public import TauCeti.RingTheory.Connection.Submodule
public import TauCeti.RingTheory.Derivation.PCurvature.TensorProduct
import TauCeti.LinearAlgebra.End.LocallyNilpotent.Hom
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Nilpotence bounds for tensor products, Hom and dual connections

For connections of nilpotence exponents at most `m` and `n`, the tensor product and Hom
connections have exponent at most `m + n - 1` (N. M. Katz, *Nilpotent connections and the
monodromy theorem*, 1970, Proposition 5.7). The two actions on separate factors commute,
so the bounds on products of `p`-curvature operators require no flatness.

For a finite projective module, duality preserves and reflects each exponent bound.
More precisely, the common kernel of the dual words of length `m` is the annihilator of
the `m`-th step of the original `p`-curvature filtration.

Nilpotence of `p`-curvature at a given exponent is also closed under quotients, horizontal
submodules, and kernels of horizontal maps.
-/

public section

namespace TauCeti.ModuleConnection

section TensorHomDual

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  {c : ModuleConnection (KaehlerDifferential.D R A) M}
  {c' : ModuleConnection (KaehlerDifferential.D R A) N} {p m n : ℕ} [ExpChar A p]

/-- The tensor product has nilpotent `p`-curvature of exponent at most `m + n - 1`. -/
theorem IsNilpotentPCurvature.tensor (hc : c.IsNilpotentPCurvature p m)
    (hc' : c'.IsNilpotentPCurvature p n) :
    (c.tensor c').IsNilpotentPCurvature p (m + n - 1) := by
  rw [isNilpotentPCurvature_def, funext (pCurvature_tensor c c' p)]
  exact Module.End.wordKer_rTensor_add_lTensor_eq_top
    ((c.isNilpotentPCurvature_def p m).mp hc) ((c'.isNilpotentPCurvature_def p n).mp hc')

variable [Module.Projective A M] [Module.Finite A M]

/-- The Hom connection has nilpotent `p`-curvature of exponent at most `m + n - 1`. -/
theorem IsNilpotentPCurvature.hom (hc : c.IsNilpotentPCurvature p m)
    (hc' : c'.IsNilpotentPCurvature p n) :
    (c.hom c').IsNilpotentPCurvature p (m + n - 1) := by
  rw [isNilpotentPCurvature_def, funext (pCurvature_hom c c' p)]
  exact Module.End.wordKer_llcomp_sub_lcomp_eq_top
    ((c.isNilpotentPCurvature_def p m).mp hc) ((c'.isNilpotentPCurvature_def p n).mp hc')

variable (c p)

/-- The dual words kill precisely the functionals vanishing on the corresponding step of
the `p`-curvature filtration. -/
theorem wordKer_pCurvature_dual (m : ℕ) :
    Module.End.wordKer (c.dual.pCurvature p) m = (c.pCurvatureFiltration p m).dualAnnihilator := by
  rw [funext (pCurvature_dual c p), Module.End.wordKer_neg, Module.End.wordKer_dualMap,
    pCurvatureFiltration_def]

/-- Duality preserves and reflects nilpotence of `p`-curvature at every exponent. -/
@[simp]
theorem isNilpotentPCurvature_dual_iff (m : ℕ) :
    c.dual.IsNilpotentPCurvature p m ↔ c.IsNilpotentPCurvature p m := by
  rw [isNilpotentPCurvature_def, wordKer_pCurvature_dual, Submodule.dualAnnihilator_eq_top_iff,
    pCurvatureFiltration_eq_bot_iff]

end TensorHomDual

section SubQuot

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  {c : ModuleConnection (KaehlerDifferential.D R A) M} {p m : ℕ} [ExpChar A p]

/-- The quotient of a connection with nilpotent `p`-curvature of exponent at most `m` has
nilpotent `p`-curvature of exponent at most `m`. -/
theorem IsNilpotentPCurvature.quotient (hc : c.IsNilpotentPCurvature p m) (P : Submodule A M)
    (hP : ∀ x ∈ P, P.mkQ.rTensor Ω[A⁄R] (c x) = 0) :
    (c.quotient P hP).IsNilpotentPCurvature p m :=
  hc.of_horizontal_surjective (c.isHorizontal_mkQ P hP) P.mkQ_surjective

/-- A horizontal submodule of a connection with nilpotent `p`-curvature of exponent at most `m` has
nilpotent `p`-curvature of exponent at most `m`. -/
theorem IsNilpotentPCurvature.restrict (hc : c.IsNilpotentPCurvature p m) (P : Submodule A M)
    (hP : Function.Injective (P.subtype.rTensor Ω[A⁄R]))
    (h : ∀ x ∈ P, c x ∈ LinearMap.range (P.subtype.rTensor Ω[A⁄R])) :
    (c.restrict P hP h).IsNilpotentPCurvature p m :=
  hc.of_horizontal_injective (isHorizontal_subtype_restrict hP h) Subtype.val_injective

/-- The kernel connection of a horizontal map out of a connection with nilpotent `p`-curvature of
exponent at most `m` has nilpotent `p`-curvature of exponent at most `m`. -/
theorem IsNilpotentPCurvature.kerConnection {N : Type*} [AddCommGroup N] [Module A N]
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hc : c.IsNilpotentPCurvature p m) (hf : c.IsHorizontal c' f)
    (hr : Function.Injective ((LinearMap.range f).subtype.rTensor Ω[A⁄R]))
    (hk : Function.Injective ((LinearMap.ker f).subtype.rTensor Ω[A⁄R])) :
    (hf.kerConnection hr hk).IsNilpotentPCurvature p m :=
  hc.of_horizontal_injective (hf.isHorizontal_subtype_kerConnection hr hk) Subtype.val_injective

end SubQuot

end TauCeti.ModuleConnection
