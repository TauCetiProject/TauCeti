/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.RingTheory.KoszulComplex.Basic

/-!
# Leibniz rules for exterior multiplication and the Koszul differential

The derivation action `exteriorPower.lieMap n f` of an endomorphism `f` on the exterior powers of
a module over a commutative ring satisfies Leibniz rules with exterior multiplication by a vector
(`TauCeti.ExteriorAlgebra.wedgeLeft`) and with the contraction by a linear functional
(`TauCeti.koszulDifferential`):

* `exteriorPower.lieMap_wedgeLeft`: `D (m ∧ x) = f m ∧ x + m ∧ D x`;
* `exteriorPower.lieMap_koszulDifferential`: `D (ι_φ y) = ι_φ (D y) - ι_{φ ∘ f} y`.
-/

public section

open Module

/-- **The Leibniz rule for exterior multiplication by a vector**: the derivation action of an
endomorphism `f` on `m ∧ x` is `f m ∧ x + m ∧ f x`. This is the case of
`exteriorPower.lieMap_wedge` for `TauCeti.ExteriorAlgebra.wedgeLeft`, whose target degree is
`n + 1` rather than `1 + n`. -/
theorem exteriorPower.lieMap_wedgeLeft {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : Module.End R M) (m : M) (n : ℕ) (x : ⋀[R]^n M) :
    lieMap (n + 1) f (TauCeti.ExteriorAlgebra.wedgeLeft m n x) =
      TauCeti.ExteriorAlgebra.wedgeLeft (f m) n x +
        TauCeti.ExteriorAlgebra.wedgeLeft m n (lieMap n f x) :=
  Subtype.ext <| by
    simp only [← ExteriorAlgebra.derivationOfEnd_apply_coe,
      TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, Submodule.coe_add,
      TauCeti.derivationLieAlgebra.leibniz, ExteriorAlgebra.derivationOfEnd_ι]

/-- **The Leibniz rule for contraction**: the derivation action `D` of an endomorphism `f` and the
contraction `ι_φ` by a linear functional `φ` (`TauCeti.koszulDifferential`) satisfy
`D (ι_φ y) = ι_φ (D y) - ι_{φ ∘ f} y`. -/
theorem exteriorPower.lieMap_koszulDifferential {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : Module.End R M) (φ : Module.Dual R M) (n : ℕ) (y : ⋀[R]^(n + 1) M) :
    lieMap n f (TauCeti.koszulDifferential φ n y) =
      TauCeti.koszulDifferential φ n (lieMap (n + 1) f y) -
        TauCeti.koszulDifferential (φ ∘ₗ f) n y := by
  refine Subtype.ext ?_
  simp only [← ExteriorAlgebra.derivationOfEnd_apply_coe,
    TauCeti.coe_koszulDifferential_apply, Submodule.coe_sub]
  -- the identity holds on the whole exterior algebra, by induction on `ι m * x`
  generalize (y : ExteriorAlgebra R M) = x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | ι_mul x m hx =>
    simp only [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul,
      TauCeti.derivationLieAlgebra.leibniz, ExteriorAlgebra.derivationOfEnd_ι, map_add, hx,
      LinearMap.comp_apply, mul_sub]
    abel
