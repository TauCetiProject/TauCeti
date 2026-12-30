/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# The pullback of differential forms and base change

Let `B` be an algebra over an `R`-algebra `A`. The pullback of differential forms
`⋀_A Ω[A⁄R] → ⋀_B Ω[B⁄R]` factors through the base change `B ⊗[A] ⋀_A Ω[A⁄R]`, which is the exterior
algebra of `B ⊗[A] Ω[A⁄R]` over `B`. So its kernel can be computed from the `B`-linear map
`B ⊗[A] Ω[A⁄R] → Ω[B⁄R]`.

## Main results

* `TauCeti.KaehlerDeRham.map_toAlgHom_eq_map_mapBaseChange`: the pullback of forms in terms of
  the map `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]`.
-/

public section

open KaehlerDifferential TensorProduct

namespace TauCeti.KaehlerDeRham

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]

/-- The pullback of forms along `A → B` is the composite
`⋀_A Ω[A⁄R] → B ⊗[A] ⋀_A Ω[A⁄R] ≃ ⋀_B (B ⊗[A] Ω[A⁄R]) → ⋀_B Ω[B⁄R]`. -/
theorem map_toAlgHom_eq_map_mapBaseChange (x : ExteriorAlgebra A Ω[A⁄R]) :
    map (IsScalarTower.toAlgHom R A B) x =
      ExteriorAlgebra.map (mapBaseChange R A B)
        (ExteriorAlgebra.baseChangeEquiv A Ω[A⁄R] B (1 ⊗ₜ x)) := by
  induction x using inductionOn with
  | algebraMap a => simp
  | ι_D a =>
    rw [map_ι, mapSemilinear_D]
    simp [ExteriorAlgebra.baseChangeEquiv_apply]
  | mul x y hx hy =>
    simp only [← Algebra.TensorProduct.includeRight_apply, map_mul] at hx hy ⊢
    rw [hx, hy]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

end TauCeti.KaehlerDeRham
