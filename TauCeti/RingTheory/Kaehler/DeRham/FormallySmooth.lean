/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# The de Rham complex of a formally smooth extension

Let `B` be a formally smooth `A`-algebra over a base ring `R`. The map `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]` has
a `B`-linear retraction, so it induces an injection of exterior algebras over `B`. Hence the
pullback of differential forms from `A` to `B` is injective when `Ω[A⁄R]` is projective and `A → B`
is injective. This applies to formally étale extensions, and so to every separable algebraic
extension of fields, finite or not.

## Main results

* `TauCeti.KaehlerDeRham.map_toAlgHom_injective_of_formallySmooth`: the pullback of differential
  forms to a formally smooth extension is injective.
* `TauCeti.KaehlerDeRham.extDeriv_eq_zero_iff_map_toAlgHom_of_formallySmooth`: a differential form
  is closed if and only if its pullback to a faithful formally smooth extension is closed.

## References

* The Stacks Project, Tag 00S2, for the Jacobi–Zariski sequence, which gives the retraction of
  `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]`.
-/

public section

open KaehlerDifferential TensorProduct

namespace TauCeti.KaehlerDeRham

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]

/-- **Injectivity of the pullback of forms along a formally smooth extension.** If `B` is a faithful
formally smooth `A`-algebra and `Ω[A⁄R]` is projective, then `⋀_A Ω[A⁄R] → ⋀_B Ω[B⁄R]` is
injective. -/
theorem map_toAlgHom_injective_of_formallySmooth [Algebra.FormallySmooth A B]
    [Module.Projective A Ω[A⁄R]] [FaithfulSMul A B] :
    Function.Injective (map (IsScalarTower.toAlgHom R A B)) := by
  -- The pullback is the composite
  -- `⋀_A Ω[A⁄R] → B ⊗[A] ⋀_A Ω[A⁄R] ≃ ⋀_B (B ⊗[A] Ω[A⁄R]) → ⋀_B Ω[B⁄R]`.
  have hmap (x : ExteriorAlgebra A Ω[A⁄R]) : map (IsScalarTower.toAlgHom R A B) x =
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
  intro x y h
  rw [hmap, hmap] at h
  exact Module.Flat.tensorProduct_mk_injective A _ B
    ((ExteriorAlgebra.baseChangeEquiv A Ω[A⁄R] B).injective
      (ExteriorAlgebra.map_injective (exists_retraction_mapBaseChange R A B) h))

/-- Under a faithful formally smooth extension with projective `Ω[A⁄R]`, pullback of differential
forms reflects equality. -/
theorem map_toAlgHom_inj_of_formallySmooth [Algebra.FormallySmooth A B]
    [Module.Projective A Ω[A⁄R]] [FaithfulSMul A B] {x y : ExteriorAlgebra A Ω[A⁄R]} :
    map (IsScalarTower.toAlgHom R A B) x = map (IsScalarTower.toAlgHom R A B) y ↔ x = y :=
  (map_toAlgHom_injective_of_formallySmooth (R := R) (A := A) (B := B)).eq_iff

/-- Under a faithful formally smooth extension with projective `Ω[A⁄R]`, a differential form
vanishes if and only if its pullback vanishes. -/
theorem map_toAlgHom_eq_zero_iff_of_formallySmooth [Algebra.FormallySmooth A B]
    [Module.Projective A Ω[A⁄R]] [FaithfulSMul A B] {x : ExteriorAlgebra A Ω[A⁄R]} :
    map (IsScalarTower.toAlgHom R A B) x = 0 ↔ x = 0 := by
  rw [← map_zero (map (IsScalarTower.toAlgHom R A B)),
    map_toAlgHom_inj_of_formallySmooth]

/-- A differential form on `A` is closed if and only if its pullback to a faithful formally smooth
extension `B` is closed, when `Ω[A⁄R]` is projective. -/
theorem extDeriv_eq_zero_iff_map_toAlgHom_of_formallySmooth [Algebra.FormallySmooth A B]
    [Module.Projective A Ω[A⁄R]] [FaithfulSMul A B] {x : ExteriorAlgebra A Ω[A⁄R]} :
    extDeriv R A x = 0 ↔ extDeriv R B (map (IsScalarTower.toAlgHom R A B) x) = 0 := by
  rw [← map_toAlgHom_eq_zero_iff_of_formallySmooth (R := R) (A := A) (B := B),
    (map (IsScalarTower.toAlgHom R A B)).map_d x]

end TauCeti.KaehlerDeRham
