/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.MapSemilinear
public import TauCeti.RingTheory.Dagger.Omega.Map

/-!
# Exterior forms of universally finite differentials

Records degreewise vanishing and functorial pullback `formsMap` for exterior powers
`⋀[A]^q (Omega R A)` without requiring the exterior derivative or the de Rham complex: over a
complete ultrametric normed field `K`, the exterior powers of `Omega K (washnitzerAlgebra σ K)`
vanish in degrees strictly above `Nat.card σ`, and every homomorphism `f : A →ₐ[K] B` into a
`K`-dagger algebra induces `formsMap f q : ⋀[A]^q (Omega K A) →ₗ[K] ⋀[B]^q (Omega K B)`.
-/

public section

namespace TauCeti.Dagger.Omega

section Functoriality

variable {K A B C : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
  [IsDaggerAlgebra K B] [IsDaggerAlgebra K C]

/-- The `K`-linear pullback of overconvergent `q`-forms along `f : A →ₐ[K] B`. -/
noncomputable def formsMap (f : A →ₐ[K] B) (q : ℕ) :
    ⋀[A]^q (Omega K A) →ₗ[K] ⋀[B]^q (Omega K B) where
  toFun := exteriorPower.mapSemilinear q (mapSemilinear f)
  map_add' := map_add _
  map_smul' r ω := by
    have hfr : f.toRingHom (algebraMap K A r) = algebraMap K B r := f.commutes r
    rw [← algebraMap_smul A r ω, LinearMap.map_smulₛₗ, hfr, algebraMap_smul, RingHom.id_apply]

theorem formsMap_apply (f : A →ₐ[K] B) (q : ℕ) (ω : ⋀[A]^q (Omega K A)) :
    formsMap f q ω = exteriorPower.mapSemilinear q (mapSemilinear f) ω := (rfl)

@[simp] theorem formsMap_id [IsDaggerAlgebra K A] (q : ℕ) :
    formsMap (AlgHom.id K A) q = LinearMap.id :=
  LinearMap.ext fun ω ↦ (congrArg (exteriorPower.mapSemilinear q · ω) mapSemilinear_id).trans
    (exteriorPower.mapSemilinear_id_apply q ω)

@[simp] theorem formsMap_comp (g : B →ₐ[K] C) (f : A →ₐ[K] B) (q : ℕ) :
    formsMap (g.comp f) q = (formsMap g q) ∘ₗ (formsMap f q) := LinearMap.ext fun ω ↦ by
  rw [formsMap_apply, mapSemilinear_comp, exteriorPower.mapSemilinear_comp_apply,
    LinearMap.comp_apply, formsMap_apply, formsMap_apply]

/-- Pullback of a decomposable `q`-form along `f : A →ₐ[K] B`. -/
@[simp] theorem formsMap_ιMulti (f : A →ₐ[K] B) (q : ℕ) (v : Fin q → Omega K A) :
    formsMap f q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti B q (mapSemilinear f ∘ v) :=
  exteriorPower.mapSemilinear_apply_ιMulti q (mapSemilinear f) v

/-- Pullback of a `0`-form along `f : A →ₐ[K] B` evaluates `f` on the underlying function. -/
@[simp] theorem formsMap_zeroEquiv_symm (f : A →ₐ[K] B) (a : A) :
    formsMap f 0 ((exteriorPower.zeroEquiv A (Omega K A)).symm a) =
      (exteriorPower.zeroEquiv B (Omega K B)).symm (f a) :=
  exteriorPower.mapSemilinear_zeroEquiv_symm (mapSemilinear f) a

/-- Pullback of a `1`-form along `f : A →ₐ[K] B` applies `mapSemilinear f` to the differential. -/
@[simp] theorem formsMap_oneEquiv_symm (f : A →ₐ[K] B) (ω : Omega K A) :
    formsMap f 1 ((exteriorPower.oneEquiv A (Omega K A)).symm ω) =
      (exteriorPower.oneEquiv B (Omega K B)).symm (mapSemilinear f ω) :=
  exteriorPower.mapSemilinear_oneEquiv_symm (mapSemilinear f) ω

/-- Pullback of forms commutes with the wedge product. -/
theorem formsMap_wedge (f : A →ₐ[K] B) (p q : ℕ) (ω : ⋀[A]^p (Omega K A))
    (η : ⋀[A]^q (Omega K A)) :
    formsMap f (p + q) (exteriorPower.wedge A (Omega K A) p q ω η) =
      exteriorPower.wedge B (Omega K B) p q (formsMap f p ω) (formsMap f q η) :=
  exteriorPower.mapSemilinear_wedge p q (mapSemilinear f) ω η

end Functoriality

section Washnitzer

variable {σ K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- On `washnitzerAlgebra σ K` over a complete ultrametric normed field `K`, every exterior power
of `Omega` above `Nat.card σ` vanishes. -/
theorem subsingleton_forms_washnitzer_of_card_lt [Finite σ] {q : ℕ} (hq : Nat.card σ < q) :
    Subsingleton (⋀[washnitzerAlgebra σ K]^q (Omega K (washnitzerAlgebra σ K))) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt (washnitzerBasis σ K)
    (washnitzerBasis σ K).span_eq q hq

end Washnitzer

end TauCeti.Dagger.Omega
