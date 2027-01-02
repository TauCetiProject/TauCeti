/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.ScalarChange
public import TauCeti.RepresentationTheory.BaseChange.Along
public import TauCeti.RepresentationTheory.RepresentationRing.FiniteProjective.Lambda
import TauCeti.LinearAlgebra.Exact
import TauCeti.RepresentationTheory.BaseChange.ExteriorPower

/-!
# Base change of the exact representation ring

Let `φ : A →+* B` be a homomorphism of commutative rings and `G` a monoid. Extension of scalars
`V ↦ B ⊗[A, φ] V` carries representations of `G` on finitely generated projective `A`-modules to
representations on finitely generated projective `B`-modules. It preserves short exact sequences,
whose underlying sequences of modules split, and commutes with tensor products and exterior powers.
So it induces a ring homomorphism `R_A(G) → R_B(G)` of exact representation rings that commutes with
the exterior operations. It is functorial in `φ`, and compatible with restriction along monoid
homomorphisms, with the underlying module and with trivial representations.

Flatness of `φ` is not needed. For a ring `A` of characteristic `p` and `φ = frobenius A p`, this is
the map induced by the Frobenius twist.

## Main definitions

* `TauCeti.exactRepRingBaseChange G φ`: the ring homomorphism `R_A(G) → R_B(G)`.
* `TauCeti.exactRepRingBaseChangeLambdaHom G φ`: the same, as a morphism of exterior pre-λ
  structures.

## Main results

* `TauCeti.exactRepRingBaseChange_id`, `TauCeti.exactRepRingBaseChange_comp`: functoriality.
* `TauCeti.exactRepRingRes_comp_exactRepRingBaseChange`: compatibility with restriction.
* `TauCeti.exactRepRingForget_comp_exactRepRingBaseChange`,
  `TauCeti.exactRepRingBaseChange_comp_exactRepRingTrivial`: compatibility with the maps to and from
  `K₀`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society, 2013, Chapter II, Exercise 4.2.
* C. Kratzer, *λ-structure en K-théorie algébrique*, Comment. Math. Helv. 55 (1980), §2.
-/

public noncomputable section

open CategoryTheory Rep

namespace TauCeti

universe u v v'

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {G : Type v} {H : Type v'}
  [Monoid G] [Monoid H]

/-- The class of the extension of scalars of a finitely generated projective module along `φ`, in
terms of the same-universe model `TauCeti.TensorAlong φ`. -/
private theorem splitK0_of_extendScalars (φ : A →+* B)
    (P : (finiteProjectiveModules A).FullSubcategory) :
    SplitK0.of.{u} (φ.finiteProjectiveModulesExtendScalars.obj P) =
      SplitK0.of.{u} (FiniteProjectiveModules.of B (TensorAlong φ P.obj)) :=
  letI := φ.toAlgebra
  SplitK0.of_extendScalars_obj (BalancedExtension.tensorProductEquiv A B P.obj)

variable (G) in
/-- **Base change of the exact representation ring** along `φ : A →+* B`: the ring homomorphism
`R_A(G) → R_B(G)` induced by extension of scalars `V ↦ B ⊗[A, φ] V`. -/
def exactRepRingBaseChange (φ : A →+* B) : exactRepRing A G →+* exactRepRing B G :=
  ExactK0.liftRingHom
    { obj V := ExactK0.of (finiteProjective (V.obj.ρ.baseChangeAlong φ))
      map_conflation S hS := by
        obtain ⟨hf, hfg, hg⟩ := finiteProjectiveExactStructure_conflation_iff_exact.1 hS
        -- The sequence of underlying modules splits, so its base change is still injective.
        obtain ⟨e, he, -⟩ := Function.Exact.exists_linearEquiv_prod_of_projective
          (f := S.f.hom.hom.toLinearMap) (g := S.g.hom.hom.toLinearMap) hfg hf hg
        have hr : (LinearMap.fst A _ _ ∘ₗ e.toLinearMap) ∘ₗ S.f.hom.hom.toLinearMap = .id := by
          rw [he]
          ext
          simp
        refine exactRepRing_of_eq_add (S.f.hom.hom.baseChangeAlong φ)
          (S.g.hom.hom.baseChangeAlong φ) ?_
          (Representation.IntertwiningMap.baseChangeAlong_exact φ hfg hg)
          (Representation.IntertwiningMap.baseChangeAlong_surjective φ hg)
        refine Function.LeftInverse.injective
          (g := TensorAlong.map φ (.fst A _ _ ∘ₗ e.toLinearMap)) fun x ↦ ?_
        have h := congr(TensorAlong.map φ $hr x)
        rw [TensorAlong.map_comp, ← Representation.IntertwiningMap.toLinearMap_baseChangeAlong,
          TensorAlong.map_id] at h
        exact h }
    ((exactRepRing_of_congr (Representation.baseChangeAlongTrivialEquiv G φ)).trans
      exactRepRing_of_trivial)
    fun V W ↦
      (exactRepRing_of_congr (Representation.baseChangeAlongTprodEquiv φ V.obj.ρ W.obj.ρ)).trans
        exactRepRing_of_tprod

/-- Base change sends the class of a representation to the class of its extension of scalars. -/
@[simp]
theorem exactRepRingBaseChange_of (φ : A →+* B) (V : (isFiniteProjective A G).FullSubcategory) :
    exactRepRingBaseChange G φ (ExactK0.of V) =
      ExactK0.of (finiteProjective (V.obj.ρ.baseChangeAlong φ)) :=
  ExactK0.liftRingHom_of ..

/-- Base change along the identity is the identity. -/
@[simp]
theorem exactRepRingBaseChange_id : exactRepRingBaseChange G (.id A) = .id (exactRepRing A G) :=
  ExactK0.ringHom_ext fun V ↦ by
    rw [exactRepRingBaseChange_of]
    exact exactRepRing_of_congr (ρ₂ := V.obj.ρ) V.obj.ρ.baseChangeAlongIdEquiv

/-- Base change along a composite is the composite of the base changes. -/
theorem exactRepRingBaseChange_comp (φ : A →+* B) (ψ : B →+* C) :
    exactRepRingBaseChange G (ψ.comp φ) =
      (exactRepRingBaseChange G ψ).comp (exactRepRingBaseChange G φ) :=
  ExactK0.ringHom_ext fun V ↦ by
    simp only [RingHom.comp_apply, exactRepRingBaseChange_of]
    exact (exactRepRing_of_congr (V.obj.ρ.baseChangeAlongCompEquiv φ ψ)).symm

/-- Base change commutes with restriction along a monoid homomorphism. -/
theorem exactRepRingRes_comp_exactRepRingBaseChange (φ : A →+* B) (θ : G →* H) :
    (exactRepRingRes B θ).comp (exactRepRingBaseChange H φ) =
      (exactRepRingBaseChange G φ).comp (exactRepRingRes A θ) :=
  ExactK0.ringHom_ext fun V ↦ by
    simp only [RingHom.comp_apply, exactRepRingBaseChange_of, exactRepRingRes_of]
    exact exactRepRing_of_congr (.mk (.refl B _) fun g ↦ by
      simp [Representation.baseChangeAlong_apply])

/-- On underlying modules, base change is extension of scalars `K₀(A) → K₀(B)`. -/
theorem exactRepRingForget_comp_exactRepRingBaseChange (φ : A →+* B) :
    (exactRepRingForget B G).comp (exactRepRingBaseChange G φ) =
      φ.finiteProjectiveModulesSplitK0Extend.comp (exactRepRingForget A G) :=
  ExactK0.ringHom_ext fun V ↦ by
    simp only [RingHom.comp_apply, exactRepRingBaseChange_of, exactRepRingForget_of,
      RingHom.finiteProjectiveModulesSplitK0Extend_of]
    exact (splitK0_of_extendScalars φ (FiniteProjectiveModules.of A V.obj)).symm

/-- The base change of a trivial representation is the trivial representation on the extension of
scalars. -/
theorem exactRepRingBaseChange_comp_exactRepRingTrivial (φ : A →+* B) :
    (exactRepRingBaseChange G φ).comp (exactRepRingTrivial A G) =
      (exactRepRingTrivial B G).comp φ.finiteProjectiveModulesSplitK0Extend :=
  SplitK0.ringHom_ext fun P ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, exactRepRingTrivial_of, exactRepRingBaseChange_of,
      RingHom.finiteProjectiveModulesSplitK0Extend_of, splitK0_of_extendScalars,
      exactRepRingTrivial_of]
    exact exactRepRing_of_congr (.mk (.refl B _) fun g ↦ by
      rw [Representation.isTrivial_def, Representation.isTrivial_def]; rfl)

variable (G) in
/-- **Base change is a morphism of exterior pre-λ structures**, since
`B ⊗[A, φ] ⋀ⁿ V ≅ ⋀ⁿ (B ⊗[A, φ] V)` equivariantly. -/
def exactRepRingBaseChangeLambdaHom (φ : A →+* B) :
    PreLambdaHom (exactRepRingLambda A G) (exactRepRingLambda B G) :=
  .ofClosure (exactRepRingBaseChange G φ) ExactK0.closure_range_of <| by
    rintro _ ⟨V, rfl⟩
    ext n
    simp only [PowerSeries.coeff_map, PreLambdaStructure.coeff_totalSeries,
      exactRepRingLambda_lambda_of, exactRepRingBaseChange_of]
    exact exactRepRing_of_congr (V.obj.ρ.baseChangeAlongExteriorPowerEquiv φ n)

@[simp]
theorem coe_exactRepRingBaseChangeLambdaHom (φ : A →+* B) :
    ⇑(exactRepRingBaseChangeLambdaHom G φ) = exactRepRingBaseChange G φ :=
  PreLambdaHom.coe_ofClosure _ _ _

end TauCeti
