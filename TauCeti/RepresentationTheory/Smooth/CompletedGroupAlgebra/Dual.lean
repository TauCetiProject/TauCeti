/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompletedGroupAlgebra.LocallyConstant
import TauCeti.Algebra.Module.Injective.Cogenerator.LocalRing

/-!
# Duals of smooth representations as modules over the completed group algebra

Let `Γ` be a topological group and `ρ` a representation of `Γ` on an `R`-module `V` in which every
vector is fixed by an open normal subgroup, such as a smooth representation of a compact group. For
an `R`-module `E`, the dual `Hom_R(V, E)` is a module over the completed group algebra `R[[Γ]]`,
through the contragredient action: a group element `γ` sends `f` to `f ∘ ρ(γ⁻¹)`. For `R = 𝒪` the
integers of a finite extension `L` of `ℚ_p`, `E = L/𝒪` and `V` a smooth torsion representation,
this is the Pontryagin dual `V^∨` as a module over the Iwasawa algebra `𝒪[[Γ]]`.

The main result is a criterion for a finite family of functionals `f i : V → E` to generate the
dual over `R[[Γ]]`, when `Γ` is compact, `ρ` is smooth, `R` is a complete Noetherian local ring and
`E` is an injective envelope of its residue field: the `f i` generate exactly when no nonzero vector
is killed by all the functionals `f i ∘ ρ(γ)`. Equivalently, the map from `V` to a finite power of
the space of locally constant functions `Γ → E` given by the `f i` is injective. No topology on the
dual is used.

## Main definitions

* `Representation.matrixCoefficientMap ρ f`: for a functional `f`, the intertwining map from `V` to
  the locally constant functions `Γ → E` sending `v` to `γ ↦ f (ρ γ⁻¹ v)`.
* `Representation.completedDualModule ρ E`: the `R[[Γ]]`-module structure on `Hom_R(V, E)`.
* `Representation.IntertwiningMap.completedDualMap`: the `R[[Γ]]`-linear map of duals induced by an
  intertwining map.

## Main results

* `Representation.completedDualModule_smul_apply_eq_integral`: the action of `x` on a functional
  `f` is integration of the matrix coefficients of `f` against `x`.
* `Representation.span_range_eq_top_iff_forall_eq_zero`: the criterion for generating the dual.

## References

* P. Colmez, G. Dospinescu, W. Nizioł, *Factorisation de la cohomologie étale p-adique de la tour
  de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.
* M. Emerton, *Ordinary parts of admissible representations of p-adic reductive groups I.
  Definition and first properties*, Astérisque 331 (2010), 355–402, §2.2.
-/

public section

open TauCeti

namespace Representation

universe u v

variable {R : Type u} [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (ρ : Representation R Γ V) (σ : Representation R Γ W)
  (E : Type v) [AddCommGroup E] [Module R E]

/-! ### The module structure on the dual -/

section Module

variable [HasOpenNormalInvariants ρ]

/-- **The dual of a representation over the completed group algebra.** If every vector of `ρ` is
fixed by an open normal subgroup, then `R[[Γ]]` acts on `Hom_R(V, E)` by the contragredient action:
`x • f` is `f` precomposed with the action of the antipode of `x`, so a group element `γ` sends `f`
to `f ∘ ρ γ⁻¹`. The structure depends on `ρ` and is not an instance; consumers introduce it with
`letI := ρ.completedDualModule E`. -/
@[instance_reducible]
noncomputable def completedDualModule : Module (completedGroupAlgebra R Γ) (V →ₗ[R] E) where
  smul x f := f ∘ₗ
    { toFun := ρ.completedSMul (completedGroupAlgebra.antipode R Γ x).unop
      map_add' := ρ.completedSMul_add _
      map_smul' := ρ.completedSMul_smul _ }
  one_smul f := LinearMap.ext fun v ↦ congrArg f (by simp [one_completedSMul])
  mul_smul x y f := LinearMap.ext fun v ↦ congrArg f (by simp [mul_completedSMul])
  smul_zero x := LinearMap.zero_comp _
  smul_add x f g := LinearMap.add_comp _ _ _
  add_smul x y f := LinearMap.ext fun v ↦
    (congrArg f (by simp [add_completedSMul])).trans (map_add f _ _)
  zero_smul f := LinearMap.ext fun v ↦
    (congrArg f (by simp [zero_completedSMul])).trans (map_zero f)

variable {E}

/-- The action of `x` on a functional is precomposition with the action of its antipode. -/
theorem completedDualModule_smul_apply (x : completedGroupAlgebra R Γ) (f : V →ₗ[R] E) (v : V) :
    letI := ρ.completedDualModule E
    (x • f) v = f (ρ.completedSMul (completedGroupAlgebra.antipode R Γ x).unop v) :=
  (rfl)

/-- A group element `γ` acts on functionals by precomposition with `ρ γ⁻¹`. -/
@[simp]
theorem completedDualModule_of_smul_apply (γ : Γ) (f : V →ₗ[R] E) (v : V) :
    letI := ρ.completedDualModule E
    (completedGroupAlgebra.of R Γ γ • f) v = f (ρ γ⁻¹ v) := by
  rw [completedDualModule_smul_apply, completedGroupAlgebra.antipode_of, MulOpposite.unop_op,
    completedSMul_of]

variable (E) in
/-- The `R[[Γ]]`-module structure on the dual is compatible with its `R`-module structure. -/
theorem isScalarTower_completedDualModule :
    letI := ρ.completedDualModule E
    IsScalarTower R (completedGroupAlgebra R Γ) (V →ₗ[R] E) :=
  letI := ρ.completedDualModule E
  ⟨fun r x f ↦ LinearMap.ext fun v ↦ by
    simp [completedDualModule_smul_apply, smul_completedSMul]⟩

/-- For a continuous homomorphism `g : Δ → Γ`, the algebra `R[[Δ]]` acts on the dual of the pullback
of `ρ` along `g` through the induced map `R[[Δ]] → R[[Γ]]`. -/
theorem completedDualModule_comp_smul {Δ : Type*} [Group Δ] [TopologicalSpace Δ] (g : Δ →* Γ)
    (hg : Continuous g) [HasOpenNormalInvariants (ρ.comp g)] (x : completedGroupAlgebra R Δ)
    (f : V →ₗ[R] E) :
    (letI := completedDualModule (ρ.comp g) E; x • f) =
      letI := ρ.completedDualModule E
      completedGroupAlgebra.map R g hg x • f :=
  LinearMap.ext fun v ↦ by
    rw [completedDualModule_smul_apply, completedDualModule_smul_apply,
      completedSMul_comp ρ g hg, completedGroupAlgebra.antipode_map, MulOpposite.unop_op]

variable {ρ σ} [HasOpenNormalInvariants σ]

variable (E) in
/-- **Functoriality of the dual.** The map `Hom_R(W, E) → Hom_R(V, E)` induced by an intertwining
map `V → W` is `R[[Γ]]`-linear. -/
noncomputable def IntertwiningMap.completedDualMap (g : ρ.IntertwiningMap σ) :
    letI := σ.completedDualModule E
    letI := ρ.completedDualModule E
    (W →ₗ[R] E) →ₗ[completedGroupAlgebra R Γ] V →ₗ[R] E :=
  letI := σ.completedDualModule E
  letI := ρ.completedDualModule E
  { toFun := fun f ↦ f ∘ₗ g.toLinearMap
    map_add' := fun _ _ ↦ LinearMap.add_comp _ _ _
    map_smul' := fun _ f ↦ LinearMap.ext fun v ↦ congrArg f (g.map_completedSMul _ v).symm }

@[simp]
theorem IntertwiningMap.completedDualMap_apply_apply (g : ρ.IntertwiningMap σ) (f : W →ₗ[R] E)
    (v : V) : g.completedDualMap E f v = f (g v) :=
  (rfl)

end Module

/-! ### Matrix coefficients and generators of the dual -/

section Compact

variable [IsTopologicalGroup Γ] [IsSmooth ρ] {E}

/-- **Matrix coefficients of a functional.** For a smooth representation `ρ` and a linear map
`f : V → E`, the map sending `v` to the locally constant function `γ ↦ f (ρ γ⁻¹ v)` intertwines `ρ`
with the translation representation. -/
noncomputable def matrixCoefficientMap (f : V →ₗ[R] E) :
    ρ.IntertwiningMap (locallyConstantRep R Γ Γ E) where
  toFun v := ⟨fun γ ↦ f (ρ γ⁻¹ v),
    ((ρ.isLocallyConstant_orbit v).comp f).comp_continuous continuous_inv⟩
  map_add' _ _ := LocallyConstant.ext fun _ ↦ by simp
  map_smul' _ _ := LocallyConstant.ext fun _ ↦ by simp
  isIntertwining' γ := LinearMap.ext fun v ↦ LocallyConstant.ext fun δ ↦ by simp

@[simp]
theorem matrixCoefficientMap_apply_apply (f : V →ₗ[R] E) (v : V) (γ : Γ) :
    ρ.matrixCoefficientMap f v γ = f (ρ γ⁻¹ v) :=
  (rfl)

variable [CompactSpace Γ]

/-- The action of `x` on a functional `f` integrates the matrix coefficients of `f` against `x`. -/
theorem completedDualModule_smul_apply_eq_integral (x : completedGroupAlgebra R Γ) (f : V →ₗ[R] E)
    (v : V) :
    letI := ρ.completedDualModule E
    (x • f) v = completedGroupAlgebra.integral R Γ E x (ρ.matrixCoefficientMap f v) := by
  rw [completedDualModule_smul_apply, completedGroupAlgebra.integral_apply,
    ← IntertwiningMap.map_completedSMul, matrixCoefficientMap_apply_apply, inv_one, map_one,
    one_apply_eq_self]

variable [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [Small.{v} R] {ι : IsLocalRing.ResidueField R →ₗ[R] E}

/-- **Generators of the dual of a smooth representation.** Let `ρ` be a smooth representation of a
compact group over a complete Noetherian local ring, and `E` an injective envelope of the residue
field. Finitely many functionals `f i : V → E` generate `Hom_R(V, E)` over `R[[Γ]]` exactly when no
nonzero vector is killed by all the functionals `f i ∘ ρ γ`. -/
theorem span_range_eq_top_iff_forall_eq_zero (hι : IsInjectiveEnvelope ι) {I : Type*} [Finite I]
    (f : I → V →ₗ[R] E) :
    letI := ρ.completedDualModule E
    Submodule.span (completedGroupAlgebra R Γ) (Set.range f) = ⊤ ↔
      ∀ v : V, (∀ i γ, f i (ρ γ v) = 0) → v = 0 := by
  classical
  let := ρ.completedDualModule E
  have := hι.moduleInjective
  have := Fintype.ofFinite I
  refine ⟨fun h v hv ↦ ?_, fun h ↦ eq_top_iff.2 fun g _ ↦ ?_⟩
  · -- Every functional kills `v`, hence `v = 0`.
    by_contra hv0
    obtain ⟨g, hg⟩ := exists_apply_ne_zero_of_injective hι.injective hv0
    have hgmem : g ∈ Submodule.span (completedGroupAlgebra R Γ) (Set.range f) :=
      h ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hgmem
    refine hg ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : ρ.matrixCoefficientMap (f i) v = 0 := LocallyConstant.ext fun γ ↦ by simp [hv]
    rw [completedDualModule_smul_apply_eq_integral, h0, map_zero]
  · -- The matrix coefficients embed `V` into a finite power of the locally constant functions, so
    -- `g` extends to that power, where functionals are given by elements of `R[[Γ]]`.
    let Φ : V →ₗ[R] I → LocallyConstant Γ E :=
      LinearMap.pi fun i ↦ (ρ.matrixCoefficientMap (f i)).toLinearMap
    have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun v hv ↦ h v fun i γ ↦ by
      simpa [Φ] using DFunLike.congr_fun (congrFun hv i) γ⁻¹
    obtain ⟨G, hG⟩ := Module.Injective.extension_property R E V _ Φ hΦ g
    choose x hx using fun i ↦
      (completedGroupAlgebra.integral_bijective (Γ := Γ) hι).2
        (G ∘ₗ LinearMap.single R (fun _ ↦ LocallyConstant Γ E) i)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, LinearMap.ext fun v ↦ ?_⟩
    rw [LinearMap.sum_apply, ← hG, LinearMap.comp_apply, ← Finset.univ_sum_single (Φ v), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [completedDualModule_smul_apply_eq_integral, hx]
    rfl

end Compact

end Representation
