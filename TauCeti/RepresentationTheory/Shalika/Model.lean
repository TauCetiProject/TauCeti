/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Shalika.Functional
public import TauCeti.RepresentationTheory.MatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.RepresentationTheory.Coinduced
public import Mathlib.LinearAlgebra.Projectivization.Basic
import TauCeti.RepresentationTheory.Induction.CoindProjection
import TauCeti.RepresentationTheory.Smooth.Schur

/-!
# Realization of Shalika models by matrix coefficients

For the Shalika subgroup `S` of `G = GL₂ₙ(R)`, consider functions satisfying
`W(sg) = η(det a) ψ(tr X) W(g)` for `s = u(X) diag(a, a)`. Right translation on these
functions is Mathlib's `Representation.coind` of the Shalika character.

A Shalika functional `ℓ` gives the intertwiner `v ↦ (g ↦ ℓ(ρ(g)v))` into this ambient
representation. Its image `ℓ.model` is the Shalika model attached to the chosen functional.
For irreducible `ρ` and nonzero `ℓ`, `ℓ.modelEquiv` identifies `ρ` with this image. When
`ρ` is smooth, the image lies in smooth induction and consists of locally constant functions.

The construction uses the dual projection formula `TauCeti.coindProjectionHom` for the
forward direction of restriction–coinduction reciprocity and `Representation.coindEvalOne`
for its inverse. This gives the analogue of `Rep.resCoindHomEquiv` over a commutative
semiring with independent universes for the group, the scalars and the carrier.

For smooth irreducible representations of a separable group over an uncountable
algebraically closed field, `ShalikaFunctional.projectiveModel_bijective_of_isSmooth`
identifies the lines of functionals with the copies of the representation in this function
space. Thus uniqueness of the embedded model amounts to multiplicity at most one for the
functionals. The parametrization does not assert this multiplicity bound.

The isomorphism `ShalikaFunctional.modelCharTwistEquiv` sends `W(g)` to `μ(det g) W(g)`
and replaces `η` by `η μ²`. At `diag(g, 1)` the determinant simplifies to `det g`, giving
the character factor in the local Friedberg–Jacquet integral.

## References

* H. Grobner and A. Raghuram, *On the arithmetic of Shalika models and the critical values of
  L-functions for GL(2n)*, Amer. J. Math. 136 (2014), 675–728, §§3.1, 3.3, 3.8.
-/

public noncomputable section

open Matrix Representation

namespace TauCeti

variable {n R k V : Type*} [Fintype n] [DecidableEq n] [CommRing R]

section Semiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V]
  {ρ : Representation k (GL (n ⊕ n) R) V} {η : Rˣ →* kˣ} {ψ : AddChar R kˣ}

/-- Right translation on all functions transforming on the left by the Shalika character.
Its smooth vectors give the ambient smooth induction over a nonarchimedean local field. -/
abbrev shalikaCoind (n : Type*) [Fintype n] [DecidableEq n] (η : Rˣ →* kˣ) (ψ : AddChar R kˣ) :=
  coind (shalikaSubgroup n R).subtype (ofLinearCharacter (shalikaCharacter n η ψ))

namespace ShalikaFunctional

/-- Shalika functionals correspond linearly to intertwiners into the space of Shalika
functions. The inverse evaluates at the identity. -/
def coefficientEquiv :
    ShalikaFunctional ρ η ψ ≃ₗ[k] ρ.IntertwiningMap (shalikaCoind n η ψ) where
  toFun ℓ := (coindProjectionHom _ _ ρ (coindConst _ _ ρ ℓ)).intertwiningMap_of_isIntertwiningMap
    _ _ fun g v ↦ Subtype.ext <| funext fun x ↦ by simp
  invFun F := (coindEvalOne _ _).comp (F.res _)
  left_inv ℓ := by ext v; simp
  right_inv F := by ext v g; simp [F.isIntertwining]
  map_add' _ _ := by ext v g; simp
  map_smul' _ _ := by ext v g; simp

variable (ℓ : ShalikaFunctional ρ η ψ)

/-- The underlying function of the image of `v` is its matrix coefficient against `ℓ`. -/
theorem coe_coefficientEquiv_apply (v : V) :
    (coefficientEquiv ℓ v).val = ρ.matrixCoefficient ℓ.toLinearMap v := by
  funext g
  simp [coefficientEquiv, matrixCoefficient_apply]

/-- The Shalika function attached to `v` takes the value `ℓ(ρ(g)v)` at `g`. -/
@[simp]
theorem coefficientEquiv_apply (v : V) (g : GL (n ⊕ n) R) :
    (coefficientEquiv ℓ v).val g = ℓ (ρ g v) := by
  rw [coe_coefficientEquiv_apply, matrixCoefficient_apply, IntertwiningMap.toLinearMap_apply]

/-- Recover the functional of an intertwiner by evaluation at the identity. -/
@[simp]
theorem coefficientEquiv_symm_apply (F : ρ.IntertwiningMap (shalikaCoind n η ψ)) (v : V) :
    coefficientEquiv.symm F v = (F v).val 1 := by
  simp [coefficientEquiv]

/-- The Shalika model attached to `ℓ`, as a subrepresentation under right translation. -/
def model : Subrepresentation (shalikaCoind n η ψ) :=
  (coefficientEquiv ℓ).range

/-- The model is precisely the image of the coefficient intertwiner. -/
theorem model_eq_range : ℓ.model = (coefficientEquiv ℓ).range := (rfl)

/-- Membership in the model amounts to a single vector giving all values of the function. -/
theorem mem_model_iff {W : coindV (shalikaSubgroup n R).subtype
    (ofLinearCharacter (shalikaCharacter n η ψ))} :
    W ∈ ℓ.model ↔ ∃ v, ∀ g, W.val g = ℓ (ρ g v) := by
  rw [model_eq_range, IntertwiningMap.mem_range]
  simp only [Subtype.ext_iff, funext_iff, coefficientEquiv_apply, eq_comm]

/-- Each coefficient belongs to the model. -/
@[simp]
theorem coefficientEquiv_mem_model (v : V) : coefficientEquiv ℓ v ∈ ℓ.model :=
  (ℓ.mem_model_iff).2 ⟨v, ℓ.coefficientEquiv_apply v⟩

/-- The model vanishes precisely for the zero functional. -/
@[simp]
theorem model_eq_bot_iff : ℓ.model = ⊥ ↔ ℓ = 0 := by
  rw [model_eq_range, ← IntertwiningMap.eq_zero_iff_range_eq_bot, LinearEquiv.map_eq_zero_iff]

/-- Every copy of `ρ` inside the coinduced representation is the model of the functional
obtained by evaluating the embedding at the identity. -/
@[simp]
theorem model_eq_of_equiv {P : Subrepresentation (shalikaCoind n η ψ)}
    (e : ρ.Equiv P.toRepresentation) :
    (coefficientEquiv.symm (P.subtype.comp e.toIntertwiningMap)).model = P := by
  rw [model_eq_range, LinearEquiv.apply_symm_apply]
  apply Subrepresentation.toSubmodule_injective
  rw [IntertwiningMap.range_toSubmodule, IntertwiningMap.comp_toLinearMap,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
    Subrepresentation.toLinearMap_subtype, Submodule.range_subtype]

section Smooth

variable [TopologicalSpace R] [ρ.IsSmooth]

section

variable [SeparatelyContinuousMul (GL (n ⊕ n) R)]

/-- For smooth `ρ` the whole model lies in smooth induction from the Shalika subgroup. -/
theorem model_le_smoothVectors : ℓ.model ≤ (shalikaCoind n η ψ).smoothVectors := by
  rw [model_eq_range]
  intro W hW
  rw [IntertwiningMap.mem_range] at hW
  obtain ⟨v, rfl⟩ := hW
  exact (coefficientEquiv ℓ).apply_mem_smoothVectors (IsSmooth.mem_smoothVectors v)

/-- The right translation action on the model of a smooth representation is smooth. -/
instance : ℓ.model.toRepresentation.IsSmooth :=
  le_smoothVectors_iff.mp ℓ.model_le_smoothVectors

end

/-- The Shalika functions of a smooth representation are locally constant. -/
theorem isLocallyConstant_of_mem_model
    [ContinuousConstSMul (GL (n ⊕ n) R) (GL (n ⊕ n) R)]
    {W : coindV (shalikaSubgroup n R).subtype (ofLinearCharacter (shalikaCharacter n η ψ))}
    (hW : W ∈ ℓ.model) :
    IsLocallyConstant W.val := by
  obtain ⟨v, hv⟩ := ℓ.mem_model_iff.mp hW
  rw [funext hv]
  exact (ρ.isLocallyConstant_orbit v).comp ℓ

end Smooth

/-! ### Determinant twists -/

variable (μ : Rˣ →* kˣ)

/-- Multiplication by `μ ∘ det` on all Shalika functions, before restricting to a model. -/
def coindCharTwistLinearEquiv :
    coindV (shalikaSubgroup n R).subtype (ofLinearCharacter (shalikaCharacter n η ψ)) ≃ₗ[k]
      coindV (shalikaSubgroup n R).subtype
        (ofLinearCharacter (shalikaCharacter n (η * μ ^ 2) ψ)) := by
  let e : (GL (n ⊕ n) R → k) ≃ₗ[k] (GL (n ⊕ n) R → k) :=
    LinearEquiv.piCongrRight fun g ↦ Units.mulLeftLinearEquiv k k (μ (GeneralLinearGroup.det g))
  refine e.ofSubmodules _ _ (Submodule.ext fun W ↦ ?_)
  obtain ⟨W, rfl⟩ := e.surjective W
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_coindV, mem_coindV]
  refine forall_congr' fun s ↦ forall_congr' fun g ↦ ?_
  simp only [e, LinearEquiv.piCongrRight_apply, Units.mulLeftLinearEquiv_apply]
  simp only [ofLinearCharacter_apply, shalikaCharacter_mul_pow_two, Subgroup.subtype_apply,
    map_mul, Units.val_mul]
  have hu := (μ (GeneralLinearGroup.det s.val) * μ (GeneralLinearGroup.det g)).isUnit
  rw [← hu.mul_right_inj, Units.val_mul]
  ring_nf

/-- Pointwise formula for twisting the ambient function space. -/
@[simp]
theorem coindCharTwistLinearEquiv_apply (W : coindV (shalikaSubgroup n R).subtype
    (ofLinearCharacter (shalikaCharacter n η ψ))) (g : GL (n ⊕ n) R) :
    (coindCharTwistLinearEquiv μ W).val g = (μ (GeneralLinearGroup.det g) : k) * W.val g := by
  simp [coindCharTwistLinearEquiv]

/-- The inverse removes the determinant character pointwise. -/
@[simp]
theorem coindCharTwistLinearEquiv_symm_apply
    (W : coindV (shalikaSubgroup n R).subtype
      (ofLinearCharacter (shalikaCharacter n (η * μ ^ 2) ψ))) (g : GL (n ⊕ n) R) :
    ((coindCharTwistLinearEquiv (η := η) μ).symm W).val g =
      (↑(μ (GeneralLinearGroup.det g))⁻¹ : k) * W.val g := by
  rw [Units.eq_inv_mul_iff_mul_eq, ← coindCharTwistLinearEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- Twisting a coefficient gives the coefficient of the same vector for the twisted
functional, with new multiplicative character `η μ²`. -/
@[simp]
theorem coindCharTwistLinearEquiv_coefficientEquiv (v : V) :
    coindCharTwistLinearEquiv μ (coefficientEquiv ℓ v) =
      coefficientEquiv (charTwistLinearEquiv μ ℓ) v := by
  ext g
  simp

/-- The image of the entire model under pointwise twisting is the model of the twist. -/
theorem map_model_coindCharTwistLinearEquiv :
    ℓ.model.toSubmodule.map (coindCharTwistLinearEquiv μ).toLinearMap =
      (charTwistLinearEquiv μ ℓ).model.toSubmodule := by
  rw [model_eq_range, model_eq_range, IntertwiningMap.range_toSubmodule,
    IntertwiningMap.range_toSubmodule, ← LinearMap.range_comp]
  congr 1
  exact LinearMap.ext fun v ↦ ℓ.coindCharTwistLinearEquiv_coefficientEquiv μ v

/-- The twist of the right translation action on the model is equivalent to the right
translation action on the model attached to the twisted functional. -/
def modelCharTwistEquiv :
    (charTwist (μ.comp GeneralLinearGroup.det) ℓ.model.toRepresentation).Equiv
      (charTwistLinearEquiv μ ℓ).model.toRepresentation :=
  .mk ((coindCharTwistLinearEquiv μ).ofSubmodules _ _ (ℓ.map_model_coindCharTwistLinearEquiv μ))
    fun g ↦ by
      ext W x
      simp [shalikaCoind]
      ring

/-- The model isomorphism multiplies each value by the determinant character. -/
@[simp]
theorem modelCharTwistEquiv_apply (W : ℓ.model.toSubmodule) (g : GL (n ⊕ n) R) :
    (ℓ.modelCharTwistEquiv μ W).val.val g = (μ (GeneralLinearGroup.det g) : k) * W.val.val g := by
  simp [modelCharTwistEquiv]

/-- The inverse model isomorphism divides out the determinant character. -/
@[simp]
theorem modelCharTwistEquiv_symm_apply (W : (charTwistLinearEquiv μ ℓ).model.toSubmodule)
    (g : GL (n ⊕ n) R) :
    ((ℓ.modelCharTwistEquiv μ).symm W).val.val g =
      (↑(μ (GeneralLinearGroup.det g))⁻¹ : k) * W.val.val g := by
  rw [Units.eq_inv_mul_iff_mul_eq, ← modelCharTwistEquiv_apply,
    Representation.Equiv.apply_symm_apply]

end ShalikaFunctional

end Semiring

namespace ShalikaFunctional

section Semifield

variable [Semifield k] [AddCommMonoid V] [Module k V]
  {ρ : Representation k (GL (n ⊕ n) R) V} {η : Rˣ →* kˣ} {ψ : AddChar R kˣ}
  (ℓ : ShalikaFunctional ρ η ψ)

/-- Rescaling a Shalika functional by a nonzero scalar preserves the entire model. -/
@[simp]
theorem model_smul {c : k} (hc : c ≠ 0) : (c • ℓ).model = ℓ.model := by
  apply Subrepresentation.toSubmodule_injective
  rw [model_eq_range, model_eq_range, map_smul, IntertwiningMap.range_toSubmodule,
    IntertwiningMap.range_toSubmodule, IntertwiningMap.toLinearMap_smul,
    LinearMap.range_smul _ _ hc]

end Semifield

variable [Field k] [AddCommGroup V] [Module k V]
  {ρ : Representation k (GL (n ⊕ n) R) V} {η : Rˣ →* kˣ} {ψ : AddChar R kˣ}
  (ℓ : ShalikaFunctional ρ η ψ)

variable [hρ : ρ.IsIrreducible]

/-- For an irreducible representation the translates of any nonzero Shalika functional
separate vectors. -/
theorem coefficientEquiv_injective (hℓ : ℓ ≠ 0) : Function.Injective (coefficientEquiv ℓ) :=
  (IsIrreducible.injective_or_eq_zero _).resolve_right
    (fun h ↦ hℓ (coefficientEquiv.map_eq_zero_iff.mp h))

/-- Realization of an irreducible representation in its Shalika model. -/
def modelEquiv (hℓ : ℓ ≠ 0) : ρ.Equiv ℓ.model.toRepresentation :=
  (coefficientEquiv ℓ).equivOfRange (ℓ.coefficientEquiv_injective hℓ)
    (by rw [model_eq_range, IntertwiningMap.range_toSubmodule])

/-- The isomorphism to the model sends a vector to its Shalika function. -/
@[simp]
theorem modelEquiv_apply_coe (hℓ : ℓ ≠ 0) (v : V) :
    (ℓ.modelEquiv hℓ v).val = coefficientEquiv ℓ v := by
  simp [modelEquiv]

/-! ### The space of copies of an irreducible representation -/

/-- If the endomorphisms of `ρ` are scalar, a nonzero Shalika functional gives
the same model as another precisely when it is a multiple of the other. This separates Schur's
lemma from the question of whether the space of functionals has dimension at most one. -/
theorem model_eq_model_iff (hscalar : Function.Surjective (algebraMap k (ρ.IntertwiningMap ρ)))
    {ℓ' : ShalikaFunctional ρ η ψ} (hℓ : ℓ ≠ 0) :
    ℓ.model = ℓ'.model ↔ ∃ c : k, c • ℓ' = ℓ := by
  constructor
  · intro h
    have hℓ' : ℓ' ≠ 0 := by rwa [ne_eq, ← model_eq_bot_iff, ← h, model_eq_bot_iff]
    let F := (coefficientEquiv ℓ).codRestrict ℓ'.model fun v ↦
      h.le (ℓ.coefficientEquiv_mem_model v)
    let e := ℓ'.modelEquiv hℓ'
    obtain ⟨c, hc⟩ := hscalar (e.symm.toIntertwiningMap.comp F)
    have hv (v : V) : c • v = e.symm (F v) := by
      simpa using DFunLike.congr_fun hc v
    refine ⟨c, coefficientEquiv.injective ?_⟩
    rw [map_smul]
    refine DFunLike.ext _ _ fun v ↦ ?_
    rw [IntertwiningMap.smul_apply, ← map_smul, hv, ← modelEquiv_apply_coe _ hℓ']
    simp [e, F]
  · rintro ⟨c, rfl⟩
    exact model_smul _ (fun hc ↦ hℓ (by rw [hc, zero_smul]))

/-- Send a line of Shalika functionals to its copy of `ρ` in the coinduced representation. -/
def projectiveModel (L : Projectivization k (ShalikaFunctional ρ η ψ)) :
    {P : Subrepresentation (shalikaCoind n η ψ) // Nonempty (ρ.Equiv P.toRepresentation)} :=
  ⟨L.rep.model, ⟨L.rep.modelEquiv L.rep_ne_zero⟩⟩

/-- The model of the line generated by `ℓ` is the image of its coefficient map. -/
@[simp]
theorem projectiveModel_mk (hℓ : ℓ ≠ 0) :
    (projectiveModel (Projectivization.mk k ℓ hℓ)).val = ℓ.model := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k ℓ hℓ
  simp only [projectiveModel, ← ha, Units.smul_def, model_smul _ a.ne_zero]

/-- Every subrepresentation isomorphic to `ρ` comes from a line of Shalika functionals. -/
theorem projectiveModel_surjective :
    Function.Surjective (projectiveModel (ρ := ρ) (η := η) (ψ := ψ)) := by
  rintro ⟨P, ⟨e⟩⟩
  let ℓ := coefficientEquiv.symm (P.subtype.comp e.toIntertwiningMap)
  have hp : ℓ.model = P := model_eq_of_equiv e
  have hℓ : ℓ ≠ 0 := by
    rw [ne_eq, ← model_eq_bot_iff, hp]
    have := hρ.nontrivial
    have hP := e.toLinearEquiv.toEquiv.symm.nontrivial
    exact fun h ↦ (Submodule.nontrivial_iff_ne_bot.mp hP)
      (by rw [h, Subrepresentation.toSubmodule_bot])
  refine ⟨Projectivization.mk k ℓ hℓ, Subtype.ext ?_⟩
  rw [projectiveModel_mk]
  exact hp

/-- Under Schur's scalar endomorphism condition the copies of `ρ` are parametrized
without repetition by the projective space of Shalika functionals. -/
theorem projectiveModel_injective
    (hscalar : Function.Surjective (algebraMap k (ρ.IntertwiningMap ρ))) :
    Function.Injective (projectiveModel (ρ := ρ) (η := η) (ψ := ψ)) := by
  intro L L'
  induction L with | h ℓ hℓ =>
  induction L' with | h ℓ' hℓ' =>
  rw [Subtype.ext_iff, projectiveModel_mk, projectiveModel_mk,
    Projectivization.mk_eq_mk_iff', model_eq_model_iff ℓ hscalar hℓ]
  exact id

/-- For smooth irreducible representations of a separable group over an uncountable
algebraically closed field, in particular for smooth irreducible complex representations
over a nonarchimedean local field, lines of functionals correspond bijectively to embedded
models. No admissibility assumption is needed. -/
theorem projectiveModel_bijective_of_isSmooth [TopologicalSpace R]
    [SeparatelyContinuousMul (GL (n ⊕ n) R)] [TopologicalSpace.SeparableSpace (GL (n ⊕ n) R)]
    [IsAlgClosed k] [Uncountable k] [ρ.IsSmooth] :
    Function.Bijective (projectiveModel (ρ := ρ) (η := η) (ψ := ψ)) :=
  ⟨projectiveModel_injective
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth_of_separableSpace.2,
    projectiveModel_surjective⟩

end ShalikaFunctional

end TauCeti
