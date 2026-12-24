/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi

/-!
# Tensor overlaps and coactions

Let `S` be a commutative `R`-algebra and `M` an `S`-module (with the compatible `R`-module
structure). A *tensor overlap* on `M` is an isomorphism `θ : M ⊗_R S ≅ S ⊗_R M` of
`S ⊗_R S`-modules satisfying the cocycle condition `θ₁₂ ∘ θ₀₁ = θ₀₂` on `M ⊗_R S ⊗_R S`: this is
the classical presentation of a descent datum for modules along `R → S`
([Stacks, Definition 35.3.1](https://stacks.math.columbia.edu/tag/023F)). Here the scalar `s ⊗ t`
acts on `M ⊗_R S` by `m ⊗ b ↦ s m ⊗ t b` and on `S ⊗_R M` by `a ⊗ m ↦ s a ⊗ t m`. We encode
`S ⊗_R S`-linearity as `S`-linearity for the first factors (the default `S`-module structures on
both tensor products) together with compatibility with the second factors
(`θ (m ⊗ t b) = (1 ⊗ t) • θ (m ⊗ b)`), and the cocycle condition as an equation of `R`-linear
maps.

A *coaction* on `M` is an `S`-linear map `d : M → S ⊗_R M` satisfying the counit law
`Σ aᵢ nᵢ = m` and the coassociativity law `Σ aᵢ ⊗ d nᵢ = Σ aᵢ ⊗ 1 ⊗ nᵢ` whenever
`d m = Σ aᵢ ⊗ nᵢ`: a coalgebra for the comonad `S ⊗_R -` on `S`-modules.

This file proves, for an arbitrary `R`-algebra `S` and with no flatness hypothesis, that the two
notions determine each other:

* a tensor overlap `θ` gives the coaction `TauCeti.TensorOverlap.coaction θ`, `m ↦ θ (m ⊗ 1)`.
  Its counit law (`TauCeti.TensorOverlap.liftBaseChange_coaction`) is the normalisation of `θ` on
  the diagonal, which holds for every overlap: multiplying the cocycle condition out shows that
  `p = (s ⊗ m ↦ s m) ∘ θ (- ⊗ 1)` is idempotent, and `p` is injective because `θ` is invertible.
  Its coassociativity is the cocycle condition at `m ⊗ 1 ⊗ 1`.
* a coaction `d` gives the transition map `TauCeti.TensorOverlap.transition d`,
  `m ⊗ b ↦ Σ aᵢ ⊗ b nᵢ`, with inverse `TauCeti.TensorOverlap.transitionInv d`,
  `s ⊗ m ↦ Σ s nᵢ ⊗ aᵢ`. The cocycle condition is coassociativity contracted along a suitable
  trilinear map, and the inverse laws follow in the same way with the counit law. Both maps are
  linear for the first factors by definition, and compatible with the second factors by
  `TauCeti.TensorOverlap.transition_tmul_mul` and `TauCeti.TensorOverlap.transitionInv_tmul_smul`.
* the two constructions are mutually inverse (`TauCeti.TensorOverlap.transition_coaction`,
  `TauCeti.TensorOverlap.coaction_transition`), and an `S`-linear map intertwines two overlaps
  exactly when it intertwines their coactions
  (`TauCeti.TensorOverlap.lTensor_comp_eq_comp_rTensor_iff`).

If `R → S` is a ring epimorphism, for instance a quotient map or a localization, then the
multiplication `S ⊗_R M → M` is an isomorphism, and every tensor overlap on `M` is the swap
`m ⊗ b ↦ b ⊗ m` (`TauCeti.TensorOverlap.apply_eq_comm_of_isEpi`).

The bundled statement, an equivalence between the category of tensor overlaps and the category
of coalgebras for Mathlib's comonad of `ModuleCat.extendRestrictScalarsAdj`, is in
`TauCeti.Algebra.Category.ModuleCat.TensorOverlap`.

## References

* [The Stacks Project, Section 35.3, Descent for modules](https://stacks.math.columbia.edu/tag/023F)
-/

public section

open TensorProduct

namespace TauCeti.TensorOverlap

variable {R S M M' : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']

section Cocycle

variable (θ : M ⊗[R] S →ₗ[R] S ⊗[R] M)

/-- The base change `θ₀₁ : M ⊗ S ⊗ S → S ⊗ M ⊗ S` of `θ : M ⊗ S → S ⊗ M` along
`p₀₁ : a ⊗ b ↦ a ⊗ b ⊗ 1`; it sends `m ⊗ b ⊗ c` to `θ (m ⊗ b) ⊗ c`. -/
def baseChange01 : (M ⊗[R] S) ⊗[R] S →ₗ[R] S ⊗[R] (M ⊗[R] S) :=
  (TensorProduct.assoc R S M S).toLinearMap ∘ₗ θ.rTensor S

/-- The base change `θ₁₂ : S ⊗ M ⊗ S → S ⊗ S ⊗ M` of `θ : M ⊗ S → S ⊗ M` along
`p₁₂ : a ⊗ b ↦ 1 ⊗ a ⊗ b`; it sends `a ⊗ m ⊗ c` to `a ⊗ θ (m ⊗ c)`. -/
def baseChange12 : S ⊗[R] (M ⊗[R] S) →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  θ.lTensor S

/-- The base change `θ₀₂ : M ⊗ S ⊗ S → S ⊗ S ⊗ M` of `θ : M ⊗ S → S ⊗ M` along
`p₀₂ : a ⊗ b ↦ a ⊗ 1 ⊗ b`; if `θ (m ⊗ c) = Σ aᵢ ⊗ nᵢ`, it sends `m ⊗ b ⊗ c` to
`Σ aᵢ ⊗ b ⊗ nᵢ`. -/
def baseChange02 : (M ⊗[R] S) ⊗[R] S →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  (TensorProduct.comm R M S).toLinearMap.lTensor S ∘ₗ baseChange01 θ ∘ₗ
    (TensorProduct.rightComm R M S S).toLinearMap

@[simp]
theorem baseChange01_tmul (m : M) (b c : S) :
    baseChange01 θ ((m ⊗ₜ b) ⊗ₜ c) = TensorProduct.assoc R S M S (θ (m ⊗ₜ b) ⊗ₜ c) := by
  simp [baseChange01]

@[simp]
theorem baseChange12_tmul (a : S) (x : M ⊗[R] S) :
    baseChange12 θ (a ⊗ₜ x) = a ⊗ₜ θ x := by
  simp [baseChange12]

@[simp]
theorem baseChange02_tmul (m : M) (b c : S) :
    baseChange02 θ ((m ⊗ₜ b) ⊗ₜ c) =
      (TensorProduct.comm R M S).toLinearMap.lTensor S
        (TensorProduct.assoc R S M S (θ (m ⊗ₜ c) ⊗ₜ b)) := by
  simp [baseChange02]

end Cocycle

variable [Module S M] [IsScalarTower R S M] [Module S M'] [IsScalarTower R S M']

section Transition

variable (d : M →ₗ[S] S ⊗[R] M)

/-- The transition map `θ_d : M ⊗_R S → S ⊗_R M` of a coaction `d`: if `d m = Σ aᵢ ⊗ nᵢ`, then
`θ_d (m ⊗ b) = Σ aᵢ ⊗ b nᵢ`. -/
def transition : M ⊗[R] S →ₗ[S] S ⊗[R] M :=
  AlgebraTensorModule.lift <| LinearMap.mk₂' S R
    (fun m b ↦ (Algebra.lsmul R R M b).baseChange S (d m))
    (fun m₁ m₂ b ↦ by simp)
    (fun s m b ↦ by simp)
    (fun m b₁ b₂ ↦ by rw [map_add, LinearMap.baseChange_add, LinearMap.add_apply])
    (fun r m b ↦ by rw [map_smul, LinearMap.baseChange_smul, LinearMap.smul_apply])

@[simp]
theorem transition_tmul (m : M) (b : S) :
    transition d (m ⊗ₜ b) = (Algebra.lsmul R R M b).baseChange S (d m) := by
  simp [transition]

/-- If `d m = ∑ aᵢ ⊗ nᵢ`, then `θ_d (m ⊗ b) = ∑ aᵢ ⊗ b nᵢ`, for any such expression of `d m`. -/
theorem transition_tmul_of_eq_sum {ι : Type*} {I : Finset ι} {a : ι → S} {n : ι → M} {m : M}
    (h : d m = ∑ i ∈ I, a i ⊗ₜ n i) (b : S) :
    transition d (m ⊗ₜ b) = ∑ i ∈ I, a i ⊗ₜ (b • n i) := by
  simp [h]

/-- The inverse `ψ_d : S ⊗_R M → M ⊗_R S` of the transition map of a coaction `d`: if
`d m = Σ aᵢ ⊗ nᵢ`, then `ψ_d (s ⊗ m) = Σ s nᵢ ⊗ aᵢ`. -/
def transitionInv : S ⊗[R] M →ₗ[S] M ⊗[R] S :=
  ((TensorProduct.comm R S M).toLinearMap ∘ₗ d.restrictScalars R).liftBaseChange S

@[simp]
theorem transitionInv_tmul (s : S) (m : M) :
    transitionInv d (s ⊗ₜ m) = s • TensorProduct.comm R S M (d m) := by
  simp [transitionInv]

/-- If `d m = ∑ aᵢ ⊗ nᵢ`, then `ψ_d (s ⊗ m) = ∑ s nᵢ ⊗ aᵢ`, for any such expression of `d m`. -/
theorem transitionInv_tmul_of_eq_sum {ι : Type*} {I : Finset ι} {a : ι → S} {n : ι → M} {m : M}
    (h : d m = ∑ i ∈ I, a i ⊗ₜ n i) (s : S) :
    transitionInv d (s ⊗ₜ m) = ∑ i ∈ I, (s • n i) ⊗ₜ a i := by
  simp [h, Finset.smul_sum, smul_tmul']

end Transition

/-! ### From a coaction to a tensor overlap -/

section Coaction

variable (d : M →ₗ[S] S ⊗[R] M)

/-- The contraction `a ⊗ c ⊗ v ↦ a v ⊗ b c`, used for `ψ_d ∘ θ_d = id`. -/
private def contractLeft (b : S) : S ⊗[R] (S ⊗[R] M) →ₗ[R] M ⊗[R] S :=
  (LinearMap.mulLeft R b).lTensor M ∘ₗ
    (((LinearMap.id : M →ₗ[R] M).liftBaseChange S).restrictScalars R).rTensor S ∘ₗ
    (TensorProduct.assoc R S M S).symm.toLinearMap ∘ₗ
    (TensorProduct.comm R S M).toLinearMap.lTensor S

private theorem contractLeft_tmul (b a c : S) (v : M) :
    contractLeft b (a ⊗ₜ (c ⊗ₜ v) : S ⊗[R] (S ⊗[R] M)) = (a • v) ⊗ₜ (b * c) := by
  simp [contractLeft]

/-- The contraction `a ⊗ c ⊗ v ↦ s c ⊗ a v`, used for `θ_d ∘ ψ_d = id`. -/
private def contractRight (s : S) : S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] M :=
  (LinearMap.mulLeft R s).rTensor M ∘ₗ
    (((LinearMap.id : M →ₗ[R] M).liftBaseChange S).restrictScalars R).lTensor S ∘ₗ
    (TensorProduct.assoc R S S M).toLinearMap ∘ₗ
    (TensorProduct.comm R S S).toLinearMap.rTensor M ∘ₗ
    (TensorProduct.assoc R S S M).symm.toLinearMap

private theorem contractRight_tmul (s a c : S) (v : M) :
    contractRight s (a ⊗ₜ (c ⊗ₜ v) : S ⊗[R] (S ⊗[R] M)) = (s * c) ⊗ₜ (a • v) := by
  simp [contractRight]

private theorem transitionInv_baseChange_toLinearMap (b : S) (x : S ⊗[R] M) :
    transitionInv d ((Algebra.lsmul R R M b).baseChange S x) =
      contractLeft b ((d.restrictScalars R).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a n =>
    simp only [LinearMap.baseChange_tmul, Algebra.lsmul_apply, transitionInv_tmul,
      LinearMap.restrictScalars_apply, map_smul]
    induction d n using TensorProduct.inductionOn with
    | add y z hy hz => simp only [smul_add, map_add, tmul_add, hy, hz]
    | tmul c v => simp [contractLeft_tmul, smul_tmul']

private theorem contractLeft_baseChange_mk (b : S) (x : S ⊗[R] M) :
    contractLeft b ((TensorProduct.mk R S M 1).baseChange S x) =
      (LinearMap.id : M →ₗ[R] M).liftBaseChange S x ⊗ₜ b := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
  | tmul a n => simp [contractLeft_tmul]

private theorem transition_smul_comm (s : S) (x : S ⊗[R] M) :
    transition d (s • TensorProduct.comm R S M x) =
      contractRight s ((d.restrictScalars R).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul a n =>
    simp only [TensorProduct.comm_tmul, smul_tmul', transition_tmul, map_smul,
      LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply]
    induction d n using TensorProduct.inductionOn with
    | add y z hy hz => simp only [smul_add, map_add, tmul_add, hy, hz]
    | tmul c v => simp [contractRight_tmul, smul_tmul']

private theorem contractRight_baseChange_mk (s : S) (x : S ⊗[R] M) :
    contractRight s ((TensorProduct.mk R S M 1).baseChange S x) =
      s ⊗ₜ (LinearMap.id : M →ₗ[R] M).liftBaseChange S x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, tmul_add]
  | tmul a n => simp [contractRight_tmul]

variable {d}
variable (hcounit : ∀ m, (LinearMap.id : M →ₗ[R] M).liftBaseChange S (d m) = m)
  (hcoassoc : ∀ m, (d.restrictScalars R).baseChange S (d m) =
    (TensorProduct.mk R S M 1).baseChange S (d m))
include hcounit hcoassoc

/-- For a coaction `d`, `ψ_d` is a left inverse of the transition map `θ_d`. -/
theorem transitionInv_transition (x : M ⊗[R] S) :
    transitionInv d (transition d x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m b =>
    rw [transition_tmul, transitionInv_baseChange_toLinearMap, hcoassoc,
      contractLeft_baseChange_mk, hcounit]

/-- For a coaction `d`, `ψ_d` is a right inverse of the transition map `θ_d`. -/
theorem transition_transitionInv (x : S ⊗[R] M) :
    transition d (transitionInv d x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    rw [transitionInv_tmul, transition_smul_comm, hcoassoc, contractRight_baseChange_mk, hcounit]

/-- The transition map of a coaction, as an isomorphism `M ⊗_R S ≃ S ⊗_R M`. -/
def transitionEquiv : M ⊗[R] S ≃ₗ[S] S ⊗[R] M :=
  LinearEquiv.ofLinearMap (transition d) (transitionInv d)
    (LinearMap.ext (transition_transitionInv hcounit hcoassoc))
    (LinearMap.ext (transitionInv_transition hcounit hcoassoc))

@[simp]
theorem transitionEquiv_apply (x : M ⊗[R] S) :
    transitionEquiv hcounit hcoassoc x = transition d x := by
  simp [transitionEquiv]

@[simp]
theorem transitionEquiv_toLinearMap :
    (transitionEquiv hcounit hcoassoc).toLinearMap = transition d :=
  LinearMap.ext fun x ↦ transitionEquiv_apply hcounit hcoassoc x

@[simp]
theorem transitionEquiv_symm_apply (x : S ⊗[R] M) :
    (transitionEquiv hcounit hcoassoc).symm x = transitionInv d x := by
  simp [transitionEquiv]

end Coaction

section Cocycle

variable (d : M →ₗ[S] S ⊗[R] M)

/-- The transition map of a coaction is compatible with the second factors:
`θ_d (m ⊗ c b) = (1 ⊗ c) • θ_d (m ⊗ b)`. -/
theorem transition_tmul_mul (m : M) (b c : S) :
    transition d (m ⊗ₜ (c * b)) =
      (Algebra.lsmul R R M c).baseChange S (transition d (m ⊗ₜ b)) := by
  rw [transition_tmul, transition_tmul, map_mul, Module.End.mul_eq_comp, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

/-- The inverse transition map of a coaction is compatible with the second factors:
`ψ_d (s ⊗ c m) = (1 ⊗ c) • ψ_d (s ⊗ m)`. -/
theorem transitionInv_tmul_smul (s c : S) (m : M) :
    transitionInv d (s ⊗ₜ (c • m)) =
      (LinearMap.mulLeft R c).lTensor M (transitionInv d (s ⊗ₜ m)) := by
  rw [transitionInv_tmul, transitionInv_tmul, map_smul, ← LinearMap.smul_lTensor,
    LinearMap.lTensor_comm, AlgebraTensorModule.smul_eq_lsmul_rTensor c,
    show Algebra.lsmul R R S c = LinearMap.mulLeft R c by ext; simp]

/-- The map `a ⊗ t ⊗ v ↦ a ⊗ b t ⊗ c v`, used for the cocycle condition of `θ_d`. -/
private def scaleTail (b c : S) : S ⊗[R] (S ⊗[R] M) →ₗ[R] S ⊗[R] (S ⊗[R] M) :=
  (TensorProduct.map (LinearMap.mulLeft R b) (Algebra.lsmul R R M c)).lTensor S

private theorem baseChange12_assoc_baseChange_toLinearMap (b c : S) (x : S ⊗[R] M) :
    baseChange12 ((transition d).restrictScalars R) (TensorProduct.assoc R S M S
      ((Algebra.lsmul R R M b).baseChange S x ⊗ₜ c)) =
      scaleTail b c ((d.restrictScalars R).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul a n =>
    simp only [LinearMap.baseChange_tmul, Algebra.lsmul_apply,
      TensorProduct.assoc_tmul, baseChange12_tmul, LinearMap.restrictScalars_apply,
      transition_tmul, map_smul, scaleTail, LinearMap.lTensor_tmul]
    congr 1
    induction d n using TensorProduct.inductionOn with
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    | tmul t v => simp [smul_tmul']

private theorem lTensor_comm_assoc_baseChange_toLinearMap (b c : S) (x : S ⊗[R] M) :
    (TensorProduct.comm R M S).toLinearMap.lTensor S (TensorProduct.assoc R S M S
      ((Algebra.lsmul R R M c).baseChange S x ⊗ₜ b)) =
      scaleTail b c ((TensorProduct.mk R S M 1).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul a n => simp [scaleTail]

variable {d}
variable (hcoassoc : ∀ m, (d.restrictScalars R).baseChange S (d m) =
    (TensorProduct.mk R S M 1).baseChange S (d m))
include hcoassoc

/-- The transition map of a coaction satisfies the cocycle condition `θ₁₂ ∘ θ₀₁ = θ₀₂`. -/
theorem baseChange12_comp_baseChange01_transition :
    baseChange12 ((transition d).restrictScalars R) ∘ₗ
        baseChange01 ((transition d).restrictScalars R) =
      baseChange02 ((transition d).restrictScalars R) := by
  refine TensorProduct.ext_threefold fun m b c ↦ ?_
  rw [LinearMap.comp_apply, baseChange01_tmul, baseChange02_tmul, LinearMap.restrictScalars_apply,
    LinearMap.restrictScalars_apply, transition_tmul, transition_tmul,
    baseChange12_assoc_baseChange_toLinearMap, lTensor_comm_assoc_baseChange_toLinearMap,
    hcoassoc]

end Cocycle

/-! ### From a tensor overlap to a coaction -/

section Overlap

variable (θ : M ⊗[R] S →ₗ[S] S ⊗[R] M)

/-- The coaction `m ↦ θ (m ⊗ 1)` of a map `θ : M ⊗_R S → S ⊗_R M`. -/
def coaction : M →ₗ[S] S ⊗[R] M where
  toFun m := θ (m ⊗ₜ 1)
  map_add' m n := by rw [add_tmul, map_add]
  map_smul' s m := by rw [RingHom.id_apply, ← smul_tmul', map_smul]

@[simp]
theorem coaction_apply (m : M) : coaction θ m = θ (m ⊗ₜ 1) := by
  simp [coaction]

/-- The coaction of the transition map of `d` is `d`. -/
@[simp]
theorem coaction_transition (d : M →ₗ[S] S ⊗[R] M) : coaction (transition d) = d :=
  LinearMap.ext fun m ↦ by
    rw [coaction_apply, transition_tmul, map_one, Module.End.one_eq_id, LinearMap.baseChange_id,
      LinearMap.id_apply]

section SecondFactor

variable {θ}
variable (hθ : ∀ (m : M) (b c : S), θ (m ⊗ₜ (c * b)) =
  (Algebra.lsmul R R M c).baseChange S (θ (m ⊗ₜ b)))
include hθ

/-- A map `θ : M ⊗_R S → S ⊗_R M` compatible with the second factors is the transition map of
its coaction. -/
theorem transition_coaction : transition (coaction θ) = θ :=
  TensorProduct.AlgebraTensorModule.curry_injective <| LinearMap.ext₂ fun m b ↦ by
    simp only [AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_apply, curry_apply,
      transition_tmul, coaction_apply, ← hθ, mul_one]

/-- A map compatible with the second factors intertwines the second-factor actions. -/
theorem map_lTensor_mulLeft (c : S) (x : M ⊗[R] S) :
    θ ((LinearMap.mulLeft R c).lTensor M x) =
      (Algebra.lsmul R R M c).baseChange S (θ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m b => rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, hθ]

end SecondFactor

section Cocycle

private theorem baseChange_coaction_eq (x : S ⊗[R] M) :
    ((coaction θ).restrictScalars R).baseChange S x =
      baseChange12 (θ.restrictScalars R) (TensorProduct.assoc R S M S (x ⊗ₜ 1)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul a n => simp

omit [Module S M] [IsScalarTower R S M] in
private theorem baseChange_mk_eq (x : S ⊗[R] M) :
    (TensorProduct.mk R S M 1).baseChange S x =
      (TensorProduct.comm R M S).toLinearMap.lTensor S
        (TensorProduct.assoc R S M S (x ⊗ₜ 1)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul a n => simp

variable {θ}
variable (hcocycle : baseChange12 (θ.restrictScalars R) ∘ₗ baseChange01 (θ.restrictScalars R) =
  baseChange02 (θ.restrictScalars R))
include hcocycle

/-- The cocycle condition evaluated at `m ⊗ 1 ⊗ 1`: if `θ (m ⊗ 1) = Σ aᵢ ⊗ nᵢ`, then
`Σ aᵢ ⊗ θ (nᵢ ⊗ 1) = Σ aᵢ ⊗ 1 ⊗ nᵢ`. -/
private theorem baseChange12_assoc_coaction (m : M) :
    baseChange12 (θ.restrictScalars R) (TensorProduct.assoc R S M S (coaction θ m ⊗ₜ 1)) =
      (TensorProduct.comm R M S).toLinearMap.lTensor S
        (TensorProduct.assoc R S M S (coaction θ m ⊗ₜ 1)) := by
  have := congr($hcocycle ((m ⊗ₜ (1 : S)) ⊗ₜ (1 : S)))
  rwa [LinearMap.comp_apply, baseChange01_tmul, baseChange02_tmul] at this

/-- The coaction of a tensor overlap is coassociative: this is the cocycle condition at
`m ⊗ 1 ⊗ 1`. -/
theorem baseChange_coaction_coaction (m : M) :
    ((coaction θ).restrictScalars R).baseChange S (coaction θ m) =
      (TensorProduct.mk R S M 1).baseChange S (coaction θ m) := by
  rw [baseChange_coaction_eq, baseChange_mk_eq, baseChange12_assoc_coaction hcocycle]

end Cocycle

end Overlap

section Diagonal

variable {θ : M ⊗[R] S ≃ₗ[S] S ⊗[R] M}
  (hθ : ∀ (m : M) (b c : S), θ (m ⊗ₜ (c * b)) =
    (Algebra.lsmul R R M c).baseChange S (θ (m ⊗ₜ b)))
  (hcocycle : baseChange12 (θ.toLinearMap.restrictScalars R) ∘ₗ
      baseChange01 (θ.toLinearMap.restrictScalars R) =
    baseChange02 (θ.toLinearMap.restrictScalars R))

/-- The multiplication `M ⊗_R S → M`, `m ⊗ b ↦ b m`. -/
private def mulRight : M ⊗[R] S →ₗ[R] M :=
  (((LinearMap.id : M →ₗ[R] M).liftBaseChange S).restrictScalars R) ∘ₗ
    (TensorProduct.comm R M S).toLinearMap

private theorem mulRight_tmul (m : M) (b : S) : mulRight (m ⊗ₜ b : M ⊗[R] S) = b • m := by
  simp [mulRight]

private theorem mulRight_smul (a : S) (x : M ⊗[R] S) : mulRight (a • x) = a • mulRight x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul m b => rw [smul_tmul', mulRight_tmul, mulRight_tmul, smul_comm]

private theorem mulRight_lTensor_mulLeft (a : S) (x : M ⊗[R] S) :
    mulRight ((LinearMap.mulLeft R a).lTensor M x) = a • mulRight x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul m b => rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mulRight_tmul,
      mulRight_tmul, mul_smul]

include hθ in
/-- `m ↦ Σ bᵢ mᵢ`, where `θ⁻¹ (1 ⊗ m) = Σ mᵢ ⊗ bᵢ`, is a left inverse of
`m ↦ Σ aᵢ nᵢ`, where `θ (m ⊗ 1) = Σ aᵢ ⊗ nᵢ`. -/
private theorem mulRight_symm_tmul_liftBaseChange (x : S ⊗[R] M) :
    mulRight (θ.symm (1 ⊗ₜ (LinearMap.id : M →ₗ[R] M).liftBaseChange S x)) =
      mulRight (θ.symm x) := by
  have hsymm (c : S) (y : S ⊗[R] M) : θ.symm ((Algebra.lsmul R R M c).baseChange S y) =
      (LinearMap.mulLeft R c).lTensor M (θ.symm y) := by
    rw [θ.symm_apply_eq]
    have := map_lTensor_mulLeft (θ := θ.toLinearMap) hθ c (θ.symm y)
    rwa [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, eq_comm] at this
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul a n =>
    rw [LinearMap.liftBaseChange_tmul, LinearMap.id_apply,
      show (1 : S) ⊗ₜ[R] (a • n) = (Algebra.lsmul R R M a).baseChange S (1 ⊗ₜ n) by simp,
      hsymm, mulRight_lTensor_mulLeft,
      show a ⊗ₜ[R] n = a • ((1 : S) ⊗ₜ[R] n) by rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, mulRight_smul]

include hθ hcocycle in
/-- **Diagonal normalisation.** The coaction of a tensor overlap satisfies the counit law: if
`θ (m ⊗ 1) = Σ aᵢ ⊗ nᵢ`, then `Σ aᵢ nᵢ = m`. No flatness of `S` over `R` is needed. -/
theorem liftBaseChange_coaction (m : M) :
    (LinearMap.id : M →ₗ[R] M).liftBaseChange S (coaction θ.toLinearMap m) = m := by
  set θ' : M ⊗[R] S →ₗ[S] S ⊗[R] M := θ.toLinearMap
  set μ := (LinearMap.id : M →ₗ[R] M).liftBaseChange S
  -- `p = μ ∘ coaction θ` is idempotent: multiply out the cocycle condition at `m ⊗ 1 ⊗ 1`.
  have hidem (m : M) : μ (coaction θ' (μ (coaction θ' m))) = μ (coaction θ' m) := by
    set ν := μ.restrictScalars R ∘ₗ (μ.restrictScalars R).lTensor S
    have h₁ (x : S ⊗[R] M) : ν (baseChange12 (θ'.restrictScalars R)
        (TensorProduct.assoc R S M S (x ⊗ₜ 1))) = μ (coaction θ' (μ x)) := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
      | tmul a n => simp [ν, μ, θ']
    have h₂ (x : S ⊗[R] M) : ν ((TensorProduct.comm R M S).toLinearMap.lTensor S
        (TensorProduct.assoc R S M S (x ⊗ₜ 1))) = μ x := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
      | tmul a n => simp [ν, μ]
    rw [← h₁, baseChange12_assoc_coaction hcocycle, h₂]
  -- `p` has the left inverse `m ↦ mulRight (θ⁻¹ (1 ⊗ m))`.
  have hinv (m : M) : mulRight (θ.symm (1 ⊗ₜ μ (coaction θ' m))) = m := by
    rw [mulRight_symm_tmul_liftBaseChange hθ, coaction_apply]
    simp [θ', mulRight_tmul]
  rw [← hinv (μ (coaction θ' m)), hidem, hinv]

include hcocycle in
/-- If `R → S` is a ring epimorphism, every tensor overlap on `M` is the swap `m ⊗ b ↦ b ⊗ m`: it is
the identity of `M` under `M ⊗_R S ≅ M ≅ S ⊗_R M`. Compatibility with the second factors is
automatic here, so it is not assumed. -/
theorem apply_eq_comm_of_isEpi [Algebra.IsEpi R S] (x : M ⊗[R] S) :
    θ x = TensorProduct.comm R M S x := by
  -- The multiplication `S ⊗_R M → M` is bijective, so `a ⊗ n = 1 ⊗ a n` and `n ⊗ a = a n ⊗ 1`.
  have hS (a : S) (n : M) : a ⊗ₜ[R] n = 1 ⊗ₜ (a • n) :=
    (TensorProduct.lid' R S M).injective (by simp)
  have hM (n : M) (a : S) : n ⊗ₜ[R] a = (a • n) ⊗ₜ 1 :=
    (TensorProduct.comm R M S).injective (by simpa using hS a n)
  -- So `θ (n ⊗ 1) = 1 ⊗ k` for some `k`. The cocycle condition at `n ⊗ 1 ⊗ 1` then says
  -- `θ (k ⊗ 1) = 1 ⊗ k`, and `k = n` because `θ` is injective.
  have h (n : M) : θ (n ⊗ₜ 1) = 1 ⊗ₜ n := by
    obtain ⟨k, hk⟩ := (TensorProduct.lid' R S M).symm.surjective (θ (n ⊗ₜ 1))
    rw [TensorProduct.lid'_symm_apply] at hk
    have hk' : θ (k ⊗ₜ 1) = 1 ⊗ₜ k := (TensorProduct.lid' R S (S ⊗[R] M)).symm.injective <| by
      simpa [← hk] using baseChange12_assoc_coaction hcocycle n
    have hkn := congr(TensorProduct.lid' R S M (TensorProduct.comm R M S
      $(θ.injective (hk'.trans hk))))
    rw [← hk, show k = n by simpa using hkn]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul n b => rw [hM, h, TensorProduct.comm_tmul]

end Diagonal

section Morphism

variable {θ : M ⊗[R] S →ₗ[S] S ⊗[R] M} {θ' : M' ⊗[R] S →ₗ[S] S ⊗[R] M'}
  (hθ : ∀ (m : M) (b c : S), θ (m ⊗ₜ (c * b)) =
    (Algebra.lsmul R R M c).baseChange S (θ (m ⊗ₜ b)))
  (hθ' : ∀ (m : M') (b c : S), θ' (m ⊗ₜ (c * b)) =
    (Algebra.lsmul R R M' c).baseChange S (θ' (m ⊗ₜ b)))
include hθ hθ'

/-- An `S`-linear map `h` intertwines two maps `θ`, `θ'` compatible with the second factors,
`(1 ⊗ h) ∘ θ = θ' ∘ (h ⊗ 1)`, exactly when it intertwines their coactions. -/
theorem lTensor_comp_eq_comp_rTensor_iff (h : M →ₗ[S] M') :
    (h.restrictScalars R).lTensor S ∘ₗ θ.restrictScalars R =
        θ'.restrictScalars R ∘ₗ (h.restrictScalars R).rTensor S ↔
      (h.restrictScalars R).baseChange S ∘ₗ coaction θ = coaction θ' ∘ₗ h := by
  constructor
  · intro H
    ext m
    simpa [LinearMap.baseChange_eq_lTensor] using congr($H (m ⊗ₜ (1 : S)))
  · intro H
    -- `h` commutes with the second-factor actions, hence so does its base change.
    have hc (c : S) : (h.restrictScalars R).baseChange S ∘ₗ (Algebra.lsmul R R M c).baseChange S =
        (Algebra.lsmul R R M' c).baseChange S ∘ₗ (h.restrictScalars R).baseChange S := by
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
      exact congrArg _ (LinearMap.ext (h.map_smul c))
    refine TensorProduct.ext' fun m b ↦ ?_
    have hm := congr($H m)
    simp only [LinearMap.comp_apply, coaction_apply] at hm
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.rTensor_tmul,
      ← LinearMap.baseChange_eq_lTensor]
    rw [← mul_one b, hθ, hθ', ← hm, ← LinearMap.comp_apply, hc, LinearMap.comp_apply]

end Morphism

end TauCeti.TensorOverlap
