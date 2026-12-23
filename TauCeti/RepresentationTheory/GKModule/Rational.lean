/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal.Complex
public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GKModule.Irreducible
public import TauCeti.Algebra.Lie.Orthogonal.ComplexAd
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Analytic
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Conjugation

/-!
# The `(𝔤𝔩ₙ(ℂ), O(n))`-module of a rational representation of `GLₙ(ℂ)`

Let `ρ` be a rational representation of `GLₙ(ℂ)` on `W` and `s : ℂ`. The finite-dimensional
representation `g ↦ |det g| ^ s ρ(g)` of `GLₙ(ℝ)` has a `(𝔤𝔩ₙ(ℂ), O(n))`-module, on the vector
space `W`:

* `X ∈ 𝔤𝔩ₙ(ℂ)` acts by `dρ(X) + s tr(X)`, with `dρ` the differential of `ρ`;
* `g ∈ O(n)` acts by `ρ(g)`, since `|det g| = 1`.

This file constructs it and proves that it is compatible with the inclusion `Lie O(n) → 𝔤𝔩ₙ(ℂ)`,
and that it is irreducible exactly when `ρ` is. The construction uses `dρ` and not the group
`GLₙ(ℝ)`: the function `|det g| ^ s` enters only through its differential `s tr` at `1` and its
restriction to `O(n)`.

The intended application is to `n = 2` and `ρ = Sym^d ⊗ det^k`, a symmetric power of the standard
representation twisted by an integer power of the determinant, as models of the irreducible
finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-modules. The parity of `k` accounts for the twist by the
character `sgn ∘ det`, which `|det| ^ s` does not see.

## Main definitions

* `TauCeti.IsRationalRep.GKSpace hρ s`: the space `W` with `X ∈ 𝔤𝔩ₙ(ℂ)` acting by
  `dρ(X) + s tr(X)`.
* `TauCeti.IsRationalRep.gkModule hρ s`: the `(𝔤𝔩ₙ(ℂ), O(n))`-module.
* `TauCeti.IsRationalRep.gkSubmoduleOrderIso hρ s`: its submodules are the subrepresentations
  of `ρ`.

## Main results

* `TauCeti.IsRationalRep.isCompatible_gkModule`: it is compatible with
  `TauCeti.orthogonalLieInclusion`.
* `TauCeti.IsRationalRep.isIrreducible_gkModule_iff`: it is irreducible exactly when `ρ` is.
* `TauCeti.IsRationalRep.isHarishChandraModule_gkModule`: it is a Harish-Chandra module.
-/

public section

noncomputable section

open Manifold Matrix
open scoped ContDiff Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace TauCeti.IsRationalRep

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-! ### The action of `𝔤𝔩ₙ(ℂ)` -/

/-- The linear map `X ↦ dρ(X) + s tr(X)`. -/
private def twistedDifferentialLinear (hρ : IsRationalRep ρ) (s : ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ W :=
  hρ.differential.toLinearMap + (s • Matrix.traceLinearMap (Fin n) ℂ ℂ).smulRight 1

private theorem twistedDifferentialLinear_apply (hρ : IsRationalRep ρ) (s : ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (w : W) :
    twistedDifferentialLinear hρ s X w = hρ.differential X w + (s * X.trace) • w := by
  simp [twistedDifferentialLinear]

/-- The action `X ↦ dρ(X) + s tr(X)` of `𝔤𝔩ₙ(ℂ)`, the differential at `1` of the representation
`g ↦ |det g| ^ s ρ(g)` of `GLₙ(ℝ)`, extended to complex matrices. -/
def twistedDifferential (hρ : IsRationalRep ρ) (s : ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W where
  toLinearMap := twistedDifferentialLinear hρ s
  map_lie' {X Y} := LinearMap.ext fun w ↦ by
    have htr : (⁅X, Y⁆).trace = 0 := by
      rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self]
    refine (twistedDifferentialLinear_apply hρ s ⁅X, Y⁆ w).trans ?_
    rw [htr, mul_zero, zero_smul, add_zero, LieHom.map_lie, Ring.lie_def, Ring.lie_def]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, AddHom.toFun_eq_coe,
      LinearMap.coe_toAddHom, twistedDifferentialLinear_apply, map_add, map_smul]
    module

/-- `X` acts by `dρ(X) + s tr(X)`. -/
@[simp]
theorem twistedDifferential_apply (hρ : IsRationalRep ρ) (s : ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
    (w : W) : hρ.twistedDifferential s X w = hρ.differential X w + (s * X.trace) • w :=
  twistedDifferentialLinear_apply hρ s X w

/-- The space `W` of a rational representation `ρ` of `GLₙ(ℂ)`, as a `𝔤𝔩ₙ(ℂ)`-module on which `X`
acts by `dρ(X) + s tr(X)`. The type synonym is exposed because the transported instances need its
underlying type. -/
@[expose]
def GKSpace {ρ : Representation ℂ (GL (Fin n) ℂ) W} (_hρ : IsRationalRep ρ) (_s : ℂ) : Type _ := W

variable (hρ : IsRationalRep ρ) (s : ℂ)

instance instAddCommGroupGKSpace : AddCommGroup (hρ.GKSpace s) := inferInstanceAs (AddCommGroup W)

instance instModuleGKSpace : Module ℂ (hρ.GKSpace s) := inferInstanceAs (Module ℂ W)

/-- The identification of `TauCeti.IsRationalRep.GKSpace hρ s` with the space `W` of `ρ`. -/
def gkSpaceEquiv : hρ.GKSpace s ≃ₗ[ℂ] W := LinearEquiv.refl ℂ W

/-- `X ∈ 𝔤𝔩ₙ(ℂ)` acts by `dρ(X) + s tr(X)`. -/
instance instLieRingModuleGKSpace : LieRingModule (Matrix (Fin n) (Fin n) ℂ) (hρ.GKSpace s) :=
  LieRingModule.compLieHom W (hρ.twistedDifferential s)

instance instLieModuleGKSpace : LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) (hρ.GKSpace s) :=
  LieModule.compLieHom W (hρ.twistedDifferential s)

instance instFiniteDimensionalGKSpace : FiniteDimensional ℂ (hρ.GKSpace s) :=
  have := hρ.finite
  Module.Finite.equiv (hρ.gkSpaceEquiv s).symm

/-- `X ∈ 𝔤𝔩ₙ(ℂ)` acts by `dρ(X) + s tr(X)`. -/
@[simp]
theorem gkSpaceEquiv_lie (X : Matrix (Fin n) (Fin n) ℂ) (v : hρ.GKSpace s) :
    hρ.gkSpaceEquiv s ⁅X, v⁆ =
      hρ.differential X (hρ.gkSpaceEquiv s v) + (s * X.trace) • hρ.gkSpaceEquiv s v :=
  hρ.twistedDifferential_apply s X (hρ.gkSpaceEquiv s v)

/-! ### The `(𝔤𝔩ₙ(ℂ), O(n))`-module -/

/-- **The `(𝔤𝔩ₙ(ℂ), O(n))`-module of a rational representation** `ρ` of `GLₙ(ℂ)`, twisted by
`|det| ^ s`: a matrix `X` acts by `dρ(X) + s tr(X)`, and `g ∈ O(n)` by `ρ(g)`. -/
def gkModule : GKModule (orthogonalAd (Fin n)) (hρ.GKSpace s) where
  ρ := (hρ.gkSpaceEquiv s).symm.conjRingEquiv.toMonoidHom.comp
    (ρ.comp (Unitary.toUnits.comp orthogonalComplexMatrix))
  map_lie g X v := by
    have hinv : (((Unitary.toUnits (orthogonalComplexMatrix g))⁻¹ : GL (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) = (orthogonalComplexMatrix g : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
      ext i j
      simp [← map_inv]
    have htr : (orthogonalAd (Fin n) g X).trace = X.trace := by
      rw [orthogonalAd_apply, ← hinv, ← Unitary.val_toUnits_apply, trace_mul_comm, ← mul_assoc,
        Units.inv_mul, one_mul]
    refine (hρ.gkSpaceEquiv s).injective ?_
    simp only [MonoidHom.comp_apply, gkSpaceEquiv_lie, htr]
    have h := hρ.apply_differential_apply (Unitary.toUnits (orthogonalComplexMatrix g)) X
      (hρ.gkSpaceEquiv s v)
    rw [hinv, Unitary.val_toUnits_apply, ← orthogonalAd_apply] at h
    simp [h]
  isGFinite v := .of_finiteDimensional v

/-- `g ∈ O(n)` acts by `ρ(g)`. -/
@[simp]
theorem gkSpaceEquiv_gkModule_ρ (g : orthogonalGroup (Fin n) ℝ) (v : hρ.GKSpace s) :
    hρ.gkSpaceEquiv s ((hρ.gkModule s).ρ g v) =
      ρ (Unitary.toUnits (orthogonalComplexMatrix g)) (hρ.gkSpaceEquiv s v) := by
  simp [gkModule]

/-- The `(𝔤𝔩ₙ(ℂ), O(n))`-module of a rational representation is a Harish-Chandra module, being
finite-dimensional. -/
theorem isHarishChandraModule_gkModule : (hρ.gkModule s).IsHarishChandraModule :=
  GKModule.isHarishChandraModule_of_finiteDimensional _

/-- **Compatibility**: the action of `O(n)` on the `(𝔤𝔩ₙ(ℂ), O(n))`-module of a rational
representation is smooth, with differential the action of `Lie O(n) ⊆ 𝔤𝔩ₙ(ℂ)`. The twist does not
contribute, since the matrices in `Lie O(n)` have trace zero. -/
theorem isCompatible_gkModule : (hρ.gkModule s).IsCompatible (orthogonalLieInclusion (Fin n)) := by
  -- A matrix coefficient of `O(n)` is the restriction of one of `GLₙ(ℂ)`, which extends to all
  -- matrices.
  have key (f : Module.Dual ℂ (hρ.GKSpace s)) (v : hρ.GKSpace s) :
      ∃ F : Matrix (Fin n) (Fin n) ℂ → ℂ,
        (fun g : orthogonalGroup (Fin n) ℝ ↦ f ((hρ.gkModule s).ρ g v)) =
          F ∘ (fun g ↦ (orthogonalComplexMatrix g : Matrix (Fin n) (Fin n) ℂ)) ∧
        (∀ g : orthogonalGroup (Fin n) ℝ,
          ContDiffAt ℂ ω F (orthogonalComplexMatrix g : Matrix (Fin n) (Fin n) ℂ)) ∧
        ∀ X, fderiv ℂ F 1 X = f ((hρ.gkSpaceEquiv s).symm
          (hρ.differential X (hρ.gkSpaceEquiv s v))) := by
    obtain ⟨F, hF, hFd, hF1⟩ := hρ.exists_forall_eq_and_contDiffAt_and_fderiv_eq
      (f ∘ₗ (hρ.gkSpaceEquiv s).symm.toLinearMap) (hρ.gkSpaceEquiv s v)
    refine ⟨F, funext fun g ↦ ?_, fun g ↦ hFd (Unitary.toUnits (orthogonalComplexMatrix g)), hF1⟩
    rw [Function.comp_apply, ← Unitary.val_toUnits_apply, hF, ← gkSpaceEquiv_gkModule_ρ,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  refine ⟨fun f v ↦ ?_, fun f v X ↦ ?_⟩
  · obtain ⟨F, hF, hFd, -⟩ := key f v
    rw [hF]
    exact fun g ↦ (((hFd g).restrict_scalars ℝ).of_le (by simp)).contMDiffAt.comp g
      (contMDiff_orthogonalComplexMatrix g)
  · obtain ⟨F, hF, hFd, hF1⟩ := key f v
    have hd := ((hFd 1).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have h := hd.hasMFDerivAt.comp (1 : orthogonalGroup (Fin n) ℝ)
      (contMDiff_orthogonalComplexMatrix.mdifferentiable (by simp) 1).hasMFDerivAt
    rw [hF]
    refine (DFunLike.congr_fun h.mfderiv X).trans ?_
    refine (congrArg _ (mfderiv_orthogonalComplexMatrix_one_apply X)).trans ?_
    rw [map_one]
    refine (hF1 _).trans (congrArg f ((hρ.gkSpaceEquiv s).injective ?_))
    simp only [LinearEquiv.apply_symm_apply, gkSpaceEquiv_lie, trace_orthogonalLieInclusion,
      mul_zero, zero_smul, add_zero]

/-! ### Submodules -/

/-- A `𝔤𝔩ₙ(ℂ)`-stable subspace is stable under `GLₙ(ℂ)`. -/
private theorem symm_apply_mem_of_lie_mem {U : Submodule ℂ (hρ.GKSpace s)}
    (hU : ∀ (X : Matrix (Fin n) (Fin n) ℂ), ∀ v ∈ U, ⁅X, v⁆ ∈ U) (g : GL (Fin n) ℂ) {w : W}
    (hw : (hρ.gkSpaceEquiv s).symm w ∈ U) : (hρ.gkSpaceEquiv s).symm (ρ g w) ∈ U := by
  let e := hρ.gkSpaceEquiv s
  refine (Representation.mem_invtSubmodule ρ).1
    ((hρ.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential
      (U.comap e.symm.toLinearMap)).2 fun X w hw ↦ ?_) g hw
  have hw : e.symm w ∈ U := Submodule.mem_comap.1 hw
  have h := sub_mem (hU X _ hw) (U.smul_mem (s * X.trace) hw)
  have h' : ⁅X, e.symm w⁆ - (s * X.trace) • e.symm w = e.symm (hρ.differential X w) :=
    e.injective (by simp [e])
  rw [h'] at h
  exact h

/-- An invariant subspace of `ρ` is stable under `𝔤𝔩ₙ(ℂ)`. -/
private theorem gkSpaceEquiv_lie_mem (S : Subrepresentation ρ) (X : Matrix (Fin n) (Fin n) ℂ)
    {v : hρ.GKSpace s} (hv : hρ.gkSpaceEquiv s v ∈ S.toSubmodule) :
    hρ.gkSpaceEquiv s ⁅X, v⁆ ∈ S.toSubmodule := by
  rw [gkSpaceEquiv_lie]
  exact add_mem ((hρ.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential _).1
    ((Representation.mem_invtSubmodule ρ).2 fun g _ hw ↦ S.apply_mem_toSubmodule g hw) X hv)
    (S.toSubmodule.smul_mem _ hv)

/-- **The `(𝔤𝔩ₙ(ℂ), O(n))`-submodules are the subrepresentations of `ρ`.** The subspaces stable
under `𝔤𝔩ₙ(ℂ)` are those stable under `GLₙ(ℂ)`, and these are stable under `O(n)`. -/
def gkSubmoduleOrderIso : GKSubmodule (hρ.gkModule s) ≃o Subrepresentation ρ where
  toFun N := ⟨N.toLieSubmodule.toSubmodule.comap (hρ.gkSpaceEquiv s).symm.toLinearMap,
    fun g _ hw ↦ hρ.symm_apply_mem_of_lie_mem s (fun _ _ hv ↦ N.toLieSubmodule.lie_mem hv) g hw⟩
  invFun S :=
    { toLieSubmodule :=
        { S.toSubmodule.comap (hρ.gkSpaceEquiv s).toLinearMap with
          lie_mem := fun {X _} hv ↦ hρ.gkSpaceEquiv_lie_mem s S X hv }
      apply_mem _ _ hv := S.apply_mem_toSubmodule _ hv }
  left_inv N := GKSubmodule.toLieSubmodule_injective <| LieSubmodule.ext _ _ fun v ↦ by simp
  right_inv S := Subrepresentation.toSubmodule_injective <| Submodule.ext fun w ↦ by simp
  map_rel_iff' := Submodule.comap_le_comap_iff_of_surjective (hρ.gkSpaceEquiv s).symm.surjective

/-- The subrepresentation of `ρ` attached to a `(𝔤𝔩ₙ(ℂ), O(n))`-submodule has the same vectors. -/
@[simp]
theorem mem_gkSubmoduleOrderIso_iff {N : GKSubmodule (hρ.gkModule s)} {w : W} :
    w ∈ hρ.gkSubmoduleOrderIso s N ↔ (hρ.gkSpaceEquiv s).symm w ∈ N :=
  Iff.rfl

/-- The `(𝔤𝔩ₙ(ℂ), O(n))`-submodule attached to a subrepresentation of `ρ` has the same vectors. -/
@[simp]
theorem mem_gkSubmoduleOrderIso_symm_iff {S : Subrepresentation ρ} {v : hρ.GKSpace s} :
    v ∈ (hρ.gkSubmoduleOrderIso s).symm S ↔ hρ.gkSpaceEquiv s v ∈ S :=
  Iff.rfl

/-- **The `(𝔤𝔩ₙ(ℂ), O(n))`-module of a rational representation is irreducible exactly when the
representation is.** -/
theorem isIrreducible_gkModule_iff : (hρ.gkModule s).IsIrreducible ↔ ρ.IsIrreducible :=
  OrderIso.isSimpleOrder_iff (hρ.gkSubmoduleOrderIso s)

end TauCeti.IsRationalRep
