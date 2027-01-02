/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.VectorBundle.Associated.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# The complex vector bundle of a unitary representation

Let `P → B` be a principal `G`-bundle for a topological group `G`, and let `ρ : G →ₜ* U(n)` be a
continuous homomorphism into the unitary matrices of size `n`. The rows and columns are indexed by
an arbitrary finite type `ι`, for instance `Fin n`; `ℂⁿ` stands for `ι → ℂ` and `n` for the
cardinality of `ι`. The group `G` acts on `ℂⁿ` through `ρ`, by `g • z = ρ g *ᵥ z`; this is the
action `ContinuousMonoidHom.distribMulActionUnitary ρ`, explicit data rather than an instance, and
the associated bundle

`P ×_ρ ℂⁿ = TauCeti.UnitaryAssociatedBundle P ρ`

is a complex vector bundle over `B` with model fibre `ℂⁿ`. Its fibres are given no norm and no inner
product here: the norm of `ι → ℂ` is the supremum norm, which unitary matrices do not preserve
in general, so it does not descend to the fibres.

## Main definitions

* `ContinuousMonoidHom.distribMulActionUnitary ρ`: the action of `G` on `ℂⁿ` by the unitary
  matrices `ρ g`. It is not an instance.
* `TauCeti.UnitaryAssociatedBundle P ρ`: the complex vector bundle `P ×_ρ ℂⁿ`.
* `TauCeti.UnitaryAssociatedBundle.mk ρ p z`: the class `[p, z]`.
* `TauCeti.UnitaryAssociatedBundle.mkContinuousLinearEquiv ρ p`: the identification
  `z ↦ [p, z]` of `ℂⁿ` with the fibre of `p`.

## Main results

* `ContinuousMonoidHom.distribMulActionUnitary_smul`: `g` acts on `ℂⁿ` by the matrix `ρ g`.
* `TauCeti.UnitaryAssociatedBundle.mk_smul`: `[p · g, z] = [p, ρ g *ᵥ z]`.
* `TauCeti.UnitaryAssociatedBundle.mk_eq_mk_iff`: `[p, z] = [q, w]` exactly when `z = ρ g *ᵥ w`
  for the element `g` dividing `p` and `q`.
* `TauCeti.UnitaryAssociatedBundle.finrank_eq`: the fibres have complex dimension `|ι|`.
* `TauCeti.UnitaryAssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk`: the total space is an open
  quotient of `P × ℂⁿ`.
-/

public section

noncomputable section

open Bundle MulOpposite
open scoped Matrix

namespace ContinuousMonoidHom

variable {G : Type*} [Monoid G] [TopologicalSpace G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : G →ₜ* Matrix.unitaryGroup ι ℂ)

/-- The action of `G` on `ℂⁿ` through a continuous homomorphism `ρ : G →ₜ* U(n)` into the unitary
matrices, in which `g` acts by the matrix `ρ g`
(`ContinuousMonoidHom.distribMulActionUnitary_smul`). `G` may be any topological monoid. It is
explicit data, not an instance: `ℂⁿ` has one such action for every `ρ`, and some groups already act
on `ℂⁿ` in Mathlib.

For a group with such an action, such as `Circle`, which acts by scalars, `•` means Mathlib's
action, even where this one is installed locally, and so does
`TauCeti.AssociatedBundle G P (ι → ℂ)`, which does not mention `ρ`; only a search for
`DistribMulAction` itself then finds this one, so the two can be mixed. So statements about a
particular group should use `distribMulActionUnitary_smul` and `TauCeti.UnitaryAssociatedBundle`,
which name `ρ`. See library note [reducible non-instances]. -/
abbrev distribMulActionUnitary : DistribMulAction G (ι → ℂ) :=
  DistribMulAction.compHom (ι → ℂ) (ρ : G →* Matrix.unitaryGroup ι ℂ)

/-- In the action of `G` on `ℂⁿ` through `ρ`, the element `g` acts by the matrix `ρ g`. The action
is named in the statement, which therefore says the same for every group `G`. -/
@[simp]
theorem distribMulActionUnitary_smul (g : G) (z : ι → ℂ) :
    letI := ρ.distribMulActionUnitary
    g • z = (ρ g : Matrix ι ι ℂ) *ᵥ z :=
  (rfl)

-- The next instances are propositions about the action `ρ.distribMulActionUnitary`, which their
-- types name; they provide no action.
instance smulCommClass_distribMulActionUnitary :
    letI := ρ.distribMulActionUnitary; SMulCommClass G ℂ (ι → ℂ) :=
  letI := ρ.distribMulActionUnitary
  ⟨fun g c z ↦ by simp only [ρ.distribMulActionUnitary_smul, Matrix.mulVec_smul]⟩

instance continuousSMul_distribMulActionUnitary :
    letI := ρ.distribMulActionUnitary; ContinuousSMul G (ι → ℂ) :=
  MulAction.continuousSMul_compHom (map_continuous ρ)

end ContinuousMonoidHom

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →ₜ* Matrix.unitaryGroup ι ℂ)

/-- The **complex vector bundle of a unitary representation**: for a principal `G`-bundle `P → B`
and a continuous homomorphism `ρ : G →ₜ* U(n)`, the complex vector bundle `P ×_ρ ℂⁿ` associated to
`P` by the action `g • z = ρ g *ᵥ z` of `G` on `ℂⁿ`. The representation is an explicit argument, so
the action is that of `ρ` for every group `G`, the circle included. -/
abbrev UnitaryAssociatedBundle : B → Type _ :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle G P (ι → ℂ)

namespace UnitaryAssociatedBundle

-- The instances of associated bundles look for an action of `G` on `ℂⁿ` by instance search. These
-- take it from the representation instead.
instance instAddCommGroup (b : B) : AddCommGroup (UnitaryAssociatedBundle P ρ b) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.instAddCommGroup b

instance instIsTopologicalAddGroup (b : B) :
    IsTopologicalAddGroup (UnitaryAssociatedBundle P ρ b) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.instIsTopologicalAddGroup b

instance instModule (b : B) : Module ℂ (UnitaryAssociatedBundle P ρ b) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.instModule b

instance instContinuousSMul (b : B) : ContinuousSMul ℂ (UnitaryAssociatedBundle P ρ b) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.instContinuousSMul b

instance instVectorBundle : VectorBundle ℂ (ι → ℂ) (UnitaryAssociatedBundle P ρ) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.instVectorBundle

instance instFiniteDimensional (b : B) : FiniteDimensional ℂ (UnitaryAssociatedBundle P ρ b) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.instFiniteDimensional b

/-- The fibres of `P ×_ρ ℂⁿ` have complex dimension `n`, the cardinality of `ι`. -/
theorem finrank_eq (b : B) : Module.finrank ℂ (UnitaryAssociatedBundle P ρ b) = Fintype.card ι :=
  letI := ρ.distribMulActionUnitary
  (AssociatedBundle.finrank_eq (𝕜 := ℂ) (G := G) (P := P) (F := ι → ℂ) b).trans
    (Module.finrank_pi ℂ)

variable {P}

/-- The class `[p, z]` in `P ×_ρ ℂⁿ` of a point `p` of `P` and `z : ℂⁿ`. -/
abbrev mk {b : B} (p : P b) (z : ι → ℂ) : UnitaryAssociatedBundle P ρ b :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.mk G p z

/-- `[p · g, z] = [p, ρ g *ᵥ z]` in the bundle of `ρ`. -/
theorem mk_smul {b : B} (p : P b) (g : G) (z : ι → ℂ) :
    mk ρ (op g • p) z = mk ρ p ((ρ g : Matrix ι ι ℂ) *ᵥ z) :=
  letI := ρ.distribMulActionUnitary
  (AssociatedBundle.mk_smul p g z).trans (congrArg (mk ρ p) (ρ.distribMulActionUnitary_smul g z))

/-- The class `[p, 0]` is the zero of the fibre. -/
theorem mk_zero {b : B} (p : P b) : mk ρ p 0 = 0 :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.mk_zero p

/-- The classes `[p, z]` for a fixed point `p` are additive in `z`. -/
theorem mk_add {b : B} (p : P b) (z w : ι → ℂ) : mk ρ p (z + w) = mk ρ p z + mk ρ p w :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.mk_add p z w

/-- The classes `[p, z]` for a fixed point `p` respect negation. -/
theorem mk_neg {b : B} (p : P b) (z : ι → ℂ) : mk ρ p (-z) = -mk ρ p z :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.mk_neg p z

/-- The classes `[p, z]` for a fixed point `p` respect multiplication of `z` by complex scalars.
For the full `ℂ`-linearity of `z ↦ [p, z]` see
`TauCeti.UnitaryAssociatedBundle.mkContinuousLinearEquiv`. -/
theorem mk_smul_scalar {b : B} (p : P b) (c : ℂ) (z : ι → ℂ) :
    mk ρ p (c • z) = c • mk ρ p z :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.mk_smul_scalar p c z

/-- `[p, z] = [q, w]` exactly when `z = ρ g *ᵥ w`, where `g` is the element of `G` dividing `p` and
`q`. -/
theorem mk_eq_mk_iff {b : B} {p q : P b} {z w : ι → ℂ} :
    mk ρ p z = mk ρ q w ↔
      z = (ρ (PrincipalBundle.division G p q) : Matrix ι ι ℂ) *ᵥ w :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.mk_eq_mk_iff.trans
    (Eq.congr_right (ρ.distribMulActionUnitary_smul (PrincipalBundle.division G p q) w))

/-- Each point `p` of the fibre of `P` identifies `ℂⁿ` with the fibre of `P ×_ρ ℂⁿ`. -/
theorem mk_bijective {b : B} (p : P b) : Function.Bijective (mk ρ p) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.mk_bijective p

/-- The continuous linear equivalence `z ↦ [p, z]` from `ℂⁿ` to the fibre of `P ×_ρ ℂⁿ` at a point
`p` of `P`, for the action `ρ.distribMulActionUnitary` of `G` on `ℂⁿ`. -/
def mkContinuousLinearEquiv {b : B} (p : P b) :
    (ι → ℂ) ≃L[ℂ] UnitaryAssociatedBundle P ρ b :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.mkContinuousLinearEquiv ℂ G p

/-- The identification of `ℂⁿ` with the fibre at `p` sends `z` to the class `[p, z]`. -/
@[simp]
theorem mkContinuousLinearEquiv_apply {b : B} (p : P b) (z : ι → ℂ) :
    mkContinuousLinearEquiv ρ p z = mk ρ p z :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.mkContinuousLinearEquiv_apply p z

/-- The coordinate of the class `[q, z]` with respect to the point `p` is `ρ g *ᵥ z`, where `g` is
the element of `G` dividing `p` and `q`. -/
@[simp]
theorem mkContinuousLinearEquiv_symm_apply_mk {b : B} (p q : P b) (z : ι → ℂ) :
    (mkContinuousLinearEquiv ρ p).symm (mk ρ q z) =
      (ρ (PrincipalBundle.division G p q) : Matrix ι ι ℂ) *ᵥ z :=
  letI := ρ.distribMulActionUnitary
  (AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk p q z).trans
    (ρ.distribMulActionUnitary_smul _ z)

variable (P) in
/-- The map `(p, z) ↦ [p, z]` from the total space of `P` times `ℂⁿ` onto the total space of
`P ×_ρ ℂⁿ` is an open quotient map. -/
theorem isOpenQuotientMap_totalSpaceMk_mk :
    IsOpenQuotientMap fun x : TotalSpace G P × (ι → ℂ) ↦
      (⟨x.1.proj, mk ρ x.1.snd x.2⟩ : TotalSpace (ι → ℂ) (UnitaryAssociatedBundle P ρ)) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk G P (ι → ℂ)

end UnitaryAssociatedBundle

end TauCeti
