/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
public import TauCeti.RepresentationTheory.Langlands.ContinuousParameter.Basic
public import TauCeti.RepresentationTheory.Langlands.Parameter.LanglandsGroup
public import TauCeti.Topology.Algebra.ContinuousMulEquiv
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
import TauCeti.GroupTheory.OrderOfElement.Cauchy

/-!
# Langlands parameters with values in a torus

Let `G = Spec H` be an affine group over a topological field `K` all of whose `K`-points are
semisimple, for example a torus, and let `W` act on `G`. Let `S` be an affine group that has only
the trivial homomorphism to `G`. This holds if `S` is trivial, and also if `S = SL₂` and `G` is
commutative. Then a Langlands parameter `W × S(K) → G(K) ⋊ W` is determined by its restriction to
`W`. Suppose that the order of the finite group of automorphisms by which `W` acts on `G` is nonzero
in `K`, as it is in characteristic zero. Then the condition of semisimplicity is automatic, and the
parameters are the continuous crossed cocycles `W → G(K)`. Without this assumption even the trivial
cocycle can fail to give a parameter, by `TauCeti.Langlands.LGroup.isSemisimple_inr_iff`.

If moreover `W` acts trivially on the group `G(K)`, then the parameters are the continuous
homomorphisms `W → G(K)`. If the group `G(K)` is also commutative, then it acts trivially on them by
conjugation, so the classes of parameters are the continuous homomorphisms `W → G(K)`. For `G = 𝔾ₘ`,
which is the dual group of `GL₁`, they are the continuous characters `W → Kˣ`.

Both assumptions on the action hold if `W` acts trivially on `G` itself, by
`TauCeti.CommHopfAlgCat.pointsAction_one` and `MonoidHom.neZero_natCard_range_of_eq_one`. They also
hold for some nontrivial actions: inversion on `𝔾ₘ` over the field with three elements has order two
and fixes all `K`-points.

## Main definitions

* `TauCeti.Langlands.Parameter.continuousParameterEquiv`: parameters as continuous parameters of
  `W`, that is, as continuous homomorphisms `W → G(K) ⋊ W` over `W`.
* `TauCeti.Langlands.Parameter.weilCocycleEquiv`: parameters as crossed cocycles of `W`.
* `TauCeti.Langlands.Parameter.continuousMonoidHomEquiv`: parameters as homomorphisms
  `W → G(K)`, if `W` acts trivially on `G(K)`.
* `TauCeti.Langlands.ParameterClass.continuousMonoidHomEquiv`: the same for classes of parameters.
* `TauCeti.Langlands.ParameterClass.multiplicativeGroupEquiv`: classes of parameters with values in
  `𝔾ₘ` as continuous characters `W → Kˣ`.
* `TauCeti.Langlands.ParameterClass.multiplicativeGroupEquivOfAbelianization`: classes of parameters
  with values in `𝔾ₘ` as continuous characters of a group identified with the topological
  abelianization of `W`, if `Kˣ` is a T₁ space.

## Main results

* `TauCeti.Langlands.Parameter.coe_weilCocycleEquiv_smul`: if the multiplication of the L-group is
  separately continuous, so that conjugation of parameters is defined, then it is gauge of crossed
  cocycles. So the classes of parameters are the classes of continuous crossed cocycles.

## References

* A. Borel, *Automorphic L-functions*, §§8–9.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open scoped LaurentPolynomial

namespace TauCeti.Langlands

universe u

variable {K : Type u} [Field K] [TopologicalSpace K] {H S : _root_.CommHopfAlgCat.{u} K}
  {W : Type*} [Group W] [TopologicalSpace W] {σ : W →* Aut H} [Finite σ.range]

namespace Parameter

section Cocycle

variable [Subsingleton (H ⟶ S)] [NeZero (Nat.card σ.range : K)]

/-- **Parameters with values in a torus are continuous parameters of `W`.** Let `G` be an affine
group all of whose `K`-points are semisimple, for example a torus, and let every homomorphism
`S → G` be trivial. Let the order of the group of automorphisms by which `W` acts on `G` be nonzero
in `K`, which holds in characteristic zero. Restriction to `W` identifies Langlands parameters with
the continuous homomorphisms `W → G(K) ⋊ W` over `W`, because their values are semisimple. -/
def continuousParameterEquiv (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) :
    Parameter σ S ≃ ContinuousParameter σ K :=
  weilEquiv.trans
    { toFun r := ⟨r.val, MonoidHom.ext r.property.1⟩
      invFun φ := ⟨φ.toContinuousMonoidHom, φ.right_apply, fun _ ↦
        LGroup.isSemisimple_of_forall_isSemisimplePoint hs <|
          σ.range.natCast_orderOf_ne_zero ⟨_, rfl⟩ (NeZero.ne _)⟩
      left_inv _ := rfl
      right_inv _ := rfl }

@[simp]
theorem continuousParameterEquiv_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (φ : Parameter σ S) (w : W) : continuousParameterEquiv hs φ w = φ (w, 1) := by
  simp [continuousParameterEquiv]

@[simp]
theorem continuousParameterEquiv_symm_apply
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (φ : ContinuousParameter σ K)
    (x : W × WithConv (S →ₐ[K] K)) : (continuousParameterEquiv hs).symm φ x = φ x.1 := by
  simp [continuousParameterEquiv]

/-- Restriction to `W` is compatible with conjugation of parameters. -/
@[simp]
theorem continuousParameterEquiv_smul [SeparatelyContinuousMul (LGroup σ K)]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (h : WithConv (H →ₐ[K] K))
    (φ : Parameter σ S) :
    continuousParameterEquiv hs (h • φ) = h • continuousParameterEquiv hs φ :=
  DFunLike.ext _ _ fun w ↦ by simp

/-- **Parameters with values in a torus are crossed cocycles of `W`.** Let `G` be an affine group
all of whose `K`-points are semisimple, for example a torus, and let every homomorphism `S → G` be
trivial. Let the order of the group of automorphisms by which `W` acts on `G` be nonzero in `K`,
which holds in characteristic zero. The `G(K)`-coordinate on `W` identifies Langlands parameters
with the continuous crossed cocycles `W → G(K)`. -/
def weilCocycleEquiv (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) : Parameter σ S ≃
    {c : CrossedCocycle (pointsAction σ K) // Continuous c} :=
  (continuousParameterEquiv hs).trans ContinuousParameter.equivCrossedCocycle

@[simp]
theorem coe_weilCocycleEquiv_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (φ : Parameter σ S) (w : W) : (weilCocycleEquiv hs φ).val w = (φ (w, 1)).left := by
  simp [weilCocycleEquiv]

@[simp]
theorem weilCocycleEquiv_symm_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (c)
    (x : W × WithConv (S →ₐ[K] K)) :
    (weilCocycleEquiv (σ := σ) hs).symm c x = ⟨c.val x.1, x.1⟩ := by
  simp [weilCocycleEquiv]

/-- Conjugation of parameters, which is defined if the multiplication of the L-group is separately
continuous, is gauge of crossed cocycles of `W`. -/
@[simp]
theorem coe_weilCocycleEquiv_smul [SeparatelyContinuousMul (LGroup σ K)]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (h : WithConv (H →ₐ[K] K))
    (φ : Parameter σ S) :
    (weilCocycleEquiv hs (h • φ)).val = h • (weilCocycleEquiv hs φ).val :=
  CrossedCocycle.ext fun w ↦ by simp [mul_assoc]

end Cocycle

section TrivialAction

variable [Subsingleton (H ⟶ S)] [NeZero (Nat.card σ.range : K)] (hσ : pointsAction σ K = 1)

/-- **Parameters with values in a torus with trivial action are homomorphisms.** Let `G` be an
affine group all of whose `K`-points are semisimple, for example a torus, and let every homomorphism
`S → G` be trivial. Let `W` act trivially on the group `G(K)`, and let the order of the group of
automorphisms by which `W` acts on `G` be nonzero in `K`. Both hold if `W` acts trivially on `G`.
The `G(K)`-coordinate on `W` identifies Langlands parameters with the continuous homomorphisms
`W → G(K)`. -/
def continuousMonoidHomEquiv (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) :
    Parameter σ S ≃ (W →ₜ* WithConv (H →ₐ[K] K)) :=
  (continuousParameterEquiv hs).trans (ContinuousParameter.equivContinuousMonoidHom hσ)

@[simp]
theorem continuousMonoidHomEquiv_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (φ : Parameter σ S) (w : W) : continuousMonoidHomEquiv hσ hs φ w = (φ (w, 1)).left := by
  simp [continuousMonoidHomEquiv]

@[simp]
theorem continuousMonoidHomEquiv_symm_apply (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g)
    (χ : W →ₜ* WithConv (H →ₐ[K] K)) (x : W × WithConv (S →ₐ[K] K)) :
    (continuousMonoidHomEquiv (σ := σ) hσ hs).symm χ x = ⟨χ x.1, x.1⟩ := by
  simp [continuousMonoidHomEquiv]

end TrivialAction

end Parameter

namespace ParameterClass

variable [SeparatelyContinuousMul (LGroup σ K)] [Subsingleton (H ⟶ S)]
  [NeZero (Nat.card σ.range : K)] (hσ : pointsAction σ K = 1)

/-- **Classes of parameters with values in a torus with trivial action are homomorphisms.** Let `G`
be an affine group whose `K`-points are semisimple and commute with each other, and let every
homomorphism `S → G` be trivial. Let `W` act trivially on the group `G(K)`, and let the order of the
group of automorphisms by which `W` acts on `G` be nonzero in `K`. Both hold if `W` acts trivially
on `G`. Then the classes of Langlands parameters are the continuous homomorphisms `W → G(K)`. The
group `G` itself need not be commutative. -/
def continuousMonoidHomEquiv [IsMulCommutative (WithConv (H →ₐ[K] K))]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) :
    ParameterClass σ S ≃ (W →ₜ* WithConv (H →ₐ[K] K)) where
  toFun := MulAction.orbitRelQuotientLift (Parameter.continuousMonoidHomEquiv hσ hs) fun h φ ↦
    congrArg _ <| Parameter.smul_eq_self (Subgroup.mem_center_iff.mpr fun g ↦ mul_comm' g h)
      (fun w ↦ by simp [hσ]) φ
  invFun χ := Quotient.mk _ ((Parameter.continuousMonoidHomEquiv hσ hs).symm χ)
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h φ => simp only [MulAction.orbitRelQuotientLift_mk, Equiv.symm_apply_apply]
  right_inv χ := by rw [MulAction.orbitRelQuotientLift_mk, Equiv.apply_symm_apply]

@[simp]
theorem continuousMonoidHomEquiv_mk [IsMulCommutative (WithConv (H →ₐ[K] K))]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (φ : Parameter σ S) :
    continuousMonoidHomEquiv hσ hs (Quotient.mk _ φ) =
      Parameter.continuousMonoidHomEquiv hσ hs φ :=
  MulAction.orbitRelQuotientLift_mk φ

@[simp]
theorem continuousMonoidHomEquiv_symm_apply [IsMulCommutative (WithConv (H →ₐ[K] K))]
    (hs : ∀ g : WithConv (H →ₐ[K] K), IsSemisimplePoint g) (χ : W →ₜ* WithConv (H →ₐ[K] K)) :
    (continuousMonoidHomEquiv (σ := σ) (S := S) hσ hs).symm χ =
      Quotient.mk _ ((Parameter.continuousMonoidHomEquiv hσ hs).symm χ) := (rfl)

end ParameterClass

section MultiplicativeGroup

variable [IsTopologicalSemiring K] [Subsingleton (_root_.CommHopfAlgCat.of K K[T;T⁻¹] ⟶ S)]
  {σ : W →* Aut (_root_.CommHopfAlgCat.of K K[T;T⁻¹])} [Finite σ.range]
  [NeZero (Nat.card σ.range : K)] [SeparatelyContinuousMul (LGroup σ K)]

/-- **Langlands parameters of `GL₁`.** Let `W` act trivially on `𝔾ₘ(K)`, let the order of the group
of automorphisms by which `W` acts on `𝔾ₘ` be nonzero in `K`, and let `S` have no nontrivial
character. Then the classes of Langlands parameters with values in `𝔾ₘ` are the continuous
characters `W → Kˣ`. -/
def ParameterClass.multiplicativeGroupEquiv (hσ : pointsAction σ K = 1) :
    ParameterClass σ S ≃ (W →ₜ* Kˣ) :=
  (ParameterClass.continuousMonoidHomEquiv hσ MultiplicativeGroup.isSemisimplePoint).trans
    (MultiplicativeGroup.pointsContinuousMulEquiv K K).continuousMonoidHomCongrRightEquiv

@[simp]
theorem ParameterClass.multiplicativeGroupEquiv_mk (hσ : pointsAction σ K = 1) (φ : Parameter σ S)
    (w : W) : ParameterClass.multiplicativeGroupEquiv hσ (Quotient.mk _ φ) w =
      MultiplicativeGroup.pointsMulEquiv (φ (w, 1)).left := by
  rw [multiplicativeGroupEquiv, Equiv.trans_apply, continuousMonoidHomEquiv_mk,
    ContinuousMulEquiv.continuousMonoidHomCongrRightEquiv_apply_apply,
    MultiplicativeGroup.pointsContinuousMulEquiv_apply, Parameter.continuousMonoidHomEquiv_apply]

/-- The class of parameters attached to a character `χ : W → Kˣ` is that of
`(w, g) ↦ (χ w, w)`. -/
@[simp]
theorem ParameterClass.multiplicativeGroupEquiv_symm_apply (hσ : pointsAction σ K = 1)
    (χ : W →ₜ* Kˣ) :
    (ParameterClass.multiplicativeGroupEquiv (σ := σ) (S := S) hσ).symm χ =
      Quotient.mk _ ((Parameter.continuousMonoidHomEquiv hσ
        MultiplicativeGroup.isSemisimplePoint).symm
        ((MultiplicativeGroup.pointsContinuousMulEquiv K K).symm.continuousMonoidHomCongrRightEquiv
          χ)) := by
  rw [multiplicativeGroupEquiv, Equiv.symm_trans_apply, continuousMonoidHomEquiv_symm_apply,
    ContinuousMulEquiv.continuousMonoidHomCongrRightEquiv_symm]

/-- **Langlands parameters of `GL₁` by reciprocity.** Let the topological abelianization of `W` be
identified with a group `A` by `e`. For the Weil group of a local field `F` of characteristic zero,
`A` is `Fˣ` and `e` is the reciprocity isomorphism. Let `W` act trivially on `𝔾ₘ(K)`, let the order
of the group of automorphisms by which `W` acts on `𝔾ₘ` be nonzero in `K`, and let `S` have no
nontrivial character. Let `Kˣ` be a T₁ space, so that continuous characters `W → Kˣ` are trivial on
the closure of the commutator subgroup and factor through the topological abelianization. Then the
classes of Langlands parameters with values in `𝔾ₘ` are the continuous characters `A → Kˣ`. -/
def ParameterClass.multiplicativeGroupEquivOfAbelianization [IsTopologicalGroup W] [T1Space Kˣ]
    {A : Type*} [Group A] [TopologicalSpace A] (e : A ≃ₜ* TopologicalAbelianization W)
    (hσ : pointsAction σ K = 1) : ParameterClass σ S ≃ (A →ₜ* Kˣ) :=
  ((ParameterClass.multiplicativeGroupEquiv hσ).trans TopologicalAbelianization.lift).trans
    e.symm.continuousMonoidHomCongrLeftEquiv

/-- The character of `A` attached to a parameter `φ` takes at `x` the `𝔾ₘ(K)`-coordinate, as an
element of `Kˣ`, of the value of `φ` at any element of `W` whose class corresponds to `x`. -/
theorem ParameterClass.multiplicativeGroupEquivOfAbelianization_mk [IsTopologicalGroup W]
    [T1Space Kˣ] {A : Type*} [Group A] [TopologicalSpace A] (e : A ≃ₜ* TopologicalAbelianization W)
    (hσ : pointsAction σ K = 1) (φ : Parameter σ S) {x : A} {w : W}
    (h : e x = (w : TopologicalAbelianization W)) :
    ParameterClass.multiplicativeGroupEquivOfAbelianization e hσ (Quotient.mk _ φ) x =
      MultiplicativeGroup.pointsMulEquiv (φ (w, 1)).left := by
  rw [multiplicativeGroupEquivOfAbelianization, Equiv.trans_apply, Equiv.trans_apply,
    ContinuousMulEquiv.continuousMonoidHomCongrLeftEquiv_apply_apply, ContinuousMulEquiv.symm_symm,
    h, TopologicalAbelianization.lift_mk, multiplicativeGroupEquiv_mk]

/-- The class of parameters attached to a character `χ` of `A` is the one attached to the character
of `W` that `χ` induces by the projection of `W` to its abelianization `A`. -/
@[simp]
theorem ParameterClass.multiplicativeGroupEquivOfAbelianization_symm_apply [IsTopologicalGroup W]
    [T1Space Kˣ] {A : Type*} [Group A] [TopologicalSpace A] (e : A ≃ₜ* TopologicalAbelianization W)
    (hσ : pointsAction σ K = 1) (χ : A →ₜ* Kˣ) :
    (ParameterClass.multiplicativeGroupEquivOfAbelianization (σ := σ) (S := S) e hσ).symm χ =
      (ParameterClass.multiplicativeGroupEquiv hσ).symm
        (TopologicalAbelianization.lift.symm (e.continuousMonoidHomCongrLeftEquiv χ)) := by
  rw [multiplicativeGroupEquivOfAbelianization, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    ContinuousMulEquiv.continuousMonoidHomCongrLeftEquiv_symm, ContinuousMulEquiv.symm_symm]

end MultiplicativeGroup

end TauCeti.Langlands
