/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.ContinuousMonoidHom.CompactOpen
public import TauCeti.Topology.Algebra.ConstMulAction.Discrete
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Pointwise

/-!
# Continuous homomorphisms with the conjugation action

`TauCeti.ContinuousInternalHom G P A` is the group `Hom_cts(P, A)` of continuous additive
homomorphisms `P →ₜ+ A`, with Mathlib's compact-open topology and the conjugation action
`(g • f)(x) = g • f(g⁻¹ • x)` of a group `G` acting on `P` and `A`. It is the coefficient object
that pairs with a profinite `G`-module `P` by evaluation: when `P` is compact and `A` is discrete,
`Hom_cts(P, A)` is discrete (`ContinuousAddMonoidHom.discreteTopology`), and jointly continuous
actions on `P` and `A` make the conjugation action on it jointly continuous. So it is a discrete
`G`-module, which can enter continuous cohomology as a discrete coefficient module, and evaluation
`Hom_cts(P, A) × P → A` is equivariant (`TauCeti.ContinuousInternalHom.smul_apply_smul`).

For an infinite profinite `P` and a discrete `A`, neither the algebraic `Hom(P, A)` nor the
topology of pointwise convergence (`TauCeti.PointwiseHom`) can replace `Hom_cts(P, A)`: continuity
cuts the algebraic dual down to the homomorphisms that factor through a finite quotient of `P`, and
on these the compact-open topology is discrete while the pointwise one need not be. When `P` is
discrete, continuity is automatic and compact-open convergence is pointwise convergence:
`TauCeti.ContinuousInternalHom.pointwiseHomEquiv` identifies `Hom_cts(P, A)` with
`TauCeti.PointwiseHom G P A`, as a homeomorphic and equivariant additive equivalence.

The conjugation action is the one of `TauCeti.InternalHom`, restricted to continuous
homomorphisms: on the underlying additive homomorphism it is `TauCeti.homAction`
(`TauCeti.ContinuousInternalHom.evalPairing_smul`).

## Main definitions

* `TauCeti.ContinuousInternalHom`: `Hom_cts(P, A)` with the conjugation action.
* `TauCeti.ContinuousInternalHom.toContinuousAddMonoidHom`: the identification with Mathlib's
  `P →ₜ+ A`, forgetting the action.
* `TauCeti.ContinuousInternalHom.evalPairing`: the evaluation pairing
  `Hom_cts(P, A) →+ (P →+ A)`.
* `TauCeti.ContinuousInternalHom.pointwiseHomEquiv`: for discrete `P`, the identification with the
  pointwise `Hom`.

## Main results

* `TauCeti.ContinuousInternalHom.smul_apply`: the action is `(g • f)(x) = g • f(g⁻¹ • x)`.
* `TauCeti.ContinuousInternalHom.smul_apply_smul`: evaluation is equivariant.
* `TauCeti.ContinuousInternalHom.mem_fixedPoints_iff`: the invariants are the equivariant
  continuous homomorphisms.
* The `ContinuousSMul G (ContinuousInternalHom G P A)` instance: for compact `P` and discrete `A`,
  the conjugation action is jointly continuous.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Notations and Conventions: the continuous
  dual of a profinite abelian group is a discrete torsion group.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter II, §4,
  where `H¹(H, A) = Hom(H^ab, A)` is taken with continuous homomorphisms.
-/

public section

open Topology

namespace TauCeti

/-- **Continuous homomorphisms with the conjugation action**: the continuous additive
homomorphisms `P →ₜ+ A` with the compact-open topology, on which a group `G` acting on `P` and `A`
acts by conjugation, `(g • f)(x) = g • f(g⁻¹ • x)`. The type synonym keeps this action apart from
any action on `P →ₜ+ A` itself; `G` is a phantom parameter, as for `TauCeti.InternalHom`. Its body
is exposed so the inherited algebraic and topological instances compile across module
boundaries. -/
@[expose] def ContinuousInternalHom (_G P A : Type*) [AddMonoid P] [TopologicalSpace P]
    [AddMonoid A] [TopologicalSpace A] :=
  P →ₜ+ A

namespace ContinuousInternalHom

variable {G P A : Type*} [AddMonoid P] [TopologicalSpace P]

section AddMonoid

variable [AddMonoid A] [TopologicalSpace A]

instance : FunLike (ContinuousInternalHom G P A) P A :=
  inferInstanceAs (FunLike (P →ₜ+ A) P A)

instance : AddMonoidHomClass (ContinuousInternalHom G P A) P A :=
  inferInstanceAs (AddMonoidHomClass (P →ₜ+ A) P A)

instance : ContinuousMapClass (ContinuousInternalHom G P A) P A :=
  inferInstanceAs (ContinuousMapClass (P →ₜ+ A) P A)

@[ext]
theorem ext {f f' : ContinuousInternalHom G P A} (h : ∀ x, f x = f' x) : f = f' :=
  DFunLike.ext _ _ h

/-- The compact-open topology of `P →ₜ+ A`. -/
instance : TopologicalSpace (ContinuousInternalHom G P A) :=
  inferInstanceAs (TopologicalSpace (P →ₜ+ A))

/-- Evaluation at a fixed point is continuous. -/
instance : ContinuousEvalConst (ContinuousInternalHom G P A) P A :=
  inferInstanceAs (ContinuousEvalConst (P →ₜ+ A) P A)

instance [T2Space A] : T2Space (ContinuousInternalHom G P A) :=
  inferInstanceAs (T2Space (P →ₜ+ A))

/-- For a compact source and a discrete target, `Hom_cts(P, A)` is discrete. -/
instance [CompactSpace P] [DiscreteTopology A] : DiscreteTopology (ContinuousInternalHom G P A) :=
  inferInstanceAs (DiscreteTopology (P →ₜ+ A))

end AddMonoid

section AddCommGroup

variable [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

instance : AddCommGroup (ContinuousInternalHom G P A) :=
  inferInstanceAs (AddCommGroup (P →ₜ+ A))

instance : IsTopologicalAddGroup (ContinuousInternalHom G P A) :=
  inferInstanceAs (IsTopologicalAddGroup (P →ₜ+ A))

/-- Forget the action, retaining the continuous homomorphism. This is the identity on
`P →ₜ+ A`, as a continuous additive equivalence. -/
def toContinuousAddMonoidHom : ContinuousInternalHom G P A ≃ₜ+ (P →ₜ+ A) :=
  ContinuousAddEquiv.refl _

variable (G) in
/-- Regard a continuous homomorphism as an element of `Hom_cts(P, A)`. -/
def of (f : P →ₜ+ A) : ContinuousInternalHom G P A :=
  toContinuousAddMonoidHom.symm f

@[simp]
theorem toContinuousAddMonoidHom_apply (f : ContinuousInternalHom G P A) (x : P) :
    toContinuousAddMonoidHom f x = f x := (rfl)

@[simp]
theorem toContinuousAddMonoidHom_symm_apply (f : P →ₜ+ A) (x : P) :
    (toContinuousAddMonoidHom.symm f : ContinuousInternalHom G P A) x = f x := (rfl)

@[simp]
theorem of_apply (f : P →ₜ+ A) (x : P) : of G f x = f x := (rfl)

@[simp]
theorem toContinuousAddMonoidHom_of (f : P →ₜ+ A) :
    toContinuousAddMonoidHom (of G f) = f := (rfl)

@[simp]
theorem zero_apply (x : P) : (0 : ContinuousInternalHom G P A) x = 0 := (rfl)

@[simp]
theorem add_apply (f f' : ContinuousInternalHom G P A) (x : P) : (f + f') x = f x + f' x := (rfl)

@[simp]
theorem neg_apply (f : ContinuousInternalHom G P A) (x : P) : (-f) x = -f x := (rfl)

@[simp]
theorem sub_apply (f f' : ContinuousInternalHom G P A) (x : P) : (f - f') x = f x - f' x := (rfl)

/-- **The evaluation pairing** `Hom_cts(P, A) × P → A`, as an additive map into `P →+ A`. -/
def evalPairing : ContinuousInternalHom G P A →+ (P →+ A) where
  toFun f := (toContinuousAddMonoidHom f).toAddMonoidHom
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem evalPairing_apply (f : ContinuousInternalHom G P A) (x : P) : evalPairing f x = f x :=
  (rfl)

@[simp]
theorem nsmul_apply (n : ℕ) (f : ContinuousInternalHom G P A) (x : P) : (n • f) x = n • f x := by
  rw [← evalPairing_apply, map_nsmul, AddMonoidHom.nsmul_apply, evalPairing_apply]

@[simp]
theorem zsmul_apply (n : ℤ) (f : ContinuousInternalHom G P A) (x : P) : (n • f) x = n • f x := by
  rw [← evalPairing_apply, map_zsmul, AddMonoidHom.zsmul_apply, evalPairing_apply]

section Action

variable [Group G] [DistribMulAction G P] [ContinuousConstSMul G P] [DistribMulAction G A]
  [ContinuousConstSMul G A]

/-- The conjugation action `(g • f)(x) = g • f(g⁻¹ • x)`. The conjugate of a continuous
homomorphism is continuous because each group element acts continuously on `P` and on `A`. -/
instance : SMul G (ContinuousInternalHom G P A) where
  smul g f := of G
    { toFun x := g • f (g⁻¹ • x)
      map_zero' := by simp
      map_add' x y := by simp
      continuous_toFun := (continuous_const_smul g).comp
        ((map_continuous f).comp (continuous_const_smul g⁻¹)) }

/-- `Hom_cts(P, A)` carries the conjugation action, rather than the action on the target alone. -/
@[simp]
theorem smul_apply (g : G) (f : ContinuousInternalHom G P A) (x : P) :
    (g • f) x = g • f (g⁻¹ • x) := (rfl)

/-- The underlying additive homomorphism of `g • f` is `TauCeti.homAction g` of that of `f`:
the conjugation action is that of `TauCeti.InternalHom`. -/
theorem evalPairing_smul (g : G) (f : ContinuousInternalHom G P A) :
    evalPairing (g • f) = homAction g (evalPairing f) := by
  ext x
  simp

instance : DistribMulAction G (ContinuousInternalHom G P A) where
  one_smul f := by ext x; simp
  mul_smul g h f := by ext x; simp [mul_smul]
  smul_zero g := by ext x; simp
  smul_add g f f' := by ext x; simp

/-- **Evaluation is equivariant** for the conjugation action on `Hom_cts(P, A)` and the diagonal
action: `(g • f)(g • x) = g • f x`. -/
theorem smul_apply_smul (g : G) (f : ContinuousInternalHom G P A) (x : P) :
    (g • f) (g • x) = g • f x := by
  simp

/-- A group element fixes `f` exactly when `f` commutes with its action. -/
theorem smul_eq_self_iff {g : G} {f : ContinuousInternalHom G P A} :
    g • f = f ↔ ∀ x : P, f (g • x) = g • f x := by
  refine ⟨fun h x => ?_, fun h => ext fun x => ?_⟩
  · simpa using congrArg (· (g • x)) h.symm
  · rw [smul_apply, ← h, smul_inv_smul]

/-- The invariants of `Hom_cts(P, A)` are the `G`-equivariant continuous homomorphisms. -/
theorem mem_fixedPoints_iff {f : ContinuousInternalHom G P A} :
    f ∈ MulAction.fixedPoints G (ContinuousInternalHom G P A) ↔
      ∀ (g : G) (x : P), f (g • x) = g • f x := by
  simp only [MulAction.mem_fixedPoints]
  exact forall_congr' fun _ => smul_eq_self_iff

/-- **`Hom_cts(P, A)` is a discrete module with jointly continuous action**: for a compact source
`P` and a discrete target `A`, jointly continuous actions of `G` on `P` and `A` make the
conjugation action on `Hom_cts(P, A)` jointly continuous. No compactness of `G` is needed: the
orbit map of `f` is the currying of the continuous map `(g, x) ↦ g • f(g⁻¹ • x)`, and
`Hom_cts(P, A)` is discrete. -/
instance [TopologicalSpace G] [ContinuousInv G] [ContinuousSMul G P] [ContinuousSMul G A]
    [CompactSpace P] [DiscreteTopology A] : ContinuousSMul G (ContinuousInternalHom G P A) where
  continuous_smul := continuous_prod_of_discrete_right.mpr fun f =>
    toContinuousAddMonoidHom.symm.continuous.comp
      (ContinuousAddMonoidHom.continuous_of_continuous_uncurry
        (fun g : G => toContinuousAddMonoidHom (g • f))
        (by
          simp only [Function.uncurry_def, toContinuousAddMonoidHom_apply, smul_apply]
          exact continuous_fst.smul
            ((map_continuous f).comp (continuous_fst.inv.smul continuous_snd))))

end Action

end AddCommGroup

section Pointwise

variable [DiscreteTopology P] [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- **On a discrete source, `Hom_cts` is the pointwise `Hom`**: every homomorphism out of a
discrete `P` is continuous, and compact-open convergence is pointwise convergence. -/
def pointwiseHomEquiv : ContinuousInternalHom G P A ≃ₜ+ PointwiseHom G P A where
  toFun f := PointwiseHom.continuousAddMonoidHomHomeomorph.symm (toContinuousAddMonoidHom f)
  invFun f := of G (PointwiseHom.continuousAddMonoidHomHomeomorph f)
  left_inv f := ext fun x => by simp
  right_inv f := PointwiseHom.ext fun x => by simp
  map_add' f f' := PointwiseHom.ext fun x => by simp
  continuous_toFun := PointwiseHom.continuousAddMonoidHomHomeomorph.symm.continuous.comp
    toContinuousAddMonoidHom.continuous
  continuous_invFun := toContinuousAddMonoidHom.symm.continuous.comp
    PointwiseHom.continuousAddMonoidHomHomeomorph.continuous

@[simp]
theorem pointwiseHomEquiv_apply (f : ContinuousInternalHom G P A) (x : P) :
    pointwiseHomEquiv f x = f x :=
  PointwiseHom.continuousAddMonoidHomHomeomorph_symm_apply _ x

@[simp]
theorem pointwiseHomEquiv_symm_apply (f : PointwiseHom G P A) (x : P) :
    pointwiseHomEquiv.symm f x = f x :=
  PointwiseHom.continuousAddMonoidHomHomeomorph_apply f x

/-- The identification with the pointwise `Hom` is equivariant for the two conjugation
actions. -/
@[simp]
theorem pointwiseHomEquiv_smul [Group G] [DistribMulAction G P] [DistribMulAction G A]
    [ContinuousConstSMul G A] (g : G) (f : ContinuousInternalHom G P A) :
    pointwiseHomEquiv (g • f) = g • pointwiseHomEquiv f := by
  ext x
  simp

end Pointwise

end ContinuousInternalHom

end TauCeti
