/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
import Mathlib.GroupTheory.GroupAction.SubMulAction
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.RepresentationTheory.Intertwining

/-!
# Permutation representations

A representation `ρ` of a monoid `G` on an `R`-module `V` is a *permutation representation* if `V`
has a basis whose vectors are permuted by `G`. This says that `ρ` is equivalent to the
representation `R[X]` attached to some `G`-set `X` (`Representation.ofMulAction`). The predicate
`Representation.IsPermutation` does not choose the basis, and so not `X` either.

## Main definitions

* `Representation.IsPermutation`: some basis of the module is permuted by the action.

## Main results

* `Representation.isPermutation_ofMulAction`: `R[X]` is a permutation representation.
* `Representation.isPermutation_iff_exists_equiv_ofMulAction`: every permutation representation is
  equivalent to some `R[X]`.
* `Representation.Equiv.isPermutation_iff`: invariance under equivalence.
* `Representation.IsPermutation.comp`: restriction along a homomorphism.
* `Representation.IsPermutation.prod`, `Representation.IsPermutation.directSum`: direct sums of two
  permutation representations, and of any family of them.
* `Representation.ofMulAction_dual_dualBasis`: the contragredient of `R[X]` permutes the coordinate
  functions.
* `Representation.IsPermutation.dual`: the contragredient of a permutation representation of finite
  rank.
* `Representation.apply_leftDualBasis_flip`: along an invariant perfect pairing, the basis dual to a
  permuted basis is permuted in the same way.
* `Representation.IsPermutation.of_isPerfPair`: transport along an invariant perfect pairing.
* `Representation.isPermutation_of_forall_eq_one`: a trivial action on a free module.

## References

* J.-L. Colliot-Thélène, J.-J. Sansuc, *La R-équivalence sur les tores*, Ann. Sci. École Norm.
  Sup. (4) 10 (1977), 175–229, §1.
-/

public section

open Module

namespace Representation

universe w

section Monoid

variable {R G : Type*} [Semiring R] [Monoid G]
variable {V : Type w} [AddCommMonoid V] [Module R V]
variable {W : Type*} [AddCommMonoid W] [Module R W]
variable {ρ : Representation R G V} {σ : Representation R G W}

/-- A representation is a **permutation representation** if its module has a basis whose vectors
are permuted by the action. The index type of the basis is taken in the universe of the module,
which loses nothing (`Representation.IsPermutation.of_basis`). -/
def IsPermutation (ρ : Representation R G V) : Prop :=
  ∃ (ι : Type w) (b : Basis ι R V), ∀ g i, ρ g (b i) ∈ Set.range b

/-- Unfolding lemma for `Representation.IsPermutation`. -/
theorem isPermutation_iff :
    ρ.IsPermutation ↔ ∃ (ι : Type w) (b : Basis ι R V), ∀ g i, ρ g (b i) ∈ Set.range b :=
  .rfl

/-- A representation that permutes a basis, indexed by a type in any universe, is a permutation
representation. -/
theorem IsPermutation.of_basis {ι : Type*} (b : Basis ι R V)
    (hb : ∀ g i, ρ g (b i) ∈ Set.range b) : ρ.IsPermutation := by
  refine ⟨Set.range b, b.reindexRange, fun g ↦ ?_⟩
  rintro ⟨_, i, rfl⟩
  obtain ⟨j, hj⟩ := hb g i
  exact ⟨⟨b j, j, rfl⟩, by rw [b.reindexRange_self, b.reindexRange_self, hj]⟩

/-- The module of a permutation representation is free. -/
theorem IsPermutation.free (h : ρ.IsPermutation) : Module.Free R V :=
  let ⟨_, b, _⟩ := h
  .of_basis b

/-- The representation `R[X]` attached to an action of `G` on `X` is a permutation
representation. -/
theorem isPermutation_ofMulAction (X : Type*) [MulAction G X] :
    (ofMulAction R G X).IsPermutation :=
  .of_basis (MonoidAlgebra.basis X R) fun g x ↦ ⟨g • x, by simp⟩

/-- Being a permutation representation is transported along an equivalence. -/
theorem IsPermutation.of_equiv (h : ρ.IsPermutation) (e : ρ.Equiv σ) : σ.IsPermutation := by
  obtain ⟨ι, b, hb⟩ := h
  refine .of_basis (b.map e.toLinearEquiv) fun g i ↦ ?_
  obtain ⟨j, hj⟩ := hb g i
  refine ⟨j, ?_⟩
  simp only [Basis.map_apply, Equiv.toLinearEquiv_apply, hj]
  exact IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g (b i)

/-- Being a permutation representation is invariant under equivalence. -/
theorem Equiv.isPermutation_iff (e : ρ.Equiv σ) : ρ.IsPermutation ↔ σ.IsPermutation :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- The restriction of a permutation representation along a monoid homomorphism is a permutation
representation. -/
theorem IsPermutation.comp {H : Type*} [Monoid H] (h : ρ.IsPermutation) (f : H →* G) :
    IsPermutation (ρ.comp f) :=
  let ⟨ι, b, hb⟩ := h
  ⟨ι, b, fun g ↦ hb (f g)⟩

/-- The direct sum of two permutation representations is a permutation representation. -/
theorem IsPermutation.prod (hρ : ρ.IsPermutation) (hσ : σ.IsPermutation) :
    (ρ.prod σ).IsPermutation := by
  obtain ⟨ι, b, hb⟩ := hρ
  obtain ⟨κ, c, hc⟩ := hσ
  refine .of_basis (b.prod c) fun g ↦ ?_
  rintro (i | i)
  · obtain ⟨j, hj⟩ := hb g i
    exact ⟨.inl j, by simp [hj]⟩
  · obtain ⟨j, hj⟩ := hc g i
    exact ⟨.inr j, by simp [hj]⟩

/-- The direct sum of a family of permutation representations is a permutation representation. -/
theorem IsPermutation.directSum {ι : Type*} {V : ι → Type*} [∀ i, AddCommMonoid (V i)]
    [∀ i, Module R (V i)] {ρ : ∀ i, Representation R G (V i)} (h : ∀ i, (ρ i).IsPermutation) :
    (Representation.directSum ρ).IsPermutation := by
  classical
  choose κ b hb using fun i ↦ isPermutation_iff.1 (h i)
  refine .of_basis (DFinsupp.basis b) fun g ⟨i, x⟩ ↦ ?_
  obtain ⟨y, hy⟩ := hb i g x
  have hc (z : κ i) : DFinsupp.basis b ⟨i, z⟩ = DirectSum.lof R ι V i (b i z) :=
    (DFinsupp.basis_apply b ⟨i, z⟩).trans (DirectSum.single_eq_lof R i _)
  exact ⟨⟨i, y⟩, by rw [hc, hc, hy, directSum_apply, DirectSum.lmap_lof]⟩

/-- A free module on which every element acts as the identity is a permutation representation. -/
theorem isPermutation_of_forall_eq_one [Module.Free R V] (h : ∀ g, ρ g = 1) : ρ.IsPermutation :=
  .of_basis (Module.Free.chooseBasis R V) fun g i ↦ ⟨i, by simp [h]⟩

/-- A representation is a permutation representation exactly when it is equivalent to `R[X]` for
some `G`-set `X`. -/
theorem isPermutation_iff_exists_equiv_ofMulAction :
    ρ.IsPermutation ↔
      ∃ (X : Type w) (_ : MulAction G X), Nonempty ((ofMulAction R G X).Equiv ρ) := by
  refine ⟨fun ⟨ι, b, hb⟩ ↦ ?_, fun ⟨X, _, ⟨e⟩⟩ ↦ (isPermutation_ofMulAction X).of_equiv e⟩
  -- Acting on the basis vectors rather than on `ι` avoids assuming that `b` is injective.
  let _ : MulAction G V := .compHom V ρ
  have hsmul (g : G) (v : V) : g • v = ρ g v := by
    rw [MulAction.compHom_smul_def, Module.End.smul_def]
  let X : SubMulAction G V :=
    { carrier := Set.range b
      smul_mem' := fun g _ ⟨i, hi⟩ ↦ hi ▸ hsmul g (b i) ▸ hb g i }
  let c : Basis X R V := b.reindexRange
  have hc (v : X) : c v = v := b.reindexRange_apply v
  refine ⟨X, inferInstance, ⟨.mk ((MonoidAlgebra.basis X R).equiv c (.refl _)) fun g ↦ ?_⟩⟩
  refine (MonoidAlgebra.basis X R).ext fun v ↦ ?_
  have hv (v : X) := (MonoidAlgebra.basis X R).equiv_apply v c (.refl _)
  simp only [MonoidAlgebra.basis_apply, _root_.Equiv.refl_apply, hc] at hv
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MonoidAlgebra.basis_apply,
    ofMulAction_single, hv, SubMulAction.val_smul, hsmul]

end Monoid

section Group

variable {R G : Type*} [Group G] {V : Type w}

/-- The contragredient of the representation `R[X]` attached to a finite `G`-set `X` permutes the
coordinate functions: `g` sends the coordinate at `x` to the coordinate at `g • x`. -/
theorem ofMulAction_dual_dualBasis (R : Type*) [CommSemiring R] {X : Type*} [MulAction G X]
    [Finite X] [DecidableEq X] (g : G) (x : X) :
    (ofMulAction R G X).dual g ((MonoidAlgebra.basis X R).dualBasis x) =
      (MonoidAlgebra.basis X R).dualBasis (g • x) := by
  refine (MonoidAlgebra.basis X R).ext fun y ↦ ?_
  rw [dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, MonoidAlgebra.basis_apply,
    ofMulAction_single]
  simp only [← MonoidAlgebra.basis_apply, Basis.dualBasis_apply_self, inv_smul_eq_iff]

/-- The contragredient of a permutation representation on a finitely generated module is a
permutation representation. -/
theorem IsPermutation.dual [CommSemiring R] [AddCommMonoid V] [Module R V] [Module.Finite R V]
    {ρ : Representation R G V} (h : ρ.IsPermutation) : ρ.dual.IsPermutation := by
  classical
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (Module.Dual R V)
    exact isPermutation_of_forall_eq_one fun g ↦ Subsingleton.elim _ _
  obtain ⟨X, _, ⟨e⟩⟩ := isPermutation_iff_exists_equiv_ofMulAction.1 h
  have := Module.Finite.equiv e.symm.toLinearEquiv
  have := Module.Finite.finite_basis (MonoidAlgebra.basis X R)
  have hX : (ofMulAction R G X).dual.IsPermutation :=
    .of_basis (MonoidAlgebra.basis X R).dualBasis fun g x ↦
      ⟨g • x, (ofMulAction_dual_dualBasis R g x).symm⟩
  exact hX.of_equiv e.dual

/-- If a perfect pairing `B` is invariant under the action and `G` permutes a finite basis `b` of
the first module, then it permutes the dual basis of the second module in the same way. -/
theorem apply_leftDualBasis_flip {ι W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] [Finite ι] [DecidableEq ι] [MulAction G ι]
    {ρ : Representation R G V} {σ : Representation R G W} (B : V →ₗ[R] W →ₗ[R] R) [B.IsPerfPair]
    (hB : ∀ g v w, B (ρ g v) (σ g w) = B v w) (b : Basis ι R V)
    (hb : ∀ g i, ρ g (b i) = b (g • i)) (g : G) (i : ι) :
    σ g (B.flip.leftDualBasis b i) = B.flip.leftDualBasis b (g • i) := by
  refine (LinearMap.IsPerfPair.bijective_left B.flip).injective (b.ext fun j ↦ ?_)
  rw [LinearMap.apply_leftDualBasis, LinearMap.flip_apply, ← smul_inv_smul g j, ← hb, hB,
    ← LinearMap.flip_apply, LinearMap.apply_leftDualBasis]
  simp only [smul_left_cancel_iff]

/-- If a perfect pairing between two finitely generated modules is invariant under the action, then
one of them is a permutation representation as soon as the other is. -/
theorem IsPermutation.of_isPerfPair {W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    [Module.Finite R V] [AddCommMonoid W] [Module R W] {ρ : Representation R G V}
    {σ : Representation R G W} (h : ρ.IsPermutation) (B : V →ₗ[R] W →ₗ[R] R) [B.IsPerfPair]
    (hB : ∀ g v w, B (ρ g v) (σ g w) = B v w) : σ.IsPermutation := by
  refine h.dual.of_equiv (Equiv.mk B.flip.toPerfPair fun g ↦ ?_).symm
  ext w v
  simp only [LinearMap.comp_apply, dual_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.toLinearMap_toPerfPair, LinearMap.flip_apply, Module.Dual.transpose_apply]
  rw [← hB g (ρ g⁻¹ v), ρ.self_inv_apply]

end Group

end Representation
