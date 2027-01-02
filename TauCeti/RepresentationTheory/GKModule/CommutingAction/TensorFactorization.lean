/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.RepresentationTheory.GKModule.ActionRepresentation
public import TauCeti.RepresentationTheory.GKModule.CommutingAction
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.ExternalTensor
import TauCeti.RepresentationTheory.Irreducible.ExternalTensor.Multiplicity

/-!
# Tensor factorizations of a `(𝔤, K)`-module with a commuting action

Let `M` be a `(𝔤, K)`-module with a commuting action `A` of a monoid `G`, as for the automorphic
forms on a reductive group with the action of its finite adelic points. This file studies the ways
to write `M` as a tensor product `N ⊗ U`, where `𝔤` and `K` act on the `(𝔤, K)`-module `N` and `G`
acts on `U` through a representation `σ`. Such a presentation is a
`TauCeti.GKModule.CommutingAction.TensorFactorization A N σ`.

The three actions together form a representation `A.jointRep` of the product of the free monoid on
`𝔤 ⊕ K` with `G`, and a tensor factorization is the same thing as an equivalence of `A.jointRep`
with the external tensor product of `N.actionRep` and `σ`. So the known facts on external tensor
products of irreducible representations apply.

* If `A` is irreducible then so are both factors, and the factors are unique up to isomorphism.
* If `N` is admissible, the converse holds over an algebraically closed field.
* If `A` is admissible and both factors are nonzero then `σ` is admissible, and so is `N` when `G`
  has a compact open subgroup.

## Main definitions

* `TauCeti.GKModule.CommutingAction.jointRep`: the actions of `𝔤`, `K` and `G` as one
  representation.
* `TauCeti.GKModule.CommutingAction.TensorFactorization`: factorizations of `A` as `N ⊗ σ`.

## Main results

* `TauCeti.GKModule.CommutingAction.TensorFactorization.isIrreducible_iff`: `A` is irreducible
  exactly when `N` and `σ` are.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.exists_tensorFactorization_of_hom`: an irreducible
  admissible `(𝔤, K)`-module with a nonzero morphism to `M` is a tensor factor of `M`.
* `TauCeti.GKModule.CommutingAction.TensorFactorization.exists_bijective_hom`,
  `TauCeti.GKModule.CommutingAction.TensorFactorization.nonempty_equiv`: uniqueness of the factors.
* `TauCeti.GKModule.CommutingAction.TensorFactorization.isAdmissible_right`,
  `TauCeti.GKModule.CommutingAction.TensorFactorization.hasFiniteMultiplicities_left`: the factors
  of an admissible module are admissible.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), 179–183.
-/

public section

open scoped TensorProduct

namespace TauCeti.GKModule.CommutingAction

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {W' : Type*} [AddCommGroup W'] [Module k W'] [LieRingModule 𝔤 W'] [LieModule k 𝔤 W']
  {U : Type*} [AddCommGroup U] [Module k U] {U' : Type*} [AddCommGroup U'] [Module k U']
  {M : GKModule Ad V} {N : GKModule Ad W} {N' : GKModule Ad W'} {G : Type*}

section Monoid

variable [Monoid G]

/-! ### The joint representation -/

section JointRep

variable (A : CommutingAction M G)

/-- The commuting actions of `(𝔤, K)` and of `G` on `V`, as one representation of the product of
the free monoid on `𝔤 ⊕ K` with `G`. -/
def jointRep : Representation k (FreeMonoid (𝔤 ⊕ K) × G) V :=
  M.actionRep.noncommCoprod A.ρ fun x g ↦ LinearMap.ext fun v ↦
    (semiconj_actionRep (A.map_lie g) (A.map_ρ g) x v).symm

@[simp]
theorem jointRep_apply (p : FreeMonoid (𝔤 ⊕ K) × G) (v : V) :
    A.jointRep p v = M.actionRep p.1 (A.ρ p.2 v) :=
  (rfl)

@[simp]
theorem jointRep_comp_inl :
    A.jointRep.comp (MonoidHom.inl (FreeMonoid (𝔤 ⊕ K)) G) = M.actionRep :=
  MonoidHom.noncommCoprod_comp_inl ..

@[simp]
theorem jointRep_comp_inr :
    A.jointRep.comp (MonoidHom.inr (FreeMonoid (𝔤 ⊕ K)) G) = A.ρ :=
  MonoidHom.noncommCoprod_comp_inr ..

/-- Joint irreducibility under `𝔤`, `K` and `G` is irreducibility of the joint representation. -/
@[simp]
theorem isIrreducible_jointRep_iff : A.jointRep.IsIrreducible ↔ A.IsIrreducible := by
  refine ⟨fun h ↦ ⟨h.nontrivial, fun P hP hP0 ↦ ?_⟩, fun h ↦ ?_⟩
  · let Q : Subrepresentation A.jointRep :=
      { toSubmodule := P.toLieSubmodule.toSubmodule
        apply_mem_toSubmodule p v hv := by
          rw [jointRep_apply]
          exact actionRep_mem (fun x _ h ↦ P.toLieSubmodule.lie_mem (x := x) h)
            (fun a _ h ↦ P.apply_mem a h) p.1 (A.isStable_iff.1 hP p.2 hv) }
    refine GKSubmodule.ext fun v ↦ ⟨fun _ ↦ GKSubmodule.mem_top v, fun _ ↦ ?_⟩
    have hQ : Q = ⊤ := (h.eq_bot_or_eq_top Q).resolve_left fun hQ ↦
      hP0 (GKSubmodule.ext fun v ↦ (SetLike.ext_iff.1 hQ v).trans GKSubmodule.mem_bot.symm)
    exact (SetLike.ext_iff.1 hQ v).2 Submodule.mem_top
  · have := h.nontrivial
    refine ⟨fun Q ↦ (eq_or_ne Q ⊥).imp_right fun hQ0 ↦ ?_⟩
    let P : GKSubmodule M :=
      { toLieSubmodule :=
          { toSubmodule := Q.toSubmodule
            lie_mem {x v} hv := by
              simpa using Q.apply_mem_toSubmodule (.of (.inl x), 1) hv }
        apply_mem a v hv := by
          simpa using Q.apply_mem_toSubmodule (.of (.inr a), 1) hv }
    have hP : A.IsStable P := A.isStable_iff.2 fun g v hv ↦ by
      have h := Q.apply_mem_toSubmodule (1, g) hv
      rwa [jointRep_apply, map_one, one_apply_eq_self] at h
    have hP0 : P ≠ ⊥ := fun hP0 ↦
      hQ0 (SetLike.ext fun v ↦ (SetLike.ext_iff.1 hP0 v).trans GKSubmodule.mem_bot)
    exact SetLike.ext fun v ↦ (SetLike.ext_iff.1 (h.eq_top P hP hP0) v).trans
      ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ GKSubmodule.mem_top v⟩

end JointRep

/-! ### Tensor factorizations -/

/-- A **tensor factorization** of a `(𝔤, K)`-module `M` with a commuting action `A` of `G`: a linear
isomorphism of `V` with a tensor product `W ⊗ U`, where `𝔤` and `K` act through a
`(𝔤, K)`-module structure `N` on the first factor and `G` acts through a representation `σ` on the
second. -/
structure TensorFactorization (A : CommutingAction M G) (N : GKModule Ad W)
    (σ : Representation k G U) where
  /-- The underlying linear isomorphism. -/
  toLinearEquiv : W ⊗[k] U ≃ₗ[k] V
  /-- The Lie algebra acts on the first factor. -/
  map_lie_tmul (x : 𝔤) (w : W) (u : U) :
    toLinearEquiv (⁅x, w⁆ ⊗ₜ u) = ⁅x, toLinearEquiv (w ⊗ₜ u)⁆
  /-- The monoid `K` acts on the first factor. -/
  map_ρ_tmul (a : K) (w : W) (u : U) :
    toLinearEquiv (N.ρ a w ⊗ₜ u) = M.ρ a (toLinearEquiv (w ⊗ₜ u))
  /-- The monoid `G` acts on the second factor. -/
  map_tmul_apply (g : G) (w : W) (u : U) :
    toLinearEquiv (w ⊗ₜ σ g u) = A.ρ g (toLinearEquiv (w ⊗ₜ u))

namespace TensorFactorization

variable {A : CommutingAction M G} {σ : Representation k G U} {σ' : Representation k G U'}

/-- For `u : U`, the morphism of `(𝔤, K)`-modules `N → M` given by `w ↦ w ⊗ u`. -/
def leftHom (F : TensorFactorization A N σ) (u : U) : N.Hom M where
  toLinearMap := F.toLinearEquiv.toLinearMap ∘ₗ (TensorProduct.mk k W U).flip u
  map_lie' {x w} := F.map_lie_tmul x w u
  map_ρ a w := F.map_ρ_tmul a w u

@[simp]
theorem leftHom_apply (F : TensorFactorization A N σ) (u : U) (w : W) :
    F.leftHom u w = F.toLinearEquiv (w ⊗ₜ u) :=
  (rfl)

/-- For `w : W`, the intertwining map from `σ` to the action of `G` given by `u ↦ w ⊗ u`. -/
def rightMap (F : TensorFactorization A N σ) (w : W) : IntertwiningMap σ A.ρ :=
  (F.toLinearEquiv.toLinearMap ∘ₗ TensorProduct.mk k W U w).intertwiningMap_of_isIntertwiningMap
    _ _ fun g u ↦ F.map_tmul_apply g w u

@[simp]
theorem rightMap_apply (F : TensorFactorization A N σ) (w : W) (u : U) :
    F.rightMap w u = F.toLinearEquiv (w ⊗ₜ u) :=
  (rfl)

theorem leftHom_injective (F : TensorFactorization A N σ) {u : U} (hu : u ≠ 0) :
    Function.Injective (F.leftHom u) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := W)
    (LinearMap.toSpanSingleton k U u) (smul_left_injective k hu)
  refine F.toLinearEquiv.injective.comp fun w w' hw ↦
    (_root_.TensorProduct.rid k W).symm.injective (h ?_)
  simpa using hw

theorem rightMap_injective (F : TensorFactorization A N σ) {w : W} (hw : w ≠ 0) :
    Function.Injective (F.rightMap w) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := U)
    (LinearMap.toSpanSingleton k W w) (smul_left_injective k hw)
  refine F.toLinearEquiv.injective.comp fun u u' hu ↦
    (_root_.TensorProduct.lid k U).symm.injective (h ?_)
  simpa using hu

/-- A tensor factorization, as an equivalence of the external tensor product of the two factors with
the joint representation. -/
noncomputable def equivJointRep (F : TensorFactorization A N σ) :
    (N.actionRep.externalTensor σ).Equiv A.jointRep :=
  .mk F.toLinearEquiv fun p ↦ TensorProduct.ext' fun w u ↦ by
    have h := semiconj_actionRep (F.leftHom (σ p.2 u)).map_lie (F.leftHom (σ p.2 u)).map_ρ_apply
      p.1 w
    simpa [F.map_tmul_apply] using h

@[simp]
theorem equivJointRep_apply (F : TensorFactorization A N σ) (x : W ⊗[k] U) :
    F.equivJointRep x = F.toLinearEquiv x :=
  (rfl)

/-- The tensor factorization given by an equivalence of the external tensor product of two factors
with the joint representation. -/
noncomputable def ofEquiv (e : (N.actionRep.externalTensor σ).Equiv A.jointRep) :
    TensorFactorization A N σ where
  toLinearEquiv := e.toLinearEquiv
  map_lie_tmul x w u := by
    simpa using IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (.of (.inl x), 1) (w ⊗ₜ u)
  map_ρ_tmul a w u := by
    simpa using IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (.of (.inr a), 1) (w ⊗ₜ u)
  map_tmul_apply g w u := by
    simpa using IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (1, g) (w ⊗ₜ u)

@[simp]
theorem ofEquiv_toLinearEquiv (e : (N.actionRep.externalTensor σ).Equiv A.jointRep) :
    (ofEquiv e).toLinearEquiv = e.toLinearEquiv :=
  (rfl)

/-- Replace the second factor of a tensor factorization by an equivalent representation. -/
noncomputable def congrRight (F : TensorFactorization A N σ) (e : σ.Equiv σ') :
    TensorFactorization A N σ' :=
  ofEquiv (((Representation.Equiv.refl N.actionRep).externalTensor e.symm).trans F.equivJointRep)

@[simp]
theorem congrRight_toLinearEquiv_tmul (F : TensorFactorization A N σ) (e : σ.Equiv σ') (w : W)
    (u : U') : (F.congrRight e).toLinearEquiv (w ⊗ₜ u) = F.toLinearEquiv (w ⊗ₜ e.symm u) := by
  have h (x) : (F.congrRight e).toLinearEquiv x =
      F.equivJointRep ((Representation.Equiv.refl N.actionRep).externalTensor e.symm x) := (rfl)
  simp [h]

/-! ### Irreducibility and uniqueness of the factors -/

/-- The archimedean factor of an irreducible module is irreducible. -/
theorem isIrreducible_left (F : TensorFactorization A N σ) (hA : A.IsIrreducible) :
    N.IsIrreducible :=
  N.isIrreducible_actionRep_iff.1
    (F.equivJointRep.symm.isIrreducible (A.isIrreducible_jointRep_iff.2 hA)).of_externalTensor_left

/-- The second factor of an irreducible module is irreducible. -/
theorem isIrreducible_right (F : TensorFactorization A N σ) (hA : A.IsIrreducible) :
    σ.IsIrreducible :=
  (F.equivJointRep.symm.isIrreducible (A.isIrreducible_jointRep_iff.2 hA)).of_externalTensor_right

/-- **Irreducibility is tested on the factors.** Over an algebraically closed field, a tensor
product of an admissible `(𝔤, K)`-module and a representation of `G` is irreducible for the joint
action exactly when both factors are irreducible. -/
theorem isIrreducible_iff [IsAlgClosed k] (F : TensorFactorization A N σ)
    (hN : N.ρ.HasFiniteMultiplicities) :
    A.IsIrreducible ↔ N.IsIrreducible ∧ σ.IsIrreducible :=
  ⟨fun hA ↦ ⟨F.isIrreducible_left hA, F.isIrreducible_right hA⟩, fun ⟨h, hσ⟩ ↦
    A.isIrreducible_jointRep_iff.1 <| F.equivJointRep.isIrreducible <|
      isIrreducible_externalTensor_of_algebraMap_intertwiningMap_surjective
        (N.isIrreducible_actionRep_iff.2 h) hσ
        (h.algebraMap_intertwiningMap_actionRep_surjective hN)⟩

private theorem nonempty_equiv_and (F : TensorFactorization A N σ)
    (F' : TensorFactorization A N' σ') (hA : A.IsIrreducible) :
    Nonempty (N.actionRep.Equiv N'.actionRep) ∧ Nonempty (σ.Equiv σ') := by
  have := N.isIrreducible_actionRep_iff.2 (F.isIrreducible_left hA)
  have := N'.isIrreducible_actionRep_iff.2 (F'.isIrreducible_left hA)
  have := F.isIrreducible_right hA
  have := F'.isIrreducible_right hA
  exact (nonempty_equiv_externalTensor_iff _ _ _ _).1
    ⟨F.equivJointRep.trans F'.equivJointRep.symm⟩

/-- **Uniqueness of the archimedean factor**: the `(𝔤, K)`-modules in two tensor factorizations of
an irreducible module are isomorphic. -/
theorem exists_bijective_hom (F : TensorFactorization A N σ) (F' : TensorFactorization A N' σ')
    (hA : A.IsIrreducible) : ∃ φ : N.Hom N', Function.Bijective φ :=
  let ⟨⟨e⟩, _⟩ := nonempty_equiv_and F F' hA
  ⟨(N.homEquiv N').symm e.toIntertwiningMap, by
    rw [coe_homEquiv_symm]
    exact e.toLinearEquiv.bijective⟩

/-- **Uniqueness of the second factor**: the representations of `G` in two tensor factorizations of
an irreducible module are equivalent. -/
theorem nonempty_equiv (F : TensorFactorization A N σ) (F' : TensorFactorization A N' σ')
    (hA : A.IsIrreducible) : Nonempty (σ.Equiv σ') :=
  (nonempty_equiv_and F F' hA).2

end TensorFactorization

/-- **An irreducible admissible constituent splits off** an irreducible module `M`: if there is a
nonzero morphism from an irreducible admissible `(𝔤, K)`-module `N` to `M`, then `M` is the tensor
product of `N` with an irreducible representation of `G`, namely the space of morphisms `N → M`,
on which `G` acts by postcomposition. -/
theorem IsIrreducible.exists_tensorFactorization_of_hom.{v, w} [IsAlgClosed k]
    {V : Type v} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
    {W : Type w} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
    {M : GKModule Ad V} {N : GKModule Ad W} {A : CommutingAction M G}
    (hA : A.IsIrreducible) (hN : N.IsIrreducible) (hadm : N.ρ.HasFiniteMultiplicities)
    (f : N.Hom M) {w : W} (hf : f w ≠ 0) :
    ∃ (U : Type (max v w)) (_ : AddCommGroup U) (_ : Module k U) (σ : Representation k G U),
      σ.IsIrreducible ∧ Nonempty (TensorFactorization A N σ) := by
  have hA' := A.isIrreducible_jointRep_iff.2 hA
  have hN' := N.isIrreducible_actionRep_iff.2 hN
  have hEnd := hN.algebraMap_intertwiningMap_actionRep_surjective hadm
  let f' : IntertwiningMap N.actionRep (A.jointRep.comp (MonoidHom.inl _ G)) :=
    (N.homEquiv M f).toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun x v ↦ by
      simpa using IntertwiningMap.isIntertwining _ _ (N.homEquiv M f) x v
  have hf' : f' ≠ 0 := fun h ↦ hf <| by
    rw [← coe_homEquiv]
    exact DFunLike.congr_fun h w
  exact ⟨_, _, _, multiplicityRep N.actionRep A.jointRep,
    isIrreducible_multiplicityRep hA' hN' hEnd hf',
    ⟨.ofEquiv (multiplicityEquiv hA' hN' hEnd hf')⟩⟩

end Monoid

/-! ### Admissibility of the factors -/

section Group

variable [Group G] [TopologicalSpace G] {A : CommutingAction M G} {σ : Representation k G U}

/-- If `G` has a compact open subgroup, every vector of an admissible module is fixed by a compact
open subgroup of `G`. -/
theorem IsAdmissible.exists_isCompact_mem_invariants [SeparatelyContinuousMul G]
    (hA : A.IsAdmissible) (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G)) (v : V) :
    ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ v ∈ A.invariants J.toSubgroup := by
  obtain ⟨J, hJ⟩ := hG
  let S : OpenSubgroup G := ⟨A.ρ.stabilizer v, hA.isSmooth.isOpen_stabilizer v⟩
  refine ⟨J ⊓ S, ?_, A.mem_invariants.2 fun g ↦ mem_stabilizer.1 g.property.2⟩
  rw [OpenSubgroup.coe_inf]
  exact hJ.inter_right S.isClosed

namespace TensorFactorization

/-- In a tensor factorization of a module with smooth action of `G`, the second factor is
smooth. -/
theorem isSmooth_right [Nontrivial W] (F : TensorFactorization A N σ) [A.ρ.IsSmooth] :
    σ.IsSmooth :=
  let ⟨_, hw⟩ := exists_ne (0 : W)
  .of_injective (F.rightMap _) (F.rightMap_injective hw)

/-- **The second factor of an admissible module is admissible.** -/
theorem isAdmissible_right [Nontrivial W] (F : TensorFactorization A N σ) (hA : A.IsAdmissible) :
    σ.IsAdmissible := by
  have := hA.isSmooth
  have := F.isSmooth_right
  refine ⟨fun J hJ ↦ ?_⟩
  -- Choose an irreducible representation `S` of `K` in `N`. Tensoring with a `J`-fixed vector of
  -- `σ` embeds `S` in the `J`-fixed vectors of `M`, where its multiplicity is finite.
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨S, hS0, hS⟩ := exists_isIrreducible_subrepresentation_of_isGFinite (N.isGFinite w) hw
  have := (hA.hasFiniteMultiplicities_invariants J hJ).finiteDimensional S.toRepresentation
  obtain ⟨s, hs, hs0⟩ := S.toSubmodule.ne_bot_iff.1 fun h ↦
    hS0 (Subrepresentation.toSubmodule_injective h)
  have hmem (u : Representation.invariants (σ.comp (J : Subgroup G).subtype)) (w : W) :
      F.leftHom u w ∈ A.invariants J.toSubgroup := by
    refine A.mem_invariants.2 fun g ↦ ?_
    rw [leftHom_apply, ← F.map_tmul_apply]
    exact congrArg (fun u ↦ F.toLinearEquiv (w ⊗ₜ u)) (u.property g)
  let T : Representation.invariants (σ.comp (J : Subgroup G).subtype) →ₗ[k]
      IntertwiningMap S.toRepresentation (M.submodule (A.invariants J.toSubgroup)).ρ :=
    { toFun u := ((F.leftHom u).codRestrict _ (hmem u)).toIntertwiningMap.comp S.subtype
      map_add' u u' := DFunLike.ext _ _ fun x ↦ Subtype.ext <| by
        simp [TensorProduct.tmul_add]
      map_smul' c u := DFunLike.ext _ _ fun x ↦ Subtype.ext <| by simp }
  refine Module.Finite.of_injective T fun u u' h ↦ Subtype.ext (F.rightMap_injective hs0 ?_)
  have hT (u) : (T u ⟨s, hs⟩ : V) = F.rightMap s u := by simp [T]
  rw [← hT, ← hT, h]

/-- **The archimedean factor of an admissible module is admissible**, when `G` has a compact open
subgroup. Without such a subgroup admissibility of `A` does not restrict the multiplicities of the
`K`-types. -/
theorem hasFiniteMultiplicities_left [SeparatelyContinuousMul G] [Nontrivial U]
    (F : TensorFactorization A N σ) (hA : A.IsAdmissible)
    (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G)) : N.ρ.HasFiniteMultiplicities := by
  obtain _ | _ := subsingleton_or_nontrivial W
  · exact hasFiniteMultiplicities_of_finiteDimensional _
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨J, hJ, hJv⟩ := hA.exists_isCompact_mem_invariants hG (F.toLinearEquiv (w ⊗ₜ u))
  -- The vector `u` is fixed by `J`, so `x ↦ x ⊗ u` embeds `N` in the `J`-fixed vectors of `M`.
  have hJu (g : J.toSubgroup) : σ g u = u := F.rightMap_injective hw <| by
    rw [rightMap_apply, rightMap_apply, F.map_tmul_apply]
    exact A.mem_invariants.1 hJv g
  have hmem (x : W) : F.leftHom u x ∈ A.invariants J.toSubgroup := A.mem_invariants.2 fun g ↦ by
    rw [leftHom_apply, ← F.map_tmul_apply, hJu]
  refine (hA.hasFiniteMultiplicities_invariants J hJ).of_injective
    ((F.leftHom u).codRestrict _ hmem).toIntertwiningMap fun x y h ↦ F.leftHom_injective hu ?_
  have hc (x : W) : (((F.leftHom u).codRestrict _ hmem).toIntertwiningMap x : V) =
      F.leftHom u x := by simp
  rw [← hc, ← hc, h]

end TensorFactorization

end Group

end TauCeti.GKModule.CommutingAction
