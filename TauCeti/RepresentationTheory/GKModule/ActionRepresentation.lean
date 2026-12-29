/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
import TauCeti.RepresentationTheory.GKModule.Schur

/-!
# A `(𝔤, K)`-module as a representation of a single monoid

A `(𝔤, K)`-module carries two actions, of the Lie algebra `𝔤` and of the monoid `K`, and its
submodules and morphisms are those compatible with both. The two actions together are one
representation of the free monoid on the disjoint union of `𝔤` and `K`, in which a letter `x : 𝔤`
acts by the bracket and a letter `a : K` acts by `M.ρ a`: this is
`TauCeti.GKModule.actionRep`. The free monoid does not remember the relations between the two
actions, but subrepresentations and intertwining maps do not see these relations:

* the `(𝔤, K)`-submodules of `M` are the subrepresentations of `M.actionRep`, so `M` is irreducible
  exactly when `M.actionRep` is;
* the morphisms `M → N` are the intertwining maps `M.actionRep → N.actionRep`.

In this way statements about irreducible representations of monoids, which carry no finiteness
assumption, become available for `(𝔤, K)`-modules.

## Main definitions

* `TauCeti.GKModule.actionRep`: the representation of `FreeMonoid (𝔤 ⊕ K)` given by `M`.
* `TauCeti.GKModule.submoduleOrderIso`: `(𝔤, K)`-submodules are subrepresentations.
* `TauCeti.GKModule.homEquiv`: morphisms are intertwining maps.

## Main results

* `TauCeti.GKModule.isIrreducible_actionRep_iff`: irreducibility is that of `M.actionRep`.
* `TauCeti.GKModule.IsIrreducible.algebraMap_intertwiningMap_actionRep_surjective`: Schur's lemma
  for an irreducible admissible module, read on `M.actionRep`.
-/

public section

namespace TauCeti.GKModule

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  (M : GKModule Ad V) (N : GKModule Ad W)

/-- The actions of `𝔤` and of `K` on a `(𝔤, K)`-module, as one representation of the free monoid on
the letters `𝔤 ⊕ K`. -/
def actionRep : Representation k (FreeMonoid (𝔤 ⊕ K)) V :=
  FreeMonoid.lift (Sum.elim (LieModule.toEnd k 𝔤 V) M.ρ)

@[simp]
theorem actionRep_of_inl (x : 𝔤) (v : V) : M.actionRep (.of (.inl x)) v = ⁅x, v⁆ := by
  simp [actionRep]

@[simp]
theorem actionRep_of_inr (a : K) (v : V) : M.actionRep (.of (.inr a)) v = M.ρ a v := by
  simp [actionRep]

variable {M} in
/-- A subspace stable under `𝔤` and `K` is stable under `M.actionRep`. -/
theorem actionRep_mem {P : Submodule k V} (h𝔤 : ∀ (x : 𝔤), ∀ v ∈ P, ⁅x, v⁆ ∈ P)
    (hK : ∀ (a : K), ∀ v ∈ P, M.ρ a v ∈ P) (g : FreeMonoid (𝔤 ⊕ K)) {v : V} (hv : v ∈ P) :
    M.actionRep g v ∈ P := by
  induction g using FreeMonoid.inductionOn' generalizing v with
  | one => simpa using hv
  | of_mul c g ih =>
    rw [map_mul, mul_apply_eq_comp]
    cases c with
    | inl x => simpa using h𝔤 x _ (ih hv)
    | inr a => simpa using hK a _ (ih hv)

variable {M N} in
/-- A function commuting with `𝔤` and `K` commutes with the representations `actionRep`. -/
theorem semiconj_actionRep {f : V → W} (h𝔤 : ∀ (x : 𝔤) (v : V), f ⁅x, v⁆ = ⁅x, f v⁆)
    (hK : ∀ (a : K) (v : V), f (M.ρ a v) = N.ρ a (f v)) (g : FreeMonoid (𝔤 ⊕ K)) :
    Function.Semiconj f (M.actionRep g) (N.actionRep g) := by
  intro v
  induction g using FreeMonoid.inductionOn' generalizing v with
  | one => simp
  | of_mul c g ih =>
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
    cases c with
    | inl x => simp [h𝔤]
    | inr a => simp [hK]

/-- The `(𝔤, K)`-submodules of `M` are the subrepresentations of `M.actionRep`. -/
def submoduleOrderIso : GKSubmodule M ≃o Subrepresentation M.actionRep where
  toFun N :=
    { toSubmodule := N.toLieSubmodule.toSubmodule
      apply_mem_toSubmodule g _ hv :=
        actionRep_mem (fun x _ h ↦ N.toLieSubmodule.lie_mem (x := x) h)
          (fun a _ h ↦ N.apply_mem a h) g hv }
  invFun P :=
    { toLieSubmodule :=
        { toSubmodule := P.toSubmodule
          lie_mem {x v} hv := by simpa using P.apply_mem_toSubmodule (.of (.inl x)) hv }
      apply_mem a v hv := by simpa using P.apply_mem_toSubmodule (.of (.inr a)) hv }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem mem_submoduleOrderIso {N : GKSubmodule M} {v : V} :
    v ∈ M.submoduleOrderIso N ↔ v ∈ N :=
  (Iff.rfl)

@[simp]
theorem mem_submoduleOrderIso_symm {P : Subrepresentation M.actionRep} {v : V} :
    v ∈ M.submoduleOrderIso.symm P ↔ v ∈ P :=
  (Iff.rfl)

/-- A `(𝔤, K)`-module is irreducible exactly when its actions of `𝔤` and `K`, taken together, form
an irreducible representation. -/
@[simp]
theorem isIrreducible_actionRep_iff : M.actionRep.IsIrreducible ↔ M.IsIrreducible :=
  M.submoduleOrderIso.isSimpleOrder_iff.symm

/-- The morphisms of `(𝔤, K)`-modules `M → N` are the intertwining maps
`M.actionRep → N.actionRep`. -/
def homEquiv : Hom M N ≃ IntertwiningMap M.actionRep N.actionRep where
  toFun φ := φ.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (semiconj_actionRep φ.map_lie φ.map_ρ_apply)
  invFun f :=
    { toLinearMap := f.toLinearMap
      map_lie' {x v} := by
        simpa using IntertwiningMap.isIntertwining _ _ f (.of (.inl x)) v
      map_ρ a v := by
        simpa using IntertwiningMap.isIntertwining _ _ f (.of (.inr a)) v }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_homEquiv (φ : Hom M N) : ⇑(M.homEquiv N φ) = φ :=
  (rfl)

@[simp]
theorem coe_homEquiv_symm (f : IntertwiningMap M.actionRep N.actionRep) :
    ⇑((M.homEquiv N).symm f) = f :=
  (rfl)

variable {M} in
/-- **Schur's lemma** for an irreducible admissible `(𝔤, K)`-module over an algebraically closed
field: the endomorphisms of the representation `M.actionRep` are the scalars. -/
theorem IsIrreducible.algebraMap_intertwiningMap_actionRep_surjective [IsAlgClosed k]
    (hM : M.IsIrreducible) (hadm : M.ρ.HasFiniteMultiplicities) :
    Function.Surjective (algebraMap k (IntertwiningMap M.actionRep M.actionRep)) := fun f ↦ by
  obtain ⟨c, hc⟩ := hM.exists_forall_apply_eq_smul hadm ((M.homEquiv M).symm f)
  refine ⟨c, DFunLike.ext _ _ fun v ↦ ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  simpa using (hc v).symm

end TauCeti.GKModule
