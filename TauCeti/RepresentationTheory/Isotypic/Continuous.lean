/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Irreducible.CompleteFamily
public import TauCeti.RepresentationTheory.Isotypic
import TauCeti.RepresentationTheory.Isotypic.Topology

/-!
# Isotypic components of continuous representations of a finite group

Let `G` be a group whose group algebra `k[G]` is semisimple; by Maschke's theorem this holds for a
finite group whose order is invertible in the field `k`. The field `k` need not be algebraically
closed; for `k = ℝ` the irreducible representations may be of complex or quaternionic type, and no
character formula is used.

For a finite complete family `σ i` of irreducible representations
(`Representation.IsCompleteIrreducibleFamily`), every representation of `G` by continuous linear
maps is the topological direct sum of its isotypic components
(`ContRepresentation.isotypicEquivPi`). This is `Representation.piIsotypicComponentEquivL`, whose
hypotheses hold for every representation of `G`. So, when the space is Hausdorff, the isotypic
components are closed (`ContRepresentation.isClosed_isotypicComponent`). A continuous intertwining
map is block diagonal for these decompositions (`ContIntertwiningMap.isotypicMap`,
`ContIntertwiningMap.isotypicEquivPi_apply_eq_piMap`).

`ContRepresentation.isotypicProjector` is the projection given by the character of `σ`, for
finite-dimensional continuous representations of a compact group over an algebraically closed field.

## Main definitions

* `ContRepresentation.isotypicEquivPi`: the decomposition into isotypic components.
* `ContIntertwiningMap.isotypicMap`: the block of an intertwining map at `σ`.

## Main results

* `ContRepresentation.isClosed_isotypicComponent`: the isotypic components of a representation on a
  Hausdorff space are closed.
* `ContIntertwiningMap.isotypicEquivPi_apply_eq_piMap`,
  `ContIntertwiningMap.isotypicEquivPi_comp`: intertwining maps are block diagonal.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §2.6.
-/

public section

noncomputable section

open scoped MonoidAlgebra

namespace ContRepresentation

variable {k G V : Type*} [Field k] [Monoid G] [IsSemisimpleRing k[G]]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module k V]
  [ContinuousConstSMul k V] (π : ContRepresentation k G V)

section Family

variable {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {σ : ∀ i, Representation k G (W i)}

/-- **The isotypic decomposition.** For a finite complete family of irreducible representations
`σ i`, a representation by continuous linear maps is, as a topological vector space, the product of
its isotypic components. The inverse adds up the components; it is
`Representation.piIsotypicComponentEquivL`. -/
def isotypicEquivPi (hσ : Representation.IsCompleteIrreducibleFamily σ) :
    V ≃L[k] ∀ i, π.toRepresentation.isotypicComponent (σ i) :=
  have := hσ.isIrreducible
  have : π.toRepresentation.IsSemisimpleRepresentation :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).2 inferInstance
  (π.toRepresentation.piIsotypicComponentEquivL (fun g ↦ (π g).continuous)
    (Representation.exists_asAlgebraHom_eq_one_and_eq_zero hσ.eq_of_equiv)
    fun U _ ↦ hσ.exists_nonempty_equiv U.toRepresentation).symm

@[simp]
theorem isotypicEquivPi_symm_apply (hσ : Representation.IsCompleteIrreducibleFamily σ)
    (x : ∀ i, π.toRepresentation.isotypicComponent (σ i)) :
    (π.isotypicEquivPi hσ).symm x = ∑ i, (x i : V) := by
  have := hσ.isIrreducible
  have : π.toRepresentation.IsSemisimpleRepresentation :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).2 inferInstance
  exact Representation.piIsotypicComponentEquivL_apply _ _ _ x

/-- The isotypic decomposition of a vector of the `σ i`-isotypic component is that vector at `i` and
zero elsewhere. -/
theorem isotypicEquivPi_apply_of_mem [DecidableEq ι]
    (hσ : Representation.IsCompleteIrreducibleFamily σ) {i : ι} {v : V}
    (hv : v ∈ π.toRepresentation.isotypicComponent (σ i)) :
    π.isotypicEquivPi hσ v = Pi.single i ⟨v, hv⟩ := by
  have := hσ.isIrreducible
  have : π.toRepresentation.IsSemisimpleRepresentation :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).2 inferInstance
  exact Representation.piIsotypicComponentEquivL_symm_apply_of_mem _ _ _ hv

end Family

/-- **Isotypic components are closed.** For a representation by continuous linear maps of a group
with semisimple group algebra, for instance a finite group whose order is invertible, on a Hausdorff
topological vector space of any dimension, the isotypic component of every irreducible
representation is closed. -/
theorem isClosed_isotypicComponent [T2Space V] {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k G W) [σ.IsIrreducible] :
    IsClosed (π.toRepresentation.isotypicComponent σ : Set V) := by
  obtain ⟨n, I, hI⟩ := Representation.exists_isCompleteIrreducibleFamily k G
  obtain ⟨i, ⟨e⟩⟩ := hI.exists_nonempty_equiv σ
  rw [π.toRepresentation.isotypicComponent_congr e]
  -- The component consists of the vectors equal to their own `i`-th component.
  convert isClosed_eq (f := fun v ↦ (π.isotypicEquivPi hI v i : V)) (by fun_prop) continuous_id
    using 1
  refine Set.ext fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · simp [π.isotypicEquivPi_apply_of_mem hI hv]
  · have h : (π.isotypicEquivPi hI v i : V) = v := hv
    exact h ▸ (π.isotypicEquivPi hI v i).property

end ContRepresentation

namespace ContIntertwiningMap

section CommRing

variable {k G V V' W : Type*} [CommRing k] [Monoid G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module k V]
  [AddCommGroup V'] [TopologicalSpace V'] [IsTopologicalAddGroup V'] [Module k V']
  [AddCommGroup W] [Module k W]
  {π : ContRepresentation k G V} {π' : ContRepresentation k G V'}

/-- A continuous intertwining map sends isotypic components into isotypic components. -/
theorem apply_mem_isotypicComponent (f : ContIntertwiningMap π π') (σ : Representation k G W)
    {v : V} (hv : v ∈ π.toRepresentation.isotypicComponent σ) :
    f v ∈ π'.toRepresentation.isotypicComponent σ :=
  f.toIntertwiningMap.map_mem_isotypicComponent σ hv

/-- **The isotypic block** of a continuous intertwining map at `σ`: its restriction to the
`σ`-isotypic components. -/
def isotypicMap (f : ContIntertwiningMap π π') (σ : Representation k G W) :
    π.toRepresentation.isotypicComponent σ →L[k] π'.toRepresentation.isotypicComponent σ :=
  f.toContinuousLinearMap.restrict fun _ ↦ f.apply_mem_isotypicComponent σ

@[simp]
theorem coe_isotypicMap_apply (f : ContIntertwiningMap π π') (σ : Representation k G W)
    (v : π.toRepresentation.isotypicComponent σ) : (f.isotypicMap σ v : V') = f v :=
  (rfl)

/-- The isotypic blocks of the identity are identities. -/
@[simp]
theorem isotypicMap_id (σ : Representation k G W) :
    (ContIntertwiningMap.id : ContIntertwiningMap π π).isotypicMap σ = .id k _ :=
  ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl

/-- The isotypic blocks of a composite are the composites of the isotypic blocks. -/
theorem isotypicMap_comp {V'' : Type*} [AddCommGroup V''] [TopologicalSpace V'']
    [IsTopologicalAddGroup V''] [Module k V''] {π'' : ContRepresentation k G V''}
    (f : ContIntertwiningMap π' π'') (g : ContIntertwiningMap π π') (σ : Representation k G W) :
    (f.comp g).isotypicMap σ = f.isotypicMap σ ∘L g.isotypicMap σ :=
  ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl

/-- The blocks of an intertwining map at equivalent representations agree, on the common isotypic
component. -/
theorem ofEq_comp_isotypicMap {W' : Type*} [AddCommGroup W'] [Module k W']
    (f : ContIntertwiningMap π π') {σ : Representation k G W} {τ : Representation k G W'}
    (e : σ.Equiv τ) :
    (ContinuousLinearEquiv.ofEq _ _ (π'.toRepresentation.isotypicComponent_congr e) :
        _ →L[k] _) ∘L f.isotypicMap σ =
      f.isotypicMap τ ∘L (ContinuousLinearEquiv.ofEq _ _
        (π.toRepresentation.isotypicComponent_congr e) : _ →L[k] _) :=
  ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl

end CommRing

section Field

variable {k G V V' : Type*} [Field k] [Monoid G] [IsSemisimpleRing k[G]]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module k V]
  [ContinuousConstSMul k V]
  [AddCommGroup V'] [TopologicalSpace V'] [IsTopologicalAddGroup V'] [Module k V']
  [ContinuousConstSMul k V']
  {π : ContRepresentation k G V} {π' : ContRepresentation k G V'}

/-- **Intertwining maps are block diagonal.** The isotypic decompositions of the source and the
target turn a continuous intertwining map into the product of its isotypic blocks. -/
theorem isotypicEquivPi_apply_eq_piMap {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] {σ : ∀ i, Representation k G (W i)}
    (hσ : Representation.IsCompleteIrreducibleFamily σ) (f : ContIntertwiningMap π π') (v : V) :
    π'.isotypicEquivPi hσ (f v) =
      ContinuousLinearMap.piMap (fun i ↦ f.isotypicMap (σ i)) (π.isotypicEquivPi hσ v) := by
  obtain ⟨x, rfl⟩ := (π.isotypicEquivPi hσ).symm.surjective v
  rw [ContinuousLinearEquiv.apply_symm_apply, ← ContinuousLinearEquiv.eq_symm_apply]
  simp

/-- The isotypic decompositions conjugate a continuous intertwining map to the product of its
isotypic blocks: `ContIntertwiningMap.isotypicEquivPi_apply_eq_piMap` as an equation of continuous
linear maps. -/
theorem isotypicEquivPi_comp {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] {σ : ∀ i, Representation k G (W i)}
    (hσ : Representation.IsCompleteIrreducibleFamily σ) (f : ContIntertwiningMap π π') :
    (π'.isotypicEquivPi hσ : V' →L[k] _) ∘L f.toContinuousLinearMap =
      ContinuousLinearMap.piMap (fun i ↦ f.isotypicMap (σ i)) ∘L
        (π.isotypicEquivPi hσ : V →L[k] _) :=
  ContinuousLinearMap.ext fun v ↦ f.isotypicEquivPi_apply_eq_piMap hσ v

end Field

end ContIntertwiningMap
