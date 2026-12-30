/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Isotypic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Isotypic components under one factor of a product of monoids

Let `τ` be a representation of a product of monoids `∏ i, G i`. The isotypic components of its
restriction `τ.comp (MonoidHom.mulSingle G j)` to the factor `G j` are stable under the whole
product, since the other factors act by self-intertwiners of the restriction. Hence the restriction
of an irreducible `τ` is isotypic as soon as it contains an irreducible representation, and the
restriction of a semisimple `τ` is semisimple if it is locally finite. The index type need not be
finite.

## Main statements

* `Representation.apply_mem_isotypicComponent_comp_mulSingle_of_mem`: the isotypic components of
  the restriction to a factor are stable under the product.
* `Representation.IsIrreducible.isotypicComponent_comp_mulSingle_eq_top`: if a representation of a
  factor maps nontrivially to the restriction of an irreducible representation, then the
  restriction is isotypic of that type.
* `Representation.IsIrreducible.exists_isotypicComponent_comp_mulSingle_eq_top`: the restriction of
  an irreducible representation to a factor is isotypic, if some nonzero vector is finite under that
  factor.
* `Representation.isSemisimpleRepresentation_comp_mulSingle`: restriction to a factor preserves
  semisimplicity of representations which are locally finite under that factor.
-/

public section

namespace Representation

variable {ι : Type*} [DecidableEq ι] {k V : Type*} {G : ι → Type*} [∀ i, Monoid (G i)]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V] {τ : Representation k (∀ i, G i) V}

/-- The isotypic components of the restriction to one factor are stable under the product. -/
theorem apply_mem_isotypicComponent_comp_mulSingle_of_mem (g : ∀ i, G i) {j : ι} {U : Type*}
    [AddCommMonoid U] [Module k U] {σ : Representation k (G j) U} {v : V}
    (hv : v ∈ isotypicComponent (τ.comp (MonoidHom.mulSingle G j)) σ) :
    τ g v ∈ isotypicComponent (τ.comp (MonoidHom.mulSingle G j)) σ := by
  have hg : g = Pi.mulSingle j (g j) * Function.update g j 1 := by
    ext i
    obtain rfl | hij := eq_or_ne i j
    · simp
    · simp [hij]
  have hcomm (x : G j) : Commute (Pi.mulSingle j x) (Function.update g j 1) := by
    refine Pi.commute_iff.2 fun i ↦ ?_
    obtain rfl | hij := eq_or_ne i j
    · simp
    · simp [hij]
  let f : IntertwiningMap (τ.comp (MonoidHom.mulSingle G j)) (τ.comp (MonoidHom.mulSingle G j)) :=
    (τ (Function.update g j 1)).intertwiningMap_of_isIntertwiningMap _ _ fun x v ↦
      (LinearMap.congr_fun ((hcomm x).map τ) v).symm
  rw [hg, map_mul, mul_apply_eq_comp]
  exact apply_mem_isotypicComponent_of_mem (g j) (f.apply_mem_isotypicComponent_of_mem hv)

end CommSemiring

section Field

variable [Field k] [AddCommGroup V] [Module k V] {τ : Representation k (∀ i, G i) V}

/-- If a representation `σ` of one factor has a nonzero map to the restriction of an irreducible
representation of a product of monoids, then this restriction is its own `σ`-isotypic component. -/
theorem IsIrreducible.isotypicComponent_comp_mulSingle_eq_top (hτ : τ.IsIrreducible) {j : ι}
    {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k (G j) W}
    {f : IntertwiningMap σ (τ.comp (MonoidHom.mulSingle G j))} (hf : f ≠ 0) :
    isotypicComponent (τ.comp (MonoidHom.mulSingle G j)) σ = ⊤ := by
  let S : Subrepresentation τ :=
    ⟨_, fun g _ hv ↦ apply_mem_isotypicComponent_comp_mulSingle_of_mem (σ := σ) g hv⟩
  have hS : S = ⊤ := (hτ.eq_bot_or_eq_top S).resolve_left fun h ↦ hf <| by
    ext w
    have hw : f w ∈ S.toSubmodule := apply_mem_isotypicComponent f w
    simpa [h] using hw
  simpa [S] using congrArg Subrepresentation.toSubmodule hS

/-- The restriction of an irreducible representation of a product of monoids to one factor is
isotypic, if some nonzero vector is finite under that factor. -/
theorem IsIrreducible.exists_isotypicComponent_comp_mulSingle_eq_top (hτ : τ.IsIrreducible) {j : ι}
    {v : V} (hv : IsGFinite (τ.comp (MonoidHom.mulSingle G j)) v) (hv0 : v ≠ 0) :
    ∃ U : Subrepresentation (τ.comp (MonoidHom.mulSingle G j)), U.toRepresentation.IsIrreducible ∧
      isotypicComponent (τ.comp (MonoidHom.mulSingle G j)) U.toRepresentation = ⊤ := by
  obtain ⟨U, -, hU⟩ := exists_isIrreducible_subrepresentation_of_isGFinite hv hv0
  have := hU.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : U.toSubmodule)
  exact ⟨U, hU, hτ.isotypicComponent_comp_mulSingle_eq_top (f := U.subtype) fun h ↦ hu <|
    U.subtype_injective (by simp [h])⟩

/-- **Restriction to a factor preserves semisimplicity** of a representation of a product of monoids
which is locally finite under that factor. -/
theorem isSemisimpleRepresentation_comp_mulSingle [τ.IsSemisimpleRepresentation] {j : ι}
    (hfin : ∀ v, IsGFinite (τ.comp (MonoidHom.mulSingle G j)) v) :
    IsSemisimpleRepresentation (τ.comp (MonoidHom.mulSingle G j)) := by
  refine isSemisimpleRepresentation_of_iSup_eq_top
    (σ := fun S : {S : Subrepresentation τ // IsAtom S} ↦ S.val.res (MonoidHom.mulSingle G j))
    (fun S ↦ ?_) (isSemisimpleRepresentation_iff_iSup_atoms_eq_top.1 ‹_›)
  have hS := isIrreducible_toRepresentation_of_isAtom S.property
  have := hS.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : S.val.toSubmodule)
  obtain ⟨U, _, hU⟩ := hS.exists_isotypicComponent_comp_mulSingle_eq_top (j := j)
    (((S.val.res _).isGFinite_toRepresentation_iff v).2 (hfin v)) hv
  exact (isotypicComponent_eq_top_iff.1 hU).1

end Field

end Representation
