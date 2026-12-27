/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Isotypic.Decomposition

/-!
# The commutant of a semisimple representation

Let `ρ` be a semisimple representation on `V`, and let `σ i` be pairwise inequivalent absolutely
irreducible representations such that every irreducible subrepresentation of `ρ` is equivalent to
some `σ i`. An endomorphism of `ρ` acts on each multiplicity space `Hom_G(σ i, ρ)` by composition.
By the isotypic decomposition `V ≅ ⨁ i, Hom_G(σ i, ρ) ⊗ W i`, these actions are arbitrary and
determine the endomorphism, so the commutant of `ρ` is the product of the endomorphism algebras
of the multiplicity spaces (`Representation.commutantEquiv`). On invertible elements, the
centralizer of the image of `ρ` in `GL(V)` is the product of the general linear groups
`GL(Hom_G(σ i, ρ))` (`Representation.centralizerEquiv`). Neither the family `σ` nor `V` is
required to be finite.

## Main definitions

* `Representation.IntertwiningMap.compAlgHom`: the action of the endomorphisms of `ρ` on the
  multiplicity space `Hom_G(σ, ρ)`.
* `Representation.commutantEquiv`: the commutant is the product of the endomorphism algebras of
  the multiplicity spaces.
* `Representation.centralizerEquivUnits`: the centralizer of the image is the unit group of the
  commutant.
* `Representation.centralizerEquiv`: the centralizer of the image is the product of the general
  linear groups of the multiplicity spaces.

## Main results

* `Representation.submodule_eq_top_of_forall_apply_mem`: a subspace containing the images of all
  equivariant maps `σ i → ρ` is everything.
* `Representation.linearMap_ext_of_forall_apply`: linear maps out of `V` agreeing on all these
  images are equal.

## References

* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  Interscience (1962), §§26 and 27.
-/

public section

open TensorProduct

namespace Representation

/-- **The endomorphisms of `ρ` act on multiplicity spaces**: `T` acts on `Hom_G(σ, ρ)` by
`f ↦ T ∘ f`. -/
def IntertwiningMap.compAlgHom {k G V W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) :
    IntertwiningMap ρ ρ →ₐ[k] Module.End k (IntertwiningMap σ ρ) :=
  .ofLinearMap (IntertwiningMap.llcomp σ ρ ρ) (by ext; rfl) fun _ _ ↦ by ext; rfl

@[simp]
theorem IntertwiningMap.compAlgHom_apply {k G V W : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (T : IntertwiningMap ρ ρ) (f : IntertwiningMap σ ρ) :
    IntertwiningMap.compAlgHom ρ σ T f = T.comp f :=
  (rfl)

section Monoid

variable {k G V ι : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {ρ : Representation k G V} {σ : ∀ i, Representation k G (W i)} [ρ.IsSemisimpleRepresentation]

/-- **The images of the equivariant maps `σ i → ρ` span `ρ`**: a subspace containing all of them
is everything, when every irreducible subrepresentation of `ρ` is equivalent to some `σ i`. -/
theorem submodule_eq_top_of_forall_apply_mem
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    {P : Submodule k V} (hP : ∀ i (f : IntertwiningMap (σ i) ρ) w, f w ∈ P) : P = ⊤ := by
  rw [eq_top_iff, ← iSup_isotypicComponent_eq_top hρ]
  refine iSup_le fun i ↦ (ρ.isotypicComponent_le_iff (σ i)).2 fun f ↦ ?_
  rintro _ ⟨w, rfl⟩
  exact hP i f w

/-- **Linear maps out of `ρ` are determined on the images of the equivariant maps `σ i → ρ`**,
when every irreducible subrepresentation of `ρ` is equivalent to some `σ i`. -/
theorem linearMap_ext_of_forall_apply
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    {N : Type*} [AddCommMonoid N] [Module k N] {S T : V →ₗ[k] N}
    (h : ∀ i (f : IntertwiningMap (σ i) ρ) w, S (f w) = T (f w)) : S = T :=
  LinearMap.eqLocus_eq_top.1 (submodule_eq_top_of_forall_apply_mem hρ h)

variable (ρ) in
/-- **The commutant of a semisimple representation.** Let `σ i` be pairwise inequivalent
absolutely irreducible representations such that every irreducible subrepresentation of the
semisimple representation `ρ` is equivalent to some `σ i`. Then the algebra of endomorphisms of
`ρ` is the product of the endomorphism algebras of the multiplicity spaces `Hom_G(σ i, ρ)`, on
which it acts by composition. -/
noncomputable def commutantEquiv (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    IntertwiningMap ρ ρ ≃ₐ[k] ∀ i, Module.End k (IntertwiningMap (σ i) ρ) := by
  refine .ofBijective (AlgHom.pi fun i ↦ IntertwiningMap.compAlgHom ρ (σ i))
    ⟨fun S T h ↦ ?_, fun a ↦ ?_⟩
  · exact IntertwiningMap.ext <| linearMap_ext_of_forall_apply hρ fun i f w ↦
      DFunLike.congr_fun (LinearMap.congr_fun (congrFun h i) f) w
  · classical
    -- On `⨁ i, Hom_G(σ i, ρ) ⊗ W i`, take the endomorphism `⨁ i, a i ⊗ id`.
    let e := ρ.evalDirectSumEquiv hσ hσσ hρ
    let A (i : ι) : IntertwiningMap ((trivial k G (IntertwiningMap (σ i) ρ)).tprod (σ i))
        ((trivial k G (IntertwiningMap (σ i) ρ)).tprod (σ i)) :=
      ⟨TensorProduct.map (a i) LinearMap.id, fun g ↦ TensorProduct.ext' fun f w ↦ by simp⟩
    refine ⟨(e.toIntertwiningMap.comp (IntertwiningMap.directSumMap A)).comp
      e.symm.toIntertwiningMap, funext fun i ↦ LinearMap.ext fun f ↦
        IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)⟩
    have hf : e.symm (f w) =
        DirectSum.lof k ι (fun i ↦ IntertwiningMap (σ i) ρ ⊗[k] W i) i (f ⊗ₜ w) :=
      e.toLinearEquiv.symm_apply_eq.2 (by simp [e])
    simp [hf, A, IntertwiningMap.comp_def, IntertwiningMap.llcomp, e]

@[simp]
theorem commutantEquiv_apply_apply (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (T : IntertwiningMap ρ ρ) (i : ι) (f : IntertwiningMap (σ i) ρ) :
    ρ.commutantEquiv hσ hσσ hρ T i f = T.comp f :=
  (rfl)

end Monoid

section Group

/-- **The centralizer of the image of `ρ` is the unit group of the commutant**: an invertible
endomorphism commutes with every `ρ g` exactly when it is an invertible endomorphism of `ρ`. -/
def centralizerEquivUnits {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) :
    Subgroup.centralizer (Set.range ρ.asGroupHom) ≃* (IntertwiningMap ρ ρ)ˣ where
  toFun u :=
    { val := ⟨(u : (V →ₗ[k] V)ˣ), fun g ↦
        (congrArg Units.val (Subgroup.mem_centralizer_iff.1 u.property _ ⟨g, rfl⟩)).symm⟩
      inv := ⟨((u⁻¹ : Subgroup.centralizer (Set.range ρ.asGroupHom)) : (V →ₗ[k] V)ˣ), fun g ↦
        (congrArg Units.val (Subgroup.mem_centralizer_iff.1 (u⁻¹).property _ ⟨g, rfl⟩)).symm⟩
      val_inv := IntertwiningMap.ext (Units.mul_inv (u : (V →ₗ[k] V)ˣ))
      inv_val := IntertwiningMap.ext (Units.inv_mul (u : (V →ₗ[k] V)ˣ)) }
  invFun T := ⟨
    { val := (T : IntertwiningMap ρ ρ).toLinearMap
      inv := ((T⁻¹ : (IntertwiningMap ρ ρ)ˣ) : IntertwiningMap ρ ρ).toLinearMap
      val_inv := congrArg IntertwiningMap.toLinearMap T.mul_inv
      inv_val := congrArg IntertwiningMap.toLinearMap T.inv_mul },
    Subgroup.mem_centralizer_iff.2 <| by
      rintro _ ⟨g, rfl⟩
      exact Units.ext ((T : IntertwiningMap ρ ρ).isIntertwining' g).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem centralizerEquivUnits_apply_apply {k G V : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V)
    (u : Subgroup.centralizer (Set.range ρ.asGroupHom)) (v : V) :
    (ρ.centralizerEquivUnits u : IntertwiningMap ρ ρ) v = (u : (V →ₗ[k] V)ˣ).val v :=
  (rfl)

variable {k G V ι : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  (ρ : Representation k G V) {σ : ∀ i, Representation k G (W i)} [ρ.IsSemisimpleRepresentation]

/-- **The centralizer of a semisimple representation is a product of general linear groups.** Let
`σ i` be pairwise inequivalent absolutely irreducible representations such that every irreducible
subrepresentation of the semisimple representation `ρ` is equivalent to some `σ i`. Then the
centralizer of the image of `ρ` in `GL(V)` is the product of the general linear groups of the
multiplicity spaces `Hom_G(σ i, ρ)`, on which it acts by composition. -/
noncomputable def centralizerEquiv (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    Subgroup.centralizer (Set.range ρ.asGroupHom) ≃*
      ∀ i, LinearMap.GeneralLinearGroup k (IntertwiningMap (σ i) ρ) :=
  (ρ.centralizerEquivUnits.trans
    (Units.mapEquiv (ρ.commutantEquiv hσ hσσ hρ).toMulEquiv)).trans MulEquiv.piUnits

@[simp]
theorem centralizerEquiv_apply_apply (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (u : Subgroup.centralizer (Set.range ρ.asGroupHom)) (i : ι) (f : IntertwiningMap (σ i) ρ) :
    (ρ.centralizerEquiv hσ hσσ hρ u i).val f = (ρ.centralizerEquivUnits u).val.comp f :=
  (rfl)

end Group

end Representation
