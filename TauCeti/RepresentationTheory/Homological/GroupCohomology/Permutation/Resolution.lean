/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Permutation.Basic
import TauCeti.RepresentationTheory.Induction.Permutation

/-!
# Permutation resolutions that are surjective on invariants

Let `G` be a finite group and `A` a finitely generated representation of `G` over a Noetherian ring.
There is a morphism `k[X] ⟶ A` from a permutation representation on a finite `G`-set `X` that is
surjective on `H`-invariants for every subgroup `H`. If `k` is a principal ideal domain without
additive torsion, then its kernel `N` is finite free and `H¹(H, N) = 0` for every subgroup `H`.
These resolutions are a step in the construction of coflasque resolutions of lattices and tori.

## Main results

* `Rep.epi_of_surjective_invariantsFunctor_map`: a morphism that is surjective on invariants of the
  trivial subgroup is an epimorphism.
* `Rep.isZero_H1_kernel_of_surjective_invariantsFunctor_map`: for any morphism `f : k[X] ⟶ A` that
  is surjective on `H`-invariants for every subgroup `H`, `H¹(H, ker f) = 0` for every `H`.
* `Rep.finite_kernel` and `Rep.free_kernel`: the kernel of a morphism out of a finitely generated
  representation is finitely generated over a Noetherian ring, and free over a principal ideal
  domain if the source is free.
* `Rep.exists_ofMulAction_surjective_invariantsFunctor_map`: the morphism `k[X] ⟶ A`.
* `Rep.exists_ofMulAction_isZero_H1_kernel`: the properties of its kernel.

## References

* Y. Cao, *Approximation forte pour les variétés avec une action d'un groupe linéaire*,
  [arXiv:1604.03386v4](https://arxiv.org/abs/1604.03386v4), Lemmas 5.4–5.5.
-/

public section

open CategoryTheory Limits _root_.Rep

universe u

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

/-- A morphism of representations that is surjective on the invariants of the trivial subgroup
is an epimorphism. -/
theorem epi_of_surjective_invariantsFunctor_map {M A : Rep.{u} k G} (f : M ⟶ A)
    (hf : Function.Surjective ((invariantsFunctor k (⊥ : Subgroup G)).map
      ((resFunctor (⊥ : Subgroup G).subtype).map f))) : Epi f :=
  (Rep.epi_iff_surjective f).2 fun a ↦ by
    obtain ⟨v, hv⟩ := hf ⟨a, fun h ↦ by rw [Subsingleton.elim h 1, map_one, one_apply_eq_self]⟩
    have h := congrArg Subtype.val hv
    rw [invariantsFunctor_map_hom_apply_coe] at h
    exact ⟨v.val, h⟩

/-- Let `G` be a finite group and `k` a ring without additive torsion. If a morphism
`f : k[X] ⟶ A` is surjective on `H`-invariants for every subgroup `H` of `G`, then
`H¹(H, ker f) = 0` for every subgroup `H`. -/
theorem isZero_H1_kernel_of_surjective_invariantsFunctor_map [Finite G] [IsAddTorsionFree k]
    {X : Type u} [MulAction G X] {A : Rep.{u} k G} (f : ofMulAction k G X ⟶ A)
    (hf : ∀ H : Subgroup G,
      Function.Surjective ((invariantsFunctor k H).map ((resFunctor H.subtype).map f)))
    (H : Subgroup G) : IsZero (groupCohomology (res H.subtype (kernel f)) 1) := by
  have := epi_of_surjective_invariantsFunctor_map f (hf ⊥)
  have hS : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  exact TauCeti.groupCohomology.isZero_H1_of_surjective_invariantsFunctor_map
    ((shortExact_res H.subtype).2 hS) (hf H)
    (TauCeti.groupCohomology.isZero_H1_ofMulAction (G := H))

/-- Over a Noetherian ring, the kernel of a morphism out of a finitely generated representation is
finitely generated. -/
theorem finite_kernel [IsNoetherianRing k] {M A : Rep.{u} k G} [Module.Finite k M] (f : M ⟶ A) :
    Module.Finite k (kernel f : Rep k G) :=
  Module.Finite.of_injective (kernel.ι f).hom.toLinearMap
    ((Rep.mono_iff_injective (kernel.ι f)).1 inferInstance)

/-- Over a principal ideal domain, the kernel of a morphism out of a finite free representation is
free. -/
theorem free_kernel [IsDomain k] [IsPrincipalIdealRing k] {M A : Rep.{u} k G} [Module.Finite k M]
    [Module.Free k M] (f : M ⟶ A) : Module.Free k (kernel f : Rep k G) :=
  have := finite_kernel f
  have : Module.IsTorsionFree k (kernel f : Rep k G) :=
    ((Rep.mono_iff_injective (kernel.ι f)).1 inferInstance).moduleIsTorsionFree _
      fun r x ↦ map_smul (kernel.ι f).hom.toLinearMap r x
  inferInstance

variable [Finite G]

/-- For a finite group `G` and a finitely generated representation `A` over a Noetherian ring,
there are a finite `G`-set `X` and a morphism `k[X] ⟶ A` that is surjective on `H`-invariants for
every subgroup `H` of `G`. -/
theorem exists_ofMulAction_surjective_invariantsFunctor_map [IsNoetherianRing k] (A : Rep.{u} k G)
    [Module.Finite k A] :
    ∃ (X : Type u) (_ : Finite X) (_ : MulAction G X) (f : ofMulAction k G X ⟶ A),
      ∀ H : Subgroup G,
        Function.Surjective ((invariantsFunctor k H).map ((resFunctor H.subtype).map f)) := by
  -- Finitely many generators `s H j` of the `H`-invariants, for each subgroup `H`, and the
  -- morphisms `k[G ⧸ H] ⟶ A` that send the identity coset to them.
  have hfg (H : Subgroup G) := Module.Finite.exists_fin (R := k)
    (M := (res H.subtype A).ρ.invariants)
  choose n s hs using hfg
  let g (i : Σ H : Subgroup G, Fin (n H)) : ofMulAction k G (G ⧸ i.1) ⟶ A :=
    (TauCeti.quotientHomEquivInvariants k i.1 A).symm (s i.1 i.2)
  let X := Σ i : (Σ H : Subgroup G, Fin (n H)), G ⧸ i.1
  let φ : X → A := fun x ↦ (g x.1).hom (MonoidAlgebra.single x.2 1)
  have hφ (a : G) (x : X) : φ (a • x) = A.ρ a (φ x) := by
    obtain ⟨i, q⟩ := x
    rw [Sigma.smul_mk]
    exact ofMulAction_hom_single_smul (g i) a q
  refine ⟨X, inferInstance, inferInstance, ofMulActionLift A φ hφ, fun H y ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
    ((hs H).ge (Submodule.mem_top (x := y)))
  let x (j : Fin (n H)) : X := ⟨⟨H, j⟩, ((1 : G) : G ⧸ H)⟩
  have hx (h : H) (j : Fin (n H)) : (h : G) • x j = x j :=
    Sigma.ext rfl <| heq_of_eq <| QuotientGroup.eq.2 <| by simp
  have hφx (j : Fin (n H)) : φ (x j) = (s H j).val :=
    (TauCeti.coe_quotientHomEquivInvariants_apply k H A (g ⟨H, j⟩)).symm.trans
      congr(Subtype.val $(LinearEquiv.apply_symm_apply _ _))
  refine ⟨⟨∑ j, MonoidAlgebra.single (x j) (c j), fun h ↦ ?_⟩, Subtype.ext ?_⟩
  · simp [map_sum, Subgroup.smul_def, hx]
  · rw [invariantsFunctor_map_hom_apply_coe, ← hc, AddSubmonoidClass.coe_finsetSum]
    refine (map_sum ((resFunctor H.subtype).map (ofMulActionLift A φ hφ)).hom
      (fun j ↦ MonoidAlgebra.single (x j) (c j)) Finset.univ).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    refine (resMap_hom_apply H.subtype (ofMulActionLift A φ hφ) _).trans ?_
    rw [ofMulActionLift_hom_single, hφx, SetLike.val_smul]

/-- Let `G` be a finite group, `k` a principal ideal domain without additive torsion, and `A` a
finitely generated representation of `G`. There are a finite `G`-set `X` and a morphism
`f : k[X] ⟶ A` that is surjective on `H`-invariants for every subgroup `H` of `G`, whose kernel is a
finite free `k`-module with `H¹(H, ker f) = 0` for every subgroup `H`. -/
theorem exists_ofMulAction_isZero_H1_kernel [IsDomain k] [IsPrincipalIdealRing k]
    [IsAddTorsionFree k] (A : Rep.{u} k G) [Module.Finite k A] :
    ∃ (X : Type u) (_ : Finite X) (_ : MulAction G X) (f : ofMulAction k G X ⟶ A),
      (∀ H : Subgroup G,
        Function.Surjective ((invariantsFunctor k H).map ((resFunctor H.subtype).map f))) ∧
      Module.Finite k (kernel f : Rep k G) ∧ Module.Free k (kernel f : Rep k G) ∧
      ∀ H : Subgroup G, IsZero (groupCohomology (res H.subtype (kernel f)) 1) := by
  obtain ⟨X, _, _, f, hf⟩ := exists_ofMulAction_surjective_invariantsFunctor_map A
  exact ⟨X, inferInstance, inferInstance, f, hf, finite_kernel f, free_kernel f,
    isZero_H1_kernel_of_surjective_invariantsFunctor_map f hf⟩

end Rep
