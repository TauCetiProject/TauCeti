/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Permutation

/-!
# Permutation resolutions that are surjective on invariants

Let `G` be a finite group and `A` a finitely generated representation of `G` over a Noetherian ring.
There is a morphism `k[X] ⟶ A` from a permutation representation on a finite `G`-set `X` that is
surjective on `H`-invariants for every subgroup `H`. If `k` is a principal ideal domain without
additive torsion, then its kernel `N` is finite free and `H¹(H, N) = 0` for every subgroup `H`.
These resolutions are a step in the construction of coflasque resolutions of lattices and tori.

## Main results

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

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- For a finite group `G` and a finitely generated representation `A` over a Noetherian ring,
there are a finite `G`-set `X` and a morphism `k[X] ⟶ A` that is surjective on `H`-invariants for
every subgroup `H` of `G`. -/
theorem exists_ofMulAction_surjective_invariantsFunctor_map [IsNoetherianRing k] (A : Rep.{u} k G)
    [Module.Finite k A] :
    ∃ (X : Type u) (_ : Finite X) (_ : MulAction G X) (f : ofMulAction k G X ⟶ A),
      ∀ H : Subgroup G,
        Function.Surjective ((invariantsFunctor k H).map ((resFunctor H.subtype).map f)) := by
  -- Finitely many generators `s H j` of the `H`-invariants, for each subgroup `H`.
  have hfg (H : Subgroup G) := Module.Finite.exists_fin (R := k)
    (M := (res H.subtype A).ρ.invariants)
  choose n s hs using hfg
  let X := Σ i : (Σ H : Subgroup G, Fin (n H)), G ⧸ i.1
  let φ : X → A := fun x ↦ Quotient.liftOn' x.2 (fun g ↦ A.ρ g (s x.1.1 x.1.2).val) fun a b hab ↦ by
    have h : A.ρ (a⁻¹ * b) (s x.1.1 x.1.2).val = (s x.1.1 x.1.2).val :=
      (s x.1.1 x.1.2).property ⟨_, QuotientGroup.leftRel_apply.1 hab⟩
    conv_lhs => rw [← h]
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  have hφ (g : G) (x : X) : φ (g • x) = A.ρ g (φ x) := by
    obtain ⟨i, q⟩ := x
    induction q using QuotientGroup.induction_on with | _ a => ?_
    exact congr($(map_mul A.ρ g a) (s i.1 i.2).val)
  refine ⟨X, inferInstance, inferInstance, ofMulActionLift A φ hφ, fun H y ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
    ((hs H).ge (Submodule.mem_top (x := y)))
  let x (j : Fin (n H)) : X := ⟨⟨H, j⟩, ((1 : G) : G ⧸ H)⟩
  have hx (h : H) (j : Fin (n H)) : (h : G) • x j = x j :=
    Sigma.ext rfl <| heq_of_eq <| QuotientGroup.eq.2 <| by simp
  refine ⟨⟨∑ j, MonoidAlgebra.single (x j) (c j), fun h ↦ ?_⟩, Subtype.ext ?_⟩
  · simp [map_sum, Subgroup.smul_def, hx]
  · have hφx (j : Fin (n H)) : φ (x j) = (s H j).val := congr($(map_one A.ρ) (s H j).val)
    rw [← hc, AddSubmonoidClass.coe_finsetSum]
    refine (map_sum (ofMulActionLift A φ hφ).hom (fun j ↦ MonoidAlgebra.single (x j) (c j))
      Finset.univ).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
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
  have : Epi f := (epi_iff_surjective f).2 fun a ↦ by
    obtain ⟨v, hv⟩ := hf ⊥ ⟨a, fun h ↦ by rw [Subsingleton.elim h 1, map_one, one_apply_eq_self]⟩
    exact ⟨v.val, congr(Subtype.val $hv)⟩
  have hι : Function.Injective (kernel.ι f).hom := (mono_iff_injective _).1 inferInstance
  have : Module.Finite k (kernel f : Rep k G) :=
    Module.Finite.of_injective (kernel.ι f).hom.toLinearMap hι
  have : Module.IsTorsionFree k (kernel f : Rep k G) :=
    hι.moduleIsTorsionFree _ fun r x ↦ map_smul (kernel.ι f).hom.toLinearMap r x
  refine ⟨X, inferInstance, inferInstance, f, hf, inferInstance, inferInstance, fun H ↦ ?_⟩
  have hS : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  exact TauCeti.groupCohomology.isZero_H1_of_surjective_invariantsFunctor_map
    ((shortExact_res H.subtype).2 hS) (hf H)
    (TauCeti.groupCohomology.isZero_H1_ofMulAction (G := H))

end Rep
