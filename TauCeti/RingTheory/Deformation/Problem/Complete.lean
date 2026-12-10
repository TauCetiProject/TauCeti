/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.ContinuousLift
public import TauCeti.RingTheory.Deformation.Problem.Basic
import TauCeti.RingTheory.AdicCompletion.Chevalley

/-!
# Deformation problems over complete coefficient rings

A deformation problem `D` for a residual representation `ρbar : G →* GL n k`
(`TauCeti.Deformation.DeformationProblem`) is a condition on the lifts of `ρbar` to the objects of
the Artinian coefficient category `C_Λ`. A ring representing it, such as a quotient of the
universal framed deformation ring, is complete and Noetherian but not Artinian, and its universal
lift is a continuous lift to an object of the complete coefficient category `\hat{C}_Λ`
(`TauCeti.Deformation.ContinuousLift`). This file extends `D` to continuous lifts.

A continuous lift `ρ` to an object `A` of `\hat{C}_Λ` *satisfies* `D` when each of its truncations,
the reductions of `ρ` modulo the powers `𝔪_A ^ (m + 1)`, satisfies `D`. Equivalently, its
pushforward along every morphism from `A` to an object of `C_Λ` satisfies `D`, since such a
morphism factors through a truncation. On an object of `C_Λ` this is the original condition `D`, so
the extension determines `D`, and it is compatible with pushforward: the lifts satisfying `D` form a
subfunctor of the framed lifting functor on `\hat{C}_Λ`.

The extension inherits the detection properties of `D` over complete coefficient rings. A
continuous lift to `A` satisfies `D` exactly when its pushforwards along a family of morphisms
`fᵢ : A ⟶ Bᵢ` of `\hat{C}_Λ` do, as soon as the kernels of the `fᵢ` have zero intersection. In
particular, membership descends along injective morphisms. Taking quotient morphisms, it is
detected along a decreasing separated filtration of `A` by ideals whose quotients are objects of
`\hat{C}_Λ`. Unlike its
analogue `TauCeti.Deformation.DeformationProblem.mem_iff_forall_map_mem` over `C_Λ`, this
uses Chevalley's lemma (`TauCeti.exists_finset_biInf_le_iInf_sup_pow_smul_top`): for every `m`, the
kernels of finitely many of the composites `A ⟶ Bᵢ ⟶ Bᵢ ⧸ 𝔪 ^ (N + 1)` already meet inside
`𝔪_A ^ (m + 1)`, so the truncation of the lift at level `m` is detected over `C_Λ`.

## Main definitions

* `TauCeti.Deformation.DeformationProblem.continuousLiftSubfunctor D`: the continuous lifts
  satisfying `D`, as a subfunctor of the framed lifting functor on `\hat{C}_Λ`.

## Main results

* `TauCeti.Deformation.DeformationProblem.mem_continuousLiftSubfunctor_obj_iff`: a continuous lift
  satisfies `D` exactly when all its truncations do.
* `TauCeti.Deformation.DeformationProblem.mem_continuousLiftSubfunctor_obj_iff_forall_hom`: a
  continuous lift satisfies `D` exactly when its pushforward along every morphism to an object of
  `C_Λ` does.
* `TauCeti.Deformation.DeformationProblem.equivContinuousLift_mem_continuousLiftSubfunctor_obj_iff`:
  over an object of `C_Λ` the extension is `D` itself, and
  `TauCeti.Deformation.DeformationProblem.continuousLiftSubfunctor_le_iff`: the extension is an
  order embedding of deformation problems.
* `TauCeti.Deformation.DeformationProblem.mem_continuousLiftSubfunctor_obj_iff_forall_map_mem`:
  membership is detected along every family of morphisms of `\hat{C}_Λ` whose kernels have zero
  intersection, and
  `TauCeti.Deformation.DeformationProblem.map_mem_continuousLiftSubfunctor_obj_iff`: it descends
  along injective morphisms.

## References

* L. Clozel, M. Harris and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. IHÉS 108 (2008), §2.2, Definition 2.2.2.
* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3, Definition 3.16.
* [Stacks Project, Section 90.7 (06H3)](https://stacks.math.columbia.edu/tag/06H3), extending
  functors on `C_Λ` to `\hat{C}_Λ`.
-/

public section

open CategoryTheory IsLocalRing Matrix

universe u v w x

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]

namespace DeformationProblem

variable {ρbar : G →* GL n k} (D : DeformationProblem Λ ρbar) {A B : CompleteLocalAlg Λ k}

/-- The continuous lifts satisfying a deformation problem `D`, as a subfunctor of the framed lifting
functor on `\hat{C}_Λ`: a continuous lift to `A` satisfies `D` when all its truncations
`A ⧸ 𝔪_A ^ (m + 1)` do. -/
def continuousLiftSubfunctor : Subfunctor (continuousLiftFunctor Λ ρbar) where
  obj A := {ρ | ∀ m, ρ.truncation m ∈ D.obj (A.truncation m)}
  map f ρ hρ m := (congrArg (· ∈ D.obj _) (ρ.map_truncationHom_truncation f le_rfl)).mp
    (D.map_mem _ (hρ m))

/-- **Detection by truncations.** A continuous lift satisfies a deformation problem exactly when
all its truncations do. -/
theorem mem_continuousLiftSubfunctor_obj_iff {ρ : ContinuousLift ρbar A} :
    ρ ∈ D.continuousLiftSubfunctor.obj A ↔ ∀ m, ρ.truncation m ∈ D.obj (A.truncation m) :=
  Iff.rfl

/-- The continuous lifts satisfying a deformation problem are preserved by pushforward along
morphisms of `\hat{C}_Λ`. -/
theorem map_mem_continuousLiftSubfunctor_obj (f : A ⟶ B) {ρ : ContinuousLift ρbar A}
    (hρ : ρ ∈ D.continuousLiftSubfunctor.obj A) : ρ.map f ∈ D.continuousLiftSubfunctor.obj B :=
  D.continuousLiftSubfunctor.map f hρ

/-- A continuous lift satisfies a deformation problem exactly when its pushforward along every
morphism to an object of `C_Λ` does. Such a morphism factors through a truncation. -/
theorem mem_continuousLiftSubfunctor_obj_iff_forall_hom {ρ : ContinuousLift ρbar A} :
    ρ ∈ D.continuousLiftSubfunctor.obj A ↔
      ∀ (B : ArtinLocalAlg Λ k) (f : A ⟶ (toCompleteLocalAlg Λ k).obj B),
        Lift.equivContinuousLift.symm (ρ.map f) ∈ D.obj B := by
  refine ⟨fun hρ B f ↦ ?_, fun h ↦ D.mem_continuousLiftSubfunctor_obj_iff.mpr fun m ↦ ?_⟩
  swap
  · simpa [ContinuousLift.map_toTruncation] using h _ (A.toTruncation m)
  obtain ⟨m, g, rfl⟩ := A.exists_toTruncation_comp_eq f
  rw [ContinuousLift.map_comp, ContinuousLift.map_toTruncation, ← Lift.equivContinuousLift_map,
    Equiv.symm_apply_apply]
  exact D.map_mem g (hρ m)

/-- Over an object `B` of `C_Λ`, regarded as an object of `\hat{C}_Λ`, a lift satisfies the
extension of a deformation problem `D` to continuous lifts exactly when it satisfies `D`. -/
@[simp]
theorem equivContinuousLift_mem_continuousLiftSubfunctor_obj_iff {B : ArtinLocalAlg Λ k}
    {ρ : Lift ρbar B} :
    Lift.equivContinuousLift ρ ∈ D.continuousLiftSubfunctor.obj ((toCompleteLocalAlg Λ k).obj B) ↔
      ρ ∈ D.obj B := by
  refine ⟨fun h ↦ ?_, fun h ↦ (D.mem_continuousLiftSubfunctor_obj_iff_forall_hom).mpr fun C f ↦ ?_⟩
  · -- `B` is Artinian, so some truncation `B ⟶ B ⧸ 𝔪_B ^ (m + 1)` is injective.
    obtain ⟨m, hm⟩ := TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_ker (RingHom.id B.obj.left)
    let g : B ⟶ ((toCompleteLocalAlg Λ k).obj B).truncation m :=
      (fullyFaithfulToCompleteLocalAlg Λ k).preimage (CompleteLocalAlg.toTruncation _ m)
    have hg : (toCompleteLocalAlg Λ k).map g = CompleteLocalAlg.toTruncation _ m :=
      (fullyFaithfulToCompleteLocalAlg Λ k).map_preimage _
    have hinj : Function.Injective
        (CompleteLocalAlg.toTruncation ((toCompleteLocalAlg Λ k).obj B) m).hom.left.hom := by
      intro a b hab
      rw [CompleteLocalAlg.toTruncation_hom_left_hom_apply,
        CompleteLocalAlg.toTruncation_hom_left_hom_apply] at hab
      exact sub_eq_zero.mp (RingHom.mem_ker.mp (hm (Ideal.Quotient.eq.mp hab)))
    have hgρ : Lift.map g ρ = (Lift.equivContinuousLift ρ).truncation m := by
      apply Lift.equivContinuousLift.injective
      rw [Lift.equivContinuousLift_map, hg, ContinuousLift.map_toTruncation]
    refine D.mem_of_map_mem g (by rwa [← hg, toCompleteLocalAlg_map_hom_left_hom] at hinj) ?_
    rw [hgρ]
    exact (D.mem_continuousLiftSubfunctor_obj_iff.mp h) m
  · -- The morphism `f` comes from a morphism of `C_Λ`, along which `D` is preserved.
    obtain ⟨g, rfl⟩ := (toCompleteLocalAlg Λ k).map_surjective f
    rw [← Lift.equivContinuousLift_map, Equiv.symm_apply_apply]
    exact D.map_mem g h

/-- The extension to continuous lifts of the unrestricted deformation problem consists of all
continuous lifts. -/
@[simp]
theorem continuousLiftSubfunctor_top :
    (⊤ : DeformationProblem Λ ρbar).continuousLiftSubfunctor = ⊤ :=
  Subfunctor.ext (funext fun _ ↦ Set.eq_univ_of_forall fun _ _ ↦ mem_top_obj _)

/-- The extension to continuous lifts of an intersection of two deformation problems is the
intersection of their extensions. -/
@[simp]
theorem continuousLiftSubfunctor_inf (D' : DeformationProblem Λ ρbar) :
    (D ⊓ D').continuousLiftSubfunctor = D.continuousLiftSubfunctor ⊓ D'.continuousLiftSubfunctor :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦ forall_and)

/-- The extension of deformation problems to continuous lifts is an order embedding. -/
theorem continuousLiftSubfunctor_le_iff {D D' : DeformationProblem Λ ρbar} :
    D.continuousLiftSubfunctor ≤ D'.continuousLiftSubfunctor ↔ D ≤ D' := by
  refine ⟨fun h ↦ le_iff.mpr fun B ρ hρ ↦ ?_, fun h A ρ hρ m ↦ le_iff.mp h _ _ (hρ m)⟩
  exact D'.equivContinuousLift_mem_continuousLiftSubfunctor_obj_iff.mp
    (h _ (D.equivContinuousLift_mem_continuousLiftSubfunctor_obj_iff.mpr hρ))

/-- A deformation problem is determined by its extension to continuous lifts. -/
theorem continuousLiftSubfunctor_injective :
    Function.Injective (continuousLiftSubfunctor : DeformationProblem Λ ρbar → _) :=
  fun _ _ h ↦ le_antisymm (continuousLiftSubfunctor_le_iff.mp h.le)
    (continuousLiftSubfunctor_le_iff.mp h.ge)

/-! ### Detecting membership along families of morphisms -/

/-- Let `fᵢ : A ⟶ Bᵢ` be morphisms of `\hat{C}_Λ` whose kernels have zero intersection. For every
`m` there are finitely many pairs `(i, N)` such that the kernels of the composites
`A ⟶ Bᵢ ⟶ Bᵢ ⧸ 𝔪 ^ (N + 1)` meet inside `𝔪_A ^ (m + 1)`. This is Chevalley's lemma. -/
private theorem exists_finset_biInf_comap_le {ι : Type*} {B : ι → CompleteLocalAlg Λ k}
    (f : ∀ i, A ⟶ B i) (hf : ⨅ i, RingHom.ker (f i).hom.left.hom = ⊥) (m : ℕ) :
    ∃ s : Finset (ι × ℕ), ⨅ p ∈ s,
      (maximalIdeal (B p.1).obj.left ^ (p.2 + 1)).comap (f p.1).hom.left.hom ≤
        maximalIdeal A.obj.left ^ (m + 1) := by
  have hbot : ⨅ p : ι × ℕ,
      (maximalIdeal (B p.1).obj.left ^ (p.2 + 1)).comap (f p.1).hom.left.hom = ⊥ := by
    refine eq_bot_iff.mpr fun a ha ↦ hf.le ((Submodule.mem_iInf _).mpr fun i ↦ ?_)
    rw [RingHom.mem_ker]
    refine CompleteLocalAlg.eq_of_forall_toTruncation_eq fun N ↦ ?_
    rw [CompleteLocalAlg.toTruncation_hom_left_hom_apply, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Submodule.mem_iInf _).mp ha (i, N))
  obtain ⟨s, hs⟩ := TauCeti.exists_finset_biInf_le_iInf_sup_pow_smul_top
    (M := A.obj.left) (fun p : ι × ℕ ↦
      (maximalIdeal (B p.1).obj.left ^ (p.2 + 1)).comap (f p.1).hom.left.hom) (m + 1)
  refine ⟨s, hs.trans ?_⟩
  rw [hbot, bot_sup_eq, smul_eq_mul, Ideal.mul_top]

/-- **Detection along families of morphisms.** A continuous lift satisfies a deformation problem
exactly when its pushforwards along a family of morphisms of `\hat{C}_Λ` whose kernels have zero
intersection all do. None of the morphisms needs to be injective, and the family need not be
finite. -/
theorem mem_continuousLiftSubfunctor_obj_iff_forall_map_mem {ι : Type*}
    {B : ι → CompleteLocalAlg Λ k} (f : ∀ i, A ⟶ B i)
    (hf : ⨅ i, RingHom.ker (f i).hom.left.hom = ⊥) {ρ : ContinuousLift ρbar A} :
    ρ ∈ D.continuousLiftSubfunctor.obj A ↔
      ∀ i, ρ.map (f i) ∈ D.continuousLiftSubfunctor.obj (B i) := by
  refine ⟨fun hρ i ↦ D.map_mem_continuousLiftSubfunctor_obj (f i) hρ, fun hρ m ↦ ?_⟩
  -- Detect the truncation at level `m` from a truncation at a level `M` dominating finitely many
  -- truncations of the `Bᵢ`, given by Chevalley's lemma.
  obtain ⟨s, hs⟩ := exists_finset_biInf_comap_le f hf m
  set M := s.sup Prod.snd ⊔ m
  have hsM : ∀ p : s, p.val.2 ≤ M := fun p ↦
    le_sup_of_le_left (Finset.le_sup (f := Prod.snd) p.property)
  rw [← ρ.map_truncationMap_truncation (le_sup_right : m ≤ M)]
  refine D.map_mem_of_iInf_ker_le
    (fun p : s ↦ CompleteLocalAlg.truncationHom (f p.val.1) (hsM p)) _ ?_ fun p ↦ ?_
  · intro y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine RingHom.mem_ker.mpr ((A.truncationMap_hom_left_hom_mk _ a).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (hs ((Submodule.mem_iInf _).mpr fun p ↦
        (Submodule.mem_iInf _).mpr fun hp ↦ ?_))))
    have hy' := RingHom.mem_ker.mp ((Submodule.mem_iInf _).mp hy ⟨p, hp⟩)
    rw [CompleteLocalAlg.truncationHom_hom_left_hom_mk] at hy'
    exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hy')
  · rw [ContinuousLift.map_truncationHom_truncation]
    exact hρ p.val.1 p.val.2

/-- Along an injective morphism of `\hat{C}_Λ`, a continuous lift satisfies a deformation problem
exactly when its pushforward does. -/
theorem map_mem_continuousLiftSubfunctor_obj_iff (f : A ⟶ B)
    (hf : Function.Injective f.hom.left.hom) {ρ : ContinuousLift ρbar A} :
    ρ.map f ∈ D.continuousLiftSubfunctor.obj B ↔ ρ ∈ D.continuousLiftSubfunctor.obj A :=
  ((D.mem_continuousLiftSubfunctor_obj_iff_forall_map_mem (fun _ : Unit ↦ f)
    (by simpa using (RingHom.injective_iff_ker_eq_bot _).mp hf)).trans Unique.forall_iff).symm

end DeformationProblem

end TauCeti.Deformation
