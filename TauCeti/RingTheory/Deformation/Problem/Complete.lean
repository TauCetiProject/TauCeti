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
uses Chevalley's lemma (`TauCeti.exists_finset_biInf_comap_pow_le_pow`): for every `m`, the
kernels of finitely many of the composites `A ⟶ Bᵢ ⟶ Bᵢ ⧸ 𝔪 ^ (N + 1)` already meet inside
`𝔪_A ^ (m + 1)`, so the truncation of the lift at level `m` is detected over `C_Λ`.

A ring computed over `C_Λ` also computes the extension. If the lifts satisfying `D` to the objects
`B` of `C_Λ` correspond, naturally in `B`, to the morphisms `R ⟶ B` from an object `R` of
`\hat{C}_Λ`, then the continuous lifts satisfying `D` to an object `A` of `\hat{C}_Λ` correspond to
the morphisms `R ⟶ A`: a continuous lift is a compatible family of lifts to the truncations of `A`
(`TauCeti.Deformation.ContinuousLift.truncationEquiv`), and a morphism `R ⟶ A` is a compatible
family of morphisms to them (`TauCeti.Deformation.CompleteLocalAlg.isLimitTruncationCone`).

Corepresentations descend along quotient maps of groups. Let `ι : Δ →ₜ* Γ` be a quotient map such
that every lift of `ρ₀ ∘ ι` is trivial on the kernel of `ι`, so that restriction along `ι` is a
bijection on lifts (`TauCeti.Deformation.Lift.restrictEquiv`). If `R` corepresents the continuous
lifts of `ρ₀` satisfying the pullback of a problem `D₀` for `ρ₀ ∘ ι`, it corepresents the continuous
lifts of `ρ₀ ∘ ι` satisfying `D₀`.

## Main definitions

* `TauCeti.Deformation.DeformationProblem.continuousLiftSubfunctor D`: the continuous lifts
  satisfying `D`, as a subfunctor of the framed lifting functor on `\hat{C}_Λ`.
* `TauCeti.Deformation.DeformationProblem.continuousLiftHomEquiv D e he A`: if the lifts satisfying
  `D` to the objects of `C_Λ` correspond naturally to the morphisms out of an object `R` of
  `\hat{C}_Λ`, then so do the continuous lifts satisfying `D` to every object `A` of `\hat{C}_Λ`.
  This correspondence is natural
  (`TauCeti.Deformation.DeformationProblem.continuousLiftHomEquiv_comp`).
* `TauCeti.Deformation.DeformationProblem.comapHomEquiv hι hker hD c A` and
  `TauCeti.Deformation.DeformationProblem.corepresentableByOfComap hι hker hD c`: a
  corepresentation of the continuous lifts of `ρ₀` satisfying `D₀.comap ι` gives one of the
  continuous lifts of `ρ₀ ∘ ι` satisfying `D₀`, for a quotient map `ι`.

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
* `TauCeti.Deformation.DeformationProblem.comapHomEquiv_apply`: the continuous lift of `ρ₀ ∘ ι`
  attached to a morphism is the restriction of the continuous lift of `ρ₀` attached to it, and
  `TauCeti.Deformation.DeformationProblem.comapHomEquiv_symm_apply`: the morphism attached to the
  restriction of a continuous lift of `ρ₀` is the one attached to that lift.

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
@[simp]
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
@[simp high]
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

/-- **Detection along families of morphisms.** A continuous lift satisfies a deformation problem
exactly when its pushforwards along a family of morphisms of `\hat{C}_Λ` whose kernels have zero
intersection all do. None of the morphisms needs to be injective, and the family need not be
finite. -/
theorem mem_continuousLiftSubfunctor_obj_iff_forall_map_mem {ι : Type*}
    {B : ι → CompleteLocalAlg Λ k} (f : ∀ i, A ⟶ B i)
    (hf : ⨅ i, RingHom.ker ((f i).hom.left.hom : A.obj.left →+* (B i).obj.left) = ⊥)
    {ρ : ContinuousLift ρbar A} :
    ρ ∈ D.continuousLiftSubfunctor.obj A ↔
      ∀ i, ρ.map (f i) ∈ D.continuousLiftSubfunctor.obj (B i) := by
  refine ⟨fun hρ i ↦ D.map_mem_continuousLiftSubfunctor_obj (f i) hρ, fun hρ m ↦ ?_⟩
  -- Detect the truncation at level `m` from a truncation at a level `M` dominating finitely many
  -- truncations of the `Bᵢ`, given by Chevalley's lemma.
  obtain ⟨s, hs⟩ := TauCeti.exists_finset_biInf_comap_pow_le_pow
    (fun i ↦ ((f i).hom.left.hom : A.obj.left →+* (B i).obj.left)) hf (m + 1)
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
    rw [RingHom.coe_coe, CompleteLocalAlg.truncationHom_hom_left_hom_mk] at hy'
    exact Ideal.mem_comap.mpr
      (Ideal.pow_le_pow_right p.2.le_succ (Ideal.Quotient.eq_zero_iff_mem.mp hy'))
  · rw [ContinuousLift.map_truncationHom_truncation]
    exact hρ p.val.1 p.val.2

/-- Along an injective morphism of `\hat{C}_Λ`, a continuous lift satisfies a deformation problem
exactly when its pushforward does. -/
theorem map_mem_continuousLiftSubfunctor_obj_iff (f : A ⟶ B)
    (hf : Function.Injective f.hom.left.hom) {ρ : ContinuousLift ρbar A} :
    ρ.map f ∈ D.continuousLiftSubfunctor.obj B ↔ ρ ∈ D.continuousLiftSubfunctor.obj A :=
  ((D.mem_continuousLiftSubfunctor_obj_iff_forall_map_mem (fun _ : Unit ↦ f)
    (by simpa using (RingHom.injective_iff_ker_eq_bot
      (f.hom.left.hom : A.obj.left →+* B.obj.left)).mp hf)).trans Unique.forall_iff).symm

/-! ### Extending a corepresentation from `C_Λ` to `\hat{C}_Λ` -/

section HomEquiv

variable {R : CompleteLocalAlg Λ k}
  (e : ∀ B : ArtinLocalAlg Λ k, (R ⟶ (toCompleteLocalAlg Λ k).obj B) ≃ D.obj B)
  (he : ∀ ⦃B B' : ArtinLocalAlg Λ k⦄ (f : B ⟶ B') (φ : R ⟶ (toCompleteLocalAlg Λ k).obj B),
    (e B' (φ ≫ (toCompleteLocalAlg Λ k).map f)).val = Lift.map f (e B φ).val)

include he in
/-- The lifts to the truncations of `A` attached by `e` to a morphism `R ⟶ A` are compatible. -/
private theorem map_truncationMap_homEquiv (φ : R ⟶ A) ⦃m m' : ℕ⦄ (h : m ≤ m') :
    Lift.map (A.truncationMap h) (e _ (φ ≫ A.toTruncation m')).val =
      (e _ (φ ≫ A.toTruncation m)).val := by
  rw [← he, Category.assoc, A.toTruncation_comp_truncationMap]

include he in
/-- The cone over the truncations of `A` with vertex `R` attached by `e` to a continuous lift
satisfying `D`. -/
private noncomputable def homEquivCone (ρ : ContinuousLift ρbar A)
    (hρ : ρ ∈ D.continuousLiftSubfunctor.obj A) :
    Limits.Cone (A.truncationDiagram ⋙ toCompleteLocalAlg Λ k) where
  pt := R
  π :=
    { app m := (e _).symm ⟨ρ.truncation m.unop, hρ m.unop⟩
      naturality m m' f := (Category.id_comp _).trans <| (Equiv.symm_apply_eq _).mpr <|
        Subtype.ext <| by
          rw [Functor.comp_map, he, Equiv.apply_symm_apply]
          exact (ρ.map_truncationMap_truncation (leOfHom f.unop)).symm }

/-- **Extending a corepresentation from `C_Λ` to `\hat{C}_Λ`.** Suppose that, for the objects `B`
of `C_Λ`, the lifts to `B` satisfying `D` correspond to the morphisms `R ⟶ B`, naturally in `B`.
Then for every object `A` of `\hat{C}_Λ` the continuous lifts to `A` satisfying `D` correspond to
the morphisms `R ⟶ A`: both are the compatible families over the truncations of `A`. The
correspondence is natural in `A`
(`TauCeti.Deformation.DeformationProblem.continuousLiftHomEquiv_comp`). -/
noncomputable def continuousLiftHomEquiv (A : CompleteLocalAlg Λ k) :
    (R ⟶ A) ≃ {ρ : ContinuousLift ρbar A // ρ ∈ D.continuousLiftSubfunctor.obj A} where
  toFun φ := ⟨(ContinuousLift.truncationEquiv ρbar A).symm
      ⟨fun m ↦ (e _ (φ ≫ A.toTruncation m)).val, map_truncationMap_homEquiv D e he φ⟩,
    fun m ↦ by
      rw [ContinuousLift.truncation_truncationEquiv_symm_apply]
      exact (e _ _).property⟩
  invFun ρ := (A.isLimitTruncationCone).lift (homEquivCone D e he ρ.val ρ.property)
  left_inv φ := A.hom_ext_of_toTruncation fun m ↦
    ((A.isLimitTruncationCone).fac _ (.op m)).trans <| (Equiv.symm_apply_eq _).mpr <|
      Subtype.ext (ContinuousLift.truncation_truncationEquiv_symm_apply _ m)
  right_inv ρ := Subtype.ext <| ContinuousLift.ext_of_truncation fun m ↦
    (ContinuousLift.truncation_truncationEquiv_symm_apply _ m).trans <|
      (congrArg (fun ψ ↦ (e _ ψ).val) ((A.isLimitTruncationCone).fac _ (.op m))).trans
        (congrArg Subtype.val ((e _).apply_symm_apply _))

/-- The truncations of the continuous lift attached to a morphism `φ : R ⟶ A` are the lifts
attached by `e` to the composites of `φ` with the quotient morphisms. -/
@[simp]
theorem truncation_continuousLiftHomEquiv_apply (φ : R ⟶ A) (m : ℕ) :
    (D.continuousLiftHomEquiv e he A φ).val.truncation m = (e _ (φ ≫ A.toTruncation m)).val :=
  ContinuousLift.truncation_truncationEquiv_symm_apply _ m

/-- The morphism `R ⟶ A` attached to a continuous lift `ρ`, followed by the quotient morphism to a
truncation of `A`, is the morphism attached by `e` to the truncation of `ρ`. -/
@[reassoc (attr := simp)]
theorem continuousLiftHomEquiv_symm_apply_comp_toTruncation
    (ρ : {ρ : ContinuousLift ρbar A // ρ ∈ D.continuousLiftSubfunctor.obj A}) (m : ℕ) :
    (D.continuousLiftHomEquiv e he A).symm ρ ≫ A.toTruncation m =
      (e _).symm ⟨ρ.val.truncation m,
        D.mem_continuousLiftSubfunctor_obj_iff.mp ρ.property m⟩ :=
  A.isLimitTruncationCone.fac _ (.op m)

/-- The correspondence `continuousLiftHomEquiv` is natural: composing with a morphism `f : A ⟶ B`
pushes the continuous lift forward along `f`. -/
theorem continuousLiftHomEquiv_comp (φ : R ⟶ A) (f : A ⟶ B) :
    (D.continuousLiftHomEquiv e he B (φ ≫ f)).val =
      (D.continuousLiftHomEquiv e he A φ).val.map f :=
  ContinuousLift.ext_of_truncation fun m ↦ by
    rw [truncation_continuousLiftHomEquiv_apply, ← ContinuousLift.map_truncationHom_truncation _ f
      le_rfl, truncation_continuousLiftHomEquiv_apply, ← he, Category.assoc, Category.assoc,
      CompleteLocalAlg.toTruncation_comp_truncationHom]

end HomEquiv

/-! ### Descending a corepresentation along a quotient map -/

section Comap

variable {Γ Δ : Type w} [Group Γ] [TopologicalSpace Γ] [Group Δ] [TopologicalSpace Δ]
  {ι : Δ →ₜ* Γ} (hι : Topology.IsQuotientMap ι) {ρ₀ : Γ →* GL n k}
  (hker : ∀ (B : ArtinLocalAlg Λ k) (ρ : Lift (ρ₀.comp (ι : Δ →* Γ)) B),
    (ι : Δ →* Γ).ker ≤ ρ.toMonoidHom.ker)
  {D₀ : DeformationProblem Λ (ρ₀.comp (ι : Δ →* Γ))} {D₁ : DeformationProblem Λ ρ₀}
  (hD : D₀.comap ι = D₁) {R : CompleteLocalAlg Λ k}
  (c : D₁.continuousLiftSubfunctor.toFunctor.CorepresentableBy R)

include hD in
private theorem restrict_equivContinuousLift_symm_mem {B : ArtinLocalAlg Λ k}
    {ρ : ContinuousLift ρ₀ ((toCompleteLocalAlg Λ k).obj B)}
    (hρ : ρ ∈ D₁.continuousLiftSubfunctor.obj ((toCompleteLocalAlg Λ k).obj B)) :
    (Lift.equivContinuousLift.symm ρ).restrict ι ∈ D₀.obj B := by
  rw [← Lift.equivContinuousLift.apply_symm_apply ρ,
    equivContinuousLift_mem_continuousLiftSubfunctor_obj_iff, ← hD, mem_comap_obj_iff] at hρ
  exact hρ

include hD in
private theorem equivContinuousLift_restrictEquiv_symm_mem {B : ArtinLocalAlg Λ k}
    {ρ : Lift (ρ₀.comp (ι : Δ →* Γ)) B} (hρ : ρ ∈ D₀.obj B) :
    Lift.equivContinuousLift ((Lift.restrictEquiv hι (hker B)).symm ρ) ∈
      D₁.continuousLiftSubfunctor.obj ((toCompleteLocalAlg Λ k).obj B) := by
  rw [equivContinuousLift_mem_continuousLiftSubfunctor_obj_iff, ← hD, mem_comap_obj_iff,
    Lift.restrict_restrictEquiv_symm]
  exact hρ

/-- Over an object `B` of `C_Λ`, the morphisms `R ⟶ B` correspond to the lifts of `ρ₀` satisfying
`D₁`, and by restriction along `ι` to the lifts of `ρ₀ ∘ ι` satisfying `D₀`. -/
private noncomputable def comapArtinHomEquiv (B : ArtinLocalAlg Λ k) :
    (R ⟶ (toCompleteLocalAlg Λ k).obj B) ≃ D₀.obj B where
  toFun φ := ⟨_, restrict_equivContinuousLift_symm_mem hD (c.homEquiv φ).property⟩
  invFun ρ := c.homEquiv.symm ⟨_, equivContinuousLift_restrictEquiv_symm_mem hι hker hD ρ.property⟩
  left_inv φ := by
    refine (Equiv.symm_apply_eq _).mpr (Subtype.ext ?_)
    have h (ρ : ContinuousLift ρ₀ ((toCompleteLocalAlg Λ k).obj B)) :
        Lift.equivContinuousLift ((Lift.restrictEquiv hι (hker B)).symm
          ((Lift.equivContinuousLift.symm ρ).restrict ι)) = ρ := by
      rw [← Lift.restrictEquiv_apply hι (hker B), Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact h _
  right_inv ρ := by
    refine Subtype.ext ?_
    have h (ρ : Lift (ρ₀.comp (ι : Δ →* Γ)) B) :
        (Lift.equivContinuousLift.symm (Lift.equivContinuousLift
          ((Lift.restrictEquiv hι (hker B)).symm ρ))).restrict ι = ρ := by
      rw [Equiv.symm_apply_apply, Lift.restrict_restrictEquiv_symm]
    simp only [Equiv.apply_symm_apply]
    exact h _

private theorem coe_comapArtinHomEquiv_apply (B : ArtinLocalAlg Λ k)
    (φ : R ⟶ (toCompleteLocalAlg Λ k).obj B) :
    (comapArtinHomEquiv hι hker hD c B φ).val =
      (Lift.equivContinuousLift.symm (c.homEquiv φ).val).restrict ι :=
  (rfl)

/-- The correspondence `comapArtinHomEquiv` is natural in the Artinian coefficient algebra. -/
private theorem comapArtinHomEquiv_comp ⦃B B' : ArtinLocalAlg Λ k⦄ (f : B ⟶ B')
    (φ : R ⟶ (toCompleteLocalAlg Λ k).obj B) :
    (comapArtinHomEquiv hι hker hD c B' (φ ≫ (toCompleteLocalAlg Λ k).map f)).val =
      Lift.map f (comapArtinHomEquiv hι hker hD c B φ).val := by
  rw [coe_comapArtinHomEquiv_apply, coe_comapArtinHomEquiv_apply, ← Lift.restrict_map,
    c.homEquiv_comp]
  exact congrArg (Lift.restrict ι) (Lift.equivContinuousLift_symm_map f (c.homEquiv φ).val)

/-- **Continuous lifts through a quotient map.** Let `ι : Δ →ₜ* Γ` be a quotient map of topological
groups such that every lift of `ρ₀ ∘ ι` is trivial on the kernel of `ι`, and let `D₀` be a
deformation problem for `ρ₀ ∘ ι`. If an object `R` of `\hat{C}_Λ` corepresents the continuous lifts
of `ρ₀` whose restriction along `ι` satisfies `D₀`, then the morphisms `R ⟶ A` correspond to the
continuous lifts of `ρ₀ ∘ ι` to `A` satisfying `D₀`: the lift attached to a morphism is the
restriction along `ι` of the lift of `ρ₀` attached to it
(`TauCeti.Deformation.DeformationProblem.comapHomEquiv_apply`). -/
noncomputable def comapHomEquiv (A : CompleteLocalAlg Λ k) :
    (R ⟶ A) ≃
      {ρ : ContinuousLift (ρ₀.comp (ι : Δ →* Γ)) A // ρ ∈ D₀.continuousLiftSubfunctor.obj A} :=
  D₀.continuousLiftHomEquiv (comapArtinHomEquiv hι hker hD c)
    (comapArtinHomEquiv_comp hι hker hD c) A

/-- The correspondence `comapHomEquiv` is natural: composing with a morphism `f : A ⟶ B` pushes the
lift forward along `f`. -/
theorem comapHomEquiv_comp (φ : R ⟶ A) (f : A ⟶ B) :
    (comapHomEquiv hι hker hD c B (φ ≫ f)).val = (comapHomEquiv hι hker hD c A φ).val.map f :=
  continuousLiftHomEquiv_comp _ _ _ φ f

/-- The continuous lift attached by `comapHomEquiv` to a morphism `φ : R ⟶ A` is the restriction
along `ι` of the continuous lift attached to `φ` by `c`. -/
theorem comapHomEquiv_apply (φ : R ⟶ A) :
    (comapHomEquiv hι hker hD c A φ).val = ContinuousLift.restrict ι (c.homEquiv φ).val := by
  refine ContinuousLift.ext fun g ↦ GeneralLinearGroup.ext fun i j ↦
    CompleteLocalAlg.eq_of_forall_toTruncation_eq fun m ↦ ?_
  have h := congrArg (fun ρ : Lift (ρ₀.comp (ι : Δ →* Γ)) (A.truncation m) ↦ ρ g i j)
    (truncation_continuousLiftHomEquiv_apply D₀ (comapArtinHomEquiv hι hker hD c)
      (comapArtinHomEquiv_comp hι hker hD c) φ m)
  rw [coe_comapArtinHomEquiv_apply, c.homEquiv_comp] at h
  simp only [ContinuousLift.truncation_apply, Lift.restrict_apply] at h
  have h' (ρ : ContinuousLift ρ₀ A) :
      (Lift.equivContinuousLift.symm (ρ.map (A.toTruncation m))) (ι g) i j =
        Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1)) (ρ.restrict ι g i j) := by
    rw [ContinuousLift.map_toTruncation, Equiv.symm_apply_apply, ContinuousLift.truncation_apply,
      ContinuousLift.restrict_apply]
  rw [A.toTruncation_hom_left_hom_apply, A.toTruncation_hom_left_hom_apply]
  exact h.trans (h' _)

/-- The morphism attached by `comapHomEquiv` to a continuous lift `ρ` of `ρ₀ ∘ ι` is the one
attached by `c` to the continuous lift `ρ'` of `ρ₀` whose restriction along `ι` is `ρ`. Such a `ρ'`
exists by `TauCeti.Deformation.DeformationProblem.restrict_homEquiv_comapHomEquiv_symm`. -/
theorem comapHomEquiv_symm_apply
    {ρ : {ρ : ContinuousLift (ρ₀.comp (ι : Δ →* Γ)) A // ρ ∈ D₀.continuousLiftSubfunctor.obj A}}
    {ρ' : {ρ : ContinuousLift ρ₀ A // ρ ∈ D₁.continuousLiftSubfunctor.obj A}}
    (h : ρ'.val.restrict ι = ρ.val) :
    (comapHomEquiv hι hker hD c A).symm ρ = c.homEquiv.symm ρ' := by
  refine (Equiv.symm_apply_eq _).mpr (Subtype.ext (h.symm.trans ?_))
  rw [comapHomEquiv_apply]
  exact congrArg (fun ρ₁ ↦ ContinuousLift.restrict ι ρ₁.val) (c.homEquiv.apply_symm_apply ρ').symm

/-- The continuous lift of `ρ₀` attached by `c` to the morphism classifying a continuous lift `ρ` of
`ρ₀ ∘ ι` restricts to `ρ` along `ι`. -/
@[simp]
theorem restrict_homEquiv_comapHomEquiv_symm
    (ρ : {ρ : ContinuousLift (ρ₀.comp (ι : Δ →* Γ)) A //
      ρ ∈ D₀.continuousLiftSubfunctor.obj A}) :
    ContinuousLift.restrict ι (c.homEquiv ((comapHomEquiv hι hker hD c A).symm ρ)).val = ρ.val := by
  rw [← comapHomEquiv_apply hι hker hD c, Equiv.apply_symm_apply]

/-- **Corepresentations descend along quotient maps**: the corepresentation of the continuous lifts
of `ρ₀ ∘ ι` satisfying `D₀` whose bijections are `comapHomEquiv`. -/
noncomputable def corepresentableByOfComap :
    D₀.continuousLiftSubfunctor.toFunctor.CorepresentableBy R where
  homEquiv {A} := comapHomEquiv hι hker hD c A
  homEquiv_comp f φ := Subtype.ext (comapHomEquiv_comp hι hker hD c φ f)

/-- The bijections of `corepresentableByOfComap` are `comapHomEquiv`. -/
theorem corepresentableByOfComap_homEquiv_apply (φ : R ⟶ A) :
    (corepresentableByOfComap hι hker hD c).homEquiv φ = comapHomEquiv hι hker hD c A φ :=
  (rfl)

/-- The inverse bijections of `corepresentableByOfComap` are those of `comapHomEquiv`. -/
theorem corepresentableByOfComap_homEquiv_symm_apply
    (ρ : {ρ : ContinuousLift (ρ₀.comp (ι : Δ →* Γ)) A //
      ρ ∈ D₀.continuousLiftSubfunctor.obj A}) :
    (corepresentableByOfComap hι hker hD c).homEquiv.symm ρ =
      (comapHomEquiv hι hker hD c A).symm ρ :=
  (rfl)

end Comap

end DeformationProblem

end TauCeti.Deformation
