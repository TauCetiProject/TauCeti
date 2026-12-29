/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Center.Basic
public import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Coproducts
import TauCeti.RepresentationTheory.Smooth.Grothendieck

/-!
# Compatibility of central actions with parabolic induction

A central action on induced representations can be compared with the action on the inducing
representations by testing permutation representations of the Levi group.

## Main results

* `TauCeti.SmoothCenter.app_eq_map_iff_ofMulAction_quotient`: over a commutative ring, for a
  functor of smooth representations preserving epimorphisms and direct sums, compatibility of
  two central actions can be tested on a cofinal family of open subgroups of the source group.
* `TauCeti.SmoothCenter.app_parabolicInd_eq_map_iff`: for locally profinite groups and compact
  `G ⧸ P`, it suffices to test unnormalised induction along a continuous homomorphism `P →ₜ* M`
  on the permutation representations of compact open subgroups of `M`.

## References

* J. Bernstein and P. Deligne, *Le « centre » de Bernstein*, Proposition 2.11 and Théorème 2.13
  (central actions).
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §3.1 (parabolic induction).
-/

public section

open CategoryTheory Limits Representation

namespace TauCeti.SmoothCenter

universe u v w t

variable {A : Type u} [CommRing A] {M : Type v} [Group M] [TopologicalSpace M]
  {G : Type w} [Group G] [TopologicalSpace G]

/-- For a functor preserving epimorphisms and direct sums, two central actions agree along the
functor iff they agree on the permutation representations of a cofinal family of open subgroups.
The family need not consist of compact subgroups. -/
theorem app_eq_map_iff_ofMulAction_quotient [SeparatelyContinuousMul M]
    (z : SmoothCenter.{t} A G) (y : SmoothCenter.{max u v} A M)
    (F : SmoothRep.{max u v} A M ⥤ SmoothRep.{t} A G) [F.PreservesEpimorphisms]
    [∀ I : Type (max u v), PreservesColimitsOfShape (Discrete I) F]
    {𝒦 : Set (OpenSubgroup M)} (h𝒦 : ∀ U : OpenSubgroup M, ∃ K ∈ 𝒦, K ≤ U) :
    (∀ V, z.app (F.obj V) = F.map (y.app V)) ↔
      ∀ K ∈ 𝒦,
        let X := SmoothRep.of (ofMulAction A M (M ⧸ (K : Subgroup M)))
        z.app (F.obj X) = F.map (y.app X) := by
  refine ⟨fun h _ _ ↦ h _, fun h V ↦ ?_⟩
  let X := fun K : 𝒦 ↦ SmoothRep.of (ofMulAction A M (M ⧸ (K.val : Subgroup M)))
  let I := Σ K : 𝒦, X K ⟶ V
  let D := fun i : I ↦ X i.1
  let p : ∐ D ⟶ V := Sigma.desc fun i ↦ i.2
  have hp : Epi p := by
    constructor
    intro W f g e
    refine SmoothRep.isSeparating_ofMulAction_quotient A h𝒦 f g ?_
    rintro _ ⟨K⟩ a
    simpa only [p, Sigma.ι_comp_desc_assoc] using Sigma.ι D (⟨K, a⟩ : I) ≫= e
  have compat {B C : SmoothRep.{max u v} A M} (f : B ⟶ C)
      (e : z.app (F.obj B) = F.map (y.app B)) :
      F.map f ≫ z.app (F.obj C) = F.map f ≫ F.map (y.app C) := by
    rw [z.naturality, ← F.map_comp, y.naturality, F.map_comp, e]
  refine (cancel_epi (F.map p)).1 (compat p ?_)
  refine (isColimitOfPreserves F (coproductIsCoproduct D)).hom_ext ?_
  rintro ⟨i⟩
  simp only [Functor.mapCocone_ι_app, Cofan.mk_ι_app]
  exact compat (Sigma.ι D i) (h i.1.val i.1.property)

/-- For locally profinite groups and compact `H ⧸ P`, an element of the centre of `H`
acts on unnormalised parabolic induction along `φ` by the image of a given element of the centre
of `M` iff this holds for the permutation representations of compact open subgroups of `M`. -/
theorem app_parabolicInd_eq_map_iff
    {H : Type v} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
    [WeaklyLocallyCompactSpace H] [NonarchimedeanGroup M] [WeaklyLocallyCompactSpace M]
    {P : Subgroup H} [CompactSpace (H ⧸ P)] (z : SmoothCenter.{max u v} A H)
    (y : SmoothCenter.{max u v} A M) (φ : P →ₜ* M) :
    let F := SmoothRep.parabolicInd.{u, v, v, u} A P φ
    (∀ V, z.app (F.obj V) = F.map (y.app V)) ↔
      ∀ K : OpenSubgroup M, IsCompact (K : Set M) →
        let X := SmoothRep.of (ofMulAction A M (M ⧸ (K : Subgroup M)))
        z.app (F.obj X) = F.map (y.app X) := by
  let F := SmoothRep.parabolicInd.{u, v, v, u} A P φ
  have : ∀ I : Type (max u v), PreservesColimitsOfShape (Discrete I) F := fun I ↦ by
    have := SmoothRep.preservesColimitsOfShape_discrete_indFunctor.{max u v, u, u, v}
      (A := A) (H := P) I
    exact inferInstanceAs (PreservesColimitsOfShape (Discrete I)
      (SmoothRep.resFunctor A φ ⋙ SmoothRep.indFunctor.{u, v, u} A P))
  exact z.app_eq_map_iff_ofMulAction_quotient y F (𝒦 := {K | IsCompact (K : Set M)})
    fun U ↦ (Subgroup.isOpen_iff_exists_isCompact_openSubgroup_le (U : Subgroup M)).1 U.isOpen

end TauCeti.SmoothCenter
