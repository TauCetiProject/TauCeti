/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalIso
public import TauCeti.RingTheory.Etale.IndEtale
import Mathlib.RingTheory.Localization.Pi
import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
import TauCeti.Algebra.Category.CommAlgCat.Localization

/-!
# Ind-Zariski algebras

An algebra `S` over a commutative ring `R` is *ind-Zariski* if it is a small filtered colimit of
local isomorphisms `R → Rⱼ`, that is of `R`-algebras which are Zariski-locally on `Rⱼ` principal
localizations of `R` (`Algebra.IsLocalIso`). The colimit is taken in the category of commutative
`R`-algebras. Localizations at arbitrary submonoids and finite products of such are examples. An
ind-Zariski algebra is ind-étale, hence flat.

## Main definitions and results

* `Algebra.IsLocalIso.etale`: a local isomorphism of commutative rings is étale.
* `TauCeti.Algebra.IndZariski R S`: the `R`-algebra `S` is a small filtered colimit of local
  isomorphisms.
* `TauCeti.Algebra.IndZariski.of_isColimit`, `TauCeti.Algebra.IndZariski.of_isLocalIso`,
  `TauCeti.Algebra.IndZariski.of_equiv`: constructors.
* `TauCeti.Algebra.IndZariski.indEtale`: an ind-Zariski algebra is ind-étale.
* `TauCeti.Algebra.IndZariski.baseChange`: stability under base change.
* `TauCeti.Algebra.IndZariski.of_isLocalization`: every localization is ind-Zariski.
* `TauCeti.Algebra.IndZariski.comp_of_isLocalIso`: an ind-Zariski algebra over a local
  isomorphism is ind-Zariski.
* `TauCeti.Algebra.IndZariski.pi_of_isLocalization`: a finite product of localizations of `R` is
  ind-Zariski over `R`.

## Implementation notes

As for `TauCeti.Algebra.IndEtale`, the base ring, the algebra and the indexing category live in a
single universe `u`.

## References

* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  Section 2.2
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

/-- A local isomorphism of commutative rings is étale: étaleness is local on the target and
principal localizations are étale. -/
theorem Algebra.IsLocalIso.etale (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsLocalIso R S] : Algebra.Etale R S := by
  rw [← RingHom.etale_algebraMap]
  refine RingHom.Etale.ofLocalizationSpanTarget _ _
    (Algebra.IsLocalIso.span_isStandardOpenImmersion_eq_top R S) fun ⟨g, hg⟩ ↦ ?_
  rw [← IsScalarTower.algebraMap_eq]
  refine RingHom.etale_algebraMap.mpr ?_
  obtain ⟨r, _⟩ := (Algebra.isStandardOpenImmersion_iff _ _).mp hg
  exact Algebra.Etale.of_isLocalizationAway r

namespace TauCeti.Algebra

/-- An `R`-algebra `S` is *ind-Zariski* if it is the colimit, in the category of commutative
`R`-algebras, of a small filtered diagram of local isomorphisms `R → Rⱼ`. -/
class IndZariski (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : Prop where
  /-- `S` is a small filtered colimit of local isomorphisms in `CommAlgCat R`. -/
  ind_isLocalIso : ObjectProperty.ind.{u} (fun A : CommAlgCat.{u} R => Algebra.IsLocalIso R A)
    (CommAlgCat.of R S)

namespace IndZariski

variable {R S S' : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']

/-- The point of a colimit cocone of a small filtered diagram of local isomorphisms is
ind-Zariski, and so is every `R`-algebra isomorphic to it. -/
theorem of_isColimit {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommAlgCat.{u} R}
    (hD : ∀ j, Algebra.IsLocalIso R (D.obj j)) {c : Cocone D} (hc : IsColimit c)
    (e : c.pt ≃ₐ[R] S) : IndZariski R S :=
  ⟨ObjectProperty.prop_of_iso _ (CommAlgCat.isoMk e)
    ⟨J, inferInstance, inferInstance, ⟨D, _, hc⟩, hD⟩⟩

/-- A local isomorphism is ind-Zariski, as the colimit of the diagram consisting of itself. -/
instance of_isLocalIso [Algebra.IsLocalIso R S] : IndZariski R S :=
  ⟨ObjectProperty.le_ind _ _ ‹_›⟩

/-- Being ind-Zariski is invariant under isomorphism of algebras. -/
theorem of_equiv [IndZariski R S] (e : S ≃ₐ[R] S') : IndZariski R S' :=
  ⟨ObjectProperty.prop_of_iso _ (CommAlgCat.isoMk e) (ind_isLocalIso (R := R) (S := S))⟩

/-- An ind-Zariski algebra is ind-étale, since local isomorphisms are étale. In particular it is
flat, by `TauCeti.Algebra.IndEtale.flat`. -/
instance (priority := 100) indEtale [IndZariski R S] : IndEtale R S := by
  obtain ⟨J, _, _, pres, hD⟩ := ind_isLocalIso (R := R) (S := S)
  exact ⟨J, inferInstance, inferInstance, pres, fun j ↦
    have := hD j
    _root_.Algebra.IsLocalIso.etale R (pres.diag.obj j)⟩

/-- Ind-Zariski algebras are stable under arbitrary base change. -/
instance baseChange (T : Type u) [CommRing T] [Algebra R T] [IndZariski R S] :
    IndZariski T (T ⊗[R] S) := by
  obtain ⟨J, _, _, pres, hD⟩ := ind_isLocalIso (R := R) (S := S)
  let F := CommAlgCat.extendScalars R T
  -- By `extendScalars_obj`, `F.obj A` is definitionally `T ⊗[R] A` as a `T`-algebra.
  have h (j : J) : Algebra.IsLocalIso T (F.obj (pres.diag.obj j)) :=
    have := hD j
    inferInstanceAs (Algebra.IsLocalIso T (T ⊗[R] pres.diag.obj j))
  exact of_isColimit h (isColimitOfPreserves F pres.isColimit) AlgEquiv.refl

/-- Every localization is ind-Zariski, as the filtered colimit of the principal localizations at
finite products of denominators. -/
theorem of_isLocalization (M : Submonoid R) [IsLocalization M S] : IndZariski R S := by
  refine of_isColimit (D := M.localizationAwayDiagram) (c := M.localizationAwayCocone S)
    (fun s ↦ ?_) (M.localizationAwayCoconeIsColimit S)
    (CommAlgCat.algEquivOfIso (eqToIso (M.localizationAwayCocone_pt S)))
  rw [Submonoid.localizationAwayDiagram_obj]
  exact inferInstanceAs (Algebra.IsLocalIso R (Localization.Away (∏ x ∈ s, (x : R))))

/-- The canonical localization algebra is ind-Zariski over its base ring. -/
instance localization (M : Submonoid R) : IndZariski R (Localization M) :=
  of_isLocalization M

/-- An ind-Zariski algebra over a local isomorphism `R → S` is ind-Zariski over `R`: restriction
of scalars along `R → S` preserves filtered colimits, and local isomorphisms compose. -/
theorem comp_of_isLocalIso (T : Type u) [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra.IsLocalIso R S] [IndZariski S T] : IndZariski R T := by
  obtain ⟨J, _, _, pres, hD⟩ := ind_isLocalIso (R := S) (S := T)
  let F := CommAlgCat.restrictScalars.{u} (algebraMap R S)
  have := IsFiltered.isConnected J
  have h (j : J) : Algebra.IsLocalIso R (F.obj (pres.diag.obj j)) := by
    -- `F` does not change the underlying ring
    let : Algebra S (F.obj (pres.diag.obj j)) :=
      inferInstanceAs (Algebra S (pres.diag.obj j))
    have : Algebra.IsLocalIso S (F.obj (pres.diag.obj j)) := hD j
    have : IsScalarTower R S (F.obj (pres.diag.obj j)) := .of_algebraMap_eq fun _ ↦ rfl
    exact .trans R S _
  -- the point of the mapped cocone is `T`, with `R` acting through `S`
  exact of_isColimit h (isColimitOfPreserves F pres.isColimit)
    (AlgEquiv.ofCommutes (RingEquiv.refl T) fun r ↦
      (IsScalarTower.algebraMap_apply R S T r).symm)

/-- **Finite products of localizations are ind-Zariski.** If `B i` is the localization of `R` at
the submonoid `M i`, for `i` in a finite set, then `∏ B i` is an ind-Zariski `R`-algebra: it is a
localization of the finite product of copies of `R`. -/
theorem pi_of_isLocalization {ι : Type u} [Finite ι] (M : ι → Submonoid R) (B : ι → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] [∀ i, IsLocalization (M i) (B i)] :
    IndZariski R (∀ i, B i) := by
  have : Algebra.IsLocalIso R (ι → R) := .pi_of_finite R _
  have : IndZariski (ι → R) (∀ i, B i) := of_isLocalization (.pi .univ M)
  have : IsScalarTower R (ι → R) (∀ i, B i) := .of_algebraMap_eq fun _ ↦ rfl
  exact comp_of_isLocalIso (S := ι → R) _

end IndZariski

end TauCeti.Algebra
