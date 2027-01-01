/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.CommonFactor
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Essential
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom

/-!
# Comparing adapted preorders on fixed strata

Let each ambient module be an injective envelope of its labelled simple.
The marks may be arbitrary. The preorder on strata `Λ` bounds the projected
essential relation when
`ρ : I → Λ` is monotone for the competing adapted preorder
on the labels `I` and the labelled standards agree up to isomorphism.
A maximal label in the support of a proper costandard
for the original preorder supplies a nonzero map from the competing standard.
Off-diagonal vanishing determines that label. Only the set of simple labels
needs to be finite.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Proposition 2.9, for minimality via standard and costandard supports for
  adapted partial orders. Here we project to strata and use proper costandards.
* A. Frisk, *Dlab's theorem and tilting modules for stratified algebras*,
  J. Algebra 314 (2007), 507–537, §2 and Lemma 4(v), for the preorder setting
  and off-diagonal Hom vanishing.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w w'

variable {I : Type w} {Λ : Type w'}
variable {R : Type u} [Ring R] {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]
variable [s : Preorder I] [Preorder Λ] {ρ : I → Λ}

/-- The preorder on `Λ` bounds the projected essential relation of `r` if `ρ` is
monotone for the competing adapted preorder `s` on `I` and
the standards for `r` and `s` are isomorphic at each label. Each ambient module
is an injective envelope of its simple, independently of the marks. -/
theorem IsAdapted.stratumEssentialLE_le_of_iso_standardQuotient
    (hs : IsAdapted D) (ht : ∀ i, ∃ t : D.L i ⟶ E i, IsEssentialMono t)
    (hρ : Monotone ρ) (r : Preorder I)
    (e : ∀ i, Nonempty ((letI := r.toLE; standardQuotient D.P i) ≅
      (letI := s.toLE; standardQuotient D.P i))) :
    letI := r; stratumEssentialLE D ι ρ ≤ (· ≤ ·) := by
  let := s
  have hΔ := ((stratumEssentialLE_le_iff D (inferInstance : Preorder Λ)).mp
    (stratumEssentialLE_le D (ι := ι) hρ (fun i ↦ (ht i).imp fun _ h ↦ h.mono))).1
  let := r
  apply (stratumEssentialLE_le_iff D (inferInstance : Preorder Λ)).mpr
  refine ⟨fun j ↦ (D.supportedOn _).prop_of_iso (e j).some.symm (hΔ j), fun j ↦ ?_⟩
  let M := properCostandard ι j
  let := s
  refine (D.supportedOn_iff _ _).mpr fun i hi f ↦ ?_
  by_contra hf
  have : Finite I := D.finite
  obtain ⟨k, hik, hk⟩ :=
    Finite.exists_le_maximal (p := fun l ↦ ∃ g : D.P l ⟶ M, g ≠ 0) ⟨f, hf⟩
  obtain ⟨g, hg⟩ := hk.prop
  -- At a maximal label, the projective map factors through the competing standard.
  obtain ⟨u, hu, -⟩ := (existsUnique_standardQuotientπ_comp_eq_iff_supportedOn_range D k g).mpr
    (hs.supportedOn_of_maximal g (fun _ ↦ hk.not_gt))
  have hkj : k ≠ j := fun h ↦ hi (h ▸ hρ hik)
  let := r
  have hu0 : u = 0 := zero_of_epi_comp (e k).some.hom
    (hom_standardQuotient_properCostandard_eq_zero
      (fun _ ↦ (ht k).imp fun _ h ↦ h.mono) (fun _ ↦ inferInstance) (fun _ ↦ ht j) hkj _)
  exact hg (by rw [← hu, hu0, comp_zero])

end TauCeti.StratifiedAlgebras
