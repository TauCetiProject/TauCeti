/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Essential
import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Orthogonality
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Adapted
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom

/-!
# Comparing prestandard stratifications on fixed strata

Each mark `ι i` must exhibit `E i` as an injective envelope of `D.L i`.
The preorder on strata `Λ` bounds
the projected essential relation when
`ρ : I → Λ` is monotone for the competing prestandardly stratified preorder
on the labels `I` and the labelled proper costandards agree up to isomorphism.
Filter each original standard by quotients of competing standards, then
test support by maps to the competing proper costandards. The analogous comparison
using labelled standards assumes adaptedness and allows the essential embeddings
in the ambient injectives to be chosen independently of the marks. See
`AdaptedOrder.StratumMinimality`.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Proposition 2.9, for minimality via standard and costandard supports for
  adapted partial orders. Here we project to strata and use proper costandards.
* A. Frisk, *Dlab's theorem and tilting modules for stratified algebras*,
  J. Algebra 314 (2007), 507–537, §2 and Lemma 4(v), for the preorder setting
  and off-diagonal Hom vanishing.
* V. Mazorchuk and E. Persson Westin,
  *Essential orders on stratified algebras with duality and S-subcategories in 𝒪*,
  [preprint](https://arxiv.org/abs/2011.11492), J. Pure Appl. Algebra 226 (2022),
  §2.2, for the two support conditions.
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
monotone for the competing prestandardly stratified preorder `s` on `I` and
the proper costandards for `r` and `s` are isomorphic at each label. Each mark
`ι i : D.L i ⟶ E i` must itself be an injective-envelope inclusion. -/
theorem IsPrestandardlyStratified.stratumEssentialLE_le_of_iso_properCostandard
    (hs : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i))
    (hρ : Monotone ρ) (r : Preorder I)
    (e : ∀ i, Nonempty ((letI := r.toLT; properCostandard ι i) ≅
      (letI := s.toLT; properCostandard ι i))) :
    letI := r; stratumEssentialLE D ι ρ ≤ (· ≤ ·) := by
  let := s
  obtain ⟨hΔ, hC⟩ := (stratumEssentialLE_le_iff D (inferInstance : Preorder Λ)).mp
    (stratumEssentialLE_le D (ι := ι) hρ (fun i ↦ ⟨ι i, (hι i).mono⟩))
  let := r
  apply (stratumEssentialLE_le_iff D (inferInstance : Preorder Λ)).mpr
  refine ⟨fun j ↦ ?_, fun j ↦ (D.supportedOn _).prop_of_iso (e j).some.symm (hC j)⟩
  -- The original quotient inherits a flag by quotients of competing standards.
  let π := standardQuotientπ D.P j
  have : Epi π := inferInstanceAs (Epi (standardQuotientπ D.P j))
  let := s
  refine hs.isAdapted.supportedOn_of_hom_properCostandard_eq_zero
    (fun i _ _ ↦ (hι i).mono) (fun _ _ _ ↦ inferInstance) (fun _ _ _ k _ ↦ ⟨ι k, hι k⟩)
    (fun _ _ _ _ _ ↦ inferInstance) ?_ (hs.hasFiniteFlag_P j) π ?_
  · intro k _ hk
    refine (D.supportedOn_le_supportedOn_iff _ _).mpr ?_ _ (hΔ k)
    exact fun i hi ↦ le_trans hi hk
  · intro i _ hi f
    let := r
    exact zero_of_comp_mono (e i).some.inv
      (hom_standardQuotient_properCostandard_eq_zero (fun _ ↦ ⟨ι j, (hι j).mono⟩)
        (fun _ ↦ inferInstance) (fun _ ↦ ⟨ι i, hι i⟩)
        (fun h : j = i ↦ hi (h ▸ le_rfl)) _)

end TauCeti.StratifiedAlgebras
