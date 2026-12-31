/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.SingletonStrata
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.StratumMinimality
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Adapted
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom

/-!
# Comparing prestandard stratifications on fixed strata

Agreement of the labelled proper costandards suffices for the competing
prestandard stratification to bound the original essential relation.
Filter each original standard by quotients of competing standards, then
test support by maps to the competing proper costandards. The comparison
using labelled standards only requires adaptedness and is proved in
`AdaptedOrder.StratumMinimality`.

For singleton strata, apply the comparison of maps out of standard flags
to the projective covers to recover the ordinary essential relation.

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
* T. Conde and J. Külshammer, *Exact Borel subalgebras, idempotent quotients
  and idempotent subalgebras*, [Definition 2.5](https://doi.org/10.1007/s00209-026-04005-8),
  for the essential order on individual labels.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w w'

variable {I : Type w} {Λ : Type w'}
variable {R : Type u} [Ring R] {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]
variable [PartialOrder I] in
/-- For singleton strata, standard stratification suffices for agreement with
the essential order defined using ordinary costandards. -/
theorem IsStandardlyStratified.stratumEssentialLE_id (h : IsStandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) : stratumEssentialLE D ι id = essentialLE D E :=
  stratumEssentialLE_id_of_same_support fun i ↦
    h.isAdapted.exists_hom_properCostandard_ne_zero_iff hι (h.hasFiniteFlag_P i)

variable [s : Preorder I] [Preorder Λ] {ρ : I → Λ}

/-- If the labelled proper costandards agree, the competing prestandard
stratification bounds the essential relation of `r` without length assumptions. -/
theorem IsPrestandardlyStratified.stratumEssentialLE_le_of_iso_properCostandard
    (hs : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i))
    (hρ : Monotone ρ) (r : Preorder I)
    (e : ∀ i, Nonempty ((letI := r.toLT; properCostandard ι i) ≅
      (letI := s.toLT; properCostandard ι i))) :
    letI := r; stratumEssentialLE D ι ρ ≤ (· ≤ ·) := by
  let := s
  obtain ⟨hΔ, hC⟩ := (stratumEssentialLE_le_iff (inferInstance : Preorder Λ)).mp
    (stratumEssentialLE_le hρ (fun i ↦ (hι i).mono))
  let := r
  apply (stratumEssentialLE_le_iff (inferInstance : Preorder Λ)).mpr
  refine ⟨fun j ↦ ?_, fun j ↦ (D.supportedOn _).prop_of_iso (e j).some.symm (hC j)⟩
  -- The original quotient inherits a flag by quotients of competing standards.
  let π := standardQuotientπ D.P j
  have : Epi π := inferInstanceAs (Epi (standardQuotientπ D.P j))
  let := s
  refine hs.isAdapted.supportedOn_of_hom_properCostandard_eq_zero hι ?_
    (hs.hasFiniteFlag_P j) π ?_
  · intro k _ hk
    refine (D.supportedOn_le_supportedOn_iff _ _).mpr ?_ _ (hΔ k)
    exact fun i hi ↦ le_trans hi hk
  · intro i hi f
    let := r
    exact zero_of_comp_mono (e i).some.inv
      (hom_standardQuotient_properCostandard_eq_zero hι
        (fun h : j = i ↦ hi (h ▸ le_rfl)) _)

end TauCeti.StratifiedAlgebras
