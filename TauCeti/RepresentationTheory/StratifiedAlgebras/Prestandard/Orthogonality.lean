/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Orthogonality
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Chains
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Adapted

/-!
# Orthogonality of standards and proper costandards

For a prestandard stratification, standards and proper costandards formed with
injective envelopes are orthogonal in every positive degree. At a fixed target `j`,
the marks can be arbitrary if the simples outside its strict lower set embed
essentially in their ambient modules and the ambient modules are injective at
`j` and outside its weak lower set.

## References

* I. Ágoston, D. Happel, E. Lukács and L. Unger, *Standardly Stratified
  Algebras and Tilting*, [preprint](https://agostoni.web.elte.hu/papers/tilting.pdf),
  Lemma 1.2, for the totally ordered case.
* A. Frisk, *Dlab's theorem and tilting modules for stratified algebras*,
  J. Algebra 314 (2007), 507–537, §4.1, Theorem 2, for preorders over an
  algebraically closed field.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I]
  {D : LabelledCovers.{u, v} R I} [HasExt.{t} (ModuleCat.{v} R)]
  {i j : I}

namespace IsPrestandardlyStratified

variable {E : I → ModuleCat.{v} R} {ι : ∀ k, D.L k ⟶ E k}

/-- For a prestandard stratification, standards are orthogonal in every positive degree
to the proper costandard at `j` for arbitrary marks. For each `k` with `¬ k < j`, the simple
`D.L k` must embed essentially in `E k`. Only `E j` and the modules `E k` with `¬ k ≤ j`
need to be injective. -/
theorem ext_standardQuotient_properCostandard_eq_zero_of_forall_not_le_imp_injective
    [Injective (E j)] (h : IsPrestandardlyStratified D)
    (hu : ∀ k, ¬ k < j → ∃ t : D.L k ⟶ E k, IsEssentialMono t)
    (hE : ∀ k, ¬ k ≤ j → Injective (E k))
    {n : ℕ} (x : Ext.{t} (standardQuotient D.P i) (properCostandard ι j) (n + 1)) :
    x = 0 :=
  h.ext_eq_zero_of_isUpperSet isUpperSet_univ
    (fun _ _ ↦ h.isAdapted.ext_standardQuotient_properCostandard_eq_zero hu hE) (Set.mem_univ i) x

/-- For a family of injective envelopes, standards and proper costandards are
orthogonal in every positive degree. -/
theorem ext_standardQuotient_properCostandard_eq_zero [∀ k, Injective (E k)]
    (h : IsPrestandardlyStratified D) (hι : ∀ k, IsEssentialMono (ι k)) {n : ℕ}
    (x : Ext.{t} (standardQuotient D.P i) (properCostandard ι j) (n + 1)) :
    x = 0 :=
  h.ext_standardQuotient_properCostandard_eq_zero_of_forall_not_le_imp_injective
    (fun k _ ↦ ⟨ι k, hι k⟩) (fun _ _ ↦ inferInstance) x

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras
