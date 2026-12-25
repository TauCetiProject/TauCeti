/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.Fiber

/-!
# Detecting formal unramifiedness on fibres

An algebra with finitely generated Kähler differentials (for instance, one essentially of finite
type) is formally unramified if its fibres `κ(p) ⊗[R] S` over all primes `p` are formally
unramified. This criterion passes from fibre computations to relative unramifiedness without
requiring flatness or finite presentation.

The proof uses finite generation of Kähler differentials, their base-change equivalence
`KaehlerDifferential.tensorKaehlerEquivBase`, and the residue-field description of module support
`Module.mem_support_iff_nontrivial_residueField_tensorProduct`.

`Algebra.IsUnramifiedIn.formallyUnramified_fiber` gives the converse comparison at one prime:
unramifiedness at every prime over `p` implies formal unramifiedness of the fibre over `p`,
without a finiteness assumption. For an algebra of finite type the fibre is then étale over the
residue field (`Algebra.IsUnramifiedIn.etale_fiber`).

## References

* The Stacks Project, Tag 02G8 (the fibre criterion for unramified morphisms).
-/

public section

open scoped TensorProduct

namespace Algebra

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- If an algebra is unramified at every prime over `p`, its fibre over `p` is formally
unramified. No finiteness hypothesis is needed. -/
theorem IsUnramifiedIn.formallyUnramified_fiber {p : Ideal R} [p.IsPrime]
    (h : IsUnramifiedIn S p) : FormallyUnramified p.ResidueField (p.Fiber S) := by
  -- Use the right-factor algebra structure so that contraction to `S` and its lies-over
  -- instances apply; its algebra map is `includeRight`, as identified explicitly below.
  let : Algebra S (p.Fiber S) := TensorProduct.rightAlgebra
  apply formallyUnramified_iff_forall.mpr
  intro q
  let Q := q.asIdeal.under S
  have : Q.IsPrime := inferInstance
  have : Q.LiesOver p := inferInstance
  have : IsUnramifiedAt R Q := h Q inferInstance inferInstance
  apply IsUnramifiedAt.residueField p Q q.asIdeal
  dsimp only [Q]
  rw [Ideal.under_def, TensorProduct.algebraMap_eq_includeRight]

/-- If an algebra of finite type is unramified at every prime over `p`, its fibre over `p` is
étale. -/
theorem IsUnramifiedIn.etale_fiber [FiniteType R S] {p : Ideal R} [p.IsPrime]
    (h : IsUnramifiedIn S p) : Etale p.ResidueField (p.Fiber S) := by
  have := h.formallyUnramified_fiber
  have := (FinitePresentation.of_finiteType (R := p.ResidueField) (A := p.Fiber S)).1
    inferInstance
  exact Etale.of_formallyUnramified_of_flat

/-- An algebra with finitely generated Kähler differentials (for instance, one essentially of
finite type) is formally unramified if its fibre over every prime is formally unramified. No
flatness assumption is required. -/
theorem FormallyUnramified.of_formallyUnramified_fiber [Module.Finite S Ω[S⁄R]]
    (h : ∀ (p : Ideal R) [p.IsPrime], FormallyUnramified p.ResidueField (p.Fiber S)) :
    FormallyUnramified R S := by
  constructor
  apply (Module.support_eq_empty_iff (R := S) (M := Ω[S⁄R])).mp
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q
  let p := q.asIdeal.under R
  let : Algebra S (p.Fiber S) := TensorProduct.rightAlgebra
  -- The fibre over `p` has no Kähler differentials, so neither has `κ(p) ⊗[R] Ω[S⁄R]`.
  have : Subsingleton (p.ResidueField ⊗[R] Ω[S⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivBase R p.ResidueField S (p.Fiber S)).subsingleton
  -- Hence neither has its base change `κ(q) ⊗[R] Ω[S⁄R]` along `κ(p) → κ(q)`.
  let : Algebra p.ResidueField q.asIdeal.ResidueField :=
    (Ideal.ResidueField.mapₐ p q.asIdeal (Algebra.ofId R S) rfl).toAlgebra
  have : IsScalarTower R p.ResidueField q.asIdeal.ResidueField := .of_algHom _
  have : Subsingleton (q.asIdeal.ResidueField ⊗[R] Ω[S⁄R]) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R p.ResidueField q.asIdeal.ResidueField
      q.asIdeal.ResidueField Ω[S⁄R]).symm.subsingleton
  have : Subsingleton (q.asIdeal.ResidueField ⊗[S] Ω[S⁄R]) :=
    (_root_.TensorProduct.mapOfCompatibleSMul_surjective S R q.asIdeal.ResidueField
      q.asIdeal.ResidueField Ω[S⁄R]).subsingleton
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  exact not_nontrivial_iff_subsingleton.mpr this

end Algebra
