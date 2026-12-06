/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PGroupInvariants
public import TauCeti.RepresentationTheory.OfModule
public import TauCeti.RepresentationTheory.Quotient
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup

/-!
# Simple modules descend through a normal `p`-subgroup

Let `k` be a field of characteristic `p`, let `E` be a group and let `Q` be a finite normal
`p`-subgroup of `E`. A finite normal `p`-subgroup acts trivially on every simple `k[E]`-module
(`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`), so every simple `k[E]`-module
descends to a simple module over the quotient group algebra `k[E ⧸ Q]`, on the same carrier:
the descended representation is `Representation.ofQuotient` of the representation read off the
module, and inflating it back along the quotient map recovers the original module. In
particular the class of a simple module in the exact Grothendieck group `G₀(k[E])` is the class
of its own inflation from the quotient.

## Main results

* `IsPGroup.exists_ofQuotient_isSimpleModule_and_nonempty_linearEquiv`: a simple `k[E]`-module
  descends to a simple `k[E ⧸ Q]`-module on the same carrier, linearly equivalent over `k[E]`
  to the inflation of the descent.
* `TauCeti.eq_exactK0_of_inflation_of_isPGroup`: the `G₀(k[E])`-class of a finitely generated
  simple `k[E]`-module is the class of the inflation of its descent to `E ⧸ Q`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  §9.3.
* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §14.
-/

public section

open scoped MonoidAlgebra

universe u v w

section Descent

variable {k : Type u} [Field k] {E : Type v} [Group E] {p : ℕ} [Fact p.Prime] [CharP k p]
  {Q : Subgroup E}

/-- **A simple module descends through a normal `p`-subgroup.** Let `Q` be a finite normal
`p`-subgroup of `E` and let `S` be a simple `k[E]`-module over a field `k` of characteristic
`p`. Then `S`, on the same carrier, carries a representation of the quotient group `E ⧸ Q`
which is simple as a `k[E ⧸ Q]`-module, and `S` is linearly equivalent over `k[E]` to the
inflation of that representation along the quotient map. No finiteness hypothesis on `E` or
on `S` is needed: only `Q` is finite, as in the trivial-action input. -/
theorem IsPGroup.exists_ofQuotient_isSimpleModule_and_nonempty_linearEquiv (hQ : IsPGroup p Q)
    [Q.Normal] [Finite Q] (S : Type w) [AddCommGroup S] [Module k S] [Module k[E] S]
    [IsScalarTower k k[E] S] [IsSimpleModule k[E] S] :
    ∃ σ : Representation k (E ⧸ Q) S, IsSimpleModule k[E ⧸ Q] σ.asModule ∧
      Nonempty (S ≃ₗ[k[E]] Representation.asModule (σ.comp (QuotientGroup.mk' Q))) := by
  have hρ : (Representation.ofModule' (k := k) (G := E) S).IsIrreducible :=
    (TauCeti.Representation.isIrreducible_ofModule'_iff S).mpr inferInstance
  have htriv : (Representation.ofModule' (k := k) (G := E) S).comp Q.subtype =
      Representation.trivial k Q S :=
    hρ.comp_eq_trivial_of_isPGroup p Q hQ
  let : Representation.IsTrivial
      ((Representation.ofModule' (k := k) (G := E) S).comp Q.subtype) :=
    ⟨fun q ↦ by
      rw [htriv]
      exact Representation.isTrivial_def _ q⟩
  refine ⟨(Representation.ofModule' (k := k) (G := E) S).ofQuotient Q, ?_, ⟨?_⟩⟩
  · have hσ : ((Representation.ofModule' (k := k) (G := E) S).ofQuotient Q).IsIrreducible := by
      rw [← MonoidHom.isIrreducible_comp_surjective_iff (QuotientGroup.mk' Q)
        (QuotientGroup.mk'_surjective Q)]
      rw [Representation.ofQuotient_comp_mk']
      exact hρ
    exact (Representation.irreducible_iff_isSimpleModule_asModule _).mp hσ
  · rw [Representation.ofQuotient_comp_mk']
    exact (TauCeti.Representation.ofModule'AsModuleEquiv S).symm

end Descent

section InflationFinite

variable {k : Type u} [Field k] {E : Type u} [Group E] [Finite E] {Q : Subgroup E} [Q.Normal]
  {S : Type u} [AddCommGroup S] [Module k S] [Module k[E] S] [IsScalarTower k k[E] S]

/-- The inflation along the quotient map of a representation of `E ⧸ Q` on a carrier that is
finitely generated as a `k[E]`-module is finitely generated for its inflated `k[E]`-module
structure: the carrier is finite over `k` because `k[E]` is finite over `k`, and a finite set
of `k`-generators of the carrier generates it over `k[E]` as well. -/
instance (σ : Representation k (E ⧸ Q) S) [Module.Finite k[E] S] :
    Module.Finite k[E] (Representation.asModule (σ.comp (QuotientGroup.mk' Q))) := by
  let : Module.Finite k S := Module.Finite.trans k[E] S
  exact Module.Finite.of_restrictScalars_finite k k[E] _

end InflationFinite

namespace TauCeti

section ExactK0

variable {k : Type u} [Field k] {E : Type u} [Group E] {p : ℕ} [Fact p.Prime]
  [CharP k p] {Q : Subgroup E}

/-- **The class of a simple module is the class of its inflation from the quotient by a normal
`p`-subgroup.** Let `Q` be a finite normal `p`-subgroup of the finite group `E` and let `S` be
a finitely generated simple `k[E]`-module over a field `k` of characteristic `p`. Then `S`
descends to a simple `k[E ⧸ Q]`-module on the same carrier, and the class of `S` in
`G₀(k[E])` is the class of the inflation of that descent: the two modules are linearly
equivalent over `k[E]`, by
`IsPGroup.exists_ofQuotient_isSimpleModule_and_nonempty_linearEquiv`. -/
theorem eq_exactK0_of_inflation_of_isPGroup (hQ : IsPGroup p Q) [Q.Normal] [Finite Q] [Finite E]
    (S : Type u) [AddCommGroup S] [Module k S] [Module k[E] S] [IsScalarTower k k[E] S]
    [IsSimpleModule k[E] S] [Module.Finite k[E] S] :
    ∃ σ : Representation k (E ⧸ Q) S, IsSimpleModule k[E ⧸ Q] σ.asModule ∧
      (ExactK0.of (FGModuleCat.of k[E] S) : ExactK0 (finiteModulesExactStructure k[E])) =
        ExactK0.of (FGModuleCat.of k[E]
          (Representation.asModule (σ.comp (QuotientGroup.mk' Q)))) := by
  obtain ⟨σ, hσ, ⟨e⟩⟩ := hQ.exists_ofQuotient_isSimpleModule_and_nonempty_linearEquiv
    (k := k) (E := E) (p := p) (Q := Q) S
  exact ⟨σ, hσ, ExactK0.of_congr e.toFGModuleCatIso⟩

end ExactK0

end TauCeti
