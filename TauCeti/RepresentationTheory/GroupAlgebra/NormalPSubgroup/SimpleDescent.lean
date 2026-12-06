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
public import TauCeti.RepresentationTheory.Induction.Restriction

/-!
# Simple modules descend through a normal `p`-subgroup

Let `k` be a field of characteristic `p`, let `E` be a group and let `Q` be a finite normal
`p`-subgroup of `E`. A finite normal `p`-subgroup acts trivially on every simple `k[E]`-module
(`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`), so every simple `k[E]`-module
descends to a simple module over the quotient group algebra `k[E ⧸ Q]`, on the same carrier:
the descended representation is `Representation.ofQuotient` of the representation read off the
module, and inflating it back along the quotient map recovers the original module.

## Main results

* `IsPGroup.isTrivial_comp_subtype_of_isPGroup`: a finite normal `p`-subgroup of `E` acts
  trivially on a simple `k[E]`-module.
* `IsPGroup.isSimpleModule_asModule_ofQuotient`: given that trivial action, the descent of a
  simple `k[E]`-module to `E ⧸ Q` is simple as a `k[E ⧸ Q]`-module.
* `IsPGroup.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'`: a simple
  `k[E]`-module descends to a simple `k[E ⧸ Q]`-module on the same carrier, linearly
  equivalent over `k[E]` to the inflation of the descent.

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

/-- **A finite normal `p`-subgroup acts trivially on a simple module.** Let `Q` be a finite
normal `p`-subgroup of `E` and let `S` be a simple `k[E]`-module over a field `k` of
characteristic `p`. Then the restriction of the representation read off `S` to `Q` is
trivial. -/
theorem IsPGroup.isTrivial_comp_subtype_of_isPGroup (hQ : IsPGroup p Q) [Q.Normal] [Finite Q]
    (S : Type w) [AddCommGroup S] [Module k S] [Module k[E] S] [IsScalarTower k k[E] S]
    [IsSimpleModule k[E] S] :
    Representation.IsTrivial
      ((Representation.ofModule' (k := k) (G := E) S).comp Q.subtype) := by
  have hρ : (Representation.ofModule' (k := k) (G := E) S).IsIrreducible :=
    (TauCeti.Representation.isIrreducible_ofModule'_iff S).mpr inferInstance
  have htriv : (Representation.ofModule' (k := k) (G := E) S).comp Q.subtype =
      Representation.trivial k Q S :=
    hρ.comp_eq_trivial_of_isPGroup p Q hQ
  exact ⟨fun q ↦ by
    rw [htriv]
    exact Representation.isTrivial_def _ q⟩

/-- **The descent of a simple module is simple.** Let `Q` be a normal subgroup of `E` acting
trivially on a simple `k[E]`-module `S`. Then the descent of `S` to the quotient group
`E ⧸ Q`, on the same carrier, is simple as a `k[E ⧸ Q]`-module. -/
theorem IsPGroup.isSimpleModule_asModule_ofQuotient [Q.Normal] (S : Type w)
    [AddCommGroup S] [Module k S] [Module k[E] S] [IsScalarTower k k[E] S]
    [IsSimpleModule k[E] S]
    [Representation.IsTrivial
      ((Representation.ofModule' (k := k) (G := E) S).comp Q.subtype)] :
    IsSimpleModule k[E ⧸ Q]
      ((Representation.ofModule' (k := k) (G := E) S).ofQuotient Q).asModule := by
  have hρ : (Representation.ofModule' (k := k) (G := E) S).IsIrreducible :=
    (TauCeti.Representation.isIrreducible_ofModule'_iff S).mpr inferInstance
  exact (Representation.irreducible_iff_isSimpleModule_asModule _).mp
    ((Representation.isIrreducible_ofQuotient_iff _ Q).mpr hρ)

/-- **A simple module descends through a normal `p`-subgroup.** Let `Q` be a finite normal
`p`-subgroup of `E` and let `S` be a simple `k[E]`-module over a field `k` of characteristic
`p`. Then `S`, on the same carrier, carries a representation of the quotient group `E ⧸ Q`
which is simple as a `k[E ⧸ Q]`-module, and `S` is linearly equivalent over `k[E]` to the
inflation of that representation along the quotient map. No finiteness hypothesis on `E` or
on `S` is needed: only `Q` is finite, as in the trivial-action input. -/
theorem IsPGroup.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'
    (hQ : IsPGroup p Q) [Q.Normal] [Finite Q] (S : Type w) [AddCommGroup S] [Module k S]
    [Module k[E] S] [IsScalarTower k k[E] S] [IsSimpleModule k[E] S] :
    ∃ σ : Representation k (E ⧸ Q) S, IsSimpleModule k[E ⧸ Q] σ.asModule ∧
      Nonempty (S ≃ₗ[k[E]] Representation.asModule (σ.comp (QuotientGroup.mk' Q))) := by
  have := IsPGroup.isTrivial_comp_subtype_of_isPGroup (k := k) (E := E) (p := p) (Q := Q)
    hQ S
  refine ⟨(Representation.ofModule' (k := k) (G := E) S).ofQuotient Q,
    IsPGroup.isSimpleModule_asModule_ofQuotient (k := k) (E := E) (Q := Q) S, ⟨?_⟩⟩
  rw [Representation.ofQuotient_comp_mk']
  exact (TauCeti.Representation.ofModule'AsModuleEquiv S).symm

end Descent
