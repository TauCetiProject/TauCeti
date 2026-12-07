/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.NormalPSubgroup.SimpleDescent
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic

/-!
# The Grothendieck-group class of a simple module descending through a normal `p`-subgroup

Let `k` be a field of characteristic `p`, let `E` be a group and let `Q` be a finite normal
`p`-subgroup of `E`. Every simple `k[E]`-module descends to a simple module over the quotient
group algebra `k[E ⧸ Q]`, on the same carrier
(`IsPGroup.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'`), and inflating
the descent back along the quotient map recovers the original module. In particular, for a
simple module finite over `k[E]`, the class of the module in the exact Grothendieck group
`G₀(k[E])` is the class of its own inflation from the quotient.

## Main results

* `IsPGroup.exists_isSimpleModule_and_exactK0_eq_comp_mk'`: the `G₀(k[E])`-class
  of a simple `k[E]`-module is the class of the inflation of its descent to
  `E ⧸ Q`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  §9.3.
* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §14.
-/

public section

open scoped MonoidAlgebra

universe u

section ExactK0

variable {k : Type u} [Field k] {E : Type u} [Group E] {p : ℕ} [Fact p.Prime]
  [CharP k p] {Q : Subgroup E}

/-- **The class of a simple module is the class of its inflation from the quotient by a normal
`p`-subgroup.** Let `Q` be a finite normal `p`-subgroup of `E` and let `S` be
a simple `k[E]`-module over a field `k` of characteristic `p`. Then the theorem supplies a simple
`k[E ⧸ Q]`-module `σ` on the same carrier whose inflation along the quotient map is
finitely generated over `k[E]`, and the class of `S` in `G₀(k[E])` is the class of that
inflation. The linear equivalence over `k[E]` between `S` and the inflation is not part of
this conclusion: it is the conclusion of the module-level descent theorem
`IsPGroup.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'`, and is used in
the proof here to transport finiteness to the inflation. No finiteness hypothesis on `S`
over `k` is needed. -/
theorem IsPGroup.exists_isSimpleModule_and_exactK0_eq_comp_mk' (hQ : IsPGroup p Q)
    [Q.Normal] [Finite Q]
    (S : Type u) [AddCommGroup S] [Module k S] [Module k[E] S] [IsScalarTower k k[E] S]
    [IsSimpleModule k[E] S] :
    ∃ σ : Representation k (E ⧸ Q) S, IsSimpleModule k[E ⧸ Q] σ.asModule ∧
      ∃ _ : Module.Finite k[E]
          (Representation.asModule (σ.comp (QuotientGroup.mk' Q))),
        (TauCeti.ExactK0.of (FGModuleCat.of k[E] S) :
          TauCeti.ExactK0 (TauCeti.finiteModulesExactStructure k[E])) =
          TauCeti.ExactK0.of (FGModuleCat.of k[E]
            (Representation.asModule (σ.comp (QuotientGroup.mk' Q)))) := by
  obtain ⟨σ, hσ, ⟨e⟩⟩ :=
    hQ.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'
      (k := k) (E := E) (p := p) (Q := Q) S
  have : Module.Finite k[E]
      (Representation.asModule (σ.comp (QuotientGroup.mk' Q))) :=
    Module.Finite.equiv e
  exact ⟨σ, hσ, inferInstance, TauCeti.ExactK0.of_congr e.toFGModuleCatIso⟩

end ExactK0
