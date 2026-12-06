/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.NormalPSubgroup.SimpleDescent
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.RepresentationTheory.AsModule

/-!
# The Grothendieck-group class of a simple module descending through a normal `p`-subgroup

Let `k` be a field of characteristic `p`, let `E` be a group and let `Q` be a finite normal
`p`-subgroup of `E`. Every simple `k[E]`-module descends to a simple module over the quotient
group algebra `k[E ⧸ Q]`, on the same carrier
(`IsPGroup.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'`), and inflating
the descent back along the quotient map recovers the original module. In particular the class
of a simple module in the exact Grothendieck group `G₀(k[E])` is the class of its own
inflation from the quotient.

## Main results

* `TauCeti.exists_isSimpleModule_and_exactK0_eq_comp_mk'_of_isPGroup`: the `G₀(k[E])`-class
  of a simple `k[E]`-module finite over `k` is the class of the inflation of its descent to
  `E ⧸ Q`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  §9.3.
* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §14.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

universe u

section ExactK0

variable {k : Type u} [Field k] {E : Type u} [Group E] {p : ℕ} [Fact p.Prime]
  [CharP k p] {Q : Subgroup E}

/-- **The class of a simple module is the class of its inflation from the quotient by a normal
`p`-subgroup.** Let `Q` be a finite normal `p`-subgroup of `E` and let `S` be
a simple `k[E]`-module over a field `k` of characteristic `p`, finite over `k`. Then `S`
descends to a simple `k[E ⧸ Q]`-module on the same carrier, and the class of `S` in
`G₀(k[E])` is the class of the inflation of that descent: the two modules are linearly
equivalent over `k[E]`, by
`IsPGroup.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'`. -/
theorem exists_isSimpleModule_and_exactK0_eq_comp_mk'_of_isPGroup (hQ : IsPGroup p Q)
    [Q.Normal] [Finite Q]
    (S : Type u) [AddCommGroup S] [Module k S] [Module k[E] S] [IsScalarTower k k[E] S]
    [IsSimpleModule k[E] S] [Module.Finite k S] :
    ∃ σ : Representation k (E ⧸ Q) S, IsSimpleModule k[E ⧸ Q] σ.asModule ∧
      (ExactK0.of (FGModuleCat.of k[E] S) : ExactK0 (finiteModulesExactStructure k[E])) =
        ExactK0.of (FGModuleCat.of k[E]
          (Representation.asModule (σ.comp (QuotientGroup.mk' Q)))) := by
  obtain ⟨σ, hσ, ⟨e⟩⟩ :=
    hQ.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'
      (k := k) (E := E) (p := p) (Q := Q) S
  exact ⟨σ, hσ, ExactK0.of_congr e.toFGModuleCatIso⟩

end ExactK0

end TauCeti
