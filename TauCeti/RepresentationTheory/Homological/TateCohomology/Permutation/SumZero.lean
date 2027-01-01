/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.SumZero
public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RepresentationTheory.NormInvariants

/-!
# Representatives with restricted support of sum-zero Tate classes

Let a finite group `G` act on a set `S` and on a `k`-module `Y`, and let `D` be a subset of `S`
which meets every orbit, such that every element of `G` fixes a point of `D`. Then every class in
the Tate cohomology group of degree `-1` of the sum-zero subrepresentation of `S →₀ Y` has a
representative supported on `D`.

## Main results

* `Representation.exists_support_subset_HNegOneπ_eq`: representatives supported on `D` of the Tate
  classes of degree `-1`.

## References

* T. Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
  representations*, Invent. Math. 213 (2018), 271–369, arXiv:1501.01667v4, Lemma 3.3.2.
-/

public section

open Finsupp TauCeti.TateCohomology

namespace Representation

variable {k G S Y : Type u} [CommRing k] [Group G] [Fintype G] [MulAction G S] [AddCommGroup Y]
  [Module k Y] (ρ : Representation k G Y)

/-- Let `G` be finite, let `D` meet every orbit of `S`, and let every element of `G` fix a point of
`D`. Then every Tate cohomology class of degree `-1` of the sum-zero subrepresentation of `S →₀ Y`
is the class of a norm-zero element supported on `D`. -/
theorem exists_support_subset_HNegOneπ_eq {D : Set S}
    (hD : ∀ w : S, ∃ g : G, ∃ d ∈ D, g • d = w) (hfix : ∀ g : G, ∃ v ∈ D, g • v = v)
    (c : tateCohomology (Rep.of (sumZeroSubrepresentation S ρ).toRepresentation) (-1)) :
    ∃ y : LinearMap.ker (Rep.of (sumZeroSubrepresentation S ρ).toRepresentation).ρ.norm,
      ((y.val.val : S →₀ Y).support : Set S) ⊆ D ∧ HNegOneπ _ y = c := by
  induction c using HNegOne_induction_on with
  | h x =>
    obtain ⟨y, hy, hxy⟩ :=
      exists_support_subset_sub_mem_coinvariantsKer ρ hD hfix x.val
    have hn := Coinvariants.ker_le_ker_norm _ hxy
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hn
    refine ⟨⟨y, hn.symm.trans x.property⟩, hy, (HNegOneπ_eq_iff _ _).2 ?_⟩
    rw [Submodule.mem_submoduleOf, Submodule.coe_sub, ← neg_sub]
    exact neg_mem hxy

end Representation
