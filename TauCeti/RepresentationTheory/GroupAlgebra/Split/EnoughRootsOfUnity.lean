/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.RepresentationTheory.Irreducible.Absolute
public import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BaseChange.Radical
import TauCeti.RepresentationTheory.GroupAlgebra.Split.FiniteField
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RingTheory.Semisimple.Wedderburn.Split

/-!
# Fields of characteristic `p` with enough roots of unity split finite groups

Let `k` be a field of characteristic `p`, finite or infinite, containing a primitive `m`-th root
of unity `ζ`, and `G` a finite group in which the order of every `p`-regular element divides `m`
(for instance `m = e'`, the `p'`-part of the exponent of `G`). Then `k` is a splitting field for
`G`: every simple `k[G]`-module has endomorphism ring `k`, and every irreducible representation of
`G` over `k` is absolutely irreducible. The same holds for every subgroup of `G`.

The proof descends to the subfield `k₀ = 𝔽_p(ζ)` of `k`. It is finite, because `ζ` is algebraic
over the prime field, so the finite-field splitting theorem
(`TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`) makes `k₀[G] ⧸ rad k₀[G]` a
product of matrix algebras over `k₀`. As `k₀` is perfect, `k[G] ⧸ rad k[G]` is the scalar extension
of this quotient (`MonoidAlgebra.quotientJacobsonBaseChangeEquiv`), hence a product of matrix
algebras over `k`.

The root of unity is needed: `𝔽₂(T)` does not split the cyclic group of order `3`, although its
extension `𝔽₄(T)` does.

## Main results

* `TauCeti.nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_hasEnoughRootsOfUnity`:
  `k[G] ⧸ rad k[G]` is a product of matrix algebras over `k`.
* `TauCeti.finrank_moduleEnd_eq_one_of_hasEnoughRootsOfUnity`: every simple `k[G]`-module has a
  one-dimensional endomorphism ring, with
  `TauCeti.finrank_moduleEnd_eq_one_of_hasEnoughRootsOfUnity_of_injective` for subgroups.
* `TauCeti.scalarSchur_of_hasEnoughRootsOfUnity`: the same statement for simple objects of
  `FDRep k G`, in the form of the hypothesis of `TauCeti.finrank_end_eq_one_of_scalarSchur`.
* `Representation.IsIrreducible.isAbsolutelyIrreducible_of_hasEnoughRootsOfUnity`: every
  irreducible representation of `G` over `k` is absolutely irreducible.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Theorem 9.2.7, p. 144 (Brauer's splitting-field theorem), and Chapter 9, Exercises 4 and 8(a),
  pp. 165–166 (the radical under scalar extension).
-/

public section

open scoped MonoidAlgebra IntermediateField

namespace TauCeti

variable {k G : Type*} [Field k] [Group G] [Finite G] {m : ℕ} [NeZero m]

/-- **A field of characteristic `p` with enough roots of unity splits the group algebra.** Let `k`
be a field of characteristic `p` containing a primitive `m`-th root of unity, where the order of
every `p`-regular element of the finite group `G` divides `m`. Then the quotient of `k[G]` by its
Jacobson radical is a product of matrix algebras over `k`. -/
theorem nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_hasEnoughRootsOfUnity
    (p : ℕ) [Fact p.Prime] [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) :
    Nonempty (SplitWedderburnAlgebraPresentation k (k[G] ⧸ Ring.jacobson k[G])) := by
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  -- The finite subfield `k₀ = 𝔽_p(ζ)`.
  let k₀ := (ZMod p)⟮ζ⟯
  have : FiniteDimensional (ZMod p) k₀ :=
    IntermediateField.adjoin.finiteDimensional 
      (.of_pow (NeZero.pos m) (hζ.pow_eq_one ▸ isIntegral_one))
  have : Finite k₀ := Module.finite_of_finite (ZMod p)
  have : CharP k₀ p := charP_of_injective_algebraMap (algebraMap (ZMod p) k₀).injective p
  have hζ₀ : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen (ZMod p) ζ) m :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap k₀ k)
      (by simpa using hζ) (algebraMap k₀ k).injective
  have : HasEnoughRootsOfUnity k₀ m := ⟨⟨_, hζ₀⟩, rootsOfUnity.isCyclic k₀ m⟩
  obtain ⟨P⟩ :=
    nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_finite_of_hasEnoughRootsOfUnity
      (k := k₀) p hdvd
  let P' := P.baseChange k
  exact ⟨{ blockCount := P'.blockCount
           degree := P'.degree
           equiv := (MonoidAlgebra.quotientJacobsonBaseChangeEquiv (k := k₀)).trans P'.equiv }⟩

/-- **Fields of characteristic `p` with enough roots of unity are splitting fields.** Let `k` be a
field of characteristic `p` containing a primitive `m`-th root of unity, and `G` a finite group in
which the order of every `p`-regular element divides `m`. Then every simple `k[G]`-module has a
one-dimensional ring of `k[G]`-linear endomorphisms. -/
theorem finrank_moduleEnd_eq_one_of_hasEnoughRootsOfUnity (p : ℕ) [Fact p.Prime] [CharP k p]
    [HasEnoughRootsOfUnity k m] (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (M : Type*) [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]
    [IsSimpleModule k[G] M] : Module.finrank k (Module.End k[G] M) = 1 :=
  have ⟨P⟩ :=
    nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_hasEnoughRootsOfUnity
      (k := k) p hdvd
  P.finrank_end_eq_one M

omit [Finite G] in
/-- **Splitting passes to subgroups.** Let `k` be a field of characteristic `p` containing a
primitive `m`-th root of unity, where the order of every `p`-regular element of the group `G`
divides `m`. Then for every finite subgroup of `G`, in the form of a finite group `H` with an
injective homomorphism `φ : H →* G`, every simple `k[H]`-module has a one-dimensional endomorphism
ring. -/
theorem finrank_moduleEnd_eq_one_of_hasEnoughRootsOfUnity_of_injective (p : ℕ) [Fact p.Prime]
    [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) {H : Type*} [Group H] [Finite H]
    (φ : H →* G) (hφ : Function.Injective φ) (M : Type*) [AddCommGroup M] [Module k[H] M]
    [Module k M] [IsScalarTower k k[H] M] [IsSimpleModule k[H] M] :
    Module.finrank k (Module.End k[H] M) = 1 :=
  finrank_moduleEnd_eq_one_of_hasEnoughRootsOfUnity (m := m) p (fun h hh ↦ by
    have e : orderOf (φ h) = orderOf h := orderOf_injective φ hφ h
    exact e ▸ hdvd (φ h) (e ▸ hh)) M

open CategoryTheory in
/-- **Fields of characteristic `p` with enough roots of unity are splitting fields**, in the
scalar-Schur form: every simple finite-dimensional representation of `G` over `k` has a
one-dimensional endomorphism space. -/
theorem scalarSchur_of_hasEnoughRootsOfUnity (p : ℕ) [Fact p.Prime] [CharP k p]
    [HasEnoughRootsOfUnity k m] (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (V : FDRep k G) (_ : Simple V) : Module.finrank k (V ⟶ V) = 1 := by
  have : IsSimpleModule k[G] (Representation.asModule V.ρ) :=
    (Representation.irreducible_iff_isSimpleModule_asModule V.ρ).1
      ((FDRep.simple_iff_isIrreducible V).1 inferInstance)
  rw [FDRep.finrank_end_eq_finrank_moduleEnd]
  exact finrank_moduleEnd_eq_one_of_hasEnoughRootsOfUnity p hdvd _

end TauCeti

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [Finite G] {m : ℕ} [NeZero m] [AddCommGroup V]
  [Module k V]

/-- **Irreducible representations over a field with enough roots of unity are absolutely
irreducible.** Here `k` has characteristic `p` and contains a primitive `m`-th root of unity, and
the order of every `p`-regular element of the finite group `G` divides `m`. -/
theorem IsIrreducible.isAbsolutelyIrreducible_of_hasEnoughRootsOfUnity (p : ℕ) [Fact p.Prime]
    [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) {ρ : Representation k G V}
    (h : ρ.IsIrreducible) : ρ.IsAbsolutelyIrreducible := by
  have : IsSimpleModule k[G] ρ.asModule := (irreducible_iff_isSimpleModule_asModule ρ).mp h
  have : FiniteDimensional k V :=
    h.finiteDimensional_of_finite_range (Set.finite_range ρ)
  have hbij := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (TauCeti.finrank_moduleEnd_eq_one_of_hasEnoughRootsOfUnity (k := k) p hdvd ρ.asModule)
  exact h.isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective fun f ↦
    let ⟨c, hc⟩ := hbij.2 (IntertwiningMap.equivAlgEnd ρ f)
    ⟨c, (IntertwiningMap.equivAlgEnd ρ).injective (by rw [AlgEquiv.commutes, hc])⟩

end Representation
