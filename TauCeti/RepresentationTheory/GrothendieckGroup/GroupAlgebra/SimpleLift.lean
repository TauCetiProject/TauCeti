/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.NormalPSubgroup.SimpleDescent
public import TauCeti.RepresentationTheory.GroupAlgebra.SimpleLift
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Reduction
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Simple modules over a group with a finite normal `p`-subgroup of index prime to `p`

Let `O` be a complete discrete valuation ring, with residue field `k` of
characteristic `p`, and let `K` be a fraction field of `O`. Let `E` be a group and let `Q` be
a finite normal `p`-subgroup of `E` whose index is prime to `p`. The class in
`G₀(k[E])` of every simple `k[E]`-module is the reduction class of a
representation of `E` on a free `O`-module of finite rank whose generic
fibre is simple over `K[E]`.

This is the form of the lifting theorem for simple modules that the
decomposition map consumes: for an elementary group the Sylow `p`-subgroup
is normal, so the statement applies to every simple module over its group
algebra.

## Main results

* `IsPGroup.exists_reductionK0_eq_exactK0_of_isSimpleModule`: the
  `G₀(k[E])`-class of a simple `k[E]`-module is the reduction class of a
  representation of `E` on a free `O`-module of finite rank with simple
  generic fibre.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §16.1.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  §9.3.
-/

public section

open scoped MonoidAlgebra

universe u

/-- **A simple module over a group with a finite normal `p`-subgroup of index prime to `p`
lifts.** Let
`O` be a complete discrete valuation ring, with residue field `k` of
characteristic `p` and fraction field `K`, and let `Q` be a finite normal `p`-subgroup of a group
`E` with index prime to `p`. Then every simple `k[E]`-module `S` has the class in `G₀(k[E])` of
the reduction of a representation `ρ` of `E` on a free `O`-module `W` of finite rank whose generic
fibre `K ⊗_O W` is a simple `K[E]`-module. -/
theorem IsPGroup.exists_reductionK0_eq_exactK0_of_isSimpleModule
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K]
    {E : Type u} [Group E] {Q : Subgroup E}
    (hQ : IsPGroup p Q) [Q.Normal] [Finite Q]
    (hquot : ¬ p ∣ Nat.card (E ⧸ Q))
    (S : Type u) [AddCommGroup S] [Module (IsLocalRing.ResidueField O) S]
    [Module (IsLocalRing.ResidueField O)[E] S]
    [IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[E] S]
    [IsSimpleModule (IsLocalRing.ResidueField O)[E] S] :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module O W) (ρ : Representation O E W),
      Module.Free O W ∧ ∃ _ : Module.Finite O W,
      IsSimpleModule K[E]
        (Representation.baseChange K ρ).asModule ∧
      TauCeti.reductionK0 (IsLocalRing.ResidueField O) ρ =
        TauCeti.ExactK0.of (FGModuleCat.of (IsLocalRing.ResidueField O)[E] S) := by
  have : Finite (E ⧸ Q) :=
    Nat.finite_of_card_ne_zero (fun h ↦ hquot (by rw [h]; exact dvd_zero p))
  have : Finite E := Finite.of_subgroup_quotient Q
  -- Descend `S` to a simple `k[E ⧸ Q]`-module `σ` and lift `σ` to a lattice `ρ₀` over `O`.
  obtain ⟨σ, hσ, ⟨e⟩⟩ :=
    hQ.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'
      (k := IsLocalRing.ResidueField O) (E := E) (p := p) (Q := Q) S
  obtain ⟨W, _, _, ρ₀, hfree, hfin, hsimple, ⟨e₀⟩⟩ :=
    TauCeti.exists_representation_and_baseChange_isSimpleModule_and_nonempty_linearEquiv_baseChange
      (O := O) (p := p) (K := K) hquot σ.asModule
  -- The inflation of the equivalence `k ⊗_O W ≃ σ` along the quotient map.
  let φ := TauCeti.Representation.equivOfAsModuleLinearEquiv e₀
  let ψ : Representation.Equiv
      ((Representation.baseChange (IsLocalRing.ResidueField O) ρ₀).comp (QuotientGroup.mk' Q))
      (σ.comp (QuotientGroup.mk' Q)) :=
    .mk φ.toLinearEquiv fun g ↦ φ.isIntertwining' (QuotientGroup.mk' Q g)
  refine ⟨W, inferInstance, inferInstance, ρ₀.comp (QuotientGroup.mk' Q), hfree, hfin, ?_,
    ?_⟩
  · rw [Representation.baseChange_comp, ← Representation.irreducible_iff_isSimpleModule_asModule,
      MonoidHom.isIrreducible_comp_surjective_iff _ (QuotientGroup.mk'_surjective Q),
      Representation.irreducible_iff_isSimpleModule_asModule]
    exact hsimple
  · rw [TauCeti.reductionK0_def]
    refine TauCeti.ExactK0.of_congr (LinearEquiv.toFGModuleCatIso ?_)
    rw [Representation.baseChange_comp]
    exact (TauCeti.Representation.asModuleLinearEquivOfEquiv ψ).trans e.symm
