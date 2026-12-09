/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.NormalPSubgroup.SimpleDescent
public import TauCeti.RepresentationTheory.GroupAlgebra.NormalPSubgroup.SimpleLift
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Reduction
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Simple modules over a group with a normal `p`-subgroup of index prime to `p` lift

Let `O` be a complete discrete valuation ring of characteristic zero, with residue field `k` of
characteristic `p` and fraction field `K`, let `E` be a finite group and let `Q` be a normal
`p`-subgroup of `E` whose index is prime to `p`. Every simple `k[E]`-module `S` is the reduction
of a representation of `E` on a free `O`-module of finite rank whose generic fibre is simple over
`K[E]`: its class in `G₀(k[E])` is the reduction class of that representation.

The simple module `S` descends to a simple `k[E ⧸ Q]`-module on the same carrier
(`IsPGroup.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'`). As `E ⧸ Q` has
order prime to `p`, the descent lifts to a representation of `E ⧸ Q` with simple generic fibre
(`exists_representation_and_baseChange_isSimpleModule_and_nonempty_linearEquiv_baseChange`),
and the inflation of that lift along the quotient map is the required representation of `E`:
inflation along a surjection preserves irreducibility
(`MonoidHom.isIrreducible_comp_surjective_iff`) and commutes with base change
(`Representation.baseChange_comp`).

## Main results

* `IsPGroup.exists_reductionK0_eq_exactK0_of_isSimpleModule`: the `G₀(k[E])`-class of a simple
  `k[E]`-module is the reduction class of a representation of `E` on a free `O`-module of finite
  rank with simple generic fibre.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §16.1.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  §9.3.
-/

public section

open scoped MonoidAlgebra

universe u

/-- **A simple module over a group with a normal `p`-subgroup of index prime to `p` lifts.** Let
`O` be a complete discrete valuation ring of characteristic zero, with residue field `k` of
characteristic `p` and fraction field `K`, and let `Q` be a normal `p`-subgroup of a finite group
`E` with index prime to `p`. Then every simple `k[E]`-module `S` has the class in `G₀(k[E])` of
the reduction of a representation `ρ` of `E` on a free `O`-module `W` of finite rank whose generic
fibre `K ⊗_O W` is a simple `K[E]`-module. The representation is inflated from `E ⧸ Q`. -/
theorem IsPGroup.exists_reductionK0_eq_exactK0_of_isSimpleModule
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CharZero O]
    {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    {E : Type u} [Group E] [Finite E] {Q : Subgroup E}
    (hQ : IsPGroup p Q) [Q.Normal] [Finite Q]
    (hquot : ¬ p ∣ Nat.card (E ⧸ Q))
    (S : Type u) [AddCommGroup S] [Module (IsLocalRing.ResidueField O) S]
    [Module (IsLocalRing.ResidueField O)[E] S]
    [IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[E] S]
    [IsSimpleModule (IsLocalRing.ResidueField O)[E] S]
    [Module.Finite (IsLocalRing.ResidueField O)[E] S] :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module O W) (ρ : Representation O E W),
      Module.Free O W ∧ ∃ _ : Module.Finite O W,
      IsSimpleModule (FractionRing O)[E]
        (Representation.baseChange (FractionRing O) ρ).asModule ∧
      TauCeti.reductionK0 (IsLocalRing.ResidueField O) ρ =
        TauCeti.ExactK0.of (FGModuleCat.of (IsLocalRing.ResidueField O)[E] S) := by
  -- Descend `S` to a simple `k[E ⧸ Q]`-module `σ` and lift `σ` to a lattice `ρ₀` over `O`.
  obtain ⟨σ, hσ, ⟨e⟩⟩ :=
    hQ.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'
      (k := IsLocalRing.ResidueField O) (E := E) (p := p) (Q := Q) S
  have : Module.Finite (IsLocalRing.ResidueField O) S :=
    .trans (IsLocalRing.ResidueField O)[E] S
  obtain ⟨W, _, _, ρ₀, hfree, hfin, hsimple, ⟨e₀⟩⟩ :=
    exists_representation_and_baseChange_isSimpleModule_and_nonempty_linearEquiv_baseChange
      (O := O) (p := p) hquot σ.asModule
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
