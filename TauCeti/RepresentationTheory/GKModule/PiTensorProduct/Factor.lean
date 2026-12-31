/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.PiTensorProduct.Basic

/-!
# Restriction of a module to a factor of a product of Harish-Chandra pairs

Let `p` identify a pair `(L, K)` with a product of pairs `(𝔤 i, G i)`. A module for `(L, K)`
restricts to a module for each `(𝔤 i, G i)`, on the same space, along the inclusions
`TauCeti.GKModule.ProductHom.lieSingle` and `TauCeti.GKModule.ProductHom.compactMulSingle`.

## Main definitions

* `TauCeti.GKModule.ProductHom.factorLieRingModule`: the restriction of the Lie algebra action.
* `TauCeti.GKModule.ProductHom.factor`: the restriction of a module to the factor at `i`.

## Main statements

* `TauCeti.GKModule.ProductHom.factor_lie`, `TauCeti.GKModule.ProductHom.factor_ρ`: the two actions
  on the restriction.
-/

public section

noncomputable section

namespace TauCeti.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ProductHom

section CommRing

variable {ι : Type*} [DecidableEq ι] {k K L : Type*} [CommRing k] [Monoid K] [LieRing L]
  [LieAlgebra k L] {G 𝔤 : ι → Type*} [∀ i, Monoid (G i)] [∀ i, LieRing (𝔤 i)]
  [∀ i, LieAlgebra k (𝔤 i)] {Ad : Representation k K L}
  {α : ∀ i, Representation k (G i) (𝔤 i)} {p : ProductHom Ad α} (hl : Function.Bijective p.lie)

variable {V : Type*} [AddCommGroup V] [LieRingModule L V]

variable (p V) in
/-- The action of the Lie algebra of the factor at `i` on a module for `L`. -/
abbrev factorLieRingModule (i : ι) : LieRingModule (𝔤 i) V :=
  LieRingModule.compLieHom V (p.lieSingle hl i)

/-- The Lie algebra of the factor at `i` acts through its inclusion. -/
@[simp]
theorem factor_lie (i : ι) (X : 𝔤 i) (v : V) :
    letI := p.factorLieRingModule hl V i
    ⁅X, v⁆ = ⁅p.lieSingle hl i X, v⁆ :=
  LieRingModule.compLieHom_apply V (p.lieSingle hl i) X v

variable [Module k V] [LieModule k L V]

variable (p V) in
/-- The action of the Lie algebra of the factor at `i` is linear over the coefficient ring. -/
theorem factorLieModule (i : ι) :
    letI := p.factorLieRingModule hl V i
    LieModule k (𝔤 i) V :=
  LieModule.compLieHom V (p.lieSingle hl i)

end CommRing

section Field

variable {ι : Type*} [DecidableEq ι] {k K L : Type*} [Field k] [Monoid K] [LieRing L]
  [LieAlgebra k L] {G 𝔤 : ι → Type*} [∀ i, Monoid (G i)] [∀ i, LieRing (𝔤 i)]
  [∀ i, LieAlgebra k (𝔤 i)] {Ad : Representation k K L} [Ad.IsLieAction]
  {α : ∀ i, Representation k (G i) (𝔤 i)} [∀ i, (α i).IsLieAction] (p : ProductHom Ad α)
  (hc : Function.Bijective p.compact) (hl : Function.Bijective p.lie)
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  (M : GKModule Ad V)

/-- **Restriction to one factor**: the module `M` with the actions of the compact group and of the
Lie algebra of the factor at `i`, if `p` identifies the pair with a product of pairs. -/
def factor (i : ι) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    GKModule (α i) V :=
  letI := p.factorLieRingModule hl V i
  letI := p.factorLieModule hl V i
  { ρ := M.ρ.comp (p.compactMulSingle hc i)
    map_lie := fun g X v ↦ by
      rw [factor_lie, factor_lie, lieSingle_ad hc]
      exact M.map_lie (p.compactMulSingle hc i g) (p.lieSingle hl i X) v
    isGFinite := fun v ↦ (M.isGFinite v).comp (p.compactMulSingle hc i) }

/-- The compact group of the factor at `i` acts through its inclusion. -/
@[simp]
theorem factor_ρ (i : ι) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    (p.factor hc hl M i).ρ = M.ρ.comp (p.compactMulSingle hc i) :=
  (rfl)

end Field

end ProductHom
end TauCeti.GKModule
