/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.PiTensorProduct.Basic
public import TauCeti.RepresentationTheory.GKModule.Restrict

/-!
# Restriction of a module to a factor of a product of Harish-Chandra pairs

Let `p` identify a pair `(L, K)` with a product of pairs `(𝔤 i, G i)`. A module for `(L, K)`
restricts to a module for each `(𝔤 i, G i)`, on the same space: this is
`TauCeti.GKModule.restrict` for the inclusions
`TauCeti.GKModule.ProductHom.lieSingle` and `TauCeti.GKModule.ProductHom.compactMulSingle`.

## Main definitions

* `TauCeti.GKModule.ProductHom.factorLieRingModule`: the restriction of the Lie algebra action.
* `TauCeti.GKModule.ProductHom.factor`: the restriction of a module to the factor at `i`.
* `TauCeti.GKModule.ProductHom.factorHom`: the restriction of a morphism, which is the same map.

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
  M.restrict (p.compactMulSingle hc i) (p.lieSingle hl i) (lieSingle_ad hc hl i)

/-- The compact group of the factor at `i` acts through its inclusion. -/
@[simp]
theorem factor_ρ (i : ι) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    (p.factor hc hl M i).ρ = M.ρ.comp (p.compactMulSingle hc i) :=
  M.restrict_ρ _ _ (lieSingle_ad hc hl i)

variable {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]
  {M} {N : GKModule Ad W}

/-- The restriction of a morphism to the factor at `i`: this is `TauCeti.GKModule.Hom.restrict` for
the inclusions of the factor. -/
def factorHom (f : M.Hom N) (i : ι) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    letI := p.factorLieRingModule hl W i
    letI := p.factorLieModule hl W i
    (p.factor hc hl M i).Hom (p.factor hc hl N i) :=
  f.restrict (p.compactMulSingle hc i) (p.lieSingle hl i) (lieSingle_ad hc hl i)

/-- The restriction of a morphism to a factor is the same map. -/
@[simp]
theorem coe_factorHom (f : M.Hom N) (i : ι) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    letI := p.factorLieRingModule hl W i
    letI := p.factorLieModule hl W i
    ⇑(p.factorHom hc hl f i) = f :=
  f.coe_restrict _ _ (lieSingle_ad hc hl i)

/-- The restriction of the identity to a factor is the identity. -/
@[simp]
theorem factorHom_id (M : GKModule Ad V) (i : ι) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    p.factorHom hc hl (Hom.id M) i = Hom.id (p.factor hc hl M i) :=
  Hom.restrict_id M _ _ (lieSingle_ad hc hl i)

/-- Restriction to a factor is compatible with the composition of morphisms. -/
@[simp]
theorem factorHom_comp {U : Type*} [AddCommGroup U] [Module k U] [LieRingModule L U]
    [LieModule k L U] {P : GKModule Ad U} (q : N.Hom P) (f : M.Hom N) (i : ι) :
    letI := p.factorLieRingModule hl V i
    letI := p.factorLieModule hl V i
    letI := p.factorLieRingModule hl W i
    letI := p.factorLieModule hl W i
    letI := p.factorLieRingModule hl U i
    letI := p.factorLieModule hl U i
    p.factorHom hc hl (q.comp f) i = (p.factorHom hc hl q i).comp (p.factorHom hc hl f i) :=
  q.restrict_comp f _ _ (lieSingle_ad hc hl i)

end Field

end ProductHom
end TauCeti.GKModule
