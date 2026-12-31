/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.FCrystal.OverPrism

/-!
# Base change of F-crystals over a prism

Let `f : A →+* B` be a morphism of commutative rings intertwining endomorphisms `φ` of `A` and
`ψ` of `B`, `f ∘ φ = ψ ∘ f`, and let `g : L →+* L'` be a morphism from an `A`-algebra `L` to a
`B`-algebra `L'` lying over `f`, `(B → L') ∘ f = g ∘ (A → L)`. For a map of prisms
`(A, I) → (B, J)` these are the map itself and the induced map `A[1/I] → B[1/J]`. An F-crystal
`M` over `(A, φ)` with coefficients in `L` then has a **base change**
(`TauCeti.Prismatic.FCrystal.OverPrism.baseChange`), an F-crystal over `(B, ψ)` with coefficients
in `L'` whose underlying module is `B ⊗_{A,f} M`, for F-crystals as in Bhatt and Scholze,
*Prismatic F-crystals*, Definition 4.1. Its linearized Frobenius
(`RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChangeIdentification`) is

`L' ⊗_{B,ψ} (B ⊗_{A,f} M) ≅ L' ⊗_{L,g} (L ⊗_{A,φ} M) ≅ L' ⊗_{L,g} (L ⊗_A M)
  ≅ L' ⊗_B (B ⊗_{A,f} M)`,

the middle isomorphism being the extension of scalars along `g` of the linearized Frobenius of
`M`, and the outer ones the identifications of both sides with `L' ⊗_A M` around commutative
squares of rings (`ModuleCat.extendScalarsSquareIso`). So the Frobenius of the base change sends
`b ⊗ m` to `ψ b • g_*(F m)`, where `g_* : L ⊗_A M → L' ⊗_B (B ⊗_{A,f} M)`, the comparison around
the square `(B → L') ∘ f = g ∘ (A → L)` precomposed with `x ↦ 1 ⊗ x`, sends `s ⊗ m` to
`g s ⊗ (1 ⊗ m)` (`TauCeti.Prismatic.FCrystal.OverPrism.baseChange_frobenius_tmul`).

The construction needs no hypothesis on `f` or `g` beyond the two commutative squares. In
particular `B` may be a ring in which the image of `I` is invertible, with `L' = B`. For
`B = A[1/I]^∧_p`, base change is the étale realisation of F-crystals. For the Breuil–Kisin prism
and Fontaine's ring `B = W(C♭)`, base change gives an étale `φ`-module over `W(C♭)`, whose
`φ`-fixed points give the associated Galois representation.

Base change is a functor lifting extension of scalars along the forgetful functors
(`RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChangeCompForgetIso`)
and preserves effectivity
(`TauCeti.Prismatic.FCrystal.OverPrism.IsEffective.baseChange`). The monoidal comparison
isomorphisms for identities and composites are given on underlying modules by the identity
and composition isomorphisms of extension of scalars.

## Main definitions

* `TauCeti.Prismatic.FCrystal.OverPrism.baseChange f g hf hg`: base change along `f` and `g`, a
  braided monoidal functor `OverPrism φ L ⥤ OverPrism ψ L'`.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChangeIdentification`:
  its linearized Frobenius.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChangeCompForgetIso`:
  base change lifts extension of scalars `ModuleCat.extendScalars f`.
* `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChangeId` and
  `RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChangeComp`: monoidal comparisons
  for identities and composites, applied to the two coefficient maps of the prism.

## Main results

* `TauCeti.Prismatic.FCrystal.OverPrism.baseChange_frobenius_one_tmul` and
  `TauCeti.Prismatic.FCrystal.OverPrism.baseChange_frobenius_tmul`: the Frobenius of the base
  change.
* `TauCeti.Prismatic.FCrystal.OverPrism.map_baseChange_frobenius`: a module map out of a base
  change commutes with the Frobenii as soon as it does on the elements `1 ⊗ m`.
* `TauCeti.Prismatic.FCrystal.OverPrism.IsEffective.baseChange`: the base change of an effective
  F-crystal is effective.

## References

* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), Definition 4.1.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace TauCeti.Prismatic.FCrystal.OverPrism

open RingHom.BaseChangeIdentifiedFiniteProjectiveModules

variable {A B : Type u} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B}
  {L L' : Type u} [CommRing L] [CommRing L'] [Algebra A L] [Algebra B L']
  (f : A →+* B) (g : L →+* L') (hf : f.comp φ = ψ.comp f)
  (hg : (algebraMap B L').comp f = g.comp (algebraMap A L))

include hf hg

/-- **Base change of F-crystals** along a morphism `f : A →+* B` with `f ∘ φ = ψ ∘ f` and a
morphism of coefficient algebras `g : L →+* L'` over `f`: the extension of scalars
`B ⊗_{A,f} M`, with linearized Frobenius
`RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChangeIdentification` and Frobenius
`b ⊗ m ↦ ψ b • g_*(F m)`. The abbreviation lets the monoidal structure and its computation
rules for two commuting squares apply directly to F-crystals. -/
abbrev baseChange : OverPrism φ L ⥤ OverPrism ψ L' :=
  RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChange f g
    (RingHom.comp_intertwines hf.symm hg) hg

/-- The Frobenius of the base change sends `1 ⊗ m` to `g_*(F m)`. -/
theorem baseChange_frobenius_one_tmul (M : OverPrism φ L) (m : M.carrier) :
    ((baseChange f g hf hg).obj M).frobenius ((1 : B) ⊗ₜ[A,f] m) =
      (ModuleCat.extendScalarsSquareIso f (algebraMap B L') (algebraMap A L) g hg).inv.app
        M.carrier ((1 : L') ⊗ₜ[L,g] M.frobenius m) := by
  refine (frobenius_apply ((baseChange f g hf hg).obj M) _).trans ?_
  refine (DFunLike.congr_fun (congrArg (fun e ↦ ConcreteCategory.hom e.hom)
    (baseChange_obj_identification f g (RingHom.comp_intertwines hf.symm hg) hg M)) _).trans ?_
  rw [frobenius_apply M]
  -- Unfolding the prism abbreviation gives the two squares of the general transport.
  -- Its underlying module `M.obj.obj` is `M.carrier` by definition.
  exact baseChangeIdentification_hom_one_tmul f g
    (RingHom.comp_intertwines hf.symm hg) hg M m

/-- The Frobenius of the base change sends `b ⊗ m` to `ψ b • g_*(F m)`. -/
@[simp]
theorem baseChange_frobenius_tmul (M : OverPrism φ L) (b : B) (m : M.carrier) :
    ((baseChange f g hf hg).obj M).frobenius (b ⊗ₜ[A,f] m) =
      algebraMap B L' (ψ b) •
        (ModuleCat.extendScalarsSquareIso f (algebraMap B L') (algebraMap A L) g hg).inv.app
          M.carrier ((1 : L') ⊗ₜ[L,g] M.frobenius m) := by
  -- `b ⊗ m = b • (1 ⊗ m)`, and the Frobenius is semilinear along `b ↦ ψ b`.
  refine (congrArg _ (ModuleCat.ExtendScalars.smul_one_tmul f b m).symm).trans ?_
  refine (map_smulₛₗ _ _ _).trans ?_
  exact congrArg _ (baseChange_frobenius_one_tmul f g hf hg M m)

/-- A module map out of a base change commutes with the Frobenii as soon as it does on the
elements `1 ⊗ m`, which span the base change. -/
theorem map_baseChange_frobenius {M : OverPrism φ L} {N : OverPrism ψ L'}
    (e : ((baseChange f g hf hg).obj M).carrier ⟶ N.carrier)
    (he : ∀ m : M.carrier,
      (ModuleCat.extendScalars (algebraMap B L')).map e
          (((baseChange f g hf hg).obj M).frobenius ((1 : B) ⊗ₜ[A,f] m)) =
        N.frobenius (e ((1 : B) ⊗ₜ[A,f] m)))
    (x : ((baseChange f g hf hg).obj M).carrier) :
    (ModuleCat.extendScalars (algebraMap B L')).map e
        (((baseChange f g hf hg).obj M).frobenius x) =
      N.frobenius (e x) := by
  -- Both sides are semilinear along `b ↦ ψ b`, so they agree once they do on a spanning set.
  refine LinearMap.congr_fun (LinearMap.ext_on_range
    (ModuleCat.ExtendScalars.span_range_oneTmul f M.carrier)
    (f := ((ModuleCat.extendScalars (algebraMap B L')).map e).hom ∘ₛₗ
      ((baseChange f g hf hg).obj M).frobenius)
    (g := N.frobenius ∘ₛₗ e.hom) fun m ↦ ?_) x
  rw [ModuleCat.ExtendScalars.oneTmul_apply]
  exact he m

/-- The base change of an effective F-crystal is effective: if the Frobenius of `M` has no poles,
neither has that of `B ⊗_{A,f} M`. -/
theorem IsEffective.baseChange {M : OverPrism φ L} (hM : M.IsEffective) :
    ((baseChange f g hf hg).obj M).IsEffective := by
  refine (isEffective_iff _).mpr fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul b m =>
    obtain ⟨m', hm'⟩ := (isEffective_iff M).mp hM m
    refine ⟨ψ b ⊗ₜ[A,f] m', ?_⟩
    -- `F (b ⊗ m) = ψ b • g_*(1 ⊗ (1 ⊗ m')) = ψ b • (1 ⊗ (1 ⊗ m')) = 1 ⊗ (ψ b ⊗ m')`. The
    -- pure tensors are not type-correct at reducible transparency, so the steps are chained with
    -- `Eq.trans`.
    refine Eq.trans ?_ (baseChange_frobenius_tmul f g hf hg M b m).symm
    refine Eq.trans ?_ (congrArg (fun y ↦ algebraMap B L' (ψ b) •
      (ModuleCat.extendScalarsSquareIso f (algebraMap B L') (algebraMap A L) g hg).inv.app
        M.carrier ((1 : L') ⊗ₜ[L,g] y)) hm')
    refine Eq.trans ?_ (congrArg (algebraMap B L' (ψ b) • ·)
      (ModuleCat.extendScalarsSquareIso_inv_app_tmul f (algebraMap B L') (algebraMap A L) g hg
        M.carrier 1 m').symm)
    refine (ModuleCat.ExtendScalars.one_tmul_tmul f (algebraMap B L') M.carrier (ψ b) m').trans ?_
    exact (ModuleCat.ExtendScalars.smul_one_tmul (algebraMap B L')
      (M := (ModuleCat.extendScalars f).obj M.carrier) _ _).symm
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', (TensorProduct.tmul_add (R := B)
      (M := (ModuleCat.restrictScalars (algebraMap B L')).obj (ModuleCat.of L' L'))
      (N := (ModuleCat.extendScalars f).obj M.carrier) (1 : L') x' y').trans
      ((congrArg₂ (· + ·) hx' hy').trans (map_add _ _ _).symm)⟩

end TauCeti.Prismatic.FCrystal.OverPrism
