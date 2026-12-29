/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange
public import TauCeti.Algebra.MonoidAlgebra.CosetBasis
public import TauCeti.Algebra.MonoidAlgebra.Finite
public import TauCeti.RepresentationTheory.GrothendieckGroup.Finrank

/-!
# Restriction between Grothendieck groups of group algebras

Let `k` be a ring and `φ : H →* G` a homomorphism of monoids with `G` finite. A
`k[G]`-module becomes a `k[H]`-module through the ring homomorphism
`MonoidAlgebra.mapDomainRingHom k φ : k[H] →+* k[G]`. Since `k[G]` is a finitely generated
`k`-module, it is also a finitely generated `k[H]`-module
(`TauCeti.MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite`), so this restriction of scalars
sends finitely generated modules to finitely generated modules
(`RingHom.finiteModulesK0Restrict`). It does not change the underlying
groups, so it is exact, and it descends to the exact Grothendieck groups:

```text
res φ : G₀(k[G]) →+ G₀(k[H]),   [M] ↦ [M viewed as a k[H]-module through φ].
```

When `k` is commutative, for a representation `ρ` of `G` this is the class of the composite
representation `ρ ∘ φ`, so it is restriction of representations to a subgroup, and inflation from
a quotient. It is contravariantly functorial in `φ` and, over a field with `H` finite too,
preserves the dimension of a class. Neither `H` nor `k` need be finite for the map itself, and
`H` need not be a subgroup: `φ` is an arbitrary monoid homomorphism into a finite monoid.

For projective modules there is also restriction along a finite-index subgroup: if `S` is a
subgroup of a group `G` with `[S.FiniteIndex]`, restriction of scalars along the inclusion of
`S` in `G` sends finitely generated projective `k[G]`-modules to finitely generated projective
`k[S]`-modules, and so induces a homomorphism on the projective Grothendieck groups. Here `G`
itself need not be finite; only the index of `S` in `G` is required to be finite.

## Main definitions

* `TauCeti.resK0`: restriction along `φ : H →* G` as a homomorphism of exact Grothendieck
  groups of finitely generated group-algebra modules.
* `TauCeti.projResK0`: restriction along a finite-index subgroup inclusion as a homomorphism of
  exact Grothendieck groups of finitely generated projective modules.

## Main results

* `TauCeti.resK0_of`: the class of a module goes to the class of its restriction of scalars.
* `TauCeti.resK0_of_asModule`: the class of a representation goes to the class of its composite
  with `φ`; in particular `TauCeti.resK0_of_trivial`, the trivial line goes to the trivial line.
* `TauCeti.resK0_id` and `TauCeti.resK0_comp`: restriction is contravariantly functorial.
* `TauCeti.finrankK0_resK0`: restriction preserves the dimension of a class.
* `TauCeti.projResK0_of`: the class of a projective module goes to the class of its restriction
  of scalars along a finite-index subgroup inclusion.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III, §14.1, for the restriction
  homomorphism `R_k(G) → R_k(H)`.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u

section Ring

variable (k : Type u) [Ring k] {G H K : Type u} [Monoid G] [Monoid H] [Monoid K] [Finite G]

/-- **Restriction on the Grothendieck group of a group algebra.** For a monoid homomorphism
`φ : H →* G` with `G` finite, viewing a finitely generated `k[G]`-module as a `k[H]`-module
through `φ` induces `G₀(k[G]) →+ G₀(k[H])`. When `k` is commutative, on the class of a
representation `ρ` of `G` it is the class of `ρ ∘ φ` (`TauCeti.resK0_of_asModule`). -/
noncomputable def resK0 (φ : H →* G) :
    ExactK0 (finiteModulesExactStructure k[G]) →+ ExactK0 (finiteModulesExactStructure k[H]) :=
  (MonoidAlgebra.mapDomainRingHom k φ).finiteModulesK0Restrict
    (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite φ)

/-- Restriction sends the class of a module to the class of the same module with scalars
restricted along `φ`. -/
@[simp]
theorem resK0_of (φ : H →* G) (M : FGModuleCat.{u} k[G]) :
    resK0 k φ (ExactK0.of M) =
      ExactK0.of (((MonoidAlgebra.mapDomainRingHom k φ).finiteModulesRestrictScalars
        (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite φ)).obj M) :=
  RingHom.finiteModulesK0Restrict_of _ _ M

/-- Restriction along the identity homomorphism is the identity. -/
@[simp]
theorem resK0_id : resK0 k (MonoidHom.id G) = AddMonoidHom.id _ :=
  RingHom.finiteModulesK0Restrict_id' _ MonoidAlgebra.mapDomainRingHom_id _

/-- **Restriction is contravariantly functorial**: restricting along `ψ ∘ φ` is restricting
along `ψ` and then along `φ`. -/
@[simp]
theorem resK0_comp [Finite K] (φ : H →* G) (ψ : G →* K) :
    resK0 k (ψ.comp φ) = (resK0 k φ).comp (resK0 k ψ) :=
  RingHom.finiteModulesK0Restrict_comp' _ _ _ _ (MonoidAlgebra.mapDomainRingHom_comp ψ φ) _ _

end Ring

section CommRing

variable (k : Type u) [CommRing k] {G H : Type u} [Monoid G] [Monoid H] [Finite G]

/-- **Restriction of the class of a representation.** Restricting the class of the
`k[G]`-module of a representation `ρ` along `φ` gives the class of the `k[H]`-module of the
composite representation `ρ ∘ φ`. -/
-- Priority above `resK0_of`, whose left-hand side this one specializes.
@[simp high]
theorem resK0_of_asModule (φ : H →* G) {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (ρ : Representation k G V) :
    letI : Module.Finite k[G] ρ.asModule :=
      Module.Finite.of_restrictScalars_finite k k[G] ρ.asModule
    letI : Module.Finite k[H] (Representation.asModule (ρ.comp φ)) :=
      Module.Finite.of_restrictScalars_finite k k[H] (Representation.asModule (ρ.comp φ))
    resK0 k φ (ExactK0.of (FGModuleCat.of k[G] ρ.asModule)) =
      ExactK0.of (FGModuleCat.of k[H] (Representation.asModule (ρ.comp φ))) := by
  let : Module.Finite k[G] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] ρ.asModule
  let : Module.Finite k[H] (Representation.asModule (ρ.comp φ)) :=
    Module.Finite.of_restrictScalars_finite k k[H] (Representation.asModule (ρ.comp φ))
  rw [resK0_of]
  refine ExactK0.of_congr (ObjectProperty.isoMk _
    ((RingHom.finiteModulesRestrictScalarsCompιIso _ _).app _ ≪≫ LinearEquiv.toModuleIso
      (AddEquiv.toLinearEquiv
        (M := (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k φ)).obj
          (ModuleCat.of k[G] ρ.asModule))
        (M₂ := (Representation.asModule (ρ.comp φ))) (by rfl) fun a x ↦ ?_)))
  -- Both actions of `a : k[H]` on the underlying space `V` are the endomorphism
  -- `ρ.asAlgebraHom (mapDomain φ a) = (ρ ∘ φ).asAlgebraHom a`.
  exact congrArg (fun T : Module.End k V ↦ T x) (MonoidAlgebra.lift_mapDomain ρ φ a)

/-- Restriction sends the class of the trivial line to the class of the trivial line. -/
-- Priority above `resK0_of_asModule`, whose left-hand side this one specializes.
@[simp high + 1]
theorem resK0_of_trivial (φ : H →* G) :
    letI : Module.Finite k[G] (Representation.trivial k G k).asModule :=
      Module.Finite.of_restrictScalars_finite k k[G] _
    letI : Module.Finite k[H] (Representation.trivial k H k).asModule :=
      Module.Finite.of_restrictScalars_finite k k[H] _
    resK0 k φ (ExactK0.of (FGModuleCat.of k[G] (Representation.trivial k G k).asModule)) =
      ExactK0.of (FGModuleCat.of k[H] (Representation.trivial k H k).asModule) := by
  have h := resK0_of_asModule k φ (Representation.trivial k G k)
  rwa [Representation.trivial, MonoidHom.one_comp] at h

end CommRing

section Projective

variable (k : Type u) [Ring k] {G : Type u} [Group G] (S : Subgroup G) [S.FiniteIndex]

/-- **Restriction on `K₀` of finitely generated projective modules.** For a subgroup `S`
of finite index in `G`, restriction of finitely generated projective `k[G]`-modules to
`k[S]`-modules, on Grothendieck groups: defined through the split Grothendieck group, using
that the exact structure on finitely generated projective modules is the split one. The
middle map is the named transfer `RingHom.finiteProjectiveModulesK0Restrict` along the
inclusion. -/
noncomputable def projResK0 :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[S]) := by
  have hfin : (letI := (MonoidAlgebra.mapDomainRingHom k S.subtype).toModule;
      Module.Finite k[↥S] k[G]) :=
    Subgroup.mapDomainRingHom_moduleFinite_of_finiteIndex S
  have hproj : (letI := (MonoidAlgebra.mapDomainRingHom k S.subtype).toModule;
      Module.Projective k[↥S] k[G]) :=
    MonoidHom.mapDomainRingHom_moduleProjective_of_injective S.subtype
      S.subtype_injective
  exact (ExactK0.fromSplitEquiv.{u} (E := finiteProjectiveModulesExactStructure k[↥S])
      (finiteProjectiveModulesExactStructure_nonempty_splitting_of_conflation
        k[↥S])).toAddMonoidHom.comp
    (((MonoidAlgebra.mapDomainRingHom k S.subtype).finiteProjectiveModulesK0Restrict
        hfin hproj).comp
      (ExactK0.fromSplitEquiv.{u} (E := finiteProjectiveModulesExactStructure k[G])
        (finiteProjectiveModulesExactStructure_nonempty_splitting_of_conflation
          k[G])).symm.toAddMonoidHom)

/-- Restriction of projective modules on `K₀`, evaluated on a generator: it is the class
of the restriction of scalars of the generator. -/
@[simp]
theorem projResK0_of (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    projResK0 k S (ExactK0.of P) =
      (ExactK0.of
        (((MonoidAlgebra.mapDomainRingHom k S.subtype).finiteProjectiveModulesRestrictScalars
          (Subgroup.mapDomainRingHom_moduleFinite_of_finiteIndex S)
          (MonoidHom.mapDomainRingHom_moduleProjective_of_injective S.subtype
            S.subtype_injective)).obj P) :
        ExactK0.{u} (finiteProjectiveModulesExactStructure k[↥S])) := by
  simp only [projResK0, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
    Function.comp_apply]
  rw [ExactK0.fromSplitEquiv_symm_of,
    RingHom.finiteProjectiveModulesK0Restrict_of, ExactK0.fromSplitEquiv_apply,
    ExactK0.fromSplit_of]
  all_goals
    exact finiteProjectiveModulesExactStructure_nonempty_splitting_of_conflation _

/-- Restriction of projective modules on `K₀`, evaluated on a generator: it is the class
of any finitely generated projective `k[S]`-module isomorphic to the restricted module. -/
theorem projResK0_of_linearEquiv (Ph : (finiteProjectiveModules k[G]).FullSubcategory)
    (Q : (finiteProjectiveModules k[↥S]).FullSubcategory)
    (e : (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k S.subtype)).obj
        Ph.obj ≃ₗ[k[↥S]] Q.obj) :
    projResK0 k S (ExactK0.of Ph) =
      (ExactK0.of Q : ExactK0.{u} (finiteProjectiveModulesExactStructure k[↥S])) := by
  rw [projResK0_of]
  exact ExactK0.of_congr (ObjectProperty.isoMk _
    (((MonoidAlgebra.mapDomainRingHom k S.subtype).finiteProjectiveModulesRestrictScalarsCompιIso
      (Subgroup.mapDomainRingHom_moduleFinite_of_finiteIndex S)
      (MonoidHom.mapDomainRingHom_moduleProjective_of_injective S.subtype
        S.subtype_injective)).app Ph ≪≫ e.toModuleIso))

end Projective

/-- **Restriction preserves dimension.** Over a field, for finite monoids `H` and `G`, the
`k`-dimension of the restriction of a class along `φ : H →* G` is the dimension of the class. -/
@[simp]
theorem finrankK0_resK0 (k : Type u) [Field k] {G H : Type u} [Monoid G] [Monoid H] [Finite G]
    [Finite H] (φ : H →* G) (x : ExactK0 (finiteModulesExactStructure k[G])) :
    finrankK0 k k[H] (resK0 k φ x) = finrankK0 k k[G] x :=
  finrankK0_finiteModulesK0Restrict k k[H] _
    (MonoidAlgebra.mapDomainRingHom_comp_algebraMap (R := k) φ) x

end TauCeti
