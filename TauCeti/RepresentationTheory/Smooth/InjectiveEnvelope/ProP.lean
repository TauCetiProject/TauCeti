/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.InjectiveEnvelope.Basic
public import TauCeti.RepresentationTheory.Smooth.LocallyConstant
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.RepresentationTheory.Coinduced.Invariants
import TauCeti.RepresentationTheory.Smooth.ProP
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Injective envelopes over a group with a pro-`p` subgroup

Let `G` be a topological group, `P` a compact pro-`p` subgroup and `k` a commutative ring of
characteristic `p`. Every nonzero smooth representation of `G` over `k` has a nonzero vector fixed
by `P`, so a subrepresentation of a smooth representation is essential as soon as it contains all
vectors fixed by `P` (`Representation.isEssential_of_invariants_le`). This gives explicit
injective envelopes.

* Suppose that `G = H * P` for a finite subgroup `H` of order prime to `p`, and let `X` be a smooth
  representation of `G` on which `P` acts trivially and whose underlying `k`-module is injective, as
  is automatic over a field. Then `x ↦ (g ↦ g • x)` is an injective envelope `X ⟶ Ind_H^G (X|_H)`.
  The target is injective because `X|_H` is, by Maschke's theorem. If moreover `P` is open and
  `H ∩ P = 1`, then `Ind_H^G (X|_H)` is the space of locally constant functions from `P` to `X`, by
  `Representation.smoothVectorsCoindEquivLocallyConstant`. If `P` is normal and `k` is a field, then
  this applies to every irreducible `X`.
* Suppose that `G` is itself a compact pro-`p` group. Then the inclusion of the constant functions
  into the locally constant functions `G → W` is an injective envelope of the trivial
  representation of `G` on `W`, for every injective `k`-module `W`.

For the Iwahori subgroup `I` of `GL₂` of a local field with residue characteristic `p`, with `P` its
maximal normal pro-`p` subgroup and `H` the group of diagonal matrices with Teichmüller entries,
the first statement describes the injective envelope of a smooth character of `I`.

## Main results

* `TauCeti.SmoothRep.injective_and_isEssentialMono_resIndAdjunction_unit_app`: the injective
  envelope of a representation on which `P` acts trivially.
* `TauCeti.SmoothRep.injective_and_isEssentialMono_resIndAdjunction_unit_app_of_isIrreducible`: the
  injective envelope of an irreducible representation, for `P` normal.
* `TauCeti.SmoothRep.isEssentialMono_locallyConstantRepConst` and
  `TauCeti.SmoothRep.injective_and_isEssentialMono_locallyConstantRepConst`: the inclusion of the
  constants in the locally constant functions on a compact pro-`p` group is essential, and it is an
  injective envelope if the module of values is injective.

## References

* C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and mod `p`
  cohomology for `GL₂`*, Invent. Math. 234 (2023), 1–128;
  [arXiv:2009.03127](https://arxiv.org/abs/2009.03127), equation (45), where the dual statement is
  used for the Iwahori subgroup.
-/

public section

open CategoryTheory TauCeti
open scoped Pointwise

universe w u v

namespace TauCeti.SmoothRep

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ} [Fact p.Prime]
  {H P : Subgroup G} [CompactSpace P]

/-- **The unit of Frobenius reciprocity is essential.** Let `P` be a compact pro-`p` subgroup of `G`
and `H` a subgroup with `G = H * P`. For a smooth representation `X` of `G` in characteristic `p` on
which `P` acts trivially, the map `X ⟶ Ind_H^G (X|_H)`, `x ↦ (g ↦ g • x)`, is an essential
monomorphism. -/
theorem isEssentialMono_resIndAdjunction_unit_app {k : Type u} [CommRing k] [CharP k p]
    (hP : IsProP p P) (hHP : (H : Set G) * (P : Set G) = Set.univ) {X : SmoothRep.{max v w} k G}
    (hX : P ≤ X.obj.ρ.ker) :
    IsEssentialMono ((resIndAdjunction.{u, v, w} k H).unit.app X) := by
  have hval := resIndAdjunction_unit_app_hom_hom_apply_val_val.{u, v, w} (H := H) X
  refine (isEssentialMono_iff _).2 ⟨fun x y hxy ↦ ?_,
    Representation.isEssential_of_invariants_le hP fun f hf ↦ ?_⟩
  · have h := (hval x 1).symm.trans ((congrArg (fun f ↦ f.val.val 1) hxy).trans (hval y 1))
    simpa using h
  · -- A `P`-invariant `f` has `f (h * y) = f h = h • f 1`, so it is the image of `f 1`.
    refine ⟨f.val.val 1, indFunctor_obj_ext fun g ↦ ?_⟩
    obtain ⟨h, hh, y, hy, rfl⟩ : g ∈ (H : Set G) * (P : Set G) := hHP ▸ Set.mem_univ g
    have h1 : f.val.val (h * 1 * y) = X.obj.ρ h (f.val.val 1) :=
      Representation.coindV_val_mul_mul_of_mem_invariants _ (f := f.val)
        (fun x ↦ (Subrepresentation.coe_toRepresentation_apply _ (x : G) f).symm.trans
          (congrArg Subtype.val (hf x))) ⟨h, hh⟩ 1 hy
    have h2 : X.obj.ρ y = 1 := hX hy
    refine (hval _ _).trans ?_
    rw [← mul_one h, h1, mul_one, map_mul, h2, mul_one]

/-- **An explicit injective envelope.** Let `P` be a compact pro-`p` subgroup of `G`, and `H` a
subgroup of `G` of order invertible in `k` with `G = H * P`, where `k` has characteristic `p`. For a
smooth representation `X` of `G` on which `P` acts trivially and whose underlying `k`-module is
injective, the map `X ⟶ Ind_H^G (X|_H)`, `x ↦ (g ↦ g • x)`, is an injective envelope of `X` among
smooth representations. -/
theorem injective_and_isEssentialMono_resIndAdjunction_unit_app {k : Type u} [CommRing k]
    [CharP k p] (hH : IsUnit (Nat.card H : k)) (hP : IsProP p P)
    (hHP : (H : Set G) * (P : Set G) = Set.univ) {X : SmoothRep.{max v w} k G}
    [Module.Injective k X.obj] (hX : P ≤ X.obj.ρ.ker) :
    Injective ((indFunctor.{u, v, w} k H).obj
        ((resFunctor k (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj X)) ∧
      IsEssentialMono ((resIndAdjunction.{u, v, w} k H).unit.app X) :=
  -- Restriction to `H` does not change the underlying module.
  have : Module.Injective k
      ((resFunctor k (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj X).obj :=
    inferInstanceAs (Module.Injective k X.obj)
  have := injective_of_isUnit_natCard hH
    ((resFunctor k (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj X)
  ⟨(indFunctor k H).injective_obj _, isEssentialMono_resIndAdjunction_unit_app hP hHP hX⟩

/-- **The injective envelope of an irreducible representation.** Let `P` be a normal compact pro-`p`
subgroup of `G`, and `H` a finite subgroup of order prime to `p` with `G = H * P`. Over a field of
characteristic `p`, for an irreducible smooth representation `X` of `G`, the map
`X ⟶ Ind_H^G (X|_H)`, `x ↦ (g ↦ g • x)`, is an injective envelope of `X` among smooth
representations. -/
theorem injective_and_isEssentialMono_resIndAdjunction_unit_app_of_isIrreducible {k : Type u}
    [Field k] [CharP k p] [NeZero (Nat.card H : k)] [P.Normal] (hP : IsProP p P)
    (hHP : (H : Set G) * (P : Set G) = Set.univ) {X : SmoothRep.{max v w} k G}
    (hX : X.obj.ρ.IsIrreducible) :
    Injective ((indFunctor.{u, v, w} k H).obj
        ((resFunctor k (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj X)) ∧
      IsEssentialMono ((resIndAdjunction.{u, v, w} k H).unit.app X) :=
  have := Module.injective_of_isSemisimpleRing k X.obj
  injective_and_isEssentialMono_resIndAdjunction_unit_app (NeZero.ne _).isUnit hP hHP fun _ hg ↦
    hX.apply_eq_one_of_isProP P hP hg

section Trivial

variable [CompactSpace G] {k : Type u} [CommRing k] [CharP k p] (W : Type (max v w))
  [AddCommGroup W] [Module k W]

/-- **The constant functions are essential in the locally constant functions.** Let `G` be a compact
pro-`p` group and `W` a module over a ring of characteristic `p`. The inclusion of `W`, as the
constant functions, in the locally constant functions from `G` to `W` is an essential monomorphism
of smooth representations of `G`. -/
theorem isEssentialMono_locallyConstantRepConst (hG : IsProP p G) :
    IsEssentialMono (ObjectProperty.homMk (Rep.ofHom (locallyConstantRepConst k G G W)) :
      (of (Representation.trivial k G W) : SmoothRep.{max v w} k G) ⟶
        of (locallyConstantRep k G G W)) := by
  have : CompactSpace (⊤ : Subgroup G) :=
    Subgroup.topContinuousMulEquiv.toHomeomorph.symm.compactSpace
  refine (isEssentialMono_iff _).2 ⟨locallyConstantRepConst_injective,
    Representation.isEssential_of_invariants_le hG.top fun f hf ↦ ⟨f 1, ?_⟩⟩
  refine (locallyConstantRepConst_apply _).trans (LocallyConstant.ext fun x ↦ ?_)
  simpa using congrArg (fun f ↦ f x) (hf ⟨x, Subgroup.mem_top x⟩)

/-- **The injective envelope of a trivial representation of a pro-`p` group.** Let `G` be a compact
pro-`p` group and `W` an injective module over a ring of characteristic `p`, for instance a vector
space over a field of characteristic `p`. The inclusion of `W`, as the constant functions, in the
locally constant functions from `G` to `W` is an injective envelope of the trivial representation of
`G` on `W`. -/
theorem injective_and_isEssentialMono_locallyConstantRepConst [Module.Injective k W]
    (hG : IsProP p G) :
    Injective (of (locallyConstantRep k G G W) : SmoothRep.{max v w} k G) ∧
      IsEssentialMono (ObjectProperty.homMk (Rep.ofHom (locallyConstantRepConst k G G W)) :
        (of (Representation.trivial k G W) : SmoothRep.{max v w} k G) ⟶
          of (locallyConstantRep k G G W)) :=
  ⟨injective_locallyConstantRep W, isEssentialMono_locallyConstantRepConst W hG⟩

end Trivial

end TauCeti.SmoothRep
