/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.InjectiveEnvelope.Basic
public import TauCeti.RepresentationTheory.Smooth.LocallyConstant
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Smooth.Induction.Complement
import TauCeti.RepresentationTheory.Smooth.ProP

/-!
# Injective envelopes over a group with a pro-`p` subgroup

Let `G` be a topological group, `P` a compact pro-`p` subgroup and `k` a field of characteristic
`p`. Every nonzero smooth representation of `G` over `k` has a nonzero vector fixed by `P`, so a
subrepresentation of a smooth representation is essential as soon as it contains all vectors fixed
by `P`. This gives explicit injective envelopes.

* Suppose that `G = H * P` for a finite subgroup `H` of order prime to `p`, and let `X` be a smooth
  representation of `G` on which `P` acts trivially. Then `x ↦ (g ↦ g • x)` is an injective
  envelope `X ⟶ Ind_H^G (X|_H)`. The target is injective because every representation of `H` is, by
  Maschke's theorem. If moreover `P` is open and `H ∩ P = 1`, then `Ind_H^G (X|_H)` is the space of
  locally constant functions from `P` to `X`, by
  `Representation.smoothVectorsCoindEquivLocallyConstant`. If `P` is normal, then this applies to
  every irreducible `X`.
* Suppose that `G` is itself a compact pro-`p` group. Then the inclusion of the constant functions
  into the locally constant functions `G → W` is an injective envelope of the trivial
  representation of `G` on `W`.

For the Iwahori subgroup `I` of `GL₂` of a local field with residue characteristic `p`, with `P` its
maximal normal pro-`p` subgroup and `H` the group of diagonal matrices with Teichmüller entries,
the first statement describes the injective envelope of a smooth character of `I`.

## Main results

* `Representation.isEssential_of_invariants_le`: a subrepresentation containing the invariants of a
  compact pro-`p` subgroup is essential.
* `TauCeti.SmoothRep.injective_of_neZero_natCard`: smooth representations of a finite group of order
  invertible in `k` are injective objects.
* `TauCeti.SmoothRep.injective_and_isEssentialMono_resIndAdjunction_unit_app`: the injective
  envelope of a representation on which `P` acts trivially.
* `TauCeti.SmoothRep.injective_and_isEssentialMono_resIndAdjunction_unit_app_of_isIrreducible`: the
  injective envelope of an irreducible representation, for `P` normal.
* `TauCeti.SmoothRep.injective_locallyConstantRep`: vector-valued locally constant functions on a
  compact group are an injective object, in any characteristic.
* `TauCeti.SmoothRep.injective_and_isEssentialMono_locallyConstantRepConst`: the injective envelope
  of a trivial representation of a compact pro-`p` group.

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

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **A subrepresentation containing the invariants of a pro-`p` subgroup is essential.** Let `ρ` be
a smooth representation in characteristic `p` and `P` a compact pro-`p` subgroup. A
subrepresentation which contains every vector fixed by `P` meets every nonzero subrepresentation,
since the latter has a nonzero vector fixed by `P`. -/
theorem isEssential_of_invariants_le {P : Subgroup G} [CompactSpace P] (hP : IsProP p P)
    {ρ : Representation k G V} [IsSmooth ρ] {S : Subrepresentation ρ}
    (hS : invariants (ρ.comp P.subtype) ≤ S.toSubmodule) : IsEssential S := by
  refine isEssential_iff.2 fun T hT ↦ ?_
  by_contra hne
  have : Nontrivial T.toSubmodule := Submodule.nontrivial_iff_ne_bot.2 fun h ↦
    hne (Subrepresentation.toSubmodule_injective h)
  refine invariants_ne_bot_of_isProP hP (T.toRepresentation.comp P.subtype)
    ((Submodule.eq_bot_iff _).2 fun t ht ↦ ?_)
  have htS : (t : V) ∈ S := hS fun x ↦ congrArg Subtype.val (ht x)
  exact Subtype.ext (Subrepresentation.mem_bot.1 (hT.le ⟨htS, t.property⟩))

end Representation

namespace TauCeti.SmoothRep

section Maschke

variable {k : Type u} [Field k] {H : Type v} [Group H] [TopologicalSpace H]
  [NeZero (Nat.card H : k)]

/-- **Maschke's theorem for smooth representations.** If the order of the finite group `H` is
invertible in the field `k`, then every smooth representation of `H` is an injective object. -/
theorem injective_of_neZero_natCard (V : SmoothRep.{w} k H) : Injective V where
  factors {X Y} g f _ := by
    obtain ⟨r, hr⟩ := f.hom.hom.exists_leftInverse_of_injective
      ((mono_iff_injective f).1 inferInstance)
    refine ⟨ObjectProperty.homMk (Rep.ofHom r) ≫ g, ?_⟩
    have hfr : f ≫ ObjectProperty.homMk (Rep.ofHom r) = 𝟙 X :=
      ObjectProperty.hom_ext _ (Rep.hom_ext hr)
    rw [← Category.assoc, hfr, Category.id_comp]

end Maschke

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
  have hval (x : X.obj) (g : G) :
      (((resIndAdjunction.{u, v, w} k H).unit.app X).hom.hom x).val.val g = X.obj.ρ g x := by
    rw [← Adjunction.homEquiv_id, resIndAdjunction_homEquiv_apply]
    exact resIndHomEquiv_apply_hom_hom_apply_val_val _ x g
  refine (isEssentialMono_iff _).2 ⟨fun x y hxy ↦ ?_,
    Representation.isEssential_of_invariants_le hP fun f hf ↦ ?_⟩
  · have h := (hval x 1).symm.trans ((congrArg (fun f ↦ f.val.val 1) hxy).trans (hval y 1))
    simpa using h
  · -- A `P`-invariant `f` has `f (h * y) = f h = h • f 1`, so it is the image of `f 1`.
    refine ⟨f.val.val 1, indFunctor_obj_ext fun g ↦ ?_⟩
    obtain ⟨h, hh, y, hy, rfl⟩ : g ∈ (H : Set G) * (P : Set G) := hHP ▸ Set.mem_univ g
    have h1 : f.val.val (h * y) = f.val.val h := congrArg (fun f ↦ f.val.val h) (hf ⟨y, hy⟩)
    have h2 : f.val.val (h * 1) = X.obj.ρ h (f.val.val 1) := f.val.property ⟨h, hh⟩ 1
    have h3 : X.obj.ρ y = 1 := hX hy
    refine (hval _ _).trans ?_
    rw [h1, ← mul_one h, h2, mul_one, map_mul, h3, mul_one]

/-- **An explicit injective envelope.** Let `P` be a compact pro-`p` subgroup of `G`, and `H` a
finite subgroup of order prime to `p` with `G = H * P`. Over a field of characteristic `p`, for a
smooth representation `X` of `G` on which `P` acts trivially, the map `X ⟶ Ind_H^G (X|_H)`,
`x ↦ (g ↦ g • x)`, is an injective envelope of `X` among smooth representations. -/
theorem injective_and_isEssentialMono_resIndAdjunction_unit_app {k : Type u} [Field k] [CharP k p]
    [NeZero (Nat.card H : k)] (hP : IsProP p P) (hHP : (H : Set G) * (P : Set G) = Set.univ)
    {X : SmoothRep.{max v w} k G} (hX : P ≤ X.obj.ρ.ker) :
    Injective ((indFunctor.{u, v, w} k H).obj
        ((resFunctor k (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj X)) ∧
      IsEssentialMono ((resIndAdjunction.{u, v, w} k H).unit.app X) :=
  have := injective_of_neZero_natCard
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
  injective_and_isEssentialMono_resIndAdjunction_unit_app hP hHP fun _ hg ↦
    hX.apply_eq_one_of_isProP P hP hg

section Trivial

variable [CompactSpace G] {k : Type u} [Field k] (W : Type (max v w)) [AddCommGroup W] [Module k W]

/-- **Locally constant functions on a compact group are injective.** The locally constant functions
on a compact group `G` with values in a vector space, with `G` acting by translation, are an
injective object among smooth representations: they are smoothly induced from the trivial
subgroup. -/
theorem injective_locallyConstantRep :
    Injective (of (locallyConstantRep k G G W) : SmoothRep.{max v w} k G) := by
  have : NeZero (Nat.card (⊥ : Subgroup G) : k) := by simpa using NeZero.one
  let σ : Representation k (⊥ : Subgroup G) W := Representation.trivial k _ W
  have : Injective (of σ : SmoothRep.{max v w} k (⊥ : Subgroup G)) :=
    injective_of_neZero_natCard _
  have : CompactSpace (⊤ : Subgroup G) := isCompact_iff_compactSpace.1 isCompact_univ
  let e := (σ.smoothVectorsCoindEquivLocallyConstant isOpen_univ
    Subgroup.isComplement'_bot_top).trans
      (LocallyConstant.congrLeftₗ k ((Homeomorph.Set.univ G).trans (Homeomorph.inv G)))
  have he (f : (σ.coind (⊥ : Subgroup G).subtype).smoothVectors.toSubmodule) (x : G) :
      e f x = f.val.val x⁻¹ :=
    σ.smoothVectorsCoindEquivLocallyConstant_apply _ _ f ⟨x⁻¹, Subgroup.mem_top _⟩
  refine Injective.of_iso (mkIso (V := (indFunctor.{u, v, w} k (⊥ : Subgroup G)).obj (of σ)) e
    fun g ↦ LinearMap.ext fun f ↦ LocallyConstant.ext fun x ↦ ?_)
    ((indFunctor k _).injective_obj _)
  refine (he _ x).trans
    (Eq.trans ?_ ((locallyConstantRep_apply g (e f) x).trans (he f (g⁻¹ • x))).symm)
  rw [smul_eq_mul, mul_inv_rev, inv_inv]
  exact indFunctor_obj_ρ_apply_val_val.{u, v, w} (of σ) g f x⁻¹

/-- **The injective envelope of a trivial representation of a pro-`p` group.** Let `G` be a compact
pro-`p` group and `W` a vector space over a field of characteristic `p`. The inclusion of `W`, as
the constant functions, in the locally constant functions from `G` to `W` is an injective envelope
of the trivial representation of `G` on `W`. -/
theorem injective_and_isEssentialMono_locallyConstantRepConst [CharP k p] (hG : IsProP p G) :
    Injective (of (locallyConstantRep k G G W) : SmoothRep.{max v w} k G) ∧
      IsEssentialMono (ObjectProperty.homMk (Rep.ofHom (locallyConstantRepConst k G G W)) :
        (of (Representation.trivial k G W) : SmoothRep.{max v w} k G) ⟶
          of (locallyConstantRep k G G W)) := by
  have : CompactSpace (⊤ : Subgroup G) := isCompact_iff_compactSpace.1 isCompact_univ
  refine ⟨injective_locallyConstantRep W, (isEssentialMono_iff _).2 ⟨fun x y hxy ↦ ?_,
    Representation.isEssential_of_invariants_le hG.top fun f hf ↦ ⟨f 1, ?_⟩⟩⟩
  · have h := (locallyConstantRepConst_apply x).symm.trans
      (hxy.trans (locallyConstantRepConst_apply y))
    simpa using congrArg (fun f ↦ f (1 : G)) h
  refine (locallyConstantRepConst_apply _).trans (LocallyConstant.ext fun x ↦ ?_)
  simpa using congrArg (fun f ↦ f x) (hf ⟨x, Subgroup.mem_top x⟩)

end Trivial

end TauCeti.SmoothRep
