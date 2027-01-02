/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Module.Injective
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Semisimple

/-!
# Maschke's theorem for intertwining maps

Mathlib states Maschke's theorem for modules over the group algebra: over a field in which the
order of the finite group `G` is invertible, a `k[G]`-linear injection has a `k[G]`-linear left
inverse (`MonoidAlgebra.exists_leftInverse_of_injective`).  This file reads that statement through
Mathlib's dictionary `Representation.IntertwiningMap.equivLinearMapAsModule` between intertwining
maps and `k[G]`-linear maps of the attached modules, so that it applies to representations as they
are usually given, without passing to `Representation.asModule`. It also gives a splitting of every
short exact sequence in `Rep k G` and `FDRep k G`, the categorical form used to compare split and
exact Grothendieck rings. Over a commutative ring in which the order of `G` is invertible, the same
averaging argument extends intertwining maps to a representation whose underlying module is
injective.

The form recorded here is the one used to compare the two meanings of "a constituent of `ρ`": an
irreducible `σ` that embeds in `ρ` is also a quotient of `ρ`, because the embedding splits.

## Main statements

* `Representation.IntertwiningMap.exists_leftInverse_of_injective`: an injective intertwining map
  has an intertwining left inverse.
* `Representation.IntertwiningMap.exists_comp_eq_of_injective`: an intertwining map to a
  representation on an injective module extends along an injective intertwining map.
* `TauCeti.Rep.nonempty_splitting_of_shortExact`: a short exact sequence in `Rep` splits.
* `TauCeti.FDRep.nonempty_splitting_of_shortExact`: a short exact sequence in `FDRep` splits.
* `Representation.finrank_intertwiningMap_comm`: intertwining-space dimension is symmetric for
  finite-dimensional representations.
* `Representation.asAlgebraHom_apply_eq_zero_of_mem_center`: if `a ∈ k[G]` acts as zero in every
  finite-dimensional representation where the central element `b` does, then `b` kills no non-zero
  vector `a y`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Chapter 1.
* `Representation.asAlgebraHom_apply_eq_zero_of_mem_center` is adapted from
  `New.IsClassFunction.exists_eq_mul_groupAlgElem_mul` in
  `src/Lib/General/Groups/CharacterTheory.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), which works
  over `ℂ` with the Wedderburn decomposition of `ℂ[G]`.
-/

public section

open scoped MonoidAlgebra

namespace Representation.IntertwiningMap

variable {k G V W : Type*} [Field k] [Group G] [NeZero (Nat.card G : k)]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- **Maschke's theorem for intertwining maps.**  Over a field in which the order of the finite
group `G` is invertible, an injective intertwining map `f : ρ → σ` has an intertwining left
inverse `p : σ → ρ`, that is, `p ∘ f = id`. -/
theorem exists_leftInverse_of_injective (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    ∃ p : IntertwiningMap σ ρ, p.comp f = IntertwiningMap.id ρ := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ NeZero.ne (Nat.card G : k) (by simp [h])
  let e := IntertwiningMap.equivLinearMapAsModule ρ σ
  obtain ⟨q, hq⟩ := MonoidAlgebra.exists_leftInverse_of_injective (e f)
    (LinearMap.ker_eq_bot.mpr hf)
  let e' := IntertwiningMap.equivLinearMapAsModule σ ρ
  let p := e'.symm q
  refine ⟨p, IntertwiningMap.ext (LinearMap.ext fun v => ?_)⟩
  rw [IntertwiningMap.coe_toLinearMap, IntertwiningMap.comp_apply,
    IntertwiningMap.coe_toLinearMap, IntertwiningMap.id_apply]
  have hef : e f (ρ.asModuleEquiv.symm v) = σ.asModuleEquiv.symm (f v) := by
    apply σ.asModuleEquiv.eq_symm_apply.mpr
    rw [IntertwiningMap.equivLinearMapAsModule_apply,
      Representation.asModuleEquiv_symm_apply]
    -- `f v` is read as an element of `σ.asModule`, where `asModuleEquiv` evaluates.
    exact Representation.asModuleEquiv_apply (show σ.asModule from f v)
  have hqv := congrArg (fun l => ρ.asModuleEquiv (l (ρ.asModuleEquiv.symm v))) hq
  rw [LinearMap.comp_apply, hef, LinearMap.id_apply, LinearEquiv.apply_symm_apply] at hqv
  calc
    p (f v) = ρ.asModuleEquiv (q (σ.asModuleEquiv.symm (f v))) := by
      simpa only [p, e'] using
        (IntertwiningMap.equivLinearMapAsModule_symm_apply q (f v))
    _ = v := hqv

section Injective

universe w

variable {k G : Type*} [CommRing k] [Group G] {U V W : Type w} [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G U} {σ : Representation k G V} {τ : Representation k G W}

/-- **Maschke's theorem over a commutative ring, as an extension property.** If the order of `G` is
invertible in `k` and `W` is an injective `k`-module, then every intertwining map `ρ → τ` to a
representation on `W` extends along an injective intertwining map `f : ρ → σ`: the map
`Hom(V, W) → Hom(U, W)` of restriction along `f` is surjective, hence so is the map it induces on
invariants. -/
theorem exists_comp_eq_of_injective (hG : IsUnit (Nat.card G : k)) [Module.Injective k W]
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) (g : IntertwiningMap ρ τ) :
    ∃ h : IntertwiningMap σ τ, h.comp f = g := by
  cases subsingleton_or_nontrivial k
  · have := Module.subsingleton k W
    exact ⟨0, IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ hG.ne_zero (by simp [h])
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  have := hG.invertible
  -- Precomposition with `f` is a surjective map of representations `Hom(V, W) → Hom(U, W)`, so the
  -- invariant element `g` of the target lifts to an invariant element of the source.
  have hs : Function.Surjective (f.lcomp τ) := fun l ↦
    (Module.Injective.out f.toLinearMap hf l).imp fun h hh ↦
      (f.lcomp_apply τ h).trans (LinearMap.ext hh)
  obtain ⟨h, hh⟩ := Rep.invariantsFunctor_map_surjective (Rep.ofHom (f.lcomp τ)) hs
    ((invariantsEquivIntertwiningMap ρ τ).symm g)
  have key : h.val ∘ₗ f.toLinearMap = g.toLinearMap := by
    rw [← f.lcomp_apply τ, ← Rep.hom_ofHom (f.lcomp τ), ← Rep.invariantsFunctor_map_hom_apply_coe,
      hh]
    -- The inverse of `invariantsEquivIntertwiningMap` keeps the linear map, by definition.
    rfl
  -- `invariantsEquivIntertwiningMap` also keeps the underlying linear map, by definition.
  exact ⟨invariantsEquivIntertwiningMap σ τ h, IntertwiningMap.toLinearMap_injective _ _ <|
    (IntertwiningMap.comp_toLinearMap _ _ _ _ f).trans key⟩

end Injective

end Representation.IntertwiningMap

namespace Representation

section Central

universe u

variable {k G : Type*} [Field k] [Group G] [NeZero (Nat.card G : k)]
  {V : Type u} [AddCommGroup V] [Module k V]

/-- **A central element kills no non-zero vector in the image of `a`.** Let `G` be finite with
order invertible in `k`, `b` central in `k[G]`, and `a ∈ k[G]` act as zero in every
finite-dimensional representation in which `b` acts as zero. If `b` kills `a y`, then `a y = 0`. -/
theorem asAlgebraHom_apply_eq_zero_of_mem_center (σ : Representation k G V)
    {a b : MonoidAlgebra k G}
    (hb : b ∈ Subalgebra.center k (MonoidAlgebra k G))
    (hab : ∀ (U : Type u) [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      (τ : Representation k G U), τ.asAlgebraHom b = 0 → τ.asAlgebraHom a = 0)
    {y : V} (h : σ.asAlgebraHom b (σ.asAlgebraHom a y) = 0) : σ.asAlgebraHom a y = 0 := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ NeZero.ne (Nat.card G : k) (by simp [h])
  set U := cyclicSubrepresentation σ y
  have : FiniteDimensional k U.toSubmodule := by
    rw [toSubmodule_cyclicSubrepresentation]
    exact FiniteDimensional.span_of_finite k (Set.finite_range _)
  have hb' : b ∈ Submonoid.center (MonoidAlgebra k G) :=
    Submonoid.mem_center_iff.2 (Subalgebra.mem_center_iff.1 hb)
  set W₀ := (IntertwiningMap.centralAlgebraMul U.toRepresentation hb').ker
  obtain ⟨W₁, hc⟩ := exists_isCompl W₀
  have hc' := Subrepresentation.isCompl_toSubmodule.2 hc
  have hy : y ∈ U.toSubmodule := mem_cyclicSubrepresentation_self y
  obtain ⟨y₀, hy₀, y₁, hy₁, hsum⟩ :=
    Submodule.mem_sup.1 (hc'.sup_eq_top ▸ Submodule.mem_top (x := (⟨y, hy⟩ : U.toSubmodule)))
  -- `a` kills `W₀`, as `b` does.
  have h₀ : U.toRepresentation.asAlgebraHom a y₀ = 0 := by
    have hW₀ : W₀.toRepresentation.asAlgebraHom b = 0 := by
      ext x
      have hx := (IntertwiningMap.mem_ker _ _ _ _).1 x.property
      rw [IntertwiningMap.centralAlgebraMul_apply] at hx
      simpa [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply] using
        congrArg Subtype.val hx
    simpa [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply] using
      congrArg Subtype.val (LinearMap.congr_fun (hab _ _ hW₀) ⟨y₀, hy₀⟩)
  set x := U.toRepresentation.asAlgebraHom a ⟨y, hy⟩
  have hx₁ : x ∈ W₁.toSubmodule := by
    have hxy : x = U.toRepresentation.asAlgebraHom a y₁ := by
      -- `x` abbreviates the image of `y`.
      change U.toRepresentation.asAlgebraHom a ⟨y, hy⟩ = _
      rw [← hsum, map_add, h₀, zero_add]
    rw [hxy]
    have := (W₁.toRepresentation.asAlgebraHom a ⟨y₁, hy₁⟩).property
    rwa [W₁.coe_toRepresentation_asAlgebraHom_apply] at this
  have hx₀ : x ∈ W₀.toSubmodule := by
    refine (IntertwiningMap.mem_ker _ _ _ _).2 ?_
    rw [IntertwiningMap.centralAlgebraMul_apply]
    refine Subtype.val_injective ?_
    simpa [x, Subrepresentation.coe_toRepresentation_asAlgebraHom_apply] using h
  have hx : x = 0 := Submodule.disjoint_def.1 hc'.disjoint x hx₀ hx₁
  simpa [x, Subrepresentation.coe_toRepresentation_asAlgebraHom_apply] using
    congrArg Subtype.val hx

end Central

section Finrank

variable {k G V W : Type*} [Field k] [Group G] [NeZero (Nat.card G : k)]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [FiniteDimensional k V] [FiniteDimensional k W]

/-- When the finite group order is invertible, the spaces of intertwining maps in the two
directions between finite-dimensional representations have equal dimension. -/
theorem finrank_intertwiningMap_comm (ρ : Representation k G V) (σ : Representation k G W) :
    Module.finrank k (IntertwiningMap ρ σ) = Module.finrank k (IntertwiningMap σ ρ) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ NeZero.ne (Nat.card G : k) (by simp [h])
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr inferInstance
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mpr inferInstance
  exact ρ.finrank_intertwiningMap_comm_of_isSemisimpleRepresentation σ

end Finrank

end Representation

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v w

variable {k : Type u} {G : Type v} [Field k] [Group G] [NeZero (Nat.card G : k)]

namespace Rep

/-- Every short exact sequence of representations splits when the group
order is invertible in the coefficient field. -/
theorem nonempty_splitting_of_shortExact {S : ShortComplex (Rep.{w} k G)}
    (hS : S.ShortExact) : Nonempty S.Splitting := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ NeZero.ne (Nat.card G : k) (by simp [h])
  have := hS.mono_f
  obtain ⟨r, hr⟩ := S.f.hom.exists_leftInverse_of_injective
    ((Rep.mono_iff_injective S.f).mp inferInstance)
  refine ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact
    (ConcreteCategory.ofHom r) ?_ hS.epi_g⟩
  apply Rep.hom_ext
  simpa only [Rep.hom_comp, ConcreteCategory.hom_ofHom, Rep.hom_id] using hr

end Rep

namespace FDRep

/-- Every short exact sequence of finite-dimensional representations splits when the group
order is invertible in the coefficient field. -/
theorem nonempty_splitting_of_shortExact {S : ShortComplex (FDRep k G)}
    (hS : S.ShortExact) : Nonempty S.Splitting := by
  let F := forget₂ (FDRep k G) (Rep k G)
  obtain ⟨s⟩ := Rep.nonempty_splitting_of_shortExact (hS.map_of_exact F)
  refine ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact
    (F.preimage s.r) ?_ hS.epi_g⟩
  apply F.map_injective
  rw [F.map_comp, F.map_preimage, F.map_id]
  exact s.f_r

end FDRep

end TauCeti
