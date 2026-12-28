/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Conjugation
public import TauCeti.RepresentationTheory.Induction.Clifford.Orbit.Basic
public import TauCeti.RingTheory.Semisimple.Multiplicity

/-!
# The constituents of a restriction to a normal subgroup share one hom-space dimension

Let `N` be a normal subgroup of `G` and let `ρ` be an irreducible representation of `G` on `V`.
Restricting `ρ` to `N` breaks it into irreducible constituents, and
`TauCeti/RepresentationTheory/Induction/Clifford/Orbit/Basic.lean` identifies *which* constituents
occur: they are the translates `Representation.conjSubrep ρ g σ` of any one of them, so they
form a single `G`-orbit.  This file supplies the other half of Clifford's theorem: they all have hom
spaces of **one common dimension**, which over a splitting field is their common multiplicity.

The quantity compared throughout is `Module.finrank k (S →ₗ[k[N]] M)`.  It is the classical
multiplicity of a simple `k[N]`-module `S` in `M` only when `k` splits `S`: in general it is the
multiplicity times `Module.finrank k` of the division ring `End_{k[N]}(S)`.  Accordingly
`TauCeti/RingTheory/Semisimple/Multiplicity.lean` identifies it with a count of the factors
isomorphic to `S` only for an algebraically closed `k`, a finite-dimensional `S` and a *finite*
decomposition of `M`, the case in which that division ring is `k` itself.  Everything below instead
compares two such dimensions for two constituents of the *same* restriction, and that comparison is
a transport statement rather than a counting one: it needs no decomposition of the restriction, no
algebraically closed field and no finiteness, so no such hypothesis is imposed, and the statements
say only that the dimensions agree.  Whenever `ρ` is irreducible and `V` is finite-dimensional the
restriction is semisimple
(`Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible`), so there is a
decomposition to count there; if in addition `k` splits the constituents, the common
dimension produced below is literally the classical multiplicity `e`.

What makes the transport work is the one identity Clifford theory runs on, `ρ g ∘ ρ n = ρ (g n g⁻¹)
∘ ρ g` (`Representation.apply_conjNormal_inv`, read in the other direction).  On the
restriction viewed as a module over `k[N]`, it says that translation by `ρ g`
(`Representation.asModuleConjEquiv`) is not `k[N]`-linear but **semilinear over the conjugation
automorphism** `MonoidAlgebra.conjNormalAlgAut k k N g` of `k[N]`
(`Representation.asModuleConjEquiv_smul`).  A single semilinear map would not act on hom
spaces at all; but conjugating a map `f` -- precomposing with translation by `ρ g` and postcomposing
with translation back by `ρ g⁻¹` -- twists it by `conjNormalAlgAut g` and then by
`conjNormalAlgAut g⁻¹`, and those two twists cancel.  So `Representation.conjHom` really does land
in `k[N]`-linear maps, and it is a `k`-linear isomorphism of hom spaces
(`Representation.conjHomEquiv`).

Combining the transport with the single-orbit theorem gives the common dimension: any two minimal
`N`-stable subspaces are translates of one another up to isomorphism, so their hom spaces have equal
dimension.  The same argument on the subspaces themselves, where the twist is invisible because only
the `k`-action is retained, shows that all the constituents have the same **dimension** as well;
there it is `Representation.conjSubrepEquiv` from `Clifford/Basic.lean` that does the work.

The decomposition of the restriction itself, into `e` copies of each conjugate of one constituent
indexed by the cosets of its inertia group, is not proved here: it is
`FDRep.exists_resFDRep_iso_cliffordSum` in `Clifford/Equivalence.lean`, and its character form is
`TauCeti.clifford_restrict_character` in `Clifford/Decomposition.lean`.

## Main definitions

* `Representation.asModuleConjEquiv`: translation by `ρ g`, as a `k`-linear automorphism of the
  restriction to `N` viewed as a `k[N]`-module.
* `Representation.conjSubrepMap`: translation restricted to a pair of `N`-subrepresentations that
  it maps into one another.
* `Representation.conjHom`, `Representation.conjHomₗ` and `Representation.conjHomEquiv`: the
  induced transport of hom spaces, as a function, as a `k`-linear map, and as a `k`-linear
  isomorphism.
* `Representation.conjSubrepLinearEquiv`: the transport of a `k[N]`-linear equivalence `σ ≃ τ`
  to one between the translates.

## Main statements

* `Representation.asModuleConjEquiv_smul`: translation is semilinear over
  `MonoidAlgebra.conjNormalAlgAut`.
* `Representation.nonempty_linearEquiv_conjSubrep_iff`: translating two `N`-subrepresentations by
  the same `g` preserves whether they are isomorphic.
* `Representation.finrank_linearMap_conjSubrep` and `Representation.finrank_asSubmodule_conjSubrep`:
  a translate has a hom space of the same dimension, and is itself of the same dimension.
* `Representation.finrank_linearMap_eq_of_isAtom`: **Clifford's theorem, multiplicity form** -- any
  simple `k[N]`-submodule of the restriction of an irreducible representation has a hom space of
  the same dimension as that of a given minimal `N`-stable subspace;
  `Representation.finrank_linearMap_eq_of_isAtom_of_isAtom` is the form comparing two minimal
  `N`-stable subspaces.  Over a splitting field this says that the constituents occur with the same
  multiplicity.
* `Representation.finrank_asSubmodule_eq_of_isAtom_of_isAtom`: they also all have the same
  dimension.
* `Representation.finrank_linearMap_pos` and `Representation.exists_forall_finrank_linearMap_eq`:
  over a finite-dimensional `V` that common dimension is a positive natural number `e`, which over
  a splitting field is the `e` of the classical statement `Res_N W ≅ e · ⨁ᵢ {}^{gᵢ} V`.

## Implementation notes

The `k[N]`-module carrying the restriction is `Representation.asModule (ρ.comp N.subtype)`, a type
synonym for `V`, and its constituents are presented as `Subrepresentation.asSubmodule` of atoms of
the lattice of `N`-subrepresentations, exactly as in `Orbit/Basic.lean`; the two presentations are
matched by `Subrepresentation.isSimpleModule_asSubmodule_iff`.  Because the synonym is not
syntactically `V`, translation is packaged as the bundled `asModuleConjEquiv` and not used as the
bare `ρ g`: that is what puts the `k[N]`-scalar actions in the statements below on the type where
they are found.

The declarations here extend Mathlib's `Representation` namespace, so they are declared into it
directly rather than into `TauCeti.Representation`, which would lose dot notation and be rejected by
`scripts/lint-dot-notation.py`.  The transport itself asks only for a commutative base semiring and
an additive commutative monoid; a field enters only where the single-orbit theorem of
`Orbit/Basic.lean` does.

## References

The mathematics is the classical argument of C. W. Curtis and I. Reiner, *Representation Theory of
Finite Groups and Associative Algebras*, §49.
-/

public section

open scoped MonoidAlgebra

open TauCeti

namespace Representation

open MonoidAlgebra (conjNormalAlgAut conjNormalAlgAut_single)

section Translate

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  {N : Subgroup G} [N.Normal] (ρ : Representation k G V)

/-- **Translation by `ρ g`**, read on the restriction to `N` viewed as a module over `k[N]`.  As a
map of `k`-modules it is an isomorphism, with inverse translation by `ρ g⁻¹`; it is *not*
`k[N]`-linear, only semilinear over `MonoidAlgebra.conjNormalAlgAut k k N g`
(`Representation.asModuleConjEquiv_smul`). -/
noncomputable def asModuleConjEquiv (g : G) :
    Representation.asModule (ρ.comp N.subtype) ≃ₗ[k]
      Representation.asModule (ρ.comp N.subtype) where
  toFun v := ρ g v
  map_add' x y := map_add (ρ g) x y
  map_smul' c x := map_smul (ρ g) c x
  invFun v := ρ g⁻¹ v
  left_inv v := ρ.inv_self_apply g v
  right_inv v := ρ.self_inv_apply g v

omit [N.Normal] in
/-- Translation is given by `ρ g`.  Not a `simp` lemma: rewriting with it moves a term off the
type synonym `Representation.asModule`, where the `k[N]`-action lives. -/
theorem asModuleConjEquiv_apply (g : G)
    (v : Representation.asModule (ρ.comp N.subtype)) :
    asModuleConjEquiv ρ (N := N) g v = ρ g v :=
  (rfl)

omit [N.Normal] in
/-- Translating back by `ρ g⁻¹` inverts translating by `ρ g`. -/
@[simp]
theorem asModuleConjEquiv_symm (g : G) :
    (asModuleConjEquiv ρ (N := N) g).symm = asModuleConjEquiv ρ (N := N) g⁻¹ :=
  LinearEquiv.ext fun _ => (rfl)

/-- **Translation is semilinear over conjugation.**  Moving a group-algebra scalar across
translation by `ρ g` conjugates it: this is the conjugation identity
`Representation.apply_conjNormal_inv`, read in the other direction and extended from the
basis to all of `k[N]` by linearity.  It is the reason a single translation does not act on
`k[N]`-linear maps, and the reason a conjugate pair of translations does. -/
@[simp]
theorem asModuleConjEquiv_smul (g : G) (a : k[N])
    (v : Representation.asModule (ρ.comp N.subtype)) :
    asModuleConjEquiv ρ (N := N) g (a • v)
      = conjNormalAlgAut k k N g a • asModuleConjEquiv ρ (N := N) g v := by
  -- `apply_conjNormal_inv` read in the other direction: acting by `n` and then by `g` is acting by
  -- `g` and then by the conjugate `g n g⁻¹`.
  have hconj : ∀ (n : N) (w : V), ρ g (ρ (n : G) w) = ρ (MulAut.conjNormal g n : G) (ρ g w) :=
    fun n w => by
      have h := ρ.apply_conjNormal_inv g (MulAut.conjNormal g n) w
      rwa [map_inv, MulAut.inv_apply_self] at h
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_smul, map_add, ha, hb]
  | single n c =>
    -- After `single_smul` both sides read on `V` again, through `ρ.asModuleEquiv`, which is
    -- `LinearEquiv.refl` and so disappears definitionally; there is no lemma to rewrite it away.
    rw [conjNormalAlgAut_single, asModuleConjEquiv_apply, Representation.single_smul,
      Representation.single_smul, map_smul]
    exact congrArg (fun w => c • w) (hconj n _)

end Translate

section Hom

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  {N : Subgroup G} [N.Normal] {ρ : Representation k G V}
  {σ τ : Subrepresentation (ρ.comp N.subtype)}

variable (ρ) in
/-- Translation by `ρ g`, restricted to a pair of `N`-subrepresentations that it maps into one
another: it sends a vector of `σ` to its translate, read as a vector of `τ`.  The target `τ` is an
explicit part of the data -- which translate is being landed in is part of what the map is -- and
`h` is the accompanying proof that the translate does land in it. -/
noncomputable def conjSubrepMap (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ) (x : σ.asSubmodule) :
    τ.asSubmodule :=
  -- `Representation.asModule (ρ.comp N.subtype)` is a type synonym for `V`, so `↑x` is a vector of
  -- `V` and `h` applies to it, and membership in `σ.asSubmodule` is membership in `σ`.  The latter
  -- is `Subrepresentation.mem_asSubmodule_iff`, but that lemma cannot be *rewritten* with here: it
  -- states the membership for an element of `V`, and these elements carry the synonym as their
  -- type, so only the definitional identification applies.
  ⟨asModuleConjEquiv ρ g x.val, h x.val x.property⟩

omit [N.Normal] in
/-- The underlying vector of a translated vector. -/
@[simp]
theorem coe_conjSubrepMap (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ) (x : σ.asSubmodule) :
    (conjSubrepMap ρ g h x : Representation.asModule (ρ.comp N.subtype))
      = asModuleConjEquiv ρ g x.val :=
  (rfl)

omit [N.Normal] in
/-- Translation on subrepresentations takes `0` to `0`. -/
@[simp]
theorem conjSubrepMap_zero (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ) :
    conjSubrepMap ρ g h 0 = 0 :=
  Subtype.ext (by simp)

omit [N.Normal] in
/-- Translation on subrepresentations is additive. -/
@[simp]
theorem conjSubrepMap_add (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ) (x y : σ.asSubmodule) :
    conjSubrepMap ρ g h (x + y) = conjSubrepMap ρ g h x + conjSubrepMap ρ g h y :=
  Subtype.ext (by simp)

/-- Translation on subrepresentations is semilinear over conjugation. -/
@[simp]
theorem conjSubrepMap_smul (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ) (a : k[N]) (x : σ.asSubmodule) :
    conjSubrepMap ρ g h (a • x) = conjNormalAlgAut k k N g a • conjSubrepMap ρ g h x :=
  Subtype.ext (by simp)

omit [N.Normal] in
/-- Translating and translating back is the identity on `σ`. -/
@[simp]
theorem conjSubrepMap_inv_self_apply (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ)
    (h' : ∀ v ∈ τ, ρ g⁻¹ v ∈ σ) (x : σ.asSubmodule) :
    conjSubrepMap ρ g⁻¹ h' (conjSubrepMap ρ g h x) = x :=
  Subtype.ext (ρ.inv_self_apply g _)

omit [N.Normal] in
/-- Translating back and translating is the identity on `τ`. -/
@[simp]
theorem conjSubrepMap_self_inv_apply (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ)
    (h' : ∀ v ∈ τ, ρ g⁻¹ v ∈ σ) (y : τ.asSubmodule) :
    conjSubrepMap ρ g h (conjSubrepMap ρ g⁻¹ h' y) = y :=
  Subtype.ext (ρ.self_inv_apply g _)

variable (ρ) in
/-- **Transporting a hom space along a translation.**  Precomposing with translation by `ρ g` and
postcomposing with translation back by `ρ g⁻¹` turns a `k[N]`-linear map out of `τ` into one out of
`σ`.  Each translation is only semilinear over `k[N]`, but the two twists are
`conjNormalAlgAut g` and `conjNormalAlgAut g⁻¹`, which cancel, so the composite is `k[N]`-linear
again. -/
noncomputable def conjHom (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ)
    (f : τ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) :
    σ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype) where
  toFun x := asModuleConjEquiv ρ g⁻¹ (f (conjSubrepMap ρ g h x))
  map_add' x y := by simp
  map_smul' a x := by simp

/-- Evaluation of a transported map. -/
@[simp]
theorem conjHom_apply (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ)
    (f : τ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype))
    (x : σ.asSubmodule) :
    conjHom ρ g h f x = asModuleConjEquiv ρ g⁻¹ (f (conjSubrepMap ρ g h x)) :=
  (rfl)

variable (ρ) in
/-- `Representation.conjHom` bundled as a `k`-linear map of hom spaces. -/
noncomputable def conjHomₗ (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ) :
    (τ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) →ₗ[k]
      (σ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) where
  toFun := conjHom ρ g h
  map_add' f₁ f₂ := LinearMap.ext fun x => by
    simp only [conjHom_apply, LinearMap.add_apply, map_add]
  map_smul' c f := LinearMap.ext fun x => by
    simp only [conjHom_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- The bundled transport is the unbundled one. -/
@[simp]
theorem conjHomₗ_apply (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ)
    (f : τ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) :
    conjHomₗ ρ g h f = conjHom ρ g h f :=
  (rfl)

variable (ρ) in
/-- **The hom spaces out of two translates are `k`-linearly isomorphic.**  Translation by `ρ g`
identifies the space of `k[N]`-linear maps out of `τ` with the space of `k[N]`-linear maps out of
`σ`, with inverse the transport along translation by `ρ g⁻¹`. -/
noncomputable def conjHomEquiv (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ) (h' : ∀ v ∈ τ, ρ g⁻¹ v ∈ σ) :
    (τ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) ≃ₗ[k]
      (σ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) :=
  LinearEquiv.ofLinearMap (conjHomₗ ρ g h) (conjHomₗ ρ g⁻¹ h')
    (LinearMap.ext fun f => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, conjHomₗ_apply, LinearMap.id_apply, conjHom_apply, inv_inv,
        conjSubrepMap_inv_self_apply]
      exact ρ.inv_self_apply g _)
    (LinearMap.ext fun f => LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, conjHomₗ_apply, LinearMap.id_apply, conjHom_apply, inv_inv,
        conjSubrepMap_self_inv_apply]
      exact ρ.self_inv_apply g _)

/-- Evaluation of the transport isomorphism. -/
@[simp]
theorem conjHomEquiv_apply (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ) (h' : ∀ v ∈ τ, ρ g⁻¹ v ∈ σ)
    (f : τ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) :
    conjHomEquiv ρ g h h' f = conjHom ρ g h f :=
  (rfl)

/-- The inverse of the transport isomorphism is the transport along translation by `ρ g⁻¹`. -/
@[simp]
theorem conjHomEquiv_symm_apply (g : G) (h : ∀ v ∈ σ, ρ g v ∈ τ) (h' : ∀ v ∈ τ, ρ g⁻¹ v ∈ σ)
    (f : σ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) :
    (conjHomEquiv ρ g h h').symm f = conjHom ρ g⁻¹ h' f :=
  (rfl)

variable (ρ) in
/-- **Translating a `k[N]`-linear equivalence.** An equivalence `e : σ ≃ τ` of `k[N]`-submodules
of the restriction gives one between the translates `conjSubrep ρ g σ` and `conjSubrep ρ g τ`:
translate back by `ρ g⁻¹`, apply `e`, and translate by `ρ g`. Each translation is only semilinear
over conjugation, and the two twists cancel. -/
noncomputable def conjSubrepLinearEquiv (g : G) (e : σ.asSubmodule ≃ₗ[k[N]] τ.asSubmodule) :
    (conjSubrep ρ g σ).asSubmodule ≃ₗ[k[N]] (conjSubrep ρ g τ).asSubmodule where
  toFun x := conjSubrepMap ρ g (fun _ hv ↦ mem_conjSubrep_iff.mpr (by rwa [ρ.inv_self_apply]))
    (e (conjSubrepMap ρ g⁻¹ (fun _ hv ↦ mem_conjSubrep_iff.mp hv) x))
  invFun y := conjSubrepMap ρ g (fun _ hv ↦ mem_conjSubrep_iff.mpr (by rwa [ρ.inv_self_apply]))
    (e.symm (conjSubrepMap ρ g⁻¹ (fun _ hv ↦ mem_conjSubrep_iff.mp hv) y))
  map_add' x y := by simp
  map_smul' a x := by
    simp only [conjSubrepMap_smul, map_smul, RingHom.id_apply, ← AlgEquiv.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, AlgEquiv.one_apply]
  left_inv x := by simp
  right_inv y := by simp

/-- The translated equivalence sends `x` to `ρ g (e (ρ g⁻¹ x))`. -/
@[simp]
theorem coe_conjSubrepLinearEquiv_apply (g : G) (e : σ.asSubmodule ≃ₗ[k[N]] τ.asSubmodule)
    (x : (conjSubrep ρ g σ).asSubmodule) :
    (conjSubrepLinearEquiv ρ g e x : Representation.asModule (ρ.comp N.subtype)) =
      asModuleConjEquiv ρ g (e (conjSubrepMap ρ g⁻¹ (fun _ hv ↦ mem_conjSubrep_iff.mp hv) x)) :=
  (rfl)

/-- The inverse of the translated equivalence sends `y` to `ρ g (e.symm (ρ g⁻¹ y))`. -/
@[simp]
theorem coe_conjSubrepLinearEquiv_symm_apply (g : G) (e : σ.asSubmodule ≃ₗ[k[N]] τ.asSubmodule)
    (y : (conjSubrep ρ g τ).asSubmodule) :
    ((conjSubrepLinearEquiv ρ g e).symm y : Representation.asModule (ρ.comp N.subtype)) =
      asModuleConjEquiv ρ g
        (e.symm (conjSubrepMap ρ g⁻¹ (fun _ hv ↦ mem_conjSubrep_iff.mp hv) y)) :=
  (rfl)

variable (ρ) in
/-- Translating two `N`-subrepresentations by the same `g` does not change whether they are
isomorphic as representations of `N`. -/
theorem nonempty_linearEquiv_conjSubrep_iff (g : G) (σ τ : Subrepresentation (ρ.comp N.subtype)) :
    Nonempty ((conjSubrep ρ g σ).asSubmodule ≃ₗ[k[N]] (conjSubrep ρ g τ).asSubmodule) ↔
      Nonempty (σ.asSubmodule ≃ₗ[k[N]] τ.asSubmodule) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨conjSubrepLinearEquiv ρ g e⟩⟩
  exact ⟨(LinearEquiv.ofEq _ _
      (congrArg Subrepresentation.asSubmodule (conjSubrep_inv_conjSubrep g σ))).symm.trans
    ((conjSubrepLinearEquiv ρ g⁻¹ e).trans (LinearEquiv.ofEq _ _
      (congrArg Subrepresentation.asSubmodule (conjSubrep_inv_conjSubrep g τ))))⟩

end Hom

section Conjugate

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  {N : Subgroup G} [N.Normal] (ρ : Representation k G V)

/-- **A translate has a hom space of the same dimension.**  The hom space out of
`conjSubrep ρ g σ` and the hom space out of `σ` have the same dimension over `k`.  No
irreducibility, finiteness or algebraic closedness is involved: this is transport along
translation.  For an atom over a splitting field the dimension is the multiplicity of the
constituent, and the statement then says that a translate occurs with the same multiplicity. -/
@[simp]
theorem finrank_linearMap_conjSubrep (g : G) (σ : Subrepresentation (ρ.comp N.subtype)) :
    Module.finrank k
        ((conjSubrep ρ g σ).asSubmodule →ₗ[k[N]]
          Representation.asModule (ρ.comp N.subtype))
      = Module.finrank k
        (σ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) :=
  (conjHomEquiv ρ g
    (fun _ hv => mem_conjSubrep_iff.mpr (by rwa [Representation.inv_self_apply]))
    (fun _ hv => mem_conjSubrep_iff.mp hv)).finrank_eq

/-- **A translate has the same dimension.**  This is the `k`-linear content of
`Representation.conjSubrepEquiv`, whose underlying map is again translation by `ρ g`. -/
@[simp]
theorem finrank_asSubmodule_conjSubrep (g : G) (σ : Subrepresentation (ρ.comp N.subtype)) :
    Module.finrank k ↥(conjSubrep ρ g σ).asSubmodule = Module.finrank k ↥σ.asSubmodule :=
  -- `conjSubrepEquiv` is an equivalence of the `toSubmodule` carriers, which are `k`-subspaces of
  -- `V`, whereas the statement is about the `asSubmodule` carriers, which are `k[N]`-submodules of
  -- the type synonym `Representation.asModule (ρ.comp N.subtype)`.  The two carriers are the same
  -- subset of the same type, and their `Module k` structures -- `Submodule.module` on one side and
  -- `Submodule.module'` on the other -- both restrict the ambient `k`-action, so the two dimensions
  -- being compared here are definitionally the ones the equivalence relates.
  ((conjSubrepEquiv ρ g σ).toLinearEquiv).finrank_eq.symm

end Conjugate

section Clifford

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {N : Subgroup G} [N.Normal] (ρ : Representation k G V)

/-- **Clifford's theorem, multiplicity form.**  Every simple `k[N]`-submodule of the restriction of
an irreducible representation has a hom space of the same dimension as that of a given minimal
`N`-stable subspace; over a splitting field this says that the two constituents occur in the
restriction with the same multiplicity.  By the single-orbit theorem the submodule is isomorphic to
a translate of the subspace, and a translate transports. -/
theorem finrank_linearMap_eq_of_isAtom [ρ.IsIrreducible]
    {σ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ)
    (T : Submodule k[N] (Representation.asModule (ρ.comp N.subtype)))
    [IsSimpleModule k[N] T] :
    Module.finrank k (T →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype))
      = Module.finrank k
        (σ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) := by
  obtain ⟨g, ⟨e⟩⟩ := exists_nonempty_linearEquiv_asSubmodule_conjSubrep ρ hσ T
  rw [(LinearEquiv.congrLeft
      (Representation.asModule (ρ.comp N.subtype)) k e).finrank_eq,
    finrank_linearMap_conjSubrep]

/-- **Clifford's theorem, multiplicity form, for two minimal subspaces.**  The hom spaces of any
two minimal `N`-stable subspaces of an irreducible representation have the same dimension; over a
splitting field this says that the two constituents occur in the restriction with the same
multiplicity. -/
theorem finrank_linearMap_eq_of_isAtom_of_isAtom [ρ.IsIrreducible]
    {σ τ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ) (hτ : IsAtom τ) :
    Module.finrank k (σ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype))
      = Module.finrank k
        (τ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) :=
  have := Subrepresentation.isSimpleModule_asSubmodule_iff.mpr hσ
  finrank_linearMap_eq_of_isAtom ρ hτ σ.asSubmodule

/-- **The constituents all have the same dimension.**  The companion of the multiplicity statement:
by the single-orbit theorem the minimal `N`-stable subspaces of an irreducible representation are
translates of one another up to isomorphism, and translation is a `k`-linear isomorphism. -/
theorem finrank_asSubmodule_eq_of_isAtom_of_isAtom [ρ.IsIrreducible]
    {σ τ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ) (hτ : IsAtom τ) :
    Module.finrank k ↥σ.asSubmodule = Module.finrank k ↥τ.asSubmodule := by
  obtain ⟨g, ⟨e⟩⟩ := exists_nonempty_linearEquiv_conjSubrep ρ hσ hτ
  rw [← finrank_asSubmodule_conjSubrep ρ g σ, ← (e.restrictScalars k).finrank_eq]

omit [N.Normal] in
/-- **A nonzero `N`-subrepresentation has a positive-dimensional hom space.**  This is
`TauCeti.finrank_linearMap_pos_of_ne_bot` read on the restriction; for an atom over a splitting
field it says that the constituent occurs with positive multiplicity. -/
theorem finrank_linearMap_pos [FiniteDimensional k V] {σ : Subrepresentation (ρ.comp N.subtype)}
    (hσ : σ ≠ ⊥) :
    0 < Module.finrank k
      (σ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) := by
  refine finrank_linearMap_pos_of_ne_bot fun hc => hσ ?_
  -- `asSubmodule` is the order isomorphism `subrepresentationSubmoduleOrderIso`, so it
  -- reflects `⊥`.
  refine Subrepresentation.subrepresentationSubmoduleOrderIso.injective ?_
  rw [Subrepresentation.subrepresentationSubmoduleOrderIso.map_bot,
    Subrepresentation.subrepresentationSubmoduleOrderIso_apply]
  exact hc

/-- **Clifford's theorem, the common multiplicity.**  For a finite-dimensional irreducible `ρ`
there is a positive natural number `e` such that the hom space of every irreducible
`N`-constituent of the restriction has dimension `e`.  The restriction is semisimple
(`Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible`), so over a splitting
field this `e` is the `e` of the classical decomposition `Res_N W ≅ e · ⨁ᵢ {}^{gᵢ} V`. -/
theorem exists_forall_finrank_linearMap_eq [ρ.IsIrreducible] [FiniteDimensional k V] :
    ∃ e : ℕ, 0 < e ∧ ∀ σ : Subrepresentation (ρ.comp N.subtype), IsAtom σ →
      Module.finrank k
        (σ.asSubmodule →ₗ[k[N]] Representation.asModule (ρ.comp N.subtype)) = e := by
  obtain ⟨σ₀, hσ₀, -⟩ := exists_isAtom_forall_nonempty_linearEquiv_conjSubrep ρ (N := N)
  exact ⟨_, finrank_linearMap_pos ρ hσ₀.1,
    fun σ hσ => finrank_linearMap_eq_of_isAtom_of_isAtom ρ hσ hσ₀⟩

end Clifford

end Representation
