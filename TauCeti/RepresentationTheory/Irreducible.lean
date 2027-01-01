/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Subrepresentation
public import Mathlib.RingTheory.SimpleModule.Rank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
-- Private: the range of a representation's monoid-algebra action is used only inside proofs.
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Irreducible.Density
-- Private: the general finrank-one simplicity criterion is used only inside a proof.
import TauCeti.RingTheory.SimpleModule.Endomorphism
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.SimpleModule.Basic

/-!
# Criteria for irreducibility

This file collects criteria for recognising irreducible representations without inspecting their
subrepresentations one by one, together with existence, density, and Schur lemmas for
finite-dimensional representations.

A representation on a one-dimensional vector space is irreducible, whatever the group and however
it acts: a subrepresentation is in particular a subspace, and a line has only the two trivial
subspaces.  Nontriviality, the other half of irreducibility, is the same dimension count.  This is
how the smallest representations of a group are recognised as irreducible without knowing anything
about the group -- the trivial representation, a character, a sign.

The second criterion turns a lattice-theoretic statement about a fixed ambient representation into
a statement about a subrepresentation on its own: a subrepresentation that is an **atom** of the
lattice of subrepresentations carries an irreducible representation.  Irreducibility of a
subrepresentation `σ` of `ρ` is a statement about the subrepresentations of `σ.toRepresentation`,
one level down from `ρ`, whereas minimality is a statement inside the lattice attached to `ρ`; the
translation between them is the correspondence sending a subrepresentation of `σ.toRepresentation`
to its image in `ρ` under the inclusion of `σ.toSubmodule`.  In practice the atom form is the one
that gets proved -- one exhibits an invariant subspace of the ambient representation and shows it
has no proper nonzero invariant subspace -- and the irreducibility form is the one that gets used.
For the restriction of `ρ` to a subspace `W` that every `ρ g` maps into itself (Mathlib's
`Representation.subrepresentation`) the criterion is also stated with submodules of `V` only: the
restriction is irreducible when `W` is not zero and every submodule of `W` that every `ρ g` maps
into itself is zero or `W`.  This form applies when the invariant submodules of `V` are known, for
instance from a computation of the commutant of `ρ`.

At the other extreme, a representation on a nonzero space `V` whose algebra map exhausts
`End k V` is irreducible, because a nonzero vector space is a simple module over its own
endomorphism ring, so a nonzero vector can be carried to any other.  This is the criterion a matrix
block of a semisimple group algebra is recognised as irreducible by.  It applies equally to a
monoid acting on a nonzero space through an algebra that it spans, such as a compact real form of a
group acting through a complex algebra: invariant subspaces and intertwiners of a spanning set of
an algebra are those of the whole algebra.

## Main results

* `Representation.IsIrreducible.nontrivial`: an irreducible representation has a nonzero
  carrier.
* `Representation.IsIrreducible.of_comp`: a representation whose pullback along a monoid
  homomorphism is irreducible is irreducible.
* `Representation.IsIrreducible.finrank_pos`: a finite-dimensional irreducible
  representation has positive dimension.
* `Representation.IsIrreducible.natCast_finrank_ne_zero`: in characteristic zero that
  dimension is nonzero, hence invertible, in the base field.
* `Representation.isIrreducible_of_finrank_eq_one`: a line is irreducible.
* `Representation.isIrreducible_of_linearEquiv`: irreducibility transports along an
  equivariant linear equivalence.
* `Representation.Equiv.isIrreducible`: the same for Mathlib's bundled `Representation.Equiv`.
* `Representation.not_isIrreducible_prod`: a product of two nonzero representations is not
  irreducible.
* `Representation.IsIrreducible.nonempty_equiv_of_ne_zero`: a nonzero intertwining map between
  irreducible representations makes them equivalent.
* `Representation.isIrreducible_toRepresentation_of_isAtom`: an atom of the lattice of
  subrepresentations carries an irreducible representation.
* `Representation.isIrreducible_subrepresentation_of_forall_eq_bot_or_eq`: the same criterion
  for the restriction to an invariant submodule, in terms of the invariant submodules it contains.
* `Representation.isIrreducible_of_asAlgebraHom_surjective`: a representation on a nonzero space
  whose algebra map exhausts the endomorphisms is irreducible.
* `AlgHom.isIrreducible_toMonoidHom_comp_of_span_eq_top`: so a monoid acting on a nonzero space
  through a spanning image in an algebra whose action exhausts the endomorphisms acts
  irreducibly.
* `Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one`: a semisimple
  representation whose equivariant endomorphisms are the scalars is irreducible.
* `Representation.isIrreducible_iff_finrank_intertwiningMap_self_eq_one`: over an algebraically
  closed field and for a finite-dimensional semisimple representation this is an equivalence,
  Schur's lemma giving the converse.
* `Representation.IsIrreducible.eq_one_or_eq_neg_one_of_commute_of_mul_self_eq_one`: the
  operator form of the next lemma.
* `Representation.IsIrreducible.eq_one_or_eq_neg_one_of_mul_self_eq_one`: Schur's lemma for an
  involutive equivariant endomorphism, over any field.
* `Representation.asAlgebraHom_surjective_of_algebraMap_intertwiningMap_surjective`: over any
  field, a finite-dimensional irreducible representation whose equivariant endomorphisms are the
  scalars exhausts the endomorphisms, that is, it is absolutely irreducible;
  `Representation.span_range_eq_top_of_algebraMap_intertwiningMap_surjective` is the spanning
  form.
* `Representation.asAlgebraHom_surjective_of_isIrreducible`: over an algebraically closed
  field, every finite-dimensional irreducible representation exhausts the endomorphisms.
* `Representation.span_range_eq_top_of_isIrreducible`: equivalently, the image of such a
  representation spans the endomorphisms; `Representation.span_range_eq_top_of_finrank_eq_one`
  records the same for every one-dimensional representation, over any field.
* `Representation.Equiv.span_range_eq_top_iff`: whether the image of a representation spans the
  endomorphisms is invariant under equivalence of representations.
* `Representation.exists_ne_zero_forall_exists_rTensor_asAlgebraHom_eq_tmul`: for a
  finite-dimensional irreducible representation on `V` over an algebraically closed field, the
  monoid algebra, acting on the left factor of a nonzero tensor in `V ⊗ M`, reaches every `v ⊗ m`
  for one fixed nonzero `m`.
* `Representation.exists_ne_zero_forall_tmul_mem`: for such a representation, a nonzero subspace of
  `V ⊗ M` stable under the action on the left factor contains every `v ⊗ m` for one fixed nonzero
  `m`.
* `Representation.exists_isAtom_le`: every nonzero finite-dimensional subrepresentation
  contains an atom, so the atom criterion always has something to apply to.
* `Representation.exists_isAtom`: in particular a nonzero finite-dimensional
  representation has an atom.
* `Representation.exists_isAtom_of_finite`: a nonzero representation of a finite monoid, of any
  dimension, has an atom.
* `Representation.exists_isIrreducible_subrepresentation_of_isGFinite`: consequently a
  representation with a nonzero `G`-finite vector contains an irreducible subrepresentation.
* `Representation.exists_isIrreducible_subrepresentation`: in particular every nonzero
  finite-dimensional representation contains an irreducible subrepresentation.
* `Representation.IsIrreducible.exists_forall_apply_eq_smul`: Schur's lemma over an algebraically
  closed field, for an unbundled equivariant endomorphism of a finite-dimensional representation.
* `Representation.IsIrreducible.exists_forall_apply_eq_smul_of_mem_center`: in particular, a
  central element acts on a finite-dimensional irreducible representation by a scalar.
* `Representation.IsIrreducible.exists_ne_zero_forall_apply_eq_smul_of_mem_center`: a central unit,
  such as a central element of a group, acts on such a representation by a nonzero scalar.
* `Representation.IsIrreducible.forall_apply_eq_smul_of_hasEigenvalue`: over any field, an
  equivariant endomorphism with an eigenvalue `c` is multiplication by `c`.
* `Representation.IsIrreducible.finiteDimensional_of_isGFinite`: an irreducible representation
  with a nonzero `G`-finite vector is finite-dimensional;
  `Representation.IsIrreducible.finiteDimensional_of_finite_range` specialises it to an
  irreducible representation with finite image.
* `Representation.map_mul_of_forall_apply_eq_smul` and
  `Representation.map_one_of_forall_apply_eq_smul`: the scalars by which a representation acts on
  a nonzero space are multiplicative.
* `Representation.IsIrreducible.exists_unit_smul_of_intertwines`: over an algebraically closed
  field, two equivariant isomorphisms out of a finite-dimensional irreducible representation differ
  by a unit scalar.
* `Representation.IsIrreducible.exists_unit_smul_of_equiv`: the same for two equivalences of
  representations.
* `Representation.IsIrreducible.span_range_apply_eq_top`: an irreducible representation is
  spanned by the orbit of any nonzero vector, so it has countable dimension when that orbit is
  countable (`Representation.IsIrreducible.rank_le_aleph0`).
* `Representation.IsIrreducible.of_semilinearMap`: irreducibility descends from `σ` over `K` to a
  nonzero `ρ` over `k` along an equivariant map, semilinear over a field embedding `k →+* K`, along
  which functionals extend.
* `Representation.IsIrreducible.iSup_map_eq_top`: more generally, the translates of any nonzero
  subspace of an irreducible representation span it.
* `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt`: Schur's
  lemma for an irreducible representation of dimension less than the cardinality of an
  algebraically closed field, with no finite-dimensionality hypothesis.
* `Representation.IntertwiningMap.apply_mem_of_apply_mem`: an intertwining map from an irreducible
  representation which sends one nonzero vector into a subrepresentation sends every vector there.
* `IsIrreducible.algebraMap_intertwiningMap_bijective_of_finiteDimensional_intertwiningMap`, in the
  namespace `Representation`: Schur's lemma over an algebraically closed field for an irreducible
  representation, of any dimension, with finite-dimensional endomorphism algebra.
-/

public section

open TauCeti
open scoped TensorProduct

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

open scoped MonoidAlgebra in
/-- **An irreducible representation has a nonzero carrier.** This is `IsSimpleModule.nontrivial`
for `ρ.asModule`, read back on `V` along `ρ.asModuleEquiv`; the Mathlib statement is not an
instance, so nothing supplies `Nontrivial V` without naming it. -/
theorem IsIrreducible.nontrivial {ρ : Representation k G V}
    (h : ρ.IsIrreducible) : Nontrivial V :=
  have _ : ρ.IsIrreducible := h
  have _ := IsSimpleModule.nontrivial k[G] ρ.asModule
  ρ.asModuleEquiv.symm.toEquiv.nontrivial

/-- A representation whose pullback along a monoid homomorphism `f : H →* G` is irreducible is
irreducible: every subrepresentation of `ρ` is one of `ρ.comp f`. -/
theorem IsIrreducible.of_comp {H : Type*} [Monoid H] {ρ : Representation k G V} (f : H →* G)
    [hρ : Representation.IsIrreducible (ρ.comp f)] : ρ.IsIrreducible := by
  have := hρ.nontrivial
  refine ⟨fun S => ?_⟩
  refine (eq_bot_or_eq_top (S.res f)).imp (fun h => ?_) fun h => ?_
  · apply Subrepresentation.toSubmodule_injective
    simpa only [Subrepresentation.toSubmodule_res, Subrepresentation.toSubmodule_bot] using
      congrArg Subrepresentation.toSubmodule h
  · apply Subrepresentation.toSubmodule_injective
    simpa only [Subrepresentation.toSubmodule_res, Subrepresentation.toSubmodule_top] using
      congrArg Subrepresentation.toSubmodule h

/-- **A finite-dimensional irreducible representation has positive dimension.** This is what makes
the degree of an irreducible character positive, and, cast into the base field by
`Representation.IsIrreducible.natCast_finrank_ne_zero`, what lets the orthogonality relations and
the integrated operator divide by that degree. -/
theorem IsIrreducible.finrank_pos [FiniteDimensional k V]
    {ρ : Representation k G V} (h : ρ.IsIrreducible) : 0 < Module.finrank k V :=
  have := h.nontrivial
  Module.finrank_pos

/-- **In characteristic zero, the dimension of a finite-dimensional irreducible representation is
nonzero, hence invertible, in the base field.** This is the scalar the orthogonality relations and
the integrated operator of an irreducible representation are normalised by. -/
theorem IsIrreducible.natCast_finrank_ne_zero [CharZero k]
    [FiniteDimensional k V] {ρ : Representation k G V} (h : ρ.IsIrreducible) :
    (Module.finrank k V : k) ≠ 0 :=
  Nat.cast_ne_zero.mpr h.finrank_pos.ne'

/-- A representation on a one-dimensional vector space is irreducible. -/
theorem isIrreducible_of_finrank_eq_one (ρ : Representation k G V)
    (h : Module.finrank k V = 1) : ρ.IsIrreducible := by
  have : IsSimpleModule k V := isSimpleModule_iff_finrank_eq_one.mpr h
  have : Nontrivial V := IsSimpleModule.nontrivial k V
  refine ⟨fun σ => (eq_bot_or_eq_top σ.toSubmodule).imp (fun hσ => ?_) fun hσ => ?_⟩
  · exact Subrepresentation.toSubmodule_injective (hσ.trans Subrepresentation.toSubmodule_bot.symm)
  · exact Subrepresentation.toSubmodule_injective (hσ.trans Subrepresentation.toSubmodule_top.symm)

/-- The trivial representation of a monoid on the base field is irreducible, being a line. -/
instance isIrreducible_trivial_self : (trivial k G k).IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ (Module.finrank_self k)

/-- **Irreducibility transports along an equivariant linear equivalence.** A linear equivalence
intertwining two representations matches their lattices of subrepresentations, by taking preimages
of invariant subspaces, so one is irreducible exactly when the other is.

Only one direction is stated; the reverse is this one applied to `e.symm`. -/
theorem isIrreducible_of_linearEquiv {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : V ≃ₗ[k] W)
    (he : ∀ g v, e (ρ g v) = σ g (e v)) (h : ρ.IsIrreducible) : σ.IsIrreducible := by
  have := h.nontrivial
  have : Nontrivial W := e.symm.toEquiv.nontrivial
  refine ⟨fun τ => ?_⟩
  -- pull `τ` back along `e` to a subrepresentation of `ρ`
  let τ' : Subrepresentation ρ :=
    { toSubmodule := τ.toSubmodule.comap (e : V →ₗ[k] W)
      apply_mem_toSubmodule g v hv := by
        simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap] at hv ⊢
        rw [he]
        exact τ.apply_mem_toSubmodule g hv }
  have hmap : (τ'.toSubmodule).map (e : V →ₗ[k] W) = τ.toSubmodule :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  refine (eq_bot_or_eq_top τ').imp (fun hτ => ?_) fun hτ => ?_
  · refine Subrepresentation.toSubmodule_injective ?_
    rw [← hmap, hτ, Subrepresentation.toSubmodule_bot, Submodule.map_bot,
      Subrepresentation.toSubmodule_bot]
  · refine Subrepresentation.toSubmodule_injective ?_
    rw [← hmap, hτ, Subrepresentation.toSubmodule_top, Submodule.map_top, LinearEquiv.range,
      Subrepresentation.toSubmodule_top]

/-- **Irreducibility transports along an equivalence of representations**: the form of
`Representation.isIrreducible_of_linearEquiv` for Mathlib's bundled `Representation.Equiv`. -/
theorem Equiv.isIrreducible {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ)
    (h : ρ.IsIrreducible) : σ.IsIrreducible :=
  isIrreducible_of_linearEquiv e.toLinearEquiv e.toIntertwiningMap.isIntertwining h

/-- **A nonzero intertwining map between irreducible representations makes them equivalent**: by
Schur's lemma `Representation.IsIrreducible.bijective_or_eq_zero` it is bijective. -/
theorem IsIrreducible.nonempty_equiv_of_ne_zero {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} [ρ.IsIrreducible] [σ.IsIrreducible]
    (f : IntertwiningMap ρ σ) (hf : f ≠ 0) : Nonempty (ρ.Equiv σ) :=
  ⟨f.ofBijective ((bijective_or_eq_zero f).resolve_right hf)⟩

/-- **A product of two nonzero representations is not irreducible.** -/
theorem not_isIrreducible_prod {W : Type*} [AddCommGroup W] [Module k W] [Nontrivial V]
    [Nontrivial W] (ρ : Representation k G V) (σ : Representation k G W) :
    ¬ (ρ.prod σ).IsIrreducible := by
  intro h
  -- The first projection kills the second factor, and it is not zero.
  rcases IsIrreducible.injective_or_eq_zero (IntertwiningMap.fst k ρ σ) with hf | hf
  · obtain ⟨w, hw⟩ := exists_ne (0 : W)
    refine hw (congrArg Prod.snd (hf (a₁ := (0, w)) (a₂ := 0) ?_))
    simp
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by simpa using DFunLike.congr_fun hf (v, 0))

/-- A subrepresentation that is an **atom** of the lattice of subrepresentations -- nonzero, with
no subrepresentation strictly between it and zero -- carries an irreducible representation.  The
translation is the correspondence between the subrepresentations of `σ.toRepresentation` and the
subrepresentations of `ρ` contained in `σ`, given by pushing forward along the inclusion. -/
theorem isIrreducible_toRepresentation_of_isAtom {ρ : Representation k G V}
    {σ : Subrepresentation ρ} (h : IsAtom σ) : σ.toRepresentation.IsIrreducible := by
  rw [irreducible_iff_isSimpleModule_asModule,
    σ.asModuleEquivAsSubmodule.isSimpleModule_iff, Subrepresentation.isSimpleModule_asSubmodule_iff]
  exact h

/-- **Irreducibility of the restriction to an invariant submodule.** Let `W` be a nonzero
submodule that every `ρ g` maps into itself. If every submodule of `W` that every `ρ g` maps into
itself is zero or `W`, then the restriction of `ρ` to `W` is irreducible. This is
`Representation.isIrreducible_toRepresentation_of_isAtom` for the subrepresentation with carrier
`W`, with the condition that it is an atom spelled out in submodules of `V`. -/
theorem isIrreducible_subrepresentation_of_forall_eq_bot_or_eq {ρ : Representation k G V}
    {W : Submodule k V} (hW : ∀ g, W ≤ W.comap (ρ g)) (hne : W ≠ ⊥)
    (h : ∀ U : Submodule k V, U ≤ W → (∀ g, U ≤ U.comap (ρ g)) → U = ⊥ ∨ U = W) :
    (ρ.subrepresentation W hW).IsIrreducible := by
  let S : Subrepresentation ρ := ⟨W, fun g _ hx ↦ hW g hx⟩
  refine isIrreducible_toRepresentation_of_isAtom (σ := S) ⟨fun hS ↦ hne ?_, fun T hT ↦ ?_⟩
  · simpa [S] using congrArg Subrepresentation.toSubmodule hS
  · have hTW : T.toSubmodule < W := Subrepresentation.toSubmodule_lt_toSubmodule.mpr hT
    refine Subrepresentation.toSubmodule_injective ?_
    rw [Subrepresentation.toSubmodule_bot]
    exact (h T.toSubmodule hTW.le fun g _ hx ↦ T.apply_mem_toSubmodule g hx).resolve_right hTW.ne

/-- **A representation on a nonzero space whose algebra map exhausts the endomorphisms is
irreducible.** Every nonzero vector then generates, because a nonzero vector space is a simple
module over its endomorphism ring. -/
theorem isIrreducible_of_asAlgebraHom_surjective [Nontrivial V] (ρ : Representation k G V)
    (h : Function.Surjective ρ.asAlgebraHom) : ρ.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  have : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  refine IsSimpleModule.of_lsmul_surjective (k := k) fun T ↦ ?_
  obtain ⟨r, hr⟩ := h (ρ.asModuleEquiv.conj T)
  refine ⟨r, LinearMap.ext fun x ↦ ρ.asModuleEquiv.injective ?_⟩
  rw [Algebra.lsmul_coe, Representation.asModuleEquiv_map_smul, hr, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- **A monoid acting through a spanning image in an algebra of all endomorphisms acts
irreducibly.** If `V` is nonzero, the image of `φ : G →* A` spans the `k`-algebra `A` and
`F : A →ₐ[k] End k V` is surjective, then the representation `g ↦ F (φ g)` is irreducible. This
applies to the restriction of an algebra action along a spanning monoid map, such as a compact
real form of a group acting through a complex algebra that it spans. -/
theorem _root_.AlgHom.isIrreducible_toMonoidHom_comp_of_span_eq_top [Nontrivial V] {A : Type*}
    [Semiring A] [Algebra k A] (F : A →ₐ[k] Module.End k V) (hF : Function.Surjective F)
    (φ : G →* A) (hφ : Submodule.span k (Set.range φ) = ⊤) :
    Representation.IsIrreducible ((F : A →* Module.End k V).comp φ) := by
  refine isIrreducible_of_asAlgebraHom_surjective _ ?_
  refine (asAlgebraHom_surjective_iff_span_range_eq_top _).mpr ?_
  -- The restricted action takes the values `F (φ g)`, the image under `F` of the range of `φ`.
  have hrange : Set.range ((F : A →* Module.End k V).comp φ) = F.toLinearMap '' Set.range φ := by
    simp only [MonoidHom.coe_comp, AlgHom.coe_toMonoidHom, Set.range_comp,
      AlgHom.coe_toLinearMap]
  rw [hrange, Submodule.span_image, hφ, Submodule.map_top, LinearMap.range_eq_top,
    AlgHom.coe_toLinearMap]
  exact hF

/-- **A semisimple representation whose intertwiners are the scalars is irreducible.** If every
subrepresentation has an invariant complement and the equivariant endomorphisms of `ρ` form a line,
then `ρ` is irreducible. This is the representation-level case of
`TauCeti.isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one`.

Over a field in which the order of a finite group is invertible every representation is semisimple
(Maschke), so there this is the converse of Schur's lemma for an absolutely irreducible
representation. -/
theorem isIrreducible_of_finrank_intertwiningMap_self_eq_one {ρ : Representation k G V}
    [ρ.IsSemisimpleRepresentation] (h : Module.finrank k (IntertwiningMap ρ ρ) = 1) :
    ρ.IsIrreducible := by
  rw [irreducible_iff_isSimpleModule_asModule]
  have : IsSemisimpleModule (MonoidAlgebra k G) ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  apply TauCeti.isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one (K := k)
  rw [← (IntertwiningMap.equivAlgEnd ρ).toLinearEquiv.finrank_eq]
  exact h

/-- **Schur's lemma and its converse for semisimple representations.** Over an algebraically closed
field, a finite-dimensional semisimple representation is irreducible exactly when its equivariant
endomorphisms form a line, the scalars. -/
theorem isIrreducible_iff_finrank_intertwiningMap_self_eq_one [IsAlgClosed k]
    [FiniteDimensional k V] {ρ : Representation k G V} [ρ.IsSemisimpleRepresentation] :
    ρ.IsIrreducible ↔ Module.finrank k (IntertwiningMap ρ ρ) = 1 :=
  ⟨fun _ ↦ IsIrreducible.finrank_intertwiningMap_self ρ,
    isIrreducible_of_finrank_intertwiningMap_self_eq_one⟩

/-- **An involutive equivariant endomorphism of an irreducible representation is `±1`.** By Schur's
lemma the equivariant endomorphisms of an irreducible representation form a division ring, in which
`f * f = 1` forces `f = 1` or `f = -1`. No algebraic closure or finite dimension is needed. -/
theorem IsIrreducible.eq_one_or_eq_neg_one_of_mul_self_eq_one {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) {f : IntertwiningMap ρ ρ} (hf : f * f = 1) : f = 1 ∨ f = -1 := by
  classical
  let := hρ
  let e := IntertwiningMap.equivAlgEnd (ρ := ρ)
  have he : e f * e f = 1 := by rw [← map_mul, hf, map_one]
  exact (mul_self_eq_one_iff.mp he).imp
    (fun h ↦ e.injective (by simpa using h)) fun h ↦ e.injective (by simpa using h)

/-- **An involutive operator commuting with an irreducible representation is `±1`.** This is the
operator form of `IsIrreducible.eq_one_or_eq_neg_one_of_mul_self_eq_one`. -/
theorem IsIrreducible.eq_one_or_eq_neg_one_of_commute_of_mul_self_eq_one
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) {A : Module.End k V}
    (hA : ∀ g, A * ρ g = ρ g * A) (hAA : A * A = 1) : A = 1 ∨ A = -1 := by
  let T : IntertwiningMap ρ ρ := A.intertwiningMap_of_isIntertwiningMap ρ ρ fun g w ↦ by
    rw [← mul_apply_eq_comp, hA, mul_apply_eq_comp]
  have hT : T * T = 1 := DFunLike.ext _ _ fun w ↦ by simpa [T] using DFunLike.congr_fun hAA w
  rcases hρ.eq_one_or_eq_neg_one_of_mul_self_eq_one hT with h | h
  · exact Or.inl (LinearMap.ext fun w ↦ by simpa [T] using DFunLike.congr_fun h w)
  · exact Or.inr (LinearMap.ext fun w ↦ by simpa [T] using DFunLike.congr_fun h w)

open scoped MonoidAlgebra in
/-- **Density for a scalar commutant.** A finite-dimensional irreducible representation whose
equivariant endomorphisms are all scalars, over any field, has monoid algebra exhausting the full
endomorphism algebra: it is absolutely irreducible.

This is the finite-dimensional case of
`Representation.IsIrreducible.exists_forall_mem_asAlgebraHom_apply_eq`, applied to a finite spanning
set. -/
theorem asAlgebraHom_surjective_of_algebraMap_intertwiningMap_surjective [FiniteDimensional k V]
    (ρ : Representation k G V) (hρ : ρ.IsIrreducible)
    (h : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) :
    Function.Surjective ρ.asAlgebraHom := by
  intro T
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := V)
  obtain ⟨a, ha⟩ := hρ.exists_forall_mem_asAlgebraHom_apply_eq h T s
  exact ⟨a, LinearMap.ext_on hs ha⟩

/-- **Density for a scalar commutant, spanning form.** Over any field, the image of a
finite-dimensional irreducible representation whose equivariant endomorphisms are all scalars
spans all endomorphisms. -/
theorem span_range_eq_top_of_algebraMap_intertwiningMap_surjective [FiniteDimensional k V]
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible)
    (h : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) :
    Submodule.span k (Set.range ρ) = ⊤ := by
  exact (asAlgebraHom_surjective_iff_span_range_eq_top ρ).mp
    (asAlgebraHom_surjective_of_algebraMap_intertwiningMap_surjective ρ hρ h)

/-- **Burnside density theorem.** The monoid algebra of a finite-dimensional irreducible
representation over an algebraically closed field exhausts the full endomorphism algebra: by
Schur's lemma its equivariant endomorphisms are the scalars. -/
theorem asAlgebraHom_surjective_of_isIrreducible
    [IsAlgClosed k] [FiniteDimensional k V]
    (ρ : Representation k G V) (hρ : ρ.IsIrreducible) :
    Function.Surjective ρ.asAlgebraHom :=
  have : ρ.IsIrreducible := hρ
  asAlgebraHom_surjective_of_algebraMap_intertwiningMap_surjective ρ hρ
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective

/-- **Burnside's theorem, spanning form.** Over an algebraically closed field, the image of a
finite-dimensional irreducible representation spans all endomorphisms. -/
theorem span_range_eq_top_of_isIrreducible [IsAlgClosed k] [FiniteDimensional k V]
    {ρ : Representation k G V} (h : ρ.IsIrreducible) :
    Submodule.span k (Set.range ρ) = ⊤ := by
  exact (asAlgebraHom_surjective_iff_span_range_eq_top ρ).mp
    (asAlgebraHom_surjective_of_isIrreducible ρ h)

/-- **Spanning the endomorphisms is invariant under equivalence of representations**: the image
of `ρ` spans `End V` exactly when the image of an equivalent `σ` spans `End W`, since `σ g` is
`ρ g` conjugated by the equivalence. -/
theorem Equiv.span_range_eq_top_iff {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) :
    Submodule.span k (Set.range ρ) = ⊤ ↔ Submodule.span k (Set.range σ) = ⊤ := by
  have h : Set.range σ = e.toLinearEquiv.conj '' Set.range ρ := by
    rw [← Set.range_comp]
    congr 1
    ext g w
    have := e.toIntertwiningMap.isIntertwining _ _ g (e.symm w)
    simp only [Equiv.coe_toIntertwiningMap, Equiv.apply_symm_apply] at this
    simp [LinearEquiv.conj_apply, Equiv.coe_invFun, ← this]
  rw [h, ← LinearEquiv.coe_toLinearMap, Submodule.span_image]
  exact (Submodule.map_eq_top_iff ..).symm

/-- The image of a representation on a line spans its endomorphisms. -/
theorem span_range_eq_top_of_finrank_eq_one (ρ : Representation k G V)
    (h : Module.finrank k V = 1) : Submodule.span k (Set.range ρ) = ⊤ := by
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ h
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
  have h1 : Module.finrank k (Module.End k V) = 1 := by rw [Module.finrank_linearMap, h]
  refine eq_top_mono (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨1, map_one ρ⟩)) ?_
  exact (finrank_eq_one_iff_of_ne_zero _ one_ne_zero).mp h1

open scoped MonoidAlgebra in
/-- **Burnside density on a tensor product.** Let `ρ` be a finite-dimensional irreducible
representation over an algebraically closed field and `M` any vector space. Acting on the left
factor of a nonzero `z ∈ V ⊗ M` by the monoid algebra reaches every pure tensor `v ⊗ m` with one
fixed nonzero `m`: there is `m ≠ 0` such that for each `v` some `r ∈ k[G]` has
`(ρ r ⊗ 1) z = v ⊗ m`. -/
theorem exists_ne_zero_forall_exists_rTensor_asAlgebraHom_eq_tmul
    [IsAlgClosed k] [FiniteDimensional k V] (ρ : Representation k G V) (hρ : ρ.IsIrreducible)
    {M : Type*} [AddCommGroup M] [Module k M] {z : V ⊗[k] M} (hz : z ≠ 0) :
    ∃ m : M, m ≠ 0 ∧ ∀ v : V, ∃ r : k[G], (ρ.asAlgebraHom r).rTensor M z = v ⊗ₜ m := by
  -- Some linear functional on `V` contracts `z` to a nonzero vector of `M`.
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V, _root_.TensorProduct.lid k M (f.rTensor M z) ≠ 0 := by
    by_contra! H
    apply hz
    apply tensor_eq_zero_of_forall_rTensor_eq_zero (fun f : Module.Dual k V ↦ f)
      (fun v hv ↦ (Module.forall_dual_apply_eq_zero_iff k v).1 hv) z
    intro f
    apply (_root_.TensorProduct.lid k M).injective
    simpa only [map_zero] using H f
  refine ⟨_, hf, fun v ↦ ?_⟩
  -- By density the rank-one endomorphism `x ↦ f x • v` is the action of some `r`.
  obtain ⟨r, hr⟩ := asAlgebraHom_surjective_of_isIrreducible ρ hρ (f.smulRight v)
  have key (w : V ⊗[k] M) :
      (f.smulRight v).rTensor M w = v ⊗ₜ _root_.TensorProduct.lid k M (f.rTensor M w) := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul x m => simp [_root_.TensorProduct.smul_tmul]
    | add w w' hw hw' => simp only [map_add, hw, hw', _root_.TensorProduct.tmul_add]
  exact ⟨r, by rw [hr, key]⟩

/-- **Burnside density inside an invariant subspace.** Let `ρ` be a finite-dimensional irreducible
representation over an algebraically closed field and `M` any vector space. A nonzero subspace `P`
of `V ⊗ M` stable under every `ρ g ⊗ 1` contains every pure tensor `v ⊗ m` with one fixed nonzero
`m`. -/
theorem exists_ne_zero_forall_tmul_mem
    [IsAlgClosed k] [FiniteDimensional k V] (ρ : Representation k G V) (hρ : ρ.IsIrreducible)
    {M : Type*} [AddCommGroup M] [Module k M] {P : Submodule k (V ⊗[k] M)}
    (hP : ∀ g, ∀ z ∈ P, (ρ g).rTensor M z ∈ P) {z : V ⊗[k] M} (hzP : z ∈ P) (hz : z ≠ 0) :
    ∃ m : M, m ≠ 0 ∧ ∀ v : V, v ⊗ₜ m ∈ P := by
  -- The monoid algebra, acting on the left factor, preserves `P`.
  have hr (r : MonoidAlgebra k G) : (ρ.asAlgebraHom r).rTensor M z ∈ P := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, LinearMap.rTensor_add, LinearMap.add_apply]
      exact P.add_mem ha hb
    | single g c =>
      rw [asAlgebraHom_single, LinearMap.rTensor_smul, LinearMap.smul_apply]
      exact P.smul_mem c (hP g z hzP)
  obtain ⟨m, hm, hm'⟩ := exists_ne_zero_forall_exists_rTensor_asAlgebraHom_eq_tmul ρ hρ hz
  refine ⟨m, hm, fun v ↦ ?_⟩
  obtain ⟨r, hrv⟩ := hm' v
  exact hrv ▸ hr r

/-! ### Existence of atoms -/

section DivisionRing

variable {k G V : Type*} [DivisionRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- **Atoms exist.** Every nonzero finite-dimensional subrepresentation contains an atom of the
lattice of subrepresentations.

Finite-dimensionality is what makes a minimal nonzero subrepresentation exist, and only the
subrepresentation being minimised inside has to be finite-dimensional: the ambient representation
may be infinite-dimensional, the scalars need only be a division ring, and the acting monoid stays
arbitrary.  Over a field it combines with
`Representation.isIrreducible_toRepresentation_of_isAtom` to exhibit an irreducible
subrepresentation inside any nonzero one; that companion needs the field, because
`Representation.IsIrreducible` is defined only there. -/
theorem exists_isAtom_le {ρ : Representation k G V} {σ : Subrepresentation ρ}
    [FiniteDimensional k σ.toSubmodule] (hσ : σ ≠ ⊥) :
    ∃ τ : Subrepresentation ρ, τ ≤ σ ∧ IsAtom τ := by
  -- Among the nonzero subrepresentations contained in `σ`, pick one whose subspace has least
  -- dimension; the dimensions are natural numbers, so such a one exists.
  obtain ⟨τ, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT (fun τ : Subrepresentation ρ => τ ≠ ⊥ ∧ τ ≤ σ)
      (fun τ => Module.finrank k τ.toSubmodule) ⟨σ, hσ, le_rfl⟩
  obtain ⟨hτ, hτσ⟩ := hmin.1
  have : FiniteDimensional k τ.toSubmodule :=
    Submodule.finiteDimensional_of_le (Subrepresentation.toSubmodule_le_toSubmodule.mpr hτσ)
  -- Anything strictly inside `τ` is again inside `σ` and of strictly smaller dimension, so
  -- minimality forces it to be zero.
  refine ⟨τ, hτσ, hτ, fun υ hυ => ?_⟩
  by_contra hυ0
  exact hmin.not_prop_of_lt
    (Submodule.finrank_lt_finrank_of_lt (Subrepresentation.toSubmodule_lt_toSubmodule.mpr hυ))
    ⟨hυ0, hυ.le.trans hτσ⟩

/-- **A nonzero finite-dimensional representation has a minimal nonzero subrepresentation.**  This
is `Representation.exists_isAtom_le` applied to the whole space, which is nonzero exactly
because `V` is; the scalars need only be a division ring and the acting monoid stays arbitrary. -/
theorem exists_isAtom [FiniteDimensional k V] [Nontrivial V] (ρ : Representation k G V) :
    ∃ σ : Subrepresentation ρ, IsAtom σ :=
  let ⟨σ, _, hσ⟩ := exists_isAtom_le top_ne_bot
  ⟨σ, hσ⟩

/-- **A nonzero representation of a finite monoid has a minimal nonzero subrepresentation.**  The
representation may be infinite-dimensional, and the scalars need only be a division ring. -/
theorem exists_isAtom_of_finite [Finite G] [Nontrivial V] (ρ : Representation k G V) :
    ∃ σ : Subrepresentation ρ, IsAtom σ := by
  -- The finitely many translates of a nonzero vector span a finite-dimensional subrepresentation.
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have : FiniteDimensional k (cyclicSubrepresentation ρ v).toSubmodule :=
    .of_fg (fg_cyclicSubrepresentation (Set.finite_range _))
  have hbot : cyclicSubrepresentation ρ v ≠ ⊥ := fun h ↦
    hv (by simpa [h] using mem_cyclicSubrepresentation_self (ρ := ρ) v)
  obtain ⟨σ, -, hσ⟩ := exists_isAtom_le hbot
  exact ⟨σ, hσ⟩

end DivisionRing

/-- **Schur's lemma, scalar form.** Over an algebraically closed field, a linear endomorphism of a
finite-dimensional irreducible representation commuting with the action is multiplication by a
scalar.  This is `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`
read pointwise on an unbundled endomorphism. -/
theorem IsIrreducible.exists_forall_apply_eq_smul [IsAlgClosed k] [FiniteDimensional k V]
    {ρ : Representation k G V} [ρ.IsIrreducible] (f : V →ₗ[k] V)
    (hf : ∀ g v, f (ρ g v) = ρ g (f v)) : ∃ c : k, ∀ v, f v = c • v := by
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).surjective (f.intertwiningMap_of_isIntertwiningMap ρ ρ hf)
  refine ⟨c, fun v ↦ ?_⟩
  simpa [IntertwiningMap.algebraMap_apply] using (DFunLike.congr_fun hc v).symm

/-- **Schur's lemma for central elements.** Over an algebraically closed field, a central element
of `G` acts on a finite-dimensional irreducible representation as multiplication by a scalar. -/
theorem IsIrreducible.exists_forall_apply_eq_smul_of_mem_center [IsAlgClosed k]
    [FiniteDimensional k V] {ρ : Representation k G V} [ρ.IsIrreducible] {z : G}
    (hz : z ∈ Submonoid.center G) : ∃ c : k, ∀ v, ρ z v = c • v :=
  exists_forall_apply_eq_smul (ρ z)
    (IntertwiningMap.isIntertwiningMap_of_mem_center ρ z hz).isIntertwining

/-- **A central unit acts on an irreducible representation by a nonzero scalar.** Over an
algebraically closed field, a central element of `G` that is a unit, for instance any central
element of a group, acts on a finite-dimensional irreducible representation as multiplication by a
nonzero scalar: the scalar exists by Schur's lemma, and is nonzero because the action is invertible
on a nonzero space. -/
theorem IsIrreducible.exists_ne_zero_forall_apply_eq_smul_of_mem_center [IsAlgClosed k]
    [FiniteDimensional k V] {ρ : Representation k G V} [hρ : ρ.IsIrreducible] {z : G}
    (hz : z ∈ Submonoid.center G) (hu : IsUnit z) : ∃ c : k, c ≠ 0 ∧ ∀ v, ρ z v = c • v := by
  obtain ⟨c, hc⟩ := exists_forall_apply_eq_smul_of_mem_center (ρ := ρ) hz
  refine ⟨c, fun hc0 ↦ ?_, hc⟩
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨u, rfl⟩ := hu
  have hv' : ρ (↑u⁻¹ * ↑u) v = v := by rw [u.inv_mul, map_one, one_apply_eq_self]
  rw [map_mul, mul_apply_eq_comp, hc, hc0, zero_smul, map_zero] at hv'
  exact hv hv'.symm

/-- **Schur's lemma through an eigenvalue.** An equivariant endomorphism of an irreducible
representation with an eigenvalue `c` is multiplication by `c`, since its `c`-eigenspace is a
nonzero subrepresentation. Neither algebraic closure nor finite dimension is needed: over an
algebraically closed field every endomorphism of a nonzero finite-dimensional space has an
eigenvalue, as in `IsIrreducible.exists_forall_apply_eq_smul`, and over `ℝ` or `ℂ` a symmetric
operator on a nonzero finite-dimensional inner product space has one. -/
theorem IsIrreducible.forall_apply_eq_smul_of_hasEigenvalue {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) (f : V →ₗ[k] V) (hf : ∀ g v, f (ρ g v) = ρ g (f v)) {c : k}
    (hc : Module.End.HasEigenvalue f c) (v : V) : f v = c • v := by
  let E : Subrepresentation ρ :=
    { toSubmodule := Module.End.eigenspace f c
      apply_mem_toSubmodule := fun g w hw ↦ by
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        rw [hf, hw, map_smul] }
  have hE : E = ⊤ := (hρ.eq_bot_or_eq_top E).resolve_left fun h ↦
    Module.End.hasEigenvalue_iff.1 hc (by
      simpa [E] using congrArg Subrepresentation.toSubmodule h)
  have hv : v ∈ E.toSubmodule := by
    rw [hE, Subrepresentation.toSubmodule_top]
    exact Submodule.mem_top
  exact Module.End.mem_eigenspace_iff.1 hv

/-- **An irreducible representation with a nonzero `G`-finite vector is finite-dimensional**: the
span of the orbit of that vector is a nonzero subrepresentation, hence everything. -/
theorem IsIrreducible.finiteDimensional_of_isGFinite {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) {v : V} (hv : ρ.IsGFinite v) (hv0 : v ≠ 0) :
    FiniteDimensional k V := by
  have hW : cyclicSubrepresentation ρ v = ⊤ := (hρ.eq_bot_or_eq_top _).resolve_left fun h ↦
    hv0 (by simpa [h] using mem_cyclicSubrepresentation_self (ρ := ρ) v)
  rw [isGFinite_iff, ← toSubmodule_cyclicSubrepresentation, hW,
    Subrepresentation.toSubmodule_top] at hv
  exact Module.Finite.equiv (Submodule.topEquiv (R := k) (M := V))

/-- A locally finite irreducible representation is finite-dimensional. -/
theorem IsIrreducible.finiteDimensional_of_forall_isGFinite {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) (h : ∀ v, ρ.IsGFinite v) : FiniteDimensional k V := by
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hρ.finiteDimensional_of_isGFinite (h v) hv

/-- **An irreducible representation with finite image is finite-dimensional**, since every vector
is then `G`-finite. -/
theorem IsIrreducible.finiteDimensional_of_finite_range {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) (h : (Set.range ρ).Finite) : FiniteDimensional k V := by
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine hρ.finiteDimensional_of_isGFinite ((isGFinite_iff _ _).2 <|
    FiniteDimensional.span_of_finite k <| (h.image fun f ↦ f v).subset ?_) hv
  rintro _ ⟨g, rfl⟩
  exact ⟨ρ g, ⟨g, rfl⟩, rfl⟩

/-- **Scalar operators multiply like the group.** If each `ρ g` acts on a nonzero space as
multiplication by `c g`, then `c (g * h) = c g * c h`: both act on a nonzero vector as `ρ (g * h)`.
This is how the scalars produced by Schur's lemma assemble into a character. -/
theorem map_mul_of_forall_apply_eq_smul [Nontrivial V] (ρ : Representation k G V) {c : G → k}
    (hc : ∀ g v, ρ g v = c g • v) (g h : G) : c (g * h) = c g * c h := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine smul_left_injective k hv ?_
  dsimp only
  rw [← hc, map_mul, mul_apply_eq_comp, hc h, map_smul, hc g, smul_smul, mul_comm]

/-- **The scalar of the identity is one.** If each `ρ g` acts on a nonzero space as
multiplication by `c g`, then `c 1 = 1`, since `ρ 1` is the identity. -/
theorem map_one_of_forall_apply_eq_smul [Nontrivial V] (ρ : Representation k G V) {c : G → k}
    (hc : ∀ g v, ρ g v = c g • v) : c 1 = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact smul_left_injective k hv (by simp [← hc])

/-- **Two equivariant isomorphisms out of an irreducible representation differ by a unit scalar**,
over an algebraically closed field and for finite-dimensional `V`. If `a b : V ≃ₗ[k] W` both carry
the action `ρ` to the same `σ`, they differ by a unit scalar
(`Representation.exists_unit_smul_of_intertwines`), since every equivariant endomorphism of `V` is a
scalar by Schur's lemma (`Representation.IsIrreducible.exists_forall_apply_eq_smul`). -/
theorem IsIrreducible.exists_unit_smul_of_intertwines [IsAlgClosed k] [FiniteDimensional k V]
    {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V} [hρ : ρ.IsIrreducible]
    {σ : Representation k G W} (a b : V ≃ₗ[k] W)
    (ha : ∀ g v, a (ρ g v) = σ g (a v)) (hb : ∀ g v, b (ρ g v) = σ g (b v)) :
    ∃ c : kˣ, ∀ v, a v = (c : k) • b v := by
  have : Nontrivial V := hρ.nontrivial
  refine Representation.exists_unit_smul_of_intertwines (fun f hf ↦ ?_) a b ha hb
  obtain ⟨c, hc⟩ := exists_forall_apply_eq_smul (ρ := ρ) f fun g v ↦ LinearMap.congr_fun (hf g) v
  exact ⟨c, LinearMap.ext fun v ↦ by simp [hc]⟩

/-- **Two equivalences out of an irreducible representation differ by a unit scalar**, over an
algebraically closed field and for finite-dimensional `V`: the form of
`Representation.IsIrreducible.exists_unit_smul_of_intertwines` for Mathlib's bundled
`Representation.Equiv`. -/
theorem IsIrreducible.exists_unit_smul_of_equiv [IsAlgClosed k] [FiniteDimensional k V]
    {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V} [ρ.IsIrreducible]
    {σ : Representation k G W} (φ ψ : ρ.Equiv σ) : ∃ c : kˣ, ∀ v, ψ v = (c : k) • φ v := by
  simpa only [Equiv.toLinearEquiv_apply, Equiv.coe_toIntertwiningMap] using
    exists_unit_smul_of_intertwines ψ.toLinearEquiv φ.toLinearEquiv
      ψ.toIntertwiningMap.isIntertwining φ.toIntertwiningMap.isIntertwining

/-- **A representation with a nonzero `G`-finite vector contains an irreducible
subrepresentation.**  The vector lies in a nonzero finite-dimensional subrepresentation, which
contains a minimal nonzero one; the ambient representation may be infinite-dimensional. -/
theorem exists_isIrreducible_subrepresentation_of_isGFinite {ρ : Representation k G V} {v : V}
    (hv : ρ.IsGFinite v) (hv0 : v ≠ 0) :
    ∃ σ : Subrepresentation ρ, σ ≠ ⊥ ∧ σ.toRepresentation.IsIrreducible := by
  obtain ⟨W, hW, hvW⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1 hv
  have hW0 : W ≠ ⊥ := by
    rintro rfl
    exact hv0 (by simpa using hvW)
  obtain ⟨σ, -, hσ⟩ := exists_isAtom_le hW0
  exact ⟨σ, hσ.1, isIrreducible_toRepresentation_of_isAtom hσ⟩

/-- **Every nonzero finite-dimensional representation contains an irreducible subrepresentation.**
Finite-dimensionality alone suffices; no semisimplicity is assumed.  This produces a single
irreducible subrepresentation, not a decomposition: a representation that is not semisimple need
not be the sum of its irreducible subrepresentations. -/
theorem exists_isIrreducible_subrepresentation [FiniteDimensional k V] [Nontrivial V]
    (ρ : Representation k G V) :
    ∃ σ : Subrepresentation ρ, σ ≠ ⊥ ∧ σ.toRepresentation.IsIrreducible :=
  let ⟨v, hv⟩ := exists_ne (0 : V)
  exists_isIrreducible_subrepresentation_of_isGFinite (IsGFinite.of_finiteDimensional v) hv

end Representation

namespace Representation

/-! ### Irreducible representations of small dimension -/

section Rank

universe u w

variable {k : Type u} {G : Type*} {V : Type w} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **An irreducible representation is spanned by the orbit of any nonzero vector.** -/
theorem IsIrreducible.span_range_apply_eq_top [ρ.IsIrreducible] {v : V} (hv : v ≠ 0) :
    Submodule.span k (Set.range fun g ↦ ρ g v) = ⊤ := by
  rw [← toSubmodule_cyclicSubrepresentation]
  rcases eq_bot_or_eq_top (cyclicSubrepresentation ρ v) with h | h
  · exact absurd (h ▸ mem_cyclicSubrepresentation_self v) (by simpa using hv)
  · simp [h]

/-- **Irreducibility descends along a semilinear map.** Let `f : k →+* K` be a homomorphism of
fields and `ψ : V → W` an `f`-semilinear equivariant map from a nonzero representation `ρ` over `k`
to a representation `σ` over `K`, such that every functional `l` on `V` extends along `ψ` to a
functional on `W`. If `σ` is irreducible, then so is `ρ`. For instance, `ψ` may be the map from
`V` to its base change `K ⊗ V`. -/
theorem IsIrreducible.of_semilinearMap [Nontrivial V] {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {f : k →+* K} {σ : Representation K G W} (hσ : σ.IsIrreducible) (ψ : V →ₛₗ[f] W)
    (hψ : ∀ g v, ψ (ρ g v) = σ g (ψ v))
    (hext : ∀ l : Module.Dual k V, ∃ L : Module.Dual K W, ∀ v, L (ψ v) = f (l v)) :
    ρ.IsIrreducible := by
  have hinj (v : V) (hv : ψ v = 0) : v = 0 :=
    (Module.forall_dual_apply_eq_zero_iff k v).1 fun l ↦ by
      obtain ⟨L, hL⟩ := hext l
      exact f.injective (by rw [← hL, hv, map_zero, map_zero])
  refine ⟨fun U ↦ or_iff_not_imp_left.2 fun hU ↦ Subrepresentation.toSubmodule_injective ?_⟩
  obtain ⟨x, hx, hx0⟩ := U.toSubmodule.ne_bot_iff.1 fun h ↦
    hU (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
  rw [Subrepresentation.toSubmodule_top]
  by_contra hU1
  -- Otherwise a nonzero functional `l` vanishes on `U`; its extension `L` vanishes on the orbit of
  -- `ψ x`, which spans `W`.
  obtain ⟨l, hl0, hl⟩ := U.toSubmodule.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hU1)
  obtain ⟨L, hL⟩ := hext l
  have hspan : Submodule.span K (Set.range fun g ↦ σ g (ψ x)) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    simp only [SetLike.mem_coe]
    rw [LinearMap.mem_ker, ← hψ, hL, LinearMap.mem_ker.1 (hl (U.apply_mem_toSubmodule g hx)),
      map_zero]
  rw [IsIrreducible.span_range_apply_eq_top (mt (hinj x) hx0)] at hspan
  refine hl0 (LinearMap.ext fun v ↦ f.injective ?_)
  rw [← hL, LinearMap.mem_ker.1 (hspan Submodule.mem_top), LinearMap.zero_apply, map_zero]

/-- **One nonzero vector decides where an irreducible representation is mapped.** If an intertwining
map from an irreducible representation sends some nonzero vector into a subrepresentation `P` of the
target, then it sends every vector into `P`. -/
theorem IntertwiningMap.apply_mem_of_apply_mem [ρ.IsIrreducible] {W : Type*} [AddCommGroup W]
    [Module k W] {σ : Representation k G W} (T : IntertwiningMap ρ σ) {P : Subrepresentation σ}
    {u : V} (hu : u ≠ 0) (huP : T u ∈ P) (v : V) : T v ∈ P := by
  have hle : Submodule.span k (Set.range fun g ↦ ρ g u) ≤ P.toSubmodule.comap T.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, IntertwiningMap.toLinearMap_apply, T.isIntertwining]
    exact P.apply_mem_toSubmodule g huP
  rw [IsIrreducible.span_range_apply_eq_top hu] at hle
  exact hle Submodule.mem_top

/-- **Translates of a nonzero subspace span an irreducible representation.** If `ρ` is
irreducible and `W` is a nonzero subspace of `V`, then the translates `ρ g W` span `V`. -/
theorem IsIrreducible.iSup_map_eq_top [ρ.IsIrreducible] {W : Submodule k V} (hW : W ≠ ⊥) :
    ⨆ g, W.map (ρ g) = ⊤ := by
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.1 hW
  rw [eq_top_iff, ← span_range_apply_eq_top (ρ := ρ) hv0, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact Submodule.mem_iSup_of_mem g (Submodule.mem_map_of_mem hv)

/-- **An irreducible representation in which some nonzero vector has a countable orbit has
countable dimension.** -/
theorem IsIrreducible.rank_le_aleph0 [ρ.IsIrreducible] {v : V} (hv : v ≠ 0)
    (hc : (Set.range fun g ↦ ρ g v).Countable) : Module.rank k V ≤ Cardinal.aleph0 := by
  rw [← rank_top, ← IsIrreducible.span_range_apply_eq_top (ρ := ρ) hv]
  exact (rank_span_le _).trans hc.le_aleph0

/-- **Schur's lemma for irreducible representations of small dimension.** Over an algebraically
closed field `k`, if an irreducible representation has dimension less than `#k`, then every
intertwining endomorphism is a scalar. This replaces finite dimensionality in
`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed` by a
cardinality bound, which covers complex representations of countable dimension. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt [IsAlgClosed k]
    [ρ.IsIrreducible]
    (h : Cardinal.lift.{u} (Module.rank k V) < Cardinal.lift.{w} (Cardinal.mk k)) :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  open scoped MonoidAlgebra in
  have : Function.Bijective (algebraMap k (Module.End k[G] ρ.asModule)) :=
    IsSimpleModule.algebraMap_end_bijective_of_lift_rank_lt k h
  exact (Function.Bijective.of_comp_iff' (IntertwiningMap.equivAlgEnd (ρ := ρ)).bijective _).1 this

end Rank

open scoped MonoidAlgebra in
/-- **Schur's lemma for finite-dimensional endomorphism algebras.** Over an algebraically closed
field, if the endomorphism algebra of an irreducible representation is finite-dimensional, then
every intertwining endomorphism is multiplication by a unique scalar. The representation itself may
be infinite-dimensional. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_finiteDimensional_intertwiningMap
    {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    [IsAlgClosed k] {ρ : Representation k G V} [ρ.IsIrreducible]
    [FiniteDimensional k (IntertwiningMap ρ ρ)] :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  have : FiniteDimensional k (Module.End k[G] ρ.asModule) :=
    (IntertwiningMap.equivAlgEnd (ρ := ρ)).toLinearEquiv.finiteDimensional
  have : Function.Bijective (algebraMap k (Module.End k[G] ρ.asModule)) := by
    classical exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
  exact (Function.Bijective.of_comp_iff' (IntertwiningMap.equivAlgEnd (ρ := ρ)).bijective _).1 this

end Representation
