/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Character.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RingTheory.Semisimple.Multiplicity
public import TauCeti.RingTheory.Semisimple.Trace.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.Semisimple.HomDimension
-- Non-public: used only inside the proofs about the image of `k[G]`.
import TauCeti.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.SimpleModule.Subalgebra

/-!
# Semisimple representations are determined by their characters

Over a field of characteristic zero, two finite-dimensional semisimple representations of a monoid
with the same character are equivalent
(`Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation`). The monoid need
not be finite: for a finite group in characteristic zero every representation is semisimple by
Maschke's theorem, but the statement here is what applies to an infinite group such as `GL n ℂ`,
once complete reducibility is known by other means.

The character determines the trace of every element `a = ∑ a_g g` of the monoid algebra `k[G]`
acting on the representation, namely `∑ a_g χ(g)`. So the `k[G]`-modules of the two
representations are semisimple with equal trace functions, and
`IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq` identifies them.

In any characteristic, semisimple representations are also determined by the dimensions of the
spaces of intertwining maps out of their irreducible subrepresentations
(`Representation.nonempty_equiv_of_finrank_intertwiningMap_eq`). This is the form in which
multiplicities are known for the kernel and cokernel of an equivariant Fredholm operator.

A representation is semisimple exactly when `V` is a semisimple module over the image of `k[G]`
in `End_k(V)`; it is semisimple when that image is a semisimple ring, and conversely in finite
dimension.

## Main results

* `Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation`: **semisimple
  representations with the same character are equivalent.**
* `Representation.isSemisimpleRepresentation_prod`: a product of semisimple representations is
  semisimple, and `Representation.isSemisimpleRepresentation_prod_iff`: conversely, both factors
  of a semisimple product are semisimple.
* `Representation.isSemisimpleModule_asModule_iff_isSemisimpleModule_range_asAlgebraHom`:
  over any commutative ring `k`, `ρ.asModule` is semisimple over `k[G]` exactly when `V` is
  semisimple over the image of `k[G]`.
* `Representation.isSemisimpleRepresentation_of_isSemisimpleRing_range_asAlgebraHom` and
  `Representation.isSemisimpleRing_range_asAlgebraHom`: a representation is semisimple when the
  image of `k[G]` is a semisimple ring, and conversely in finite dimension.
* `Representation.IntertwiningMap.exists_comp_eq_id_of_surjective`: a surjective intertwining map
  out of a semisimple representation has a section.
* `Representation.isSemisimpleRepresentation_of_isMaximal`: a representation of a commutative monoid
  `C` killed by a maximal ideal of `k[C]` is semisimple.
* `Representation.IsIrreducible.exists_isMaximal_forall_asAlgebraHom_eq_zero`: such an ideal exists
  if the operators of `C` commute with an irreducible representation on the same space, which is
  finitely generated over `k[C]`.
* `Representation.finrank_intertwiningMap_comm_of_isSemisimpleRepresentation`: intertwining-space
  dimension is symmetric for finite-dimensional semisimple representations.
* `Representation.nonempty_equiv_of_finrank_intertwiningMap_eq`: over any field, two
  finite-dimensional semisimple representations are equivalent when every irreducible
  subrepresentation of either has intertwiner spaces of the same dimension into both.

## References

* S. Lang, *Algebra*, revised third edition, Chapter XVII, Corollary 3.8.
-/

public section

open scoped MonoidAlgebra

namespace Representation

section CommRing

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- `ρ.asModule` is semisimple over `k[G]` exactly when `V` is semisimple over the image of
`k[G]` in `End_k(V)`. -/
theorem isSemisimpleModule_asModule_iff_isSemisimpleModule_range_asAlgebraHom
    (ρ : Representation k G V) :
    IsSemisimpleModule k[G] ρ.asModule ↔ IsSemisimpleModule ρ.asAlgebraHom.range V := by
  -- `ρ.asModule` is a type synonym for `V`; its `range`-module structure is that of `V`, through
  -- which the action of `k[G]` on `ρ.asModule` factors.
  let : Module ρ.asAlgebraHom.range ρ.asModule := (inferInstance : Module ρ.asAlgebraHom.range V)
  exact RingHom.isSemisimpleModule_iff_of_surjective (M := ρ.asModule)
    ρ.asAlgebraHom.rangeRestrict.toRingHom (AlgHom.rangeRestrict_surjective _) fun _ _ ↦ rfl

end CommRing

variable {k G V W : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- **Semisimple representations are determined by their characters.** Over a field of
characteristic zero, two finite-dimensional semisimple representations of a monoid with the same
character are equivalent. The monoid need not be finite. -/
theorem nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation [CharZero k]
    [FiniteDimensional k V] [FiniteDimensional k W] (ρ : Representation k G V)
    (σ : Representation k G W) [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation]
    (h : ρ.character = σ.character) : Nonempty (ρ.Equiv σ) := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp ‹_›
  refine TauCeti.Representation.nonempty_equiv_iff.mpr <|
    IsSemisimpleModule.nonempty_linearEquiv_of_trace_eq (k := k) _ _ fun a => ?_
  rw [← LinearMap.trace_conj' _ ρ.asModuleEquiv, ← LinearMap.trace_conj' _ σ.asModuleEquiv]
  exact trace_asAlgebraHom_eq_of_character_eq h a

/-- **A product of semisimple representations is semisimple.** -/
instance isSemisimpleRepresentation_prod (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation] :
    (ρ.prod σ).IsSemisimpleRepresentation := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp ‹_›
  have := IsSemisimpleModule.prod (R := k[G]) (M := ρ.asModule) (N := σ.asModule)
  exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    (IsSemisimpleModule.congr (ρ.prodAsModuleEquiv σ))

/-- **A product representation is semisimple exactly when both factors are.** The factors are
quotients of the product, through the two projections. -/
theorem isSemisimpleRepresentation_prod_iff (ρ : Representation k G V)
    (σ : Representation k G W) : (ρ.prod σ).IsSemisimpleRepresentation ↔
      ρ.IsSemisimpleRepresentation ∧ σ.IsSemisimpleRepresentation := by
  refine ⟨fun h => ?_, fun ⟨_, _⟩ => inferInstance⟩
  simp only [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at h ⊢
  have := IsSemisimpleModule.congr (ρ.prodAsModuleEquiv σ).symm
  exact ⟨.of_surjective (LinearMap.fst k[G] ρ.asModule σ.asModule) LinearMap.fst_surjective,
    .of_surjective (LinearMap.snd k[G] ρ.asModule σ.asModule) LinearMap.snd_surjective⟩

/-- **A representation whose image algebra is a semisimple ring is semisimple.** No finiteness is
needed: `V` is a module over the image `A` of `k[G]` in `End_k(V)`, semisimple because `A` is, and
its subrepresentations are its `A`-submodules. -/
theorem isSemisimpleRepresentation_of_isSemisimpleRing_range_asAlgebraHom
    (ρ : Representation k G V) [IsSemisimpleRing ρ.asAlgebraHom.range] :
    ρ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule,
    isSemisimpleModule_asModule_iff_isSemisimpleModule_range_asAlgebraHom]
  infer_instance

/-- **The image algebra of a finite-dimensional semisimple representation is a semisimple
ring.** -/
theorem isSemisimpleRing_range_asAlgebraHom (ρ : Representation k G V) [FiniteDimensional k V]
    [ρ.IsSemisimpleRepresentation] : IsSemisimpleRing ρ.asAlgebraHom.range := by
  have := (isSemisimpleModule_asModule_iff_isSemisimpleModule_range_asAlgebraHom ρ).mp <|
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  exact Subalgebra.isSemisimpleRing_of_isSemisimpleModule _

/-- A finite-dimensional representation is semisimple exactly when the image of `k[G]` in
`End_k(V)` is a semisimple ring. -/
theorem isSemisimpleRing_range_asAlgebraHom_iff (ρ : Representation k G V)
    [FiniteDimensional k V] :
    IsSemisimpleRing ρ.asAlgebraHom.range ↔ ρ.IsSemisimpleRepresentation :=
  ⟨fun _ ↦ isSemisimpleRepresentation_of_isSemisimpleRing_range_asAlgebraHom ρ,
    fun _ ↦ isSemisimpleRing_range_asAlgebraHom ρ⟩

/-- **A surjective intertwining map out of a semisimple representation splits.** -/
theorem IntertwiningMap.exists_comp_eq_id_of_surjective {ρ : Representation k G V}
    {σ : Representation k G W} [ρ.IsSemisimpleRepresentation] (f : ρ.IntertwiningMap σ)
    (hf : Function.Surjective f) : ∃ s : σ.IntertwiningMap ρ, f.comp s = IntertwiningMap.id σ := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1 ‹_›
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property (equivLinearMapAsModule ρ σ f) hf
    LinearMap.id
  refine ⟨(equivLinearMapAsModule σ ρ).symm s, IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)⟩
  exact LinearMap.congr_fun hs w

section CommMonoid

variable {C : Type*} [CommMonoid C]

/-- **A representation of a commutative monoid killed by a maximal ideal of the group algebra is
semisimple.** It is a vector space over the residue field of the ideal. -/
theorem isSemisimpleRepresentation_of_isMaximal (τ : Representation k C V) {m : Ideal k[C]}
    [m.IsMaximal] (hm : ∀ r ∈ m, τ.asAlgebraHom r = 0) : τ.IsSemisimpleRepresentation := by
  have htors : Module.IsTorsionBySet k[C] τ.asModule m := fun x r ↦ by
    refine τ.asModuleEquiv.injective ?_
    rw [asModuleEquiv_map_smul, hm r r.property, LinearMap.zero_apply, map_zero]
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule, ← htors.isSemisimpleModule_iff]
  let : Field (k[C] ⧸ m) := Ideal.Quotient.field m
  let := htors.module
  infer_instance

/-- **A commutative monoid acting by endomorphisms of an irreducible representation is killed by a
maximal ideal.** Let `ρ` be an irreducible representation, and `ζ` a representation of a
commutative monoid `C` on the same space whose operators commute with those of `ρ`. If `ζ` is
finitely generated over `k[C]`, then some maximal ideal of `k[C]` acts on it by zero. No
finiteness over `k` is assumed. -/
theorem IsIrreducible.exists_isMaximal_forall_asAlgebraHom_eq_zero {ρ : Representation k G V}
    [ρ.IsIrreducible] (ζ : Representation k C V) [Module.Finite k[C] ζ.asModule]
    (h : ∀ g z, Commute (ρ g) (ζ z)) :
    ∃ m : Ideal k[C], m.IsMaximal ∧ ∀ r ∈ m, ζ.asAlgebraHom r = 0 := by
  have := ‹ρ.IsIrreducible›.nontrivial
  have : Nontrivial ζ.asModule := ζ.asModuleEquiv.symm.injective.nontrivial
  -- Take the annihilator of a simple quotient `ζ.asModule ⧸ N`.
  obtain ⟨N, hN⟩ := IsCoatomic.exists_coatom (Submodule k[C] ζ.asModule)
  have := isSimpleModule_iff_isCoatom.2 hN
  refine ⟨Module.annihilator k[C] (ζ.asModule ⧸ N), IsSimpleModule.annihilator_isMaximal,
    fun r hr ↦ ?_⟩
  -- Its elements act by equivariant maps for `ρ` which are not surjective, hence zero.
  let Φ : ρ.IntertwiningMap ρ := (ζ.asAlgebraHom r).intertwiningMap_of_isIntertwiningMap ρ ρ
    fun g x ↦ (LinearMap.congr_fun (ζ.commute_asAlgebraHom_of_forall_commute (h g) r) x).symm
  refine (IsIrreducible.surjective_or_eq_zero Φ).elim (fun hΦ ↦ (hN.1 ?_).elim) fun hΦ ↦
    congrArg IntertwiningMap.toLinearMap hΦ
  refine Submodule.eq_top_iff'.2 fun x ↦ ?_
  obtain ⟨w, hw⟩ := hΦ (ζ.asModuleEquiv x)
  have hx : x = r • ζ.asModuleEquiv.symm w := ζ.asModuleEquiv.injective (by
    rw [asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
    exact hw.symm)
  rw [hx, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  exact Module.mem_annihilator.1 hr _

end CommMonoid

/-- The spaces of intertwining maps in the two directions between finite-dimensional semisimple
representations have equal dimension. The monoid need not be finite. -/
theorem finrank_intertwiningMap_comm_of_isSemisimpleRepresentation
    [FiniteDimensional k V] [FiniteDimensional k W] (ρ : Representation k G V)
    (σ : Representation k G W) [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation] :
    Module.finrank k (IntertwiningMap ρ σ) = Module.finrank k (IntertwiningMap σ ρ) := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp ‹_›
  rw [(IntertwiningMap.equivLinearMapAsModule ρ σ).finrank_eq,
    (IntertwiningMap.equivLinearMapAsModule σ ρ).finrank_eq]
  exact TauCeti.finrank_linearMap_comm_of_isSemisimpleModule ρ.asModule σ.asModule

/-- **Semisimple representations are determined by intertwiner dimensions.** Two
finite-dimensional semisimple representations `ρ` and `σ` of a monoid over a field are equivalent
when every irreducible subrepresentation `τ` of either has spaces of intertwining maps `τ → ρ` and
`τ → σ` of the same dimension. Unlike the character criterion, this holds in every
characteristic. -/
theorem nonempty_equiv_of_finrank_intertwiningMap_eq [FiniteDimensional k V]
    [FiniteDimensional k W] (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation]
    (hρ : ∀ τ : Subrepresentation ρ, IsAtom τ →
      Module.finrank k (IntertwiningMap τ.toRepresentation ρ) =
        Module.finrank k (IntertwiningMap τ.toRepresentation σ))
    (hσ : ∀ τ : Subrepresentation σ, IsAtom τ →
      Module.finrank k (IntertwiningMap τ.toRepresentation ρ) =
        Module.finrank k (IntertwiningMap τ.toRepresentation σ)) :
    Nonempty (ρ.Equiv σ) := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp ‹_›
  refine TauCeti.Representation.nonempty_equiv_iff.mpr <|
    IsSemisimpleModule.nonempty_linearEquiv_of_finrank_linearMap_eq (k := k)
      (fun S _ ↦ ?_) (fun S _ ↦ ?_) <;>
  -- A simple submodule of the associated module is carried by an irreducible subrepresentation `τ`,
  -- whose intertwiners are the module maps out of that submodule; `τ` lives in `ρ` or in `σ`, and
  -- the matching hypothesis `hρ` or `hσ` is found by its type.
  · obtain ⟨τ, rfl⟩ : ∃ τ : Subrepresentation _, τ.asSubmodule = S :=
      Subrepresentation.subrepresentationSubmoduleOrderIso.surjective S
    simpa only [(τ.intertwiningMapEquivLinearMapAsSubmodule _).finrank_eq] using
      ‹∀ τ' : Subrepresentation _, IsAtom τ' →
        Module.finrank k (IntertwiningMap τ'.toRepresentation ρ) =
          Module.finrank k (IntertwiningMap τ'.toRepresentation σ)› τ
        (Subrepresentation.isSimpleModule_asSubmodule_iff.mp ‹_›)

end Representation
