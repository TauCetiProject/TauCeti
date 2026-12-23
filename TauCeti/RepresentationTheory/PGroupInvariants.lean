/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.GroupTheory.PGroup
-- Non-public: `TauCeti.Representation.ofModule'AsModuleEquiv` reads a simple group-algebra
-- module as a representation without proper subrepresentations, for the module form of the
-- normal-subgroup corollary.
import TauCeti.RepresentationTheory.OfModule
-- Non-public: `AddCommMonoid.zmodModule` makes a `p`-torsion additive monoid a `ZMod p`-module
-- only to build a finite invariant set inside a proof.
import Mathlib.Algebra.Module.ZMod
-- Non-public: `Module.finite_of_finite`, `Module.natCard_eq_pow_finrank` and the field structure of
-- `ZMod p` are what make that set finite and count it.
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod

/-!
# Invariants of a representation whose elements have `p`-power order in characteristic `p`

Over a semiring `k` of characteristic `p`, a representation `ρ` of a finite monoid on a
nonzero module, in which every `ρ g` has order a power of `p`, always has a nonzero fixed
vector: `Representation.exists_ne_zero_apply_eq_self_of_forall_pow_eq_one`. No finiteness or
dimension hypothesis on the module is needed, and `k` may be infinite or noncommutative. Over a
commutative ring, `Representation.invariants_ne_bot_of_forall_pow_eq_one` states this for a group
using the invariant submodule. Over a field and for a group this is the modular counterpart of
`Representation.IsIrreducible.invariants_eq_bot`, which
says that a nontrivial irreducible representation has no nonzero invariant vector; together they
say that such a representation is irreducible only if it is the trivial representation on a line.
Equivalently: over a field of characteristic `p`, the trivial module is the only irreducible
module of a finite `p`-group. That corollary is
`Representation.IsIrreducible.eq_trivial_of_forall_pow_expChar_pow_eq_one` in
`TauCeti/RepresentationTheory/Unipotent/PowerOrder.lean`, stated for a finite-dimensional
representation of any group; an irreducible representation of a finite group is
finite-dimensional (Mathlib's instance on `ρ.asModule`, read back on `V` along `ρ.asModuleEquiv`).

A finite normal `p`-subgroup of an arbitrary group acts trivially on every irreducible
representation in characteristic `p`: its nonzero invariant subspace is stable under the
whole group and must be the entire representation. This reduces the classification of simple
representations to the quotient by such a subgroup.

The fixed-vector statements assume the acting monoid is finite. For an infinite
group, the analogous statement is Kolchin's theorem, which fixes a vector of a
*finite-dimensional* vector space under a group of unipotent operators. The normal-subgroup
corollary here requires finiteness only of the subgroup.

## Main results

* `Representation.exists_ne_zero_apply_eq_self_of_forall_pow_eq_one`: **a representation of a
  finite monoid over a semiring of characteristic `p`, whose elements act with `p`-power order,
  has a nonzero fixed vector**, with `Representation.invariants_ne_bot_of_forall_pow_eq_one` its
  invariant-submodule form over a commutative ring.
* `Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`: a finite normal `p`-subgroup
  acts trivially on an irreducible representation in characteristic `p`, with
  `Representation.comp_eq_trivial_of_isPGroup_of_isSimpleOrder` its form over a commutative ring,
  `IsPGroup.of_smul_eq_self_of_isSimpleModule` its form for simple group-algebra modules and
  `IsPGroup.isTrivial_ofModule'_comp_subtype` its form as a trivial representation read off a
  simple module.

## References

The statement is classical: over a field of characteristic `p` the group algebra of a finite
`p`-group is a local ring, so the trivial module is its only irreducible module. Textbook accounts
are in J. L. Alperin, *Local Representation Theory*, Cambridge University Press (1986), and
P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016).
-/

public section

namespace Representation

universe u v w

section Semiring

variable {k : Type u} {G : Type v} {V : Type w} [Semiring k] [Monoid G]
  [AddCommMonoid V] [Module k V] (p : ℕ) [Fact p.Prime]

/-- The `ZMod p`-span of the orbit of a nonzero vector is a finite invariant set whose cardinality
`p` divides. It is delivered as a set because only its cardinality, its zero element and its
invariance are used downstream. -/
private theorem exists_finite_stable_set [CharP k p] [Finite G] (ρ : Representation k G V)
    {v : V} (hv : v ≠ 0) :
    ∃ A : Set V, A.Finite ∧ (0 : V) ∈ A ∧ v ∈ A ∧ p ∣ Nat.card A ∧
      ∀ g : G, ∀ x ∈ A, ρ g x ∈ A := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hptors : ∀ x : V, p • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  have _izmod : Module (ZMod p) V := AddCommMonoid.zmodModule hptors
  -- `p`-torsion supplies additive inverses via the `ZMod p`-module, as required by
  -- `Module.natCard_eq_pow_finrank` below. This construction definitionally extends the
  -- ambient `AddCommMonoid V`, so all module and submodule structures share addition and zero.
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup (ZMod p)
  obtain ⟨N, hN⟩ : ∃ N : Submodule (ZMod p) V,
      N = Submodule.span (ZMod p) (Set.range fun g : G => ρ g v) := ⟨_, rfl⟩
  -- the span of a finite set over a finite field is a finite set
  have : Module.Finite (ZMod p) ↥N := by
    rw [hN]; exact Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Finite ↥N := Module.finite_of_finite (ZMod p)
  have hvN : v ∈ N := by
    rw [hN]; exact Submodule.subset_span ⟨1, by simp⟩
  have : Nontrivial ↥N := ⟨⟨⟨v, hvN⟩, 0, by simpa [Submodule.mk_eq_zero] using hv⟩⟩
  -- its cardinality is a positive power of `p`, the vector `v` contributing the positivity
  have hcard : Nat.card ↥N = p ^ Module.finrank (ZMod p) ↥N := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hrank : Module.finrank (ZMod p) ↥N ≠ 0 := Module.finrank_pos.ne'
  refine ⟨(N : Set V), Set.toFinite _, N.zero_mem, hvN, hcard ▸ dvd_pow_self p hrank, ?_⟩
  -- `ρ g` is additive, hence `ZMod p`-linear, and permutes the spanning orbit
  intro g x hx
  have hle : N ≤ N.comap ((ρ g).toAddMonoidHom.toZModLinearMap p) := by
    rw [hN, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, AddMonoidHom.coe_toZModLinearMap,
      LinearMap.toAddMonoidHom_coe]
    exact Submodule.subset_span ⟨g * h, by simp⟩
  exact hle hx

/-- A monoid acting with `p`-power orders on a finite invariant set whose cardinality `p` divides
fixes a nonzero vector, because the zero vector is a fixed point it cannot be alone. -/
private theorem exists_ne_zero_fixed_vector_of_stable (ρ : Representation k G V)
    (hρ : ∀ g : G, ∃ n : ℕ, ρ g ^ p ^ n = 1) {A : Set V} (hAfin : A.Finite) (hA0 : (0 : V) ∈ A)
    (hpA : p ∣ Nat.card A) (hstab : ∀ g : G, ∀ x ∈ A, ρ g x ∈ A) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : G, ρ g v = v := by
  have : Finite A := hAfin.to_subtype
  -- the restricted action of `G` on `A`; `hsmul` records its defining evaluation
  let _ : SMul G A := ⟨fun g x => ⟨ρ g x, hstab g x x.property⟩⟩
  have hsmul : ∀ (g : G) (x : A), ((g • x : A) : V) = ρ g x := fun _ _ => rfl
  let _ : MulAction G A :=
    { one_smul := fun x => Subtype.ext (by rw [hsmul]; simp)
      mul_smul := fun g h x =>
        Subtype.ext (by rw [hsmul, hsmul, hsmul, map_mul]; exact mul_apply_eq_comp _ _ _) }
  let φ : G →* Function.End A := MulAction.toEndHom
  have hφ : ∀ (g : G) (x : A), ((φ g x : A) : V) = ρ g x := fun _ _ => rfl
  let H := MonoidHom.mrange φ
  -- Every element of the image has `p`-power order, so the image monoid is a group.
  have hpow (σ : H) : ∃ n : ℕ, σ ^ p ^ n = 1 := by
    obtain ⟨g, hg⟩ := σ.property
    obtain ⟨n, hn⟩ := hρ g
    refine ⟨n, Subtype.ext ?_⟩
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← hg, ← map_pow]
    funext x
    apply Subtype.ext
    rw [hφ, map_pow, hn]
    exact one_apply_eq_self _
  let _ : Group H := groupOfIsUnit fun σ => by
    obtain ⟨n, hn⟩ := hpow σ
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _, hn⟩).isUnit
  have hPG : IsPGroup p H := hpow
  -- The image monoid acts by evaluation of its underlying endomorphism.
  have hval : ∀ (σ : H) (x : A), σ • x = (σ : Function.End A) x := fun _ _ => rfl
  -- the zero vector is a fixed point, so the orbit count produces a second one
  have h0 : (⟨0, hA0⟩ : A) ∈ MulAction.fixedPoints H A := by
    intro σ
    obtain ⟨g, hg⟩ := σ.property
    rw [hval]
    apply Subtype.ext
    rw [← hg, hφ]
    simp
  obtain ⟨b, hb, hne⟩ :=
    hPG.exists_fixed_point_of_prime_dvd_card_of_fixed_point (α := A) hpA h0
  refine ⟨(b : V), fun h => hne (Subtype.ext h.symm), fun g => ?_⟩
  -- the element of the image named by `g` acts as `ρ g`, again by the definition of the action
  exact congrArg Subtype.val (hb ⟨φ g, g, rfl⟩)

/-- **A representation of a finite monoid in which every element acts with `p`-power order, over a
semiring of characteristic `p`, has a nonzero fixed vector.** Neither finite generation nor finite
dimensionality of the module is assumed, and `k` may be infinite or noncommutative. -/
theorem exists_ne_zero_apply_eq_self_of_forall_pow_eq_one [CharP k p] [Finite G] [Nontrivial V]
    (ρ : Representation k G V) (hρ : ∀ g : G, ∃ n : ℕ, ρ g ^ p ^ n = 1) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : G, ρ g v = v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨A, hAfin, hA0, -, hpA, hstab⟩ := exists_finite_stable_set p ρ hv
  exact exists_ne_zero_fixed_vector_of_stable p ρ hρ hAfin hA0 hpA hstab

end Semiring

section CommRing

variable {k : Type u} {G : Type v} {V : Type w} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V] (p : ℕ) [Fact p.Prime]

/-- The invariant-submodule form of
`Representation.exists_ne_zero_apply_eq_self_of_forall_pow_eq_one` over a commutative ring:
a representation of a finite group acting with `p`-power orders in characteristic `p` has a
nonzero invariant vector. No finiteness hypothesis on the module is assumed. -/
theorem invariants_ne_bot_of_forall_pow_eq_one [CharP k p] [Finite G] [Nontrivial V]
    (ρ : Representation k G V) (hρ : ∀ g : G, ∃ n : ℕ, ρ g ^ p ^ n = 1) :
    ρ.invariants ≠ ⊥ := by
  obtain ⟨v, hv0, hv⟩ := ρ.exists_ne_zero_apply_eq_self_of_forall_pow_eq_one p hρ
  exact (Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩

end CommRing

section NormalSubgroup

variable {G : Type v} {V : Type w} [Group G] [AddCommGroup V] (p : ℕ) [Fact p.Prime]

/-- **A finite normal `p`-subgroup acts trivially on a representation without proper nonzero
subrepresentations** over a commutative ring of characteristic `p`. The ambient group and the
representation need not be finite. Over a field this is
`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`. -/
theorem comp_eq_trivial_of_isPGroup_of_isSimpleOrder {R : Type u} [CommRing R] [CharP R p]
    [Module R V] (ρ : Representation R G V) [IsSimpleOrder (Subrepresentation ρ)] (N : Subgroup G)
    [N.Normal] [Finite N] (hN : IsPGroup p N) : ρ.comp N.subtype = trivial R N V := by
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun _ ↦
    not_subsingleton (Subrepresentation ρ)
      ⟨fun _ _ ↦ Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)⟩
  let W : Subrepresentation ρ :=
    ⟨Representation.invariants (ρ.comp N.subtype), ρ.le_comap_invariants N⟩
  have hW : W ≠ ⊥ := by
    intro h
    apply invariants_ne_bot_of_forall_pow_eq_one p (ρ.comp N.subtype)
      (fun g ↦ by
        obtain ⟨n, hn⟩ := hN g
        exact ⟨n, by rw [← map_pow, hn, map_one]⟩)
    exact congrArg Subrepresentation.toSubmodule h
  have htop : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hW
  ext g v
  have hv : v ∈ W.toSubmodule := by rw [htop]; trivial
  exact hv g

/-- A finite normal `p`-subgroup acts trivially on every irreducible representation in
characteristic `p`. The ambient group and the representation need not be finite. -/
theorem IsIrreducible.comp_eq_trivial_of_isPGroup {k : Type u} [Field k] [CharP k p] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) (N : Subgroup G) [N.Normal] [Finite N]
    (hN : IsPGroup p N) : ρ.comp N.subtype = trivial k N V :=
  have := hρ
  comp_eq_trivial_of_isPGroup_of_isSimpleOrder p ρ N hN

end NormalSubgroup

end Representation

namespace IsPGroup

open scoped MonoidAlgebra

variable {k : Type*} {G : Type*} [CommRing k] [Group G] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **A finite normal `p`-subgroup acts trivially on every simple `k[G]`-module**, for a
commutative ring `k` of characteristic `p`: the module form of
`Representation.comp_eq_trivial_of_isPGroup_of_isSimpleOrder`. The ambient group and the module need
not be finite. -/
theorem of_smul_eq_self_of_isSimpleModule {N : Subgroup G} [N.Normal] [Finite N]
    (hN : IsPGroup p N) (M : Type*) [AddCommGroup M] [Module k[G] M] [IsSimpleModule k[G] M]
    {n : G} (hn : n ∈ N) (m : M) : MonoidAlgebra.of k G n • m = m := by
  let := Module.restrictScalars k k[G] M
  let := IsScalarTower.restrictScalars k k[G] M
  have : IsSimpleModule k[G] (Representation.ofModule' (k := k) (G := G) M).asModule :=
    (TauCeti.Representation.ofModule'AsModuleEquiv M).isSimpleModule_iff.2 inferInstance
  have : IsSimpleOrder (Subrepresentation (Representation.ofModule' (k := k) (G := G) M)) :=
    (OrderIso.isSimpleOrder_iff Subrepresentation.subrepresentationSubmoduleOrderIso).2
      ((isSimpleModule_iff _ _).1 this)
  have h := Representation.comp_eq_trivial_of_isPGroup_of_isSimpleOrder p
    (Representation.ofModule' (k := k) (G := G) M) N hN
  simpa using LinearMap.congr_fun (congrArg (· ⟨n, hn⟩) h) m

/-- **A finite normal `p`-subgroup acts trivially on a simple module.** Let `Q` be a finite
normal `p`-subgroup of `G` and let `S` be a simple `k[G]`-module over a commutative ring `k` of
characteristic `p`. Then the restriction of the representation read off `S` to `Q` is
trivial. -/
theorem isTrivial_ofModule'_comp_subtype {Q : Subgroup G} (hQ : IsPGroup p Q) [Q.Normal]
    [Finite Q] (S : Type*) [AddCommGroup S] [Module k S] [Module k[G] S]
    [IsScalarTower k k[G] S] [IsSimpleModule k[G] S] :
    Representation.IsTrivial
      ((Representation.ofModule' (k := k) (G := G) S).comp Q.subtype) := by
  refine ⟨fun q ↦ ?_⟩
  ext x
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, LinearMap.id_coe, id_eq]
  rw [TauCeti.Representation.ofModule'_apply]
  exact hQ.of_smul_eq_self_of_isSimpleModule S q.property x

end IsPGroup
