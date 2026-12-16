/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Substructures
public import TauCeti.ModelTheory.SetTheory.ZFSet
public import TauCeti.Order.PFilter.Generic
public import TauCeti.SetTheory.Forcing.PName.Forces

/-!
# The extension by a filter and the truth lemma

Let `P` be a preorder of forcing conditions, smaller conditions being stronger, let `N` be a
subname-closed set of poset names, and let `G` be a filter of conditions. The *extension*
`N[G]` (`TauCeti.Forcing.PName.extension N G`) is the set of valuations at `G` of the names of
`N`, a substructure of the universe of sets for the language of set theory. Since `N` is closed
under subnames, the extension is transitive, and so satisfies Extensionality. This file proves the
**truth lemma**: for a bounded formula `φ` of set theory whose variables are assigned names of
`N`,

`N[G] ⊨ φ(τ[G]) ↔ ∃ p ∈ G, p ⊩_N φ(τ)`,

the quantifiers ranging over `N[G]` on the left and over `N` in the forcing relation
`TauCeti.Forcing.PName.Forces` on the right. The truth lemma does not hold for every filter: it
holds for a filter meeting a specified family of dense sets of conditions, the *truth tests* of
`φ` (`TauCeti.Forcing.PName.truthTests`). These are

* the atomic tests `TauCeti.Forcing.PName.memTest σ τ` and `TauCeti.Forcing.PName.eqTest σ τ`
  for all names `σ` and `τ` of `N`: conditions deciding membership through a child of `τ`, and
  conditions forcing equality or refuting it through a child of either name;
* for each implication `φ → ψ` occurring in `φ`, the conditions deciding `φ`;
* for each universal formula `∀ x, φ(x)` occurring in `φ`, the conditions forcing it or the
  negation of one of its instances.

Each truth test is dense, and when `N` is countable there are countably many of them, so every
condition lies in a filter meeting them (`TauCeti.Forcing.PName.exists_mem_isGeneric_truthTests`,
by the Rasiowa–Sikorski lemma). Over a countable family of names, a condition therefore forces a
formula exactly when the formula holds in the extension by every filter through the condition
that meets its truth tests (`TauCeti.Forcing.PName.forces_iff_forall_realize_toExtension`).

## Main declarations

* `TauCeti.Forcing.PName.extension N G`: the extension, with the valuation map
  `TauCeti.Forcing.PName.toExtension G : N → extension N G`.
* `TauCeti.Forcing.PName.SubnameClosed.mem_extension_of_mem`,
  `TauCeti.Forcing.PName.SubnameClosed.mem_range_subtype_extension`,
  `TauCeti.Forcing.PName.SubnameClosed.realize_extensionality_extension`: the extension is
  transitive, and so satisfies Extensionality.
* `TauCeti.Forcing.PName.memTest`, `TauCeti.Forcing.PName.eqTest`,
  `TauCeti.Forcing.PName.atomicTests N`: the atomic tests.
* `TauCeti.Forcing.PName.val_mem_val_iff_exists_forcesMem`,
  `TauCeti.Forcing.PName.val_equiv_val_iff_exists_forcesEq`: the atomic truth lemma.
* `TauCeti.Forcing.PName.truthTests N v φ`: the truth tests of a formula, with
  `TauCeti.Forcing.PName.isCoinitial_of_mem_truthTests` and
  `TauCeti.Forcing.PName.countable_truthTests`.
* `TauCeti.Forcing.PName.realize_toExtension_iff_exists_forces`: the truth lemma.
* `TauCeti.Forcing.PName.forces_iff_forall_realize_toExtension`: forcing is truth in every
  extension by a filter meeting the truth tests, over a countable family of names.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §3 (the truth lemma, Theorem 3.5, proved from the definition of the forcing
  relation by recursion on formulas, Lemma 3.6).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14, the forcing
  theorem (Theorem 14.7).
-/

public section

universe u w

namespace TauCeti.Forcing.PName

open FirstOrder Language BoundedFormula Order Set

variable {P : Type u} {N : Set (PName.{u, w} P)} {σ τ : PName.{u, w} P}

/-! ### The extension -/

section Extension

variable (N) (G : Set P)

/-- The extension `N[G]` of a set `N` of poset names by a set `G` of conditions: the sets that
are valuations at `G` of names of `N`, with the membership of the universe of sets. -/
def extension : Language.set.Substructure ZFSet.{w} :=
  Substructure.closure Language.set ((fun τ : PName.{u, w} P ↦ ZFSet.mk (τ.val G)) '' N)

variable {N G}

/-- The elements of the extension are the valuations of the names of `N`. -/
theorem mem_extension_iff {x : ZFSet.{w}} : x ∈ extension N G ↔ ∃ τ ∈ N, ZFSet.mk (τ.val G) = x :=
  by rw [extension, Substructure.mem_closure_iff_of_isRelational, mem_image]

variable (G)

/-- The valuation at `G` of a name of `N`, as an element of the extension `N[G]`. -/
def toExtension (τ : N) : extension N G :=
  ⟨ZFSet.mk ((τ : PName.{u, w} P).val G), mem_extension_iff.2 ⟨τ, τ.property, rfl⟩⟩

@[simp]
theorem coe_toExtension (τ : N) :
    (toExtension G τ : ZFSet.{w}) = ZFSet.mk ((τ : PName.{u, w} P).val G) :=
  (rfl)

/-- Every element of the extension is the valuation of a name of `N`. -/
theorem toExtension_surjective : Function.Surjective (toExtension (N := N) G) := by
  rintro ⟨x, hx⟩
  obtain ⟨τ, hτ, rfl⟩ := mem_extension_iff.1 hx
  exact ⟨⟨τ, hτ⟩, rfl⟩

variable {G}

/-- Two names have the same valuation in the extension exactly when their valuations are
extensionally equivalent pre-sets. -/
@[simp]
theorem toExtension_eq_toExtension_iff {σ τ : N} :
    toExtension G σ = toExtension G τ ↔
      ((σ : PName.{u, w} P).val G).Equiv ((τ : PName.{u, w} P).val G) := by
  rw [← Subtype.coe_inj, coe_toExtension, coe_toExtension, ZFSet.eq]

/-- Membership between valuations in the extension is membership of pre-sets. -/
theorem toExtension_mem_toExtension_iff {σ τ : N} :
    (toExtension G σ : ZFSet.{w}) ∈ (toExtension G τ : ZFSet.{w}) ↔
      (σ : PName.{u, w} P).val G ∈ (τ : PName.{u, w} P).val G := by
  rw [coe_toExtension, coe_toExtension, ZFSet.mk_mem_iff]

/-- **The extension is transitive.** For a subname-closed set `N` of names, every element of an
element of the extension `N[G]` belongs to `N[G]`: it is the valuation of a child of a name of
`N`. -/
theorem SubnameClosed.mem_extension_of_mem (hN : SubnameClosed N) {x y : ZFSet.{w}}
    (hx : x ∈ extension N G) (hy : y ∈ x) : y ∈ extension N G := by
  obtain ⟨τ, hτ, rfl⟩ := mem_extension_iff.1 hx
  obtain ⟨σ, hσ, rfl⟩ := hN.exists_mem_eq_mk_val_of_mem_mk_val hτ hy
  exact mem_extension_iff.2 ⟨σ, hσ, rfl⟩

/-- For a subname-closed set `N` of names, the inclusion of the extension `N[G]` into the
universe of sets has transitive range: every member of an element of `N[G]` belongs to `N[G]`. -/
theorem SubnameClosed.mem_range_subtype_extension (hN : SubnameClosed N) (x : extension N G)
    {y : ZFSet.{w}} (hy : y ∈ (extension N G).subtype x) :
    y ∈ Set.range (extension N G).subtype :=
  ⟨⟨y, hN.mem_extension_of_mem x.prop hy⟩, rfl⟩

/-- For a subname-closed set `N` of names, the extension `N[G]` satisfies Extensionality, since
it is transitive. -/
theorem SubnameClosed.realize_extensionality_extension (hN : SubnameClosed N) :
    extension N G ⊨ set.extensionality :=
  ZFSet.realize_extensionality_of_embedding _ fun x _ ↦ hN.mem_range_subtype_extension x

end Extension

variable [Preorder P]

/-! ### The atomic tests -/

/-- The conditions deciding through a child of `τ` whether `σ` belongs to `τ`: those forcing
`σ ∉ τ`, that is below which no condition forces `σ ∈ τ`, and those lying below the condition of
a child of `τ` forced equal to `σ`. -/
def memTest (σ τ : PName.{u, w} P) : Set P :=
  {p | (∀ q ≤ p, ¬σ.ForcesMem τ q) ∨ ∃ j, p ≤ τ.cond j ∧ σ.ForcesEq (τ.child j) p}

/-- The conditions deciding through a child whether `σ` equals `τ`: those forcing `σ = τ`, and
those lying below the condition of a child of one of the names and forcing that this child does
not belong to the other name. -/
def eqTest (σ τ : PName.{u, w} P) : Set P :=
  {p | σ.ForcesEq τ p ∨ (∃ i, p ≤ σ.cond i ∧ ∀ q ≤ p, ¬(σ.child i).ForcesMem τ q) ∨
    ∃ j, p ≤ τ.cond j ∧ ∀ q ≤ p, ¬(τ.child j).ForcesMem σ q}

@[simp]
theorem mem_memTest {p : P} :
    p ∈ memTest σ τ ↔
      (∀ q ≤ p, ¬σ.ForcesMem τ q) ∨ ∃ j, p ≤ τ.cond j ∧ σ.ForcesEq (τ.child j) p :=
  Iff.rfl

@[simp]
theorem mem_eqTest {p : P} :
    p ∈ eqTest σ τ ↔ σ.ForcesEq τ p ∨ (∃ i, p ≤ σ.cond i ∧ ∀ q ≤ p, ¬(σ.child i).ForcesMem τ q) ∨
      ∃ j, p ≤ τ.cond j ∧ ∀ q ≤ p, ¬(τ.child j).ForcesMem σ q :=
  Iff.rfl

/-- The conditions deciding membership through a child are dense. -/
theorem isCoinitial_memTest (σ τ : PName.{u, w} P) : IsCoinitial (memTest σ τ) := by
  intro p
  by_cases h : ∃ q ≤ p, σ.ForcesMem τ q
  · obtain ⟨q, hqp, hq⟩ := h
    obtain ⟨r, hrq, j, hj, hr⟩ := forcesMem_iff.1 hq q le_rfl
    exact ⟨r, .inr ⟨j, hj, hr⟩, hrq.trans hqp⟩
  · push Not at h
    exact ⟨p, .inl h, le_rfl⟩

/-- The conditions deciding equality through a child are dense. -/
theorem isCoinitial_eqTest (σ τ : PName.{u, w} P) : IsCoinitial (eqTest σ τ) := by
  intro p
  by_cases h : σ.ForcesEq τ p
  · exact ⟨p, .inl h, le_rfl⟩
  -- A condition not forcing `σ = τ` has a strengthening, below the condition of a child of one
  -- name, that does not force this child into the other name.
  rw [forcesEq_iff_forcesMem] at h
  simp only [not_and_or, not_forall] at h
  rcases h with ⟨i, r, hrp, hri, hr⟩ | ⟨j, r, hrp, hrj, hr⟩
  · obtain ⟨s, hsr, hs⟩ := exists_le_forall_not_forcesMem_of_not_forcesMem hr
    exact ⟨s, .inr (.inl ⟨i, hsr.trans hri, hs⟩), hsr.trans hrp⟩
  · obtain ⟨s, hsr, hs⟩ := exists_le_forall_not_forcesMem_of_not_forcesMem hr
    exact ⟨s, .inr (.inr ⟨j, hsr.trans hrj, hs⟩), hsr.trans hrp⟩

variable (N) in
/-- The atomic tests of a set `N` of names: the tests `memTest σ τ` and `eqTest σ τ` for all
names `σ` and `τ` of `N`. -/
def atomicTests : Set (Set P) :=
  image2 memTest N N ∪ image2 eqTest N N

/-- The atomic tests of `N` are the tests `memTest σ τ` and `eqTest σ τ` for names `σ` and `τ`
of `N`. -/
@[simp]
theorem mem_atomicTests {D : Set P} :
    D ∈ atomicTests N ↔ ∃ σ ∈ N, ∃ τ ∈ N, D = memTest σ τ ∨ D = eqTest σ τ := by
  simp only [atomicTests, mem_union, mem_image2]
  grind

/-- A filter meets the atomic tests of `N` exactly when it meets `memTest σ τ` and `eqTest σ τ`
for all names `σ` and `τ` of `N`. -/
theorem isGeneric_atomicTests_iff {G : PFilter P} :
    G.IsGeneric (atomicTests N) ↔
      ∀ σ ∈ N, ∀ τ ∈ N, (∃ p ∈ G, p ∈ memTest σ τ) ∧ ∃ p ∈ G, p ∈ eqTest σ τ := by
  rw [atomicTests, PFilter.isGeneric_union, PFilter.isGeneric_iff, PFilter.isGeneric_iff,
    forall_mem_image2, forall_mem_image2]
  exact ⟨fun h σ hσ τ hτ ↦ ⟨h.1 σ hσ τ hτ, h.2 σ hσ τ hτ⟩,
    fun h ↦ ⟨fun σ hσ τ hτ ↦ (h σ hσ τ hτ).1, fun σ hσ τ hτ ↦ (h σ hσ τ hτ).2⟩⟩

/-- Every atomic test is dense. -/
theorem isCoinitial_of_mem_atomicTests {D : Set P} (hD : D ∈ atomicTests N) : IsCoinitial D := by
  obtain ⟨σ, -, τ, -, rfl | rfl⟩ := mem_atomicTests.1 hD
  exacts [isCoinitial_memTest σ τ, isCoinitial_eqTest σ τ]

/-- A countable set of names has countably many atomic tests. -/
theorem countable_atomicTests (hN : N.Countable) : (atomicTests N).Countable :=
  (hN.image2 hN _).union (hN.image2 hN _)

/-! ### The atomic truth lemma -/

section Atomic

variable {G : PFilter P}

/-- A filter cannot contain both a condition forcing `σ ∈ τ` and a condition below which no
condition forces it. -/
private theorem false_of_forcesMem_of_forall_not_forcesMem {p q : P} (hp : p ∈ G)
    (hpm : σ.ForcesMem τ p) (hq : q ∈ G) (hn : ∀ r ≤ q, ¬σ.ForcesMem τ r) : False :=
  let ⟨r, _, hrp, hrq⟩ := G.directed p hp q hq
  hn r hrq (hpm.mono hrp)

/-- Membership of valuations from equality of valuations: if the equality of the valuations of
`σ` and of each child of `τ` is witnessed by forced equality in `G`, and `G` meets `memTest σ τ`,
then so is the membership of the valuation of `σ` in that of `τ`. -/
private theorem val_mem_val_iff_of_forall (hmem : ∃ p ∈ G, p ∈ memTest σ τ)
    (h : ∀ j, (σ.val G).Equiv ((τ.child j).val G) ↔ ∃ p ∈ G, σ.ForcesEq (τ.child j) p) :
    σ.val G ∈ τ.val G ↔ ∃ p ∈ G, σ.ForcesMem τ p := by
  rw [mem_val_iff]
  constructor
  · rintro ⟨j, hj, he⟩
    obtain ⟨p, hp, hpe⟩ := (h j).1 he
    obtain ⟨r, hr, hrp, hrj⟩ := G.directed p hp _ hj
    exact ⟨r, hr, forcesMem_iff.2 fun q hq ↦ ⟨q, le_rfl, j, hq.trans hrj, hpe.mono (hq.trans hrp)⟩⟩
  · rintro ⟨p, hp, hpm⟩
    obtain ⟨q, hq, hn | ⟨j, hqj, hqe⟩⟩ := hmem
    · exact (false_of_forcesMem_of_forall_not_forcesMem hp hpm hq hn).elim
    · exact ⟨j, G.mem_of_le hqj hq, (h j).2 ⟨q, hq, hqe⟩⟩

variable (hN : SubnameClosed N) (hG : G.IsGeneric (atomicTests N))
include hN hG

/-- The inductive step of the atomic truth lemma for equality, assuming it for each child of
`σ` and every name of `N`. -/
private theorem val_equiv_val_iff_of_forall (hσ : σ ∈ N) (hτ : τ ∈ N)
    (ih : ∀ i, ∀ υ ∈ N,
      ((σ.child i).val G).Equiv (υ.val G) ↔ ∃ p ∈ G, (σ.child i).ForcesEq υ p) :
    (σ.val G).Equiv (τ.val G) ↔ ∃ p ∈ G, σ.ForcesEq τ p := by
  have hG' := isGeneric_atomicTests_iff.1 hG
  -- The atomic truth lemma for membership of a child of either name in the other name.
  have hστ (i) : (σ.child i).val G ∈ τ.val G ↔ ∃ p ∈ G, (σ.child i).ForcesMem τ p :=
    val_mem_val_iff_of_forall (hG' _ (hN.child_mem hσ i) τ hτ).1
      fun j ↦ ih i _ (hN.child_mem hτ j)
  have hτσ (j) : (τ.child j).val G ∈ σ.val G ↔ ∃ p ∈ G, (τ.child j).ForcesMem σ p :=
    val_mem_val_iff_of_forall (hG' _ (hN.child_mem hτ j) σ hσ).1 fun i ↦
      PSet.Equiv.comm.trans ((ih i _ (hN.child_mem hτ j)).trans
        (exists_congr fun _ ↦ and_congr_right' forcesEq_comm))
  constructor
  · intro he
    obtain ⟨q, hq, hqe | ⟨i, hqi, hn⟩ | ⟨j, hqj, hn⟩⟩ := (hG' σ hσ τ hτ).2
    · exact ⟨q, hq, hqe⟩
    · obtain ⟨p, hp, hpm⟩ := (hστ i).1 ((PSet.Mem.congr_right he).1
        (val_child_mem_val (G.mem_of_le hqi hq)))
      exact (false_of_forcesMem_of_forall_not_forcesMem hp hpm hq hn).elim
    · obtain ⟨p, hp, hpm⟩ := (hτσ j).1 ((PSet.Mem.congr_right he).2
        (val_child_mem_val (G.mem_of_le hqj hq)))
      exact (false_of_forcesMem_of_forall_not_forcesMem hp hpm hq hn).elim
  · rintro ⟨p, hp, hpe⟩
    rw [forcesEq_iff_forcesMem] at hpe
    refine PSet.Mem.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨i, hi, hzi⟩ := mem_val_iff.1 hz
      obtain ⟨r, hr, hrp, hri⟩ := G.directed p hp _ hi
      exact (PSet.Mem.congr_left hzi).2 ((hστ i).2 ⟨r, hr, hpe.1 i r hrp hri⟩)
    · obtain ⟨j, hj, hzj⟩ := mem_val_iff.1 hz
      obtain ⟨r, hr, hrp, hrj⟩ := G.directed p hp _ hj
      exact (PSet.Mem.congr_left hzj).2 ((hτσ j).2 ⟨r, hr, hpe.2 j r hrp hrj⟩)

/-- **The atomic truth lemma for equality.** For names `σ` and `τ` of a subname-closed set `N`
and a filter `G` meeting the atomic tests of `N`, the valuations of `σ` and `τ` at `G` are
extensionally equivalent exactly when some condition of `G` forces `σ = τ`. -/
theorem val_equiv_val_iff_exists_forcesEq (hσ : σ ∈ N) (hτ : τ ∈ N) :
    (σ.val G).Equiv (τ.val G) ↔ ∃ p ∈ G, σ.ForcesEq τ p := by
  induction σ generalizing τ with
  | mk ι c a ih =>
    refine val_equiv_val_iff_of_forall hN hG hσ hτ fun i υ hυ ↦ ?_
    simp only [child_mk] at hσ ⊢
    exact ih i (hN.child_mem hσ i) hυ

/-- **The atomic truth lemma for membership.** For names `σ` and `τ` of a subname-closed set `N`
and a filter `G` meeting the atomic tests of `N`, the valuation of `σ` at `G` belongs to that of
`τ` exactly when some condition of `G` forces `σ ∈ τ`. -/
theorem val_mem_val_iff_exists_forcesMem (hσ : σ ∈ N) (hτ : τ ∈ N) :
    σ.val G ∈ τ.val G ↔ ∃ p ∈ G, σ.ForcesMem τ p :=
  val_mem_val_iff_of_forall (((isGeneric_atomicTests_iff.1 hG) σ hσ τ hτ).1)
    fun j ↦ val_equiv_val_iff_exists_forcesEq hN hG hσ (hN.child_mem hτ j)

end Atomic

/-! ### The truth tests of a formula -/

variable {α : Type*} {n : ℕ}

variable (N) in
/-- The truth tests of a bounded formula `φ` of set theory whose free variables are assigned the
names `v`: sets of conditions such that, when `N` is subname-closed, the truth lemma for `φ` holds
at any filter `G` meeting them, for every assignment of names of `N` to the bound variables.

* An atomic formula has the atomic tests of `N`.
* An implication `φ → ψ` has the tests of `φ` and of `ψ`, and the conditions deciding `φ`.
* A universal formula `∀ x, φ(x)` has the tests of `φ`, and the conditions forcing it or the
  negation of one of its instances. -/
def truthTests (v : α → N) : ∀ {n : ℕ}, Language.set.BoundedFormula α n → Set (Set P)
  | _, falsum => ∅
  | _, equal _ _ => atomicTests N
  | _, rel _ _ => atomicTests N
  | _, imp φ ψ => truthTests v φ ∪ truthTests v ψ ∪
      range fun xs ↦ {p | Forces N φ v xs p ∨ Forces N φ.not v xs p}
  | _, all φ => truthTests v φ ∪
      range fun xs ↦ {p | Forces N φ.all v xs p ∨ ∃ τ : N, Forces N φ.not v (Fin.snoc xs τ) p}

variable {v : α → N}

@[simp]
theorem truthTests_falsum : truthTests N v (falsum : Language.set.BoundedFormula α n) = ∅ := by
  rw [truthTests]

@[simp]
theorem truthTests_equal (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    truthTests N v (equal t₁ t₂) = atomicTests N := by
  rw [truthTests]

@[simp]
theorem truthTests_rel {l : ℕ} (R : Language.set.Relations l)
    (ts : Fin l → Language.set.Term (α ⊕ Fin n)) :
    truthTests N v (rel R ts) = atomicTests N := by
  rw [truthTests]

@[simp]
theorem truthTests_imp (φ ψ : Language.set.BoundedFormula α n) :
    truthTests N v (φ.imp ψ) = truthTests N v φ ∪ truthTests N v ψ ∪
      range fun xs ↦ {p | Forces N φ v xs p ∨ Forces N φ.not v xs p} := by
  rw [truthTests]

@[simp]
theorem truthTests_all (φ : Language.set.BoundedFormula α (n + 1)) :
    truthTests N v φ.all = truthTests N v φ ∪
      range fun xs ↦ {p | Forces N φ.all v xs p ∨ ∃ τ : N, Forces N φ.not v (Fin.snoc xs τ) p} := by
  rw [truthTests]

/-- Every truth test is dense. -/
theorem isCoinitial_of_mem_truthTests {φ : Language.set.BoundedFormula α n} {D : Set P}
    (hD : D ∈ truthTests N v φ) : IsCoinitial D := by
  induction φ with
  | falsum => simp at hD
  | equal => exact isCoinitial_of_mem_atomicTests (by simpa using hD)
  | rel => exact isCoinitial_of_mem_atomicTests (by simpa using hD)
  | imp φ ψ ihφ ihψ =>
    rcases hD with (hD | hD) | ⟨xs, rfl⟩
    exacts [ihφ hD, ihψ hD, isCoinitial_setOf_forces_or_forces_not φ v xs]
  | all φ ih =>
    rcases hD with hD | ⟨xs, rfl⟩
    exacts [ih hD, isCoinitial_setOf_forces_all_or_exists_forces_not φ v xs]

/-- Over a countable set of names, a formula has countably many truth tests. -/
theorem countable_truthTests (hN : N.Countable) (φ : Language.set.BoundedFormula α n) :
    (truthTests N v φ).Countable := by
  have := hN.to_subtype
  induction φ with
  | falsum => simp
  | equal => simpa using countable_atomicTests hN
  | rel => simpa using countable_atomicTests hN
  | imp φ ψ ihφ ihψ => simpa only [truthTests_imp] using (ihφ.union ihψ).union (countable_range _)
  | all φ ih => simpa only [truthTests_all] using ih.union (countable_range _)

/-- Over a countable set of names, every condition lies in a filter meeting the truth tests of a
given formula, by the Rasiowa–Sikorski lemma. -/
theorem exists_mem_isGeneric_truthTests (hN : N.Countable) (φ : Language.set.BoundedFormula α n)
    (v : α → N) (p : P) : ∃ G : PFilter P, p ∈ G ∧ G.IsGeneric (truthTests N v φ) :=
  PFilter.exists_mem_isGeneric_of_isCoinitial (countable_truthTests hN φ)
    (fun _ ↦ isCoinitial_of_mem_truthTests) p

/-! ### The truth lemma -/

section TruthLemma

variable {G : PFilter P}

/-- A filter cannot contain both a condition forcing a formula and one forcing its negation. -/
private theorem false_of_forces_of_forces_not {φ : Language.set.BoundedFormula α n}
    {xs : Fin n → N} {p q : P} (hp : p ∈ G) (hpφ : Forces N φ v xs p) (hq : q ∈ G)
    (hqn : Forces N φ.not v xs q) : False :=
  let ⟨_, _, hrp, hrq⟩ := G.directed p hp q hq
  (hpφ.mono hrp).not_forces_not (hqn.mono hrq)

/-- A term of set theory, a variable, is realized in the extension at valuations of names by the
valuation of the name assigned to that variable. -/
private theorem realize_term_toExtension (t : Language.set.Term (α ⊕ Fin n)) (xs : Fin n → N) :
    t.realize (Sum.elim (toExtension (G : Set P) ∘ v) (toExtension (G : Set P) ∘ xs)) =
      toExtension (G : Set P) (Sum.elim v xs t.toVar) := by
  rw [← Term.var_toVar t, Term.realize_var, Term.toVar_var, ← Sum.comp_elim, Function.comp_apply]

/-- **The truth lemma.** Let `N` be a subname-closed set of names and `G` a filter meeting the
truth tests of a formula `φ` of set theory whose free variables are assigned the names `v`. Then
`φ` holds in the extension `N[G]` at the valuations of names `xs` of `N` exactly when some
condition of `G` forces it at `xs`, the quantifiers of the forcing relation ranging over `N`. -/
theorem realize_toExtension_iff_exists_forces (hN : SubnameClosed N)
    {φ : Language.set.BoundedFormula α n} (hG : G.IsGeneric (truthTests N v φ)) (xs : Fin n → N) :
    φ.Realize (toExtension (G : Set P) ∘ v) (toExtension (G : Set P) ∘ xs) ↔
      ∃ p ∈ G, Forces N φ v xs p := by
  induction φ with
  | falsum => simp only [Realize, not_forces_falsum, and_false, exists_false]
  | equal t₁ t₂ =>
    rw [truthTests_equal] at hG
    rw [Realize, realize_term_toExtension, realize_term_toExtension,
      toExtension_eq_toExtension_iff,
      val_equiv_val_iff_exists_forcesEq hN hG (Subtype.prop _) (Subtype.prop _)]
    simp only [forces_equal]
  | @rel _ l R ts =>
    obtain rfl : l = 2 := by cases R; rfl
    rw [truthTests_rel] at hG
    simp only [forces_rel]
    cases R
    simp only [Realize, realize_term_toExtension, ZFSet.relMap_mem_substructure,
      toExtension_mem_toExtension_iff]
    exact val_mem_val_iff_exists_forcesMem hN hG (Subtype.prop _) (Subtype.prop _)
  | imp φ ψ ihφ ihψ =>
    rw [truthTests_imp, PFilter.isGeneric_union, PFilter.isGeneric_union] at hG
    obtain ⟨⟨hGφ, hGψ⟩, hdec⟩ := hG
    rw [realize_imp, ihφ hGφ, ihψ hGψ]
    simp only [forces_imp]
    constructor
    · intro h
      -- A condition of `G` decides the hypothesis.
      obtain ⟨q, hq, hqφ | hqn⟩ := hdec.exists_mem (mem_range_self xs)
      · obtain ⟨p, hp, hpψ⟩ := h ⟨q, hq, hqφ⟩
        exact ⟨p, hp, fun r hr _ ↦ hpψ.mono hr⟩
      · exact ⟨q, hq, fun r hr hrφ ↦ (hrφ.not_forces_not (hqn.mono hr)).elim⟩
    · rintro ⟨p, hp, hpi⟩ ⟨q, hq, hqφ⟩
      obtain ⟨r, hr, hrp, hrq⟩ := G.directed p hp q hq
      exact ⟨r, hr, hpi r hrp (hqφ.mono hrq)⟩
  | all φ ih =>
    rw [truthTests_all, PFilter.isGeneric_union] at hG
    obtain ⟨hGφ, hall⟩ := hG
    rw [realize_all, (toExtension_surjective _).forall]
    simp only [← Fin.comp_snoc, ih hGφ, forces_all]
    constructor
    · intro h
      -- A condition of `G` forces the universal formula or refutes one of its instances.
      obtain ⟨q, hq, hqa | ⟨τ, hqn⟩⟩ := hall.exists_mem (mem_range_self xs)
      · exact ⟨q, hq, (forces_all φ).1 hqa⟩
      · obtain ⟨p, hp, hpφ⟩ := h τ
        exact (false_of_forces_of_forces_not hp hpφ hq hqn).elim
    · rintro ⟨p, hp, hpa⟩ τ
      exact ⟨p, hp, hpa τ⟩

/-- **Forcing is truth in the extensions.** Over a countable subname-closed set `N` of names, a
condition `p` forces a formula exactly when the formula holds in the extension `N[G]` by every
filter `G` containing `p` and meeting the truth tests of the formula. -/
theorem forces_iff_forall_realize_toExtension (hN : SubnameClosed N) (hNc : N.Countable)
    {φ : Language.set.BoundedFormula α n} {xs : Fin n → N} {p : P} :
    Forces N φ v xs p ↔ ∀ G : PFilter P, p ∈ G → G.IsGeneric (truthTests N v φ) →
      φ.Realize (toExtension (G : Set P) ∘ v) (toExtension (G : Set P) ∘ xs) := by
  refine ⟨fun h G hp hG ↦ (realize_toExtension_iff_exists_forces hN hG xs).2 ⟨p, hp, h⟩,
    fun h ↦ ?_⟩
  by_contra hp
  -- A strengthening `r` of `p` forces the negation, and a filter through `r` meeting the truth
  -- tests contains a condition forcing the formula, which is compatible with `r`.
  obtain ⟨r, hrp, hr⟩ := exists_le_forces_not_of_not_forces hp
  obtain ⟨G, hrG, hG⟩ := exists_mem_isGeneric_truthTests hNc φ v r
  obtain ⟨q, hq, hqφ⟩ :=
    (realize_toExtension_iff_exists_forces hN hG xs).1 (h G (G.mem_of_le hrp hrG) hG)
  exact false_of_forces_of_forces_not hq hqφ hrG hr

end TruthLemma

end TauCeti.Forcing.PName
