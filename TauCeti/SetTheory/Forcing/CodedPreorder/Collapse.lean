/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Axioms
public import TauCeti.SetTheory.Forcing.CodedPreorder.FinitePartialFunction
public import TauCeti.SetTheory.Forcing.CodedPreorder.Generic
public import TauCeti.SetTheory.Forcing.FinitePartialFunction.Generic

/-!
# The generic function of finite partial functions over a ground, and the collapse to `ω`

Let `M` be a transitive model of ZF, `I` and `J` elements of `M`, and `G` a filter of the forcing
`Fn(I, J)` of finite partial functions from `I` to `J`, as a preorder coded in `M`
(`TauCeti.Forcing.CodedPreorder.finitePartialFunction`). The union of the members of `G` is the
*generic function* `TauCeti.Forcing.CodedPreorder.genericFunction G`, a set of pairs `⟨a, b⟩`
with `a ∈ I` and `b ∈ J`. This file shows that when `G` is generic over `M`:

* **For a nonempty `J`, it is a function from `I`, onto `J` when `I` is infinite.** For `a ∈ I`,
  the conditions defined at `a`, the *domain requirement* at `a`, form a set coded in `M`
  (`TauCeti.Forcing.CodedPreorder.isCoded_setOf_exists_pair_mem_val_fst`), dense when `J` is
  nonempty (`TauCeti.Forcing.CodedPreorder.isCoinitial_setOf_exists_pair_mem_val_fst`), so `G`
  meets it: the generic function is defined at every `a ∈ I`
  (`TauCeti.Forcing.CodedPreorder.isFunc_genericFunction`), and single-valued because the members
  of `G` are pairwise compatible. For `b ∈ J`, the conditions taking the value `b`, the *range
  requirement* at `b`, form a set coded in `M`, dense when `I` is infinite, so the generic function
  takes every value (`TauCeti.Forcing.CodedPreorder.isSurjFunc_genericFunction`).
* **It belongs to the generic extension.** It is the valuation at every filter of one ground name,
  the union name of the canonical name of the generic filter
  (`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_genericFunction`); the
  weakest condition `∅` lies in every filter, so the name does not depend on the filter.
* **It is new.** A filter consists of the conditions contained in its union
  (`TauCeti.Forcing.CodedPreorder.mem_iff_val_subset_genericFunction`). If `I` is infinite and `J`
  has two elements, the forcing is atomless, so a filter generic over `M` is not coded in `M`, and
  neither is its generic function (`TauCeti.Forcing.CodedPreorder.genericFunction_notMem`).

For `I = ω` and a nonempty element `J = λ` of `M`, such as a nonzero ordinal of `M`, the generic
extension `M[G]` contains a surjection from `ω` onto `λ`
(`TauCeti.Forcing.CodedPreorder.exists_mem_extension_isSurjFunc_toZFSet_omega0`): `λ` is
countable in `M[G]`. When `λ` is nonempty and `M` contains no surjection from `ω` onto `λ`, so
that `λ` is uncountable in `M`, the forcing collapses `λ` to `ω`. Only genericity over `M` is
used, not countability of `M`; when `M` is countable, such a filter exists through every condition
(`TauCeti.Forcing.CodedPreorder.exists_mem_isGeneric_codedDenseSets`).

## Main declarations

* `TauCeti.Forcing.CodedPreorder.genericFunction`: the union of a set of finite partial functions,
  characterized by `TauCeti.Forcing.CodedPreorder.mem_genericFunction`.
* `TauCeti.Forcing.CodedPreorder.mem_iff_val_subset_genericFunction`: a filter consists of the
  conditions contained in its union.
* `TauCeti.Forcing.CodedPreorder.isCoded_setOf_exists_pair_mem_val_fst`,
  `TauCeti.Forcing.CodedPreorder.isCoded_setOf_exists_pair_mem_val_snd`,
  `TauCeti.Forcing.CodedPreorder.isCoinitial_setOf_exists_pair_mem_val_fst`,
  `TauCeti.Forcing.CodedPreorder.isCoinitial_setOf_exists_pair_mem_val_snd`: the domain and range
  requirements are coded in the ground; the domain requirements are dense when `J` is nonempty,
  and the range requirements when `I` is infinite.
* `TauCeti.Forcing.CodedPreorder.isFunc_genericFunction`,
  `TauCeti.Forcing.CodedPreorder.isSurjFunc_genericFunction`: for a filter generic over the
  ground and a nonempty `J`, the generic function is a function from `I`, onto `J` when `I` is
  infinite.
* `TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_mk_val_eq_genericFunction`,
  `TauCeti.Forcing.CodedPreorder.genericFunction_mem_extension`: it is named in the ground, and
  belongs to the generic extension.
* `TauCeti.Forcing.CodedPreorder.genericFunction_notMem`: when `I` is infinite and `J` has two
  elements, it does not belong to the ground.
* `TauCeti.Forcing.CodedPreorder.exists_mem_extension_isSurjFunc`,
  `TauCeti.Forcing.CodedPreorder.exists_mem_extension_isSurjFunc_toZFSet_omega0`: for an infinite
  `I` and a nonempty `J`, the generic extension contains a surjection from `I` onto `J`, in
  particular from `ω` onto `J`.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §5 (forcing with `Fn(I, J)` over a countable transitive model: the density of the
  domain and range requirements, the generic function `⋃ G` from `I` onto `J`, and the collapse of
  an ordinal `λ` to `ω` by `Fn(ω, λ)`), and Chapter VII, §2 (Lemma 2.4: for atomless forcing, a
  generic filter is not in the ground).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 15 (collapsing
  cardinals to `ω` with finite conditions, and the Lévy collapse).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open Order ZFSet FirstOrder Language

variable {M I J : ZFSet.{u}} {hM : M.IsTransitive} [M ⊨ Theory.zf] {hI : I ∈ M} {hJ : J ∈ M}

/-! ### The union of a set of finite partial functions -/

/-- The conditions of the coded finite partial functions are finite partial functions. -/
private theorem val_mem_finitePartialFunctions (p : (finitePartialFunction hM hI hJ).Cond) :
    p.val ∈ finitePartialFunctions I J :=
  finitePartialFunction_carrier hM hI hJ ▸ p.mem_carrier

/-- The **generic function** of a set `G` of conditions of the forcing of finite partial functions
from `I` to `J` coded in a ground: the union of the members of `G`, the set of the pairs `⟨a, b⟩`
contained in some member of `G`. For a filter generic over the ground and a nonempty `J` it is a
function from `I` to `J` (`TauCeti.Forcing.CodedPreorder.isFunc_genericFunction`). -/
noncomputable def genericFunction (G : Set (finitePartialFunction hM hI hJ).Cond) : ZFSet.{u} :=
  have : Small.{u} G := small_of_injective (f := fun p : G ↦
    (⟨p.val.val, p.val.mem_carrier⟩ : ((finitePartialFunction hM hI hJ).carrier : ZFSet.{u})))
    fun _ _ h ↦ Subtype.ext (Cond.ext (congrArg Subtype.val h))
  ⋃ p : G, p.val.val

/-- The elements of the generic function are the elements of the members of `G`. -/
@[simp]
theorem mem_genericFunction {G : Set (finitePartialFunction hM hI hJ).Cond} {z : ZFSet.{u}} :
    z ∈ genericFunction G ↔ ∃ p ∈ G, z ∈ p.val := by
  simp [genericFunction, Subtype.exists]

/-- The generic function is a set of pairs `⟨a, b⟩` with `a ∈ I` and `b ∈ J`. -/
theorem genericFunction_subset_prod (G : Set (finitePartialFunction hM hI hJ).Cond) :
    genericFunction G ⊆ prod I J := fun _ hz ↦ by
  obtain ⟨p, -, hz⟩ := mem_genericFunction.1 hz
  exact (mem_finitePartialFunctions.1 (val_mem_finitePartialFunctions p)).1 hz

/-- **A filter is determined by its union.** A filter of finite partial functions consists of the
conditions contained in its generic function. -/
theorem mem_iff_val_subset_genericFunction (G : PFilter (finitePartialFunction hM hI hJ).Cond)
    {p : (finitePartialFunction hM hI hJ).Cond} :
    p ∈ G ↔ p.val ⊆ genericFunction (G : Set (finitePartialFunction hM hI hJ).Cond) := by
  classical
  refine ⟨fun hp _ hz ↦ mem_genericFunction.2 ⟨p, hp, hz⟩, fun h ↦ ?_⟩
  -- Transport `G` to the external finite partial functions, where a filter contains every
  -- condition whose entries are entries of its members.
  let e := finitePartialFunctionOrderIso hM hI hJ
  refine (PFilter.apply_mem_map_iff e fun _ _ ↦ e.le_iff_le.1).1
    (FinitePartialFunction.mem_of_forall_mem_entries _ fun ⟨i, b⟩ hx ↦ ?_)
  obtain ⟨q, hq, hz⟩ := mem_genericFunction.1 (h (lookup_finitePartialFunctionOrderIso_eq_some_iff.1
    (FinitePartialFunction.lookup_eq_some_iff.2 hx)))
  exact ⟨e q, PFilter.apply_mem_map e hq, FinitePartialFunction.lookup_eq_some_iff.1
    (lookup_finitePartialFunctionOrderIso_eq_some_iff.2 hz)⟩

/-! ### The domain and range requirements -/

/-- Over a transitive model `M` of ZF, for an element `X` of `M`, the conditions of a coded
preorder that contain some element of `X` form a set coded in the ground. -/
private theorem isCoded_setOf_exists_mem_val (hM : M.IsTransitive) {P : CodedPreorder M}
    {X : ZFSet.{u}} (hX : X ∈ M) : P.IsCoded {p | ∃ x ∈ X, x ∈ p.val} := by
  refine isCoded_of_definable hM ?_
  convert (P.definable_mem_carrier (0 : Fin 1)).inter (hM.definable_exists_mem hX
    (p := fun (v : Fin 1 → M) x ↦ x ∈ (v 0 : ZFSet.{u})) (definable_mem _ (Sum.inr ()) (Sum.inl 0)))
    using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, exists_prop]

/-- Over a transitive model `M` of ZF, for an element `g` of `M`, the conditions of a coded
preorder contained in `g` form a set coded in the ground. -/
private theorem isCoded_setOf_val_subset (hM : M.IsTransitive) {P : CodedPreorder M}
    {g : ZFSet.{u}} (hg : g ∈ M) : P.IsCoded {p | p.val ⊆ g} :=
  isCoded_iff.2 ⟨⟨M ∩ powerset g, hM.inter_powerset_mem hg⟩,
    Set.ext fun p ↦ by simp [mem_inter, mem_powerset, p.val_mem hM]⟩

/-- The domain requirement at `a`: the conditions defined at `a` are those containing a pair of
`{a} × J`. -/
private theorem setOf_exists_pair_mem_val_fst_eq (a : ZFSet.{u}) :
    {p : (finitePartialFunction hM hI hJ).Cond | ∃ b, pair a b ∈ p.val} =
      {p | ∃ x ∈ prod {a} J, x ∈ p.val} := by
  ext p
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨pair a b, pair_mem_prod.2 ⟨mem_singleton.2 rfl, (pair_mem_prod.1
    ((mem_finitePartialFunctions.1 (val_mem_finitePartialFunctions p)).1 hb)).2⟩, hb⟩, ?_⟩
  rintro ⟨x, hx, hxp⟩
  obtain ⟨a', ha', b, -, rfl⟩ := mem_prod.1 hx
  exact ⟨b, mem_singleton.1 ha' ▸ hxp⟩

/-- The range requirement at `b`: the conditions taking the value `b` are those containing a pair
of `I × {b}`. -/
private theorem setOf_exists_pair_mem_val_snd_eq (b : ZFSet.{u}) :
    {p : (finitePartialFunction hM hI hJ).Cond | ∃ a, pair a b ∈ p.val} =
      {p | ∃ x ∈ prod I {b}, x ∈ p.val} := by
  ext p
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨pair a b, pair_mem_prod.2 ⟨(pair_mem_prod.1
    ((mem_finitePartialFunctions.1 (val_mem_finitePartialFunctions p)).1 ha)).1,
    mem_singleton.2 rfl⟩, ha⟩, ?_⟩
  rintro ⟨x, hx, hxp⟩
  obtain ⟨a, -, b', hb', rfl⟩ := mem_prod.1 hx
  exact ⟨a, mem_singleton.1 hb' ▸ hxp⟩

/-- **The domain requirements are coded in the ground.** For an element `a` of `M`, the conditions
defined at `a` form a set coded in `M`. -/
theorem isCoded_setOf_exists_pair_mem_val_fst {a : ZFSet.{u}} (ha : a ∈ M) :
    (finitePartialFunction hM hI hJ).IsCoded {p | ∃ b, pair a b ∈ p.val} := by
  rw [setOf_exists_pair_mem_val_fst_eq]
  exact isCoded_setOf_exists_mem_val hM (hM.prod_mem (hM.singleton_mem ha) hJ)

/-- **The range requirements are coded in the ground.** For an element `b` of `M`, the conditions
taking the value `b` form a set coded in `M`. -/
theorem isCoded_setOf_exists_pair_mem_val_snd {b : ZFSet.{u}} (hb : b ∈ M) :
    (finitePartialFunction hM hI hJ).IsCoded {p | ∃ a, pair a b ∈ p.val} := by
  rw [setOf_exists_pair_mem_val_snd_eq]
  exact isCoded_setOf_exists_mem_val hM (hM.prod_mem hI (hM.singleton_mem hb))

/-- **The domain requirements are dense.** For `a ∈ I` and a nonempty `J`, every condition has a
strengthening defined at `a`. -/
theorem isCoinitial_setOf_exists_pair_mem_val_fst (hJne : J.Nonempty) {a : ZFSet.{u}}
    (ha : a ∈ I) :
    IsCoinitial {p : (finitePartialFunction hM hI hJ).Cond | ∃ b, pair a b ∈ p.val} := fun p ↦ by
  classical
  obtain ⟨b, hb⟩ := hJne
  have : Nonempty J := ⟨⟨b, hb⟩⟩
  let e := finitePartialFunctionOrderIso hM hI hJ
  obtain ⟨q, hq, hqp⟩ := FinitePartialFunction.isCoinitial_setOf_mem_keys
    (β := fun _ : I ↦ J) ⟨a, ha⟩ (e p)
  obtain ⟨c, hc⟩ := FinitePartialFunction.mem_keys_iff_exists.1 hq
  exact ⟨e.symm q, ⟨c, pair_mem_val_finitePartialFunctionOrderIso_symm_iff.2 hc⟩,
    (OrderIso.symm_apply_le e).2 hqp⟩

/-- **The range requirements are dense.** For an infinite `I` and `b ∈ J`, every condition has a
strengthening taking the value `b`. -/
theorem isCoinitial_setOf_exists_pair_mem_val_snd (hIinf : (I : Set ZFSet.{u}).Infinite)
    {b : ZFSet.{u}} (hb : b ∈ J) :
    IsCoinitial {p : (finitePartialFunction hM hI hJ).Cond | ∃ a, pair a b ∈ p.val} := fun p ↦ by
  classical
  have : Infinite I := hIinf.to_subtype
  let e := finitePartialFunctionOrderIso hM hI hJ
  obtain ⟨q, ⟨a, ha⟩, hqp⟩ := FinitePartialFunction.isCoinitial_setOf_exists_lookup_eq_some
    (ι := I) (⟨b, hb⟩ : J) (e p)
  exact ⟨e.symm q, ⟨a, pair_mem_val_finitePartialFunctionOrderIso_symm_iff.2 ha⟩,
    (OrderIso.symm_apply_le e).2 hqp⟩

/-! ### The generic function of a generic filter -/

variable {G : PFilter (finitePartialFunction hM hI hJ).Cond}

/-- **The generic function is a function.** For a filter `G` of finite partial functions from `I`
to a nonempty `J`, generic over the ground, the generic function is a function from `I` to `J`. -/
theorem isFunc_genericFunction (hG : G.IsGeneric (finitePartialFunction hM hI hJ).codedDenseSets)
    (hJne : J.Nonempty) :
    IsFunc I J (genericFunction (G : Set (finitePartialFunction hM hI hJ).Cond)) := by
  refine isFunc_iff_forall_mem.2 ⟨genericFunction_subset_prod _, fun a ha ↦ ?_,
    fun a _ b _ b' _ hb hb' ↦ ?_⟩
  · -- `G` meets the dense set of conditions defined at `a`.
    obtain ⟨p, hp, c, hc⟩ := hG.exists_mem (D := {p | ∃ b, pair a b ∈ p.val})
      (mem_codedDenseSets.2 ⟨isCoded_setOf_exists_pair_mem_val_fst (hM.mem_trans ha hI),
        isCoinitial_setOf_exists_pair_mem_val_fst hJne ha⟩)
    have hcG := mem_genericFunction.2 ⟨p, hp, hc⟩
    exact ⟨c, (pair_mem_prod.1 (genericFunction_subset_prod _ hcG)).2, hcG⟩
  · -- Two members of `G` are contained in a common member of `G`, a finite partial function.
    obtain ⟨p, hp, hbp⟩ := mem_genericFunction.1 hb
    obtain ⟨p', hp', hbp'⟩ := mem_genericFunction.1 hb'
    obtain ⟨r, -, hrp, hrp'⟩ := G.directed p hp p' hp'
    exact (mem_finitePartialFunctions.1 (val_mem_finitePartialFunctions r)).2.2 a b b'
      (finitePartialFunction_le_iff.1 hrp hbp) (finitePartialFunction_le_iff.1 hrp' hbp')

/-- **The generic function is onto.** For a filter `G` of finite partial functions from an infinite
`I` to a nonempty `J`, generic over the ground, the generic function is a function from `I` onto
`J`. -/
theorem isSurjFunc_genericFunction
    (hG : G.IsGeneric (finitePartialFunction hM hI hJ).codedDenseSets)
    (hIinf : (I : Set ZFSet.{u}).Infinite) (hJne : J.Nonempty) :
    IsSurjFunc I J (genericFunction (G : Set (finitePartialFunction hM hI hJ).Cond)) := by
  refine isSurjFunc_iff.2 ⟨isFunc_genericFunction hG hJne, fun b hb ↦ ?_⟩
  -- `G` meets the dense set of conditions taking the value `b`.
  obtain ⟨p, hp, a, ha⟩ := hG.exists_mem (D := {p | ∃ a, pair a b ∈ p.val})
    (mem_codedDenseSets.2 ⟨isCoded_setOf_exists_pair_mem_val_snd (hM.mem_trans hb hJ),
      isCoinitial_setOf_exists_pair_mem_val_snd hIinf hb⟩)
  exact ⟨a, mem_genericFunction.2 ⟨p, hp, ha⟩⟩

/-- **The generic function is new.** For a filter `G` of finite partial functions from an infinite
`I` to a set `J` with at least two elements, generic over the ground, the generic function does not
belong to the ground: otherwise `G`, the set of conditions contained in it, would be coded in the
ground, while the forcing is atomless. -/
theorem genericFunction_notMem (hG : G.IsGeneric (finitePartialFunction hM hI hJ).codedDenseSets)
    (hIinf : (I : Set ZFSet.{u}).Infinite) (hJ₂ : (J : Set ZFSet.{u}).Nontrivial) :
    genericFunction (G : Set (finitePartialFunction hM hI hJ).Cond) ∉ M := fun hg ↦ by
  have : Infinite I := hIinf.to_subtype
  have : Nontrivial J := hJ₂.coe_sort
  have hP := (finitePartialFunctionOrderIso hM hI hJ).isAtomless_iff.2
    (FinitePartialFunction.isAtomless_iff.2 (by simp [Set.infinite_univ_iff, *]))
  refine not_isCoded_of_isGeneric hM hG (isAtomless_iff.1 hP) ?_
  convert isCoded_setOf_val_subset hM hg using 1
  exact Set.ext fun _ ↦ mem_iff_val_subset_genericFunction G

/-! ### The generic function in the generic extension -/

variable (hM hI hJ) in
/-- **The name of the generic function.** One ground name has as valuation, at every filter of
finite partial functions from `I` to `J`, the generic function of the filter: the union name of
the canonical name of the generic filter, built from the weakest condition `∅`. -/
theorem exists_mem_groundNames_mk_val_eq_genericFunction :
    ∃ ρ ∈ (finitePartialFunction hM hI hJ).groundNames,
      ∀ G : PFilter (finitePartialFunction hM hI hJ).Cond,
        ZFSet.mk (ρ.val G) = genericFunction (G : Set (finitePartialFunction hM hI hJ).Cond) := by
  -- The weakest condition lies in every filter.
  set o := (finitePartialFunctionOrderIso hM hI hJ).symm ⊤
  have ho (G : PFilter (finitePartialFunction hM hI hJ).Cond) : o ∈ G := by
    obtain ⟨q, hq⟩ := G.nonempty
    exact PFilter.mem_of_le ((OrderIso.le_symm_apply _).2 le_top) hq
  obtain ⟨ρ, hρ, hρG⟩ := exists_mem_groundNames_mk_val_eq_sUnion hM
    (decodeName_genericCode_mem_groundNames hM o.mem_carrier)
  refine ⟨ρ, hρ, fun G ↦ ?_⟩
  rw [hρG G (fun _ _ h hx ↦ PFilter.mem_of_le h hx) G.directed]
  ext z
  simp only [mem_sUnion, mem_mk_val_decodeName_genericCode_iff (ho G), mem_genericFunction]
  exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hz⟩ ↦ ⟨p, hp, hz⟩, fun ⟨p, hp, hz⟩ ↦ ⟨p.val, ⟨p, hp, rfl⟩, hz⟩⟩

/-- **The generic function lies in the generic extension.** For every filter of finite partial
functions from `I` to `J`, its generic function belongs to the extension by the ground names. -/
theorem genericFunction_mem_extension (G : PFilter (finitePartialFunction hM hI hJ).Cond) :
    genericFunction (G : Set (finitePartialFunction hM hI hJ).Cond) ∈
      PName.extension (finitePartialFunction hM hI hJ).groundNames G := by
  obtain ⟨ρ, hρ, hρG⟩ := exists_mem_groundNames_mk_val_eq_genericFunction hM hI hJ
  exact PName.mem_extension_iff.2 ⟨ρ, hρ, hρG G⟩

/-- **Generic surjections.** For a filter `G` of finite partial functions from an infinite `I` to
a nonempty `J`, generic over the ground, the generic extension contains a surjection from `I` onto
`J`. -/
theorem exists_mem_extension_isSurjFunc
    (hG : G.IsGeneric (finitePartialFunction hM hI hJ).codedDenseSets)
    (hIinf : (I : Set ZFSet.{u}).Infinite) (hJne : J.Nonempty) :
    ∃ f ∈ PName.extension (finitePartialFunction hM hI hJ).groundNames G, IsSurjFunc I J f :=
  ⟨_, genericFunction_mem_extension G, isSurjFunc_genericFunction hG hIinf hJne⟩

/-- **The collapse to `ω`.** For a nonempty element `J` of a transitive model `M` of ZF, such as an
ordinal of `M`, and a filter `G` of finite partial functions from `ω` to `J`, generic over `M`, the
generic extension contains a surjection from `ω` onto `J`. When `M` contains no such surjection,
so that `M` regards `J` as uncountable, the forcing makes `J` countable. -/
theorem exists_mem_extension_isSurjFunc_toZFSet_omega0
    {G : PFilter (finitePartialFunction hM hM.toZFSet_omega0_mem hJ).Cond}
    (hG : G.IsGeneric (finitePartialFunction hM hM.toZFSet_omega0_mem hJ).codedDenseSets)
    (hJne : J.Nonempty) :
    ∃ f ∈ PName.extension (finitePartialFunction hM hM.toZFSet_omega0_mem hJ).groundNames G,
      IsSurjFunc (Ordinal.omega0 : Ordinal.{u}).toZFSet J f := by
  refine exists_mem_extension_isSurjFunc hG ?_ hJne
  rw [← Cardinal.aleph0_le_mk_set]
  exact (cardinalMk_coe_sort.trans (by
    rw [Ordinal.card_toZFSet, Ordinal.card_omega0, Cardinal.lift_aleph0])).ge

end TauCeti.Forcing.CodedPreorder
