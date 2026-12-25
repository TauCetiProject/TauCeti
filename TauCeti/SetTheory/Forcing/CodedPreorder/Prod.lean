/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.PFilter.Prod
public import TauCeti.SetTheory.Forcing.CodedPreorder.Definable
public import TauCeti.SetTheory.Forcing.CodedPreorder.Generic
public import TauCeti.SetTheory.Forcing.CodedPreorder.Name
public import TauCeti.SetTheory.Forcing.CodedPreorder.Truth
public import TauCeti.SetTheory.Forcing.PName.Extension

/-!
# Products of preorders coded in a ground model

Let `P` and `Q` be preorders of forcing conditions coded in a transitive model `M` of ZF. Their
**product** `P.prod Q hM` is again coded in `M`: its conditions are the ordered pairs `⟨p, q⟩` of a
condition of `P` and a condition of `Q`, ordered componentwise, and both codes lie in `M` because
`M` is closed under products and under separation by definable predicates. Its condition type is
the product `P.Cond × Q.Cond` of the condition types, ordered componentwise
(`TauCeti.Forcing.CodedPreorder.prodOrderIso`), so the filters of the coded product are the
products of a filter of `P` and a filter of `Q` (`Order.PFilter.prodOrderIso`).

This file proves the **product lemma** of forcing for such a product, in both directions, together
with the genericity of the coordinate projections.

* **Projections.** If a filter of the product meets every dense set coded in `M`, so do its
  projections to `P` and to `Q`: the product of a dense set coded in `M` with the set of all
  conditions of the other factor is a dense set coded in `M`.
* **Genericity over the extension.** A filter `H` of `Q` is generic over the generic extension
  `M[G]`, the valuations at a set `G` of conditions of `P` of the ground names of `P`
  (`TauCeti.Forcing.PName.extension`), when it meets every dense set of conditions of `Q` whose
  set of codes lies in `M[G]` (`TauCeti.Forcing.CodedPreorder.extensionDenseSets`). Every dense set
  coded in `M` lies in `M[G]` for nonempty `G`, so such a filter is generic over `M`.
* **The product lemma.** If `G` is generic over `M` and `H` is generic over `M[G]`, then
  `G.prod H` is generic over `M`. A dense set `D` of the product coded in `M` is met through its
  section `{q | ∃ p ∈ G, (p, q) ∈ D}` over `G`. This section is dense: `G` meets, for each `q`,
  the dense set `{p | ∃ q' ≤ q, (p, q') ∈ D}`, which is coded in `M` by Separation. It lies in
  `M[G]`: it is the valuation at `G` of the ground name with a child, the canonical name of `q`,
  carrying the condition `p` for each `⟨p, q⟩` coding a member of `D`
  (`TauCeti.Forcing.CodedPreorder.exists_mem_groundNames_forall_mem_mk_val_iff_exists_pair_mem`).
  So `H` meets it, and `G.prod H` meets `D` (`Order.PFilter.isGeneric_prod_of_left`). Genericity of
  `H` over `M` would not suffice: separately generic filters need not be mutually generic
  (`Order.PFilter.not_isGeneric_prod_self`).
* **The converse.** If `G.prod H` is generic over `M`, then `H` is generic over `M[G]`. A dense
  set `E` of `M[G]` is the valuation at `G` of a ground name `τ`. Fix a member `o` of `G`, and let
  `A` be the set of pairs `(p, q)` such that `p` forces the canonical name of `q`, built from `o`,
  to belong to `τ`; it is coded in `M` because atomic forcing is definable over `M`
  (`TauCeti.Forcing.CodedPreorder.definable_forcesMem`). So `G.prod H` meets `A`, or contains a
  pair `(p, q)` incompatible with every member of `A`. In the first case the second coordinate of
  the common member lies in `E` by the truth lemma for membership
  (`TauCeti.Forcing.CodedPreorder.mem_mk_val_iff_exists_forcesMem_decodeName_checkCode`). The
  second case is impossible: by density some `q' ≤ q` lies in `E`, so by the truth lemma some
  member of `G` forces it into `τ`, and a common strengthening `s ∈ G` of that member and `p` gives
  a member `(s, q')` of `A` below `(p, q)`.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.prod`: the product of two preorders coded in a transitive model of
  ZF, characterized by `TauCeti.Forcing.CodedPreorder.coe_prod_carrier` and
  `TauCeti.Forcing.CodedPreorder.pair_pair_mem_prod_rel_iff`.
* `TauCeti.Forcing.CodedPreorder.prodOrderIso`: its condition type is the product of the condition
  types.
* `TauCeti.Forcing.CodedPreorder.isCoded_setOf_exists_le_pair_mem`: the tests localized below a
  condition are coded in the ground.
* `TauCeti.Forcing.CodedPreorder.extensionDenseSets`: the dense sets lying in the extension, the
  tests of genericity over the extension, and
  `TauCeti.Forcing.CodedPreorder.codedDenseSets_subset_extensionDenseSets`.
* `TauCeti.Forcing.CodedPreorder.isGeneric_map_fst_of_isGeneric_map_prodOrderIso`,
  `TauCeti.Forcing.CodedPreorder.isGeneric_map_snd_of_isGeneric_map_prodOrderIso`: the projections
  of a generic filter of the product are generic.
* `TauCeti.Forcing.CodedPreorder.isGeneric_map_prodOrderIso_prod`: **the product lemma**, a filter
  generic over the ground times a filter generic over the extension is generic over the ground.
* `TauCeti.Forcing.CodedPreorder.isGeneric_extensionDenseSets_of_isGeneric_map_prodOrderIso_prod`,
  `TauCeti.Forcing.CodedPreorder.isGeneric_map_prodOrderIso_prod_iff`: **its converse**, so a
  product filter is generic over the ground exactly when its first factor is generic over the
  ground and its second factor is generic over the first extension.
* `TauCeti.Forcing.CodedPreorder.isGeneric_map_snd_extensionDenseSets_of_isGeneric_map_prodOrderIso`
  states the converse for an arbitrary generic filter of the product and its two projections.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VIII, §1 (products of partial orders in a ground model and the product lemma,
  Theorem 1.4).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 15 (the product
  lemma, Lemma 15.9).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open Order FirstOrder Language ZFSet

variable {M : ZFSet.{u}}

/-! ### The product of two coded preorders -/

section Prod

variable (P Q : CodedPreorder M)

/-- The code of the order of the product of `P` and `Q`: the ordered pairs `⟨⟨a, b⟩, ⟨c, d⟩⟩` of
pairs of conditions with `⟨a, c⟩` in the order of `P` and `⟨b, d⟩` in the order of `Q`. -/
private noncomputable def prodRel : ZFSet.{u} :=
  (ZFSet.prod (ZFSet.prod P.carrier Q.carrier) (ZFSet.prod P.carrier Q.carrier)).sep
    fun z ↦ ∃ a b c d, z = pair (pair a b) (pair c d) ∧ pair a c ∈ (P.rel : ZFSet.{u}) ∧
      pair b d ∈ (Q.rel : ZFSet.{u})

variable {P Q} in
private theorem mem_prodRel {z : ZFSet.{u}} : z ∈ prodRel P Q ↔
    z ∈ ZFSet.prod (ZFSet.prod P.carrier Q.carrier) (ZFSet.prod P.carrier Q.carrier) ∧
      ∃ a b c d, z = pair (pair a b) (pair c d) ∧ pair a c ∈ (P.rel : ZFSet.{u}) ∧
        pair b d ∈ (Q.rel : ZFSet.{u}) :=
  mem_sep

/-- In a transitive set `M`, the condition that `z = ⟨⟨a, b⟩, ⟨c, d⟩⟩` for some `a`, `b`, `c`, `d`
with `⟨a, c⟩` in the order of `P` and `⟨b, d⟩` in the order of `Q` is definable over `M`. -/
private theorem definable_exists_eq_pair_pair (hM : M.IsTransitive) :
    (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | ∃ a b c d : ZFSet.{u},
      (v 0 : ZFSet.{u}) = pair (pair a b) (pair c d) ∧ pair a c ∈ (P.rel : ZFSet.{u}) ∧
        pair b d ∈ (Q.rel : ZFSet.{u})} := by
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | ∃ a b c d s t : M,
      (s : ZFSet.{u}) = pair (a : ZFSet.{u}) b ∧ (t : ZFSet.{u}) = pair (c : ZFSet.{u}) d ∧
        (v 0 : ZFSet.{u}) = pair (s : ZFSet.{u}) t ∧ pair (a : ZFSet.{u}) c ∈ (P.rel : ZFSet.{u}) ∧
          pair (b : ZFSet.{u}) d ∈ (Q.rel : ZFSet.{u})} :=
    .ofPred_exists <| .ofPred_exists <| .ofPred_exists <| .ofPred_exists <| .ofPred_exists <|
      .ofPred_exists <| (hM.definable_eq_pair _ _ _ _).inter <|
        (hM.definable_eq_pair _ _ _ _).inter <| (hM.definable_eq_pair _ _ _ _).inter <|
          (P.definable_pair_mem_rel hM _ _).inter (Q.definable_pair_mem_rel hM _ _)
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, c, d, hv, hac, hbd⟩
    have hs : pair a b ∈ M := hM.mem_of_pair_mem_left (hv ▸ (v 0).prop)
    have ht : pair c d ∈ M := hM.mem_of_pair_mem_right (hv ▸ (v 0).prop)
    exact ⟨⟨a, hM.mem_of_pair_mem_left hs⟩, ⟨b, hM.mem_of_pair_mem_right hs⟩,
      ⟨c, hM.mem_of_pair_mem_left ht⟩, ⟨d, hM.mem_of_pair_mem_right ht⟩, ⟨_, hs⟩, ⟨_, ht⟩,
      rfl, rfl, hv, hac, hbd⟩
  · rintro ⟨a, b, c, d, s, t, hs, ht, hv, hac, hbd⟩
    exact ⟨a, b, c, d, hs ▸ ht ▸ hv, hac, hbd⟩

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]

/-- The **product** of two preorders `P` and `Q` coded in a transitive model `M` of ZF: its
conditions are the ordered pairs `⟨p, q⟩` of a condition `p` of `P` and a condition `q` of `Q`,
and `⟨p, q⟩` is stronger than `⟨p', q'⟩` when `p` is stronger than `p'` and `q` is stronger than
`q'`. The two codes are elements of `M` because `M` is closed under products and separation. Its
condition type is the product of the condition types of `P` and `Q`
(`TauCeti.Forcing.CodedPreorder.prodOrderIso`). -/
noncomputable def prod : CodedPreorder M where
  carrier := ⟨ZFSet.prod P.carrier Q.carrier, hM.prod_mem P.carrier.prop Q.carrier.prop⟩
  rel := ⟨prodRel P Q, hM.sep_mem_of_definable (definable_exists_eq_pair_pair P Q hM) <|
    hM.prod_mem (hM.prod_mem P.carrier.prop Q.carrier.prop)
      (hM.prod_mem P.carrier.prop Q.carrier.prop)⟩
  rel_subset _ hz := (mem_prodRel.1 hz).1
  pair_mem_rel_refl z hz := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 hz
    exact mem_prodRel.2 ⟨pair_mem_prod.2 ⟨hz, hz⟩, a, b, a, b, rfl, P.pair_mem_rel_refl a ha,
      Q.pair_mem_rel_refl b hb⟩
  pair_mem_rel_trans x y z hxy hyz := by
    obtain ⟨hxy₁, a, b, c, d, he, hac, hbd⟩ := mem_prodRel.1 hxy
    obtain ⟨hyz₁, c', d', e, f, he', hce, hdf⟩ := mem_prodRel.1 hyz
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    obtain ⟨hy, rfl⟩ := pair_inj.1 he'
    obtain ⟨rfl, rfl⟩ := pair_inj.1 hy
    exact mem_prodRel.2 ⟨pair_mem_prod.2 ⟨(pair_mem_prod.1 hxy₁).1, (pair_mem_prod.1 hyz₁).2⟩,
      a, b, e, f, rfl, P.pair_mem_rel_trans _ _ _ hac hce, Q.pair_mem_rel_trans _ _ _ hbd hdf⟩

/-- The set of conditions of the product of `P` and `Q` is the set of ordered pairs of a condition
of `P` and a condition of `Q`. -/
@[simp]
theorem coe_prod_carrier :
    ((P.prod Q hM).carrier : ZFSet.{u}) = ZFSet.prod P.carrier Q.carrier :=
  (rfl)

/-- In the product of `P` and `Q`, the pair `⟨a, b⟩` is stronger than the pair `⟨c, d⟩` exactly when
`a` is stronger than `c` in `P` and `b` is stronger than `d` in `Q`. -/
@[simp]
theorem pair_pair_mem_prod_rel_iff {a b c d : ZFSet.{u}} :
    pair (pair a b) (pair c d) ∈ ((P.prod Q hM).rel : ZFSet.{u}) ↔
      pair a c ∈ (P.rel : ZFSet.{u}) ∧ pair b d ∈ (Q.rel : ZFSet.{u}) := by
  refine ⟨fun h ↦ ?_, fun ⟨hac, hbd⟩ ↦ mem_prodRel.2 ⟨?_, a, b, c, d, rfl, hac, hbd⟩⟩
  · obtain ⟨-, a', b', c', d', he, hac, hbd⟩ := mem_prodRel.1 h
    obtain ⟨hab, hcd⟩ := pair_inj.1 he
    obtain ⟨rfl, rfl⟩ := pair_inj.1 hab
    obtain ⟨rfl, rfl⟩ := pair_inj.1 hcd
    exact ⟨hac, hbd⟩
  · obtain ⟨ha, hc⟩ := P.mem_carrier_of_pair_mem_rel hac
    obtain ⟨hb, hd⟩ := Q.mem_carrier_of_pair_mem_rel hbd
    exact pair_mem_prod.2 ⟨pair_mem_prod.2 ⟨ha, hb⟩, pair_mem_prod.2 ⟨hc, hd⟩⟩

/-- **The conditions of the product.** The condition type of the product of `P` and `Q` is
order-isomorphic to the product of their condition types, a pair `(p, q)` of conditions being sent
to the ordered pair `⟨p, q⟩`. -/
noncomputable def prodOrderIso : P.Cond × Q.Cond ≃o (P.prod Q hM).Cond where
  toEquiv := Equiv.ofBijective
    (fun x ↦ ⟨pair x.1.val x.2.val,
      coe_prod_carrier P Q hM ▸ pair_mem_prod.2 ⟨x.1.mem_carrier, x.2.mem_carrier⟩⟩)
    ⟨fun x y h ↦ by
      obtain ⟨h₁, h₂⟩ := pair_inj.1 (congrArg Cond.val h)
      exact Prod.ext (Cond.ext h₁) (Cond.ext h₂),
    fun c ↦ by
      obtain ⟨a, ha, b, hb, he⟩ := mem_prod.1 (coe_prod_carrier P Q hM ▸ c.mem_carrier)
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Cond.ext he.symm⟩⟩
  map_rel_iff' := Cond.le_def.trans <| (pair_pair_mem_prod_rel_iff P Q hM).trans <|
    (and_congr Cond.le_def Cond.le_def).symm.trans Prod.le_def.symm

/-- The image of a pair of conditions in the product is their ordered pair. -/
@[simp]
theorem val_prodOrderIso_apply (x : P.Cond × Q.Cond) :
    (P.prodOrderIso Q hM x).val = pair x.1.val x.2.val :=
  (rfl)

/-- The decoding in the product of a product of two sets is, through
`TauCeti.Forcing.CodedPreorder.prodOrderIso`, the product of their decodings. -/
@[simp]
theorem preimage_prodOrderIso_decode_prod (X Y : ZFSet.{u}) :
    P.prodOrderIso Q hM ⁻¹' (P.prod Q hM).decode (ZFSet.prod X Y) = P.decode X ×ˢ Q.decode Y := by
  ext x
  simp

end Prod

/-! ### Tests localized below a condition -/

section Localized

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- In a transitive model of ZF, for an element `X` of the ground and a condition `q` of `Q`, the
conditions `p` of `P` with `⟨p, q'⟩ ∈ X` for some `q'` stronger than `q` form a set coded in the
ground. -/
theorem isCoded_setOf_exists_le_pair_mem (P Q : CodedPreorder M) (q : Q.Cond) (X : M) :
    P.IsCoded {p | ∃ q' ≤ q, pair p.val q'.val ∈ (X : ZFSet.{u})} := by
  simp only [Cond.le_def]
  refine isCoded_setOf_of_definable hM
    (R := fun x y p ↦ ∃ q' : Q.Cond, pair q'.val x ∈ (Q.rel : ZFSet.{u}) ∧ pair p.val q'.val ∈ y)
    ?_ (q.val_mem hM) X.prop
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M |
      (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}) ∧ ∃ t : M,
        pair (t : ZFSet.{u}) (v 1) ∈ (Q.rel : ZFSet.{u}) ∧
          pair (v 0 : ZFSet.{u}) t ∈ (v 2 : ZFSet.{u})} :=
    (P.definable_mem_carrier _).inter <| .ofPred_exists <|
      (Q.definable_pair_mem_rel hM _ _).inter (hM.definable_pair_mem _ _ _ _)
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq, exists_prop]
  refine and_congr_right fun _ ↦ ⟨fun ⟨q', hq', h⟩ ↦ ⟨⟨_, q'.val_mem hM⟩, hq', h⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, (Q.mem_carrier_of_pair_mem_rel ht).1⟩, ht, h⟩⟩

end Localized

/-! ### Genericity over the extension -/

variable (P Q : CodedPreorder M)

/-- The dense sets of conditions of `Q` lying in the generic extension of the ground by a set `G`
of conditions of `P`: the dense sets `E` whose set of codes, a subset of the set of conditions of
`Q`, belongs to the extension `PName.extension P.groundNames G`, made of the valuations at `G` of
the ground names of `P`. A filter of conditions of `Q` meeting all of them is generic over the
extension. -/
def extensionDenseSets (G : Set P.Cond) : Set (Set Q.Cond) :=
  {E | (∃ x ∈ PName.extension P.groundNames G, x ⊆ Q.carrier ∧ Q.decode x = E) ∧ IsCoinitial E}

variable {P Q}

@[simp]
theorem mem_extensionDenseSets {G : Set P.Cond} {E : Set Q.Cond} :
    E ∈ P.extensionDenseSets Q G ↔
      (∃ x ∈ PName.extension P.groundNames G, x ⊆ Q.carrier ∧ Q.decode x = E) ∧ IsCoinitial E :=
  Iff.rfl

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- In a transitive model of ZF, the dense sets of conditions coded in the ground lie in the
extension by every nonempty set of conditions. So a filter generic over the extension is generic
over the ground. -/
theorem codedDenseSets_subset_extensionDenseSets {G : Set P.Cond} (hG : G.Nonempty) :
    Q.codedDenseSets ⊆ P.extensionDenseSets Q G := fun E hE ↦ by
  obtain ⟨hE, hEd⟩ := mem_codedDenseSets.1 hE
  obtain ⟨X, hXC, rfl⟩ := hE.exists_subset_decode_eq hM
  obtain ⟨τ, hτ, hτX⟩ := P.exists_mem_groundNames_mk_val_eq hM hG X.prop
  exact ⟨⟨X, PName.mem_extension_iff.2 ⟨τ, hτ, hτX⟩, hXC, rfl⟩, hEd⟩

/-! ### Generic filters of the product -/

variable {K : PFilter (P.Cond × Q.Cond)}

/-- If a filter `K` of `P.Cond × Q.Cond` is carried by `TauCeti.Forcing.CodedPreorder.prodOrderIso`
to a filter of the product meeting every dense set coded in the ground, then `K` meets each dense
set of pairs whose image in the product is coded by an element of the ground. -/
private theorem exists_mem_of_isGeneric_map_prodOrderIso
    (hK : (K.map (P.prodOrderIso Q hM)).IsGeneric (P.prod Q hM).codedDenseSets) (Z : M)
    (hZ : IsCoinitial (P.prodOrderIso Q hM ⁻¹' (P.prod Q hM).decode Z)) :
    ∃ y ∈ K, y ∈ P.prodOrderIso Q hM ⁻¹' (P.prod Q hM).decode Z := by
  set e := P.prodOrderIso Q hM
  have hD : (P.prod Q hM).decode Z ∈ (P.prod Q hM).codedDenseSets := by
    refine mem_codedDenseSets.2 ⟨isCoded_decode Z, ?_⟩
    rw [← e.image_preimage ((P.prod Q hM).decode Z)]
    exact hZ.image e.monotone (e.surjective.range_eq ▸ IsCoinitial.univ)
  obtain ⟨c, hc, hcZ⟩ := hK.exists_mem hD
  obtain ⟨y, rfl⟩ := e.surjective c
  exact ⟨y, (PFilter.apply_mem_map_iff e fun _ _ ↦ e.le_iff_le.1).1 hc, hcZ⟩

/-- **The first coordinate of a generic filter of the product is generic.** If a filter `K` of
`P.Cond × Q.Cond` is carried by `TauCeti.Forcing.CodedPreorder.prodOrderIso` to a filter of the
product meeting every dense set coded in the ground, then its projection to `P` meets every dense
set coded in the ground. -/
theorem isGeneric_map_fst_of_isGeneric_map_prodOrderIso
    (hK : (K.map (P.prodOrderIso Q hM)).IsGeneric (P.prod Q hM).codedDenseSets) :
    (K.map OrderHom.fst).IsGeneric P.codedDenseSets :=
  PFilter.isGeneric_map_fst_iff.2 <| PFilter.isGeneric_iff.2 <| Set.forall_mem_image.2 fun D hD ↦ by
    obtain ⟨hDc, hDd⟩ := mem_codedDenseSets.1 hD
    obtain ⟨X, rfl⟩ := isCoded_iff.1 hDc
    -- `K` meets the dense set `X × Q` of the product, coded in the ground.
    have h := exists_mem_of_isGeneric_map_prodOrderIso hM hK
      ⟨_, hM.prod_mem X.prop Q.carrier.prop⟩ <| by
        rw [preimage_prodOrderIso_decode_prod, decode_carrier, Set.prod_univ]
        exact hDd.preimage_fst
    rwa [preimage_prodOrderIso_decode_prod, decode_carrier, Set.prod_univ] at h

/-- **The second coordinate of a generic filter of the product is generic.** If a filter `K` of
`P.Cond × Q.Cond` is carried by `TauCeti.Forcing.CodedPreorder.prodOrderIso` to a filter of the
product meeting every dense set coded in the ground, then its projection to `Q` meets every dense
set coded in the ground. -/
theorem isGeneric_map_snd_of_isGeneric_map_prodOrderIso
    (hK : (K.map (P.prodOrderIso Q hM)).IsGeneric (P.prod Q hM).codedDenseSets) :
    (K.map OrderHom.snd).IsGeneric Q.codedDenseSets :=
  PFilter.isGeneric_map_snd_iff.2 <| PFilter.isGeneric_iff.2 <| Set.forall_mem_image.2 fun D hD ↦ by
    obtain ⟨hDc, hDd⟩ := mem_codedDenseSets.1 hD
    obtain ⟨Y, rfl⟩ := isCoded_iff.1 hDc
    -- `K` meets the dense set `P × Y` of the product, coded in the ground.
    have h := exists_mem_of_isGeneric_map_prodOrderIso hM hK
      ⟨_, hM.prod_mem P.carrier.prop Y.prop⟩ <| by
        rw [preimage_prodOrderIso_decode_prod, decode_carrier, Set.univ_prod]
        exact hDd.preimage_snd
    rwa [preimage_prodOrderIso_decode_prod, decode_carrier, Set.univ_prod] at h

variable {G : PFilter P.Cond} {H : PFilter Q.Cond}

/-- **The product lemma over a ground model.** Let `P` and `Q` be preorders coded in a transitive
model `M` of ZF. If a filter `G` of `P` meets every dense set coded in `M`, and a filter `H` of `Q`
meets every dense set lying in the extension `M[G]`, then the product filter `G.prod H`, carried to
the coded product by `TauCeti.Forcing.CodedPreorder.prodOrderIso`, meets every dense set coded in
`M`. -/
theorem isGeneric_map_prodOrderIso_prod (hG : G.IsGeneric P.codedDenseSets)
    (hH : H.IsGeneric (P.extensionDenseSets Q G)) :
    ((G.prod H).map (P.prodOrderIso Q hM)).IsGeneric (P.prod Q hM).codedDenseSets := by
  set e := P.prodOrderIso Q hM
  rw [PFilter.isGeneric_map_iff]
  refine PFilter.isGeneric_prod_of_left
    (ℰ := {E | ∃ x ∈ PName.extension P.groundNames G, x ⊆ Q.carrier ∧ Q.decode x = E})
    (hG.subset <| Set.iUnion₂_subset fun T hT ↦ Set.range_subset_iff.2 fun q ↦ ?_) ?_
    (hH.subset fun _ ↦ mem_extensionDenseSets.2)
  · -- The tests localized below `q` are coded in the ground and dense.
    obtain ⟨D, hD, rfl⟩ := hT
    obtain ⟨hDc, hDd⟩ := mem_codedDenseSets.1 hD
    obtain ⟨X, -, hX⟩ := (hDc.lowerClosure hM).exists_subset_decode_eq hM
    refine mem_codedDenseSets.2 ⟨?_, (hDd.preimage_lowerClosure (fun _ _ ↦ e.le_iff_le.1)
      (e.surjective.range_eq ▸ IsCoinitial.univ)).isCoinitial_setOf_exists_le_mk_mem_left q⟩
    convert isCoded_setOf_exists_le_pair_mem hM P Q q X using 1
    ext p
    simp [← hX, e]
  · -- The sections of the tests over `G` lie in the extension.
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨hDc, -⟩ := mem_codedDenseSets.1 hD
    obtain ⟨X, hXC, hX⟩ := (hDc.lowerClosure hM).exists_subset_decode_eq hM
    obtain ⟨τ, hτ, hτX⟩ :=
      exists_mem_groundNames_forall_mem_mk_val_iff_exists_pair_mem hM X.prop
    refine ⟨_, PName.mem_extension_iff.2 ⟨τ, hτ, rfl⟩, fun z hz ↦ ?_, Set.ext fun q ↦ ?_⟩
    · obtain ⟨p, -, hpz⟩ := (hτX z).1 hz
      exact (pair_mem_prod.1 (hXC hpz)).2
    · simp [hτX, ← hX, e]

/-! ### The converse of the product lemma -/

/-- In a transitive model of ZF, for a condition `o` of `P` and a ground name `τ` of `P`, the pairs
`(p, q)` of a condition of `P` and a condition of `Q` such that `p` forces the canonical name of
`q`, built from `o`, to belong to `τ` form, through
`TauCeti.Forcing.CodedPreorder.prodOrderIso`, a set of conditions of the product coded in the
ground. -/
private theorem isCoded_image_prodOrderIso_setOf_forcesMem_decodeName_checkCode (o : P.Cond)
    {τ : PName.{u + 1, u} P.Cond} (hτ : τ ∈ P.groundNames) :
    (P.prod Q hM).IsCoded (P.prodOrderIso Q hM ''
      {x | (P.decodeName (checkCode o.val x.2.val)).ForcesMem τ x.1}) := by
  obtain ⟨t, ht, -, rfl⟩ := mem_groundNames_iff.1 hτ
  have hoM := o.val_mem hM
  have hcheck {γ : Type} (a b : γ) : (Set.univ : Set M).Definable Language.set
      {w : γ → M | (w b : ZFSet.{u}) = checkCode o.val (w a)} := by
    simpa using (definable_eq_checkCode hM hoM).preimage_comp ![a, b]
  have hF₃ {γ : Type} (a b c : γ) : (Set.univ : Set M).Definable Language.set {w : γ → M |
      ∃ h : (w a : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (w b)).ForcesMem (P.decodeName (w c)) ⟨w a, h⟩} := by
    simpa using (definable_forcesMem hM).preimage_comp ![a, b, c]
  -- The code `t` of `τ` is a parameter.
  have hF {γ : Type} (a b : γ) : (Set.univ : Set M).Definable Language.set {w : γ → M |
      ∃ h : (w a : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (w b)).ForcesMem (P.decodeName t) ⟨w a, h⟩} :=
    Set.Definable.ofPred_const (L := Language.set) (p := fun (w : γ → M) (T : M) ↦
        ∃ h : (w a : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          (P.decodeName (w b)).ForcesMem (P.decodeName T) ⟨w a, h⟩)
      (hF₃ (Sum.inl a) (Sum.inl b) (Sum.inr ())) (Set.mem_univ ⟨t, ht⟩)
  -- The condition `⟨a, b⟩` of the product, with `c` the check code of `b`.
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | ∃ a b c : M,
      (v 0 : ZFSet.{u}) = pair (a : ZFSet.{u}) b ∧ (b : ZFSet.{u}) ∈ (Q.carrier : ZFSet.{u}) ∧
        (c : ZFSet.{u}) = checkCode o.val b ∧ ∃ h : (a : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          (P.decodeName c).ForcesMem (P.decodeName t) ⟨a, h⟩} :=
    .ofPred_exists <| .ofPred_exists <| .ofPred_exists <| (hM.definable_eq_pair _ _ _ _).inter <|
      (Q.definable_mem_carrier _).inter <| (hcheck _ _).inter (hF _ _)
  refine isCoded_of_definable hM ?_
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨p, q⟩, hpq, he⟩
    have hv : (v 0 : ZFSet.{u}) = pair p.val q.val := (congrArg Cond.val he).symm
    exact ⟨⟨_, p.val_mem hM⟩, ⟨_, q.val_mem hM⟩, ⟨_, checkCode_mem hM hoM (q.val_mem hM)⟩, hv,
      q.mem_carrier, rfl, p.mem_carrier, hpq⟩
  · rintro ⟨a, b, c, hv, hb, hc, ha, hpF⟩
    refine ⟨coe_prod_carrier P Q hM ▸ hv ▸ pair_mem_prod.2 ⟨ha, hb⟩, (⟨a, ha⟩, ⟨b, hb⟩), ?_,
      Cond.ext hv.symm⟩
    simpa only [Set.mem_ofPred_eq, ← hc] using hpF

/-- **The converse of the product lemma over a ground model.** Let `P` and `Q` be preorders coded
in a transitive model `M` of ZF. If the product filter `G.prod H`, carried to the coded product by
`TauCeti.Forcing.CodedPreorder.prodOrderIso`, meets every dense set coded in `M`, then `H` meets
every dense set lying in the extension `M[G]`. -/
theorem isGeneric_extensionDenseSets_of_isGeneric_map_prodOrderIso_prod
    (hGH : ((G.prod H).map (P.prodOrderIso Q hM)).IsGeneric (P.prod Q hM).codedDenseSets) :
    H.IsGeneric (P.extensionDenseSets Q G) := by
  set e := P.prodOrderIso Q hM
  have hG : G.IsGeneric P.codedDenseSets := by
    simpa using isGeneric_map_fst_of_isGeneric_map_prodOrderIso hM hGH
  have hmem {x : P.Cond × Q.Cond} : e x ∈ (G.prod H).map e ↔ x.1 ∈ G ∧ x.2 ∈ H :=
    (PFilter.apply_mem_map_iff e fun _ _ ↦ e.le_iff_le.1).trans PFilter.mem_prod
  refine PFilter.isGeneric_iff.2 fun E hE ↦ ?_
  obtain ⟨⟨x, hx, -, rfl⟩, hEd⟩ := mem_extensionDenseSets.1 hE
  obtain ⟨τ, hτ, rfl⟩ := PName.mem_extension_iff.1 hx
  obtain ⟨o, ho⟩ := G.nonempty
  -- A condition `q` of `Q` lies in the valuation of `τ` exactly when some condition of `G` forces
  -- its canonical name into `τ`.
  have hval (q : Q.Cond) : q ∈ Q.decode (ZFSet.mk (τ.val G)) ↔
      ∃ p ∈ G, (P.decodeName (checkCode o.val q.val)).ForcesMem τ p :=
    mem_decode.trans (mem_mk_val_iff_exists_forcesMem_decodeName_checkCode hM hG hτ ho
      (q.val_mem hM))
  -- The product filter meets the coded set of pairs `(p, q)` with `p` forcing `q` into `τ`, or
  -- contains a pair incompatible with all of them.
  obtain ⟨c, hc, ⟨⟨p, q⟩, hpq, rfl⟩⟩ | ⟨c, hc, hcA⟩ :=
    exists_mem_or_exists_mem_forall_not_compatible_of_isGeneric hM hGH
      (isCoded_image_prodOrderIso_setOf_forcesMem_decodeName_checkCode hM o hτ)
  · obtain ⟨hp, hq⟩ := hmem.1 hc
    exact ⟨q, hq, (hval q).2 ⟨p, hp, hpq⟩⟩
  · -- A member `q'` of the dense set below `q` is forced into `τ` by a condition `r` of `G`, and a
    -- common strengthening `s` of `p` and `r` in `G` gives a pair `(s, q')` below `(p, q)`.
    obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective c
    obtain ⟨hp, -⟩ := hmem.1 hc
    obtain ⟨q', hq'E, hq'q⟩ := hEd q
    obtain ⟨r, hr, hrq'⟩ := (hval q').1 hq'E
    obtain ⟨s, -, hsp, hsr⟩ := G.directed p hp r hr
    exact (hcA (e (s, q')) ⟨(s, q'), hrq'.mono hsr, rfl⟩
      ⟨e (s, q'), e.le_iff_le.2 ⟨hsp, hq'q⟩, le_rfl⟩).elim

/-- **The product lemma over a ground model, both directions.** Let `P` and `Q` be preorders coded
in a transitive model `M` of ZF. The product filter `G.prod H`, carried to the coded product by
`TauCeti.Forcing.CodedPreorder.prodOrderIso`, meets every dense set coded in `M` exactly when `G`
meets every dense set coded in `M` and `H` meets every dense set lying in the extension `M[G]`. -/
theorem isGeneric_map_prodOrderIso_prod_iff :
    ((G.prod H).map (P.prodOrderIso Q hM)).IsGeneric (P.prod Q hM).codedDenseSets ↔
      G.IsGeneric P.codedDenseSets ∧ H.IsGeneric (P.extensionDenseSets Q G) :=
  ⟨fun h ↦ ⟨by simpa using isGeneric_map_fst_of_isGeneric_map_prodOrderIso hM h,
      isGeneric_extensionDenseSets_of_isGeneric_map_prodOrderIso_prod hM h⟩,
    fun ⟨hG, hH⟩ ↦ isGeneric_map_prodOrderIso_prod hM hG hH⟩

/-- **The second coordinate of a generic filter of the product is generic over the first
extension.** If a filter `K` of `P.Cond × Q.Cond` is carried by
`TauCeti.Forcing.CodedPreorder.prodOrderIso` to a filter of the product meeting every dense set
coded in the ground `M`, then its projection to `Q` meets every dense set lying in the extension
`M[G]` by its projection `G` to `P`. -/
theorem isGeneric_map_snd_extensionDenseSets_of_isGeneric_map_prodOrderIso
    (hK : (K.map (P.prodOrderIso Q hM)).IsGeneric (P.prod Q hM).codedDenseSets) :
    (K.map OrderHom.snd).IsGeneric (P.extensionDenseSets Q (K.map OrderHom.fst)) := by
  rw [← PFilter.prod_map_fst_map_snd K] at hK
  exact isGeneric_extensionDenseSets_of_isGeneric_map_prodOrderIso_prod hM hK

end TauCeti.Forcing.CodedPreorder
