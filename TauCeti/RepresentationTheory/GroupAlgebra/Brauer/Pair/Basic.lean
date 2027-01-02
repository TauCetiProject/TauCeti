/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Group.Action
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Projection
import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.GroupTheory.Nilpotent.Normalizer
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Brauer pairs

Let `G` be a finite group, `p` a prime and `R` a commutative ring, in the main case a field, of
characteristic `p`. A **Brauer pair** is a pair `(Q, f)` of a `p`-subgroup `Q` of `G` and a block
idempotent `f` of `R[C_G(Q)]` (`TauCeti.BrauerPair`).

A pair `(Q, f)` is **normally contained** in `(P, f')`, written `(Q, f) ⊴ (P, f')`
(`TauCeti.BrauerPair.NormalLE`), when `Q` is a normal subgroup of `P`, `f` is fixed by conjugation
by `P` and `Br_P(f) f' = f'`. Containment `≤` of Brauer pairs is the transitive closure of `⊴`. It
is a partial order, and `G` acts on the pairs by conjugation, preserving it.

The main theorem is that containment is determined by the subgroups: for a pair `(P, f')` and
`Q ≤ P` there is exactly one pair `(Q, f) ≤ (P, f')` (`TauCeti.BrauerPair.existsUnique_le`). For
`Q = 1` this attaches to every pair one block `B` of `R[G]`, the one with `(1, e_B) ≤ (P, f')`. The
pairs attached to `B`, the *`B`-Brauer pairs*, are recognized by the Brauer homomorphism:
`(1, e_B) ≤ (Q, f)` exactly when `Br_Q(e_B) f = f`, or equivalently when `Br_Q(e_B) f ≠ 0`
(`TauCeti.BrauerPair.ofBlock_le_iff`, `TauCeti.BrauerPair.ofBlock_le_iff_ne_zero`).

The block `f` lives in the group algebra of the group `C_G(Q)`, which varies with `Q`. Blocks for
different subgroups are compared in `R[G]`, through the image
`TauCeti.BrauerPair.idempotent` of `f` under the inclusion `R[C_G(Q)] → R[G]`; a pair is determined
by its subgroup and this element (`TauCeti.BrauerPair.ext`).

The coefficients are a commutative ring `R` of characteristic `p`, assumed Artinian where a
decomposition of `1` into blocks is used.

## Main definitions

* `TauCeti.BrauerPair R G p`: the Brauer pairs of `G` at `p`, with an action of `G`.
* `TauCeti.BrauerPair.NormalLE`: normal containment `⊴`; its transitive closure is `≤`.
* `TauCeti.BrauerPair.ofBlock`: the pair `(1, e_B)` of a block `B`.

## Main results

* `TauCeti.BrauerPair.existsUnique_normalLE`: for `Q ⊴ P` there is a unique `(Q, f) ⊴ (P, f')`.
* `TauCeti.BrauerPair.existsUnique_le`: for `Q ≤ P` there is a unique `(Q, f) ≤ (P, f')`.
* `TauCeti.BrauerPair.normalLE_iff_le_and_le_normalizer`: `(Q, f) ⊴ (P, f')` exactly when
  `(Q, f) ≤ (P, f')` and `P` normalizes `Q`.
* `TauCeti.BrauerPair.ofBlock_le_iff`: the inclusion criterion for `B`-Brauer pairs.
* `TauCeti.BrauerPair.existsUnique_ofBlock_le`: every Brauer pair belongs to exactly one block.
* `TauCeti.BrauerPair.exists_ofBlock_le_iff`: `Q` is the first component of a `B`-Brauer pair
  exactly when it is a `p`-group and `Br_Q(e_B) ≠ 0`.
* `TauCeti.BrauerPair.exists_le_maximal`: every `B`-Brauer pair is contained in a maximal one.

## References

* D. A. Craven, *Fusion systems*, lecture notes, 2008,
  https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/fusionsystems.pdf, Definitions 2.6 and 2.8
  and Lemmas 2.7 and 2.9, pp. 22–24.
-/

public section

namespace TauCeti

open MonoidAlgebra
open scoped Pointwise

/-- A **Brauer pair** `(Q, f)` of a group `G` at the prime `p`, over `R`: a `p`-subgroup `Q` of `G`
and a block idempotent `f` of the group algebra `R[C_G(Q)]` of its centralizer (Craven,
Definition 2.6, p. 22). -/
structure BrauerPair (R G : Type*) [CommSemiring R] [Group G] (p : ℕ) where
  /-- The first component `Q` of a Brauer pair. -/
  subgroup : Subgroup G
  /-- The first component is a `p`-group. -/
  isPGroup : IsPGroup p subgroup
  /-- The second component `f`, a central element of `R[C_G(Q)]`. -/
  block : Subalgebra.center R (MonoidAlgebra R (Subgroup.centralizer (subgroup : Set G)))
  /-- The second component is a block idempotent. -/
  isBlockIdempotent : IsBlockIdempotent block

namespace BrauerPair

section Semiring

variable {R G : Type*} [CommSemiring R] [Group G] {p : ℕ}

/-! ### The block idempotent in the group algebra of `G` -/

/-- The block idempotent `f` of a Brauer pair `(Q, f)`, read in `R[G]` through the inclusion
`C_G(Q) → G`. -/
noncomputable def idempotent (P : BrauerPair R G p) : MonoidAlgebra R G :=
  mapDomainRingHom R (Subgroup.centralizer (P.subgroup : Set G)).subtype P.block

theorem idempotent_def (P : BrauerPair R G p) : P.idempotent =
    mapDomainRingHom R (Subgroup.centralizer (P.subgroup : Set G)).subtype P.block := (rfl)

/-- The block of a Brauer pair is recovered from `P.idempotent` by the Brauer projection. -/
@[simp]
theorem brauerProjection_idempotent (P : BrauerPair R G p) :
    brauerProjection P.subgroup P.idempotent = P.block := by
  simp [idempotent_def]

/-- The augmentation of the block `f` of a Brauer pair `(Q, f)` is the same in `R[C_G(Q)]` and in
`R[G]`. -/
theorem augmentation_idempotent (P : BrauerPair R G p) :
    augmentation R G P.idempotent = augmentation R (Subgroup.centralizer (P.subgroup : Set G))
      (P.block : MonoidAlgebra R (Subgroup.centralizer (P.subgroup : Set G))) := by
  rw [idempotent_def, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom]

/-- A Brauer pair is determined by its subgroup and its block idempotent read in `R[G]`. -/
@[ext]
theorem ext {P P' : BrauerPair R G p} (h : P.subgroup = P'.subgroup)
    (h' : P.idempotent = P'.idempotent) : P = P' := by
  obtain ⟨Q, hQ, f, hf⟩ := P
  obtain ⟨Q', hQ', f', hf'⟩ := P'
  obtain rfl : Q = Q' := h
  obtain rfl : f = f' := Subtype.ext <|
    (brauerProjection_idempotent ⟨Q, hQ, f, hf⟩).symm.trans <|
      (congrArg (brauerProjection Q) h').trans (brauerProjection_idempotent ⟨Q, hQ', f', hf'⟩)
  rfl

theorem isIdempotentElem_idempotent (P : BrauerPair R G p) : IsIdempotentElem P.idempotent :=
  P.isBlockIdempotent.isIdempotentElem_val.map _

@[simp]
theorem idempotent_ne_zero (P : BrauerPair R G p) : P.idempotent ≠ 0 := fun h =>
  P.isBlockIdempotent.ne_zero <| Subtype.ext <| by
    rw [← P.brauerProjection_idempotent, h, map_zero, ZeroMemClass.coe_zero]

/-- The block idempotent of `(Q, f)` is fixed by conjugation by `Q`. -/
theorem idempotent_mem_conjInvariants (P : BrauerPair R G p) :
    P.idempotent ∈ conjInvariants R P.subgroup :=
  mapDomainRingHom_centralizer_subtype_mem_conjInvariants _

/-- The block idempotent of `(Q, f)` is fixed by conjugation by `C_G(Q)`. -/
theorem idempotent_mem_conjInvariants_centralizer (P : BrauerPair R G p) :
    P.idempotent ∈ conjInvariants R (Subgroup.centralizer (P.subgroup : Set G)) :=
  mapDomainRingHom_subtype_mem_conjInvariants le_rfl (center_le_conjInvariants _ P.block.property)

/-! ### Conjugation -/

/-- `G` acts on its Brauer pairs by conjugation: `g • (Q, f) = (gQg⁻¹, gfg⁻¹)`. -/
@[no_expose]
noncomputable instance instSMul : SMul G (BrauerPair R G p) where
  smul g P :=
    { subgroup := MulAut.conj g • P.subgroup
      isPGroup := P.isPGroup.map _
      block := Subalgebra.centerCongr (domCongr R R ((MulAut.conj g).centralizerMap
        (Subgroup.coe_pointwise_smul (MulAut.conj g) P.subgroup).symm)) P.block
      isBlockIdempotent := P.isBlockIdempotent.domCongr _ }

@[simp]
theorem subgroup_smul (g : G) (P : BrauerPair R G p) :
    (g • P).subgroup = MulAut.conj g • P.subgroup := (rfl)

/-- Conjugation by `g` fixes the first component `Q` of a Brauer pair exactly when `g ∈ N_G(Q)`. -/
theorem subgroup_smul_eq_iff {g : G} {P : BrauerPair R G p} :
    (g • P).subgroup = P.subgroup ↔ g ∈ Subgroup.normalizer (P.subgroup : Set G) := by
  rw [subgroup_smul, Subgroup.mem_normalizer_iff_map_conj_eq, map_conj_eq_conj_smul]

@[simp]
theorem idempotent_smul (g : G) (P : BrauerPair R G p) :
    (g • P).idempotent = conjRepresentation R G g P.idempotent := by
  rw [idempotent_def P, conjRepresentation_apply,
    ← MulEquiv.mapDomainRingHom_domCongr_centralizerMap _
      (Subgroup.coe_pointwise_smul (MulAut.conj g) P.subgroup).symm]
  -- The `subgroup` and `block` fields of `g • P` hold by definition of the action, and the coercion
  -- of its block to the group algebra is `Subalgebra.centerCongr_apply_coe`.
  exact idempotent_def (g • P)

noncomputable instance instMulAction : MulAction G (BrauerPair R G p) where
  one_smul P := by ext1 <;> simp
  mul_smul g h P := by
    ext1
    · simp [mul_smul]
    · simp only [idempotent_smul, conjRepresentation_conjRepresentation]

/-- The stabilizer of a Brauer pair `(Q, f)` normalizes `Q`. -/
theorem stabilizer_le_normalizer (P : BrauerPair R G p) :
    MulAction.stabilizer G P ≤ Subgroup.normalizer (P.subgroup : Set G) := fun _ hg =>
  subgroup_smul_eq_iff.1 (congrArg subgroup (MulAction.mem_stabilizer_iff.1 hg))

/-- An element of `N_G(Q)` stabilizes the Brauer pair `(Q, f)` exactly when it fixes `f`. -/
theorem mem_stabilizer_iff {P : BrauerPair R G p} {g : G} :
    g ∈ MulAction.stabilizer G P ↔ g ∈ Subgroup.normalizer (P.subgroup : Set G) ∧
      conjRepresentation R G g P.idempotent = P.idempotent :=
  ⟨fun hg => ⟨P.stabilizer_le_normalizer hg, by
      rw [← idempotent_smul, MulAction.mem_stabilizer_iff.1 hg]⟩,
    fun ⟨hg, h⟩ => BrauerPair.ext (subgroup_smul_eq_iff.2 hg)
      ((idempotent_smul g P).trans h)⟩

/-- The first component of a Brauer pair stabilizes it. -/
theorem subgroup_le_stabilizer (P : BrauerPair R G p) :
    P.subgroup ≤ MulAction.stabilizer G P := fun g hg =>
  mem_stabilizer_iff.2 ⟨Subgroup.le_normalizer hg,
    mem_conjInvariants_iff.1 P.idempotent_mem_conjInvariants g hg⟩

/-- The centralizer of the first component of a Brauer pair stabilizes the pair. -/
theorem centralizer_le_stabilizer (P : BrauerPair R G p) :
    Subgroup.centralizer (P.subgroup : Set G) ≤ MulAction.stabilizer G P := fun g hg =>
  mem_stabilizer_iff.2 ⟨Subgroup.centralizer_le_normalizer _ hg,
    mem_conjInvariants_iff.1 P.idempotent_mem_conjInvariants_centralizer g hg⟩

/-- The block of a Brauer pair is fixed by conjugation by the stabilizer of the pair. -/
theorem idempotent_mem_conjInvariants_stabilizer (P : BrauerPair R G p) :
    P.idempotent ∈ conjInvariants R (MulAction.stabilizer G P) :=
  mem_conjInvariants_iff.2 fun _ hg => (mem_stabilizer_iff.1 hg).2

/-! ### Containment -/

/-- **Normal containment** `(Q, f) ⊴ (P, f')` of Brauer pairs: `Q` is a normal subgroup of `P`, the
block `f` is fixed by conjugation by `P`, and `Br_P(f) f' = f'` (Craven, Definition 2.6, p. 22). -/
structure NormalLE (P P' : BrauerPair R G p) : Prop where
  /-- The first component of the smaller pair is contained in that of the larger one. -/
  subgroup_le : P.subgroup ≤ P'.subgroup
  /-- The first component of the larger pair normalizes that of the smaller one. -/
  le_normalizer : P'.subgroup ≤ Subgroup.normalizer (P.subgroup : Set G)
  /-- The block of the smaller pair is stable under the first component of the larger one. -/
  mem_conjInvariants : P.idempotent ∈ conjInvariants R P'.subgroup
  /-- The Brauer projection of the smaller block acts as the identity on the larger block. -/
  brauerProjection_mul_block : brauerProjection P'.subgroup P.idempotent * P'.block = P'.block

/-- An element of `R[C_G(Q)]` fixes the block `f` of `(Q, f)` exactly when it does in `R[G]`. -/
private theorem mul_block_eq_iff (P : BrauerPair R G p)
    (x : MonoidAlgebra R (Subgroup.centralizer (P.subgroup : Set G))) :
    x * P.block = P.block ↔ mapDomainRingHom R (Subgroup.centralizer
      (P.subgroup : Set G)).subtype x * P.idempotent = P.idempotent := by
  rw [idempotent_def, ← map_mul]
  exact (mapDomain_injective (Subgroup.subtype_injective _)).eq_iff.symm

/-- Normal containment is reflexive. -/
@[refl]
theorem NormalLE.refl (P : BrauerPair R G p) : P.NormalLE P where
  subgroup_le := le_rfl
  le_normalizer := Subgroup.le_normalizer
  mem_conjInvariants := P.idempotent_mem_conjInvariants
  brauerProjection_mul_block := by
    rw [brauerProjection_idempotent, P.isBlockIdempotent.isIdempotentElem_val.eq]

/-- Normal containment is preserved by conjugation. -/
theorem NormalLE.smul {P P' : BrauerPair R G p} (h : P.NormalLE P') (g : G) :
    (g • P).NormalLE (g • P') where
  subgroup_le := by
    rw [subgroup_smul, subgroup_smul]
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff.2 h.subgroup_le
  le_normalizer := by
    intro x hx
    rw [subgroup_smul, mem_conj_smul] at hx
    rw [subgroup_smul, Subgroup.coe_pointwise_smul]
    simpa [mul_assoc] using (Subgroup.smul_mem_normalizer_smul_iff (MulAut.conj g)).2
      (h.le_normalizer hx)
  mem_conjInvariants := by
    rw [idempotent_smul, subgroup_smul]
    exact conjRepresentation_mem_conjInvariants g h.mem_conjInvariants
  brauerProjection_mul_block := by
    have h' := (mul_block_eq_iff _ _).1 h.brauerProjection_mul_block
    refine (mul_block_eq_iff _ _).2 ?_
    rw [idempotent_smul, idempotent_smul, subgroup_smul, mapDomainRingHom_brauerProjection_conj,
      ← conjRepresentation_mul, h']

/-- **Containment of Brauer pairs**: `≤` is the transitive closure of normal containment (Craven,
Definition 2.8, p. 23). -/
instance instLE : LE (BrauerPair R G p) where
  le := Relation.TransGen NormalLE

theorem le_def {P P' : BrauerPair R G p} : P ≤ P' ↔ Relation.TransGen NormalLE P P' := .rfl

theorem NormalLE.le {P P' : BrauerPair R G p} (h : P.NormalLE P') : P ≤ P' :=
  Relation.TransGen.single h

instance instPreorder : Preorder (BrauerPair R G p) where
  le_refl P := (NormalLE.refl P).le
  le_trans _ _ _ := Relation.TransGen.trans

/-- Containment of Brauer pairs implies containment of their first components. -/
@[gcongr]
theorem subgroup_mono {P P' : BrauerPair R G p} (h : P ≤ P') : P.subgroup ≤ P'.subgroup := by
  rw [le_def] at h
  induction h with
  | single h => exact h.subgroup_le
  | tail _ h ih => exact ih.trans h.subgroup_le

/-- Conjugation preserves containment of Brauer pairs. Hence it also reflects it, by
`TauCeti.smul_le_smul_iff`. -/
instance : CovariantClass G (BrauerPair R G p) HSMul.hSMul LE.le where
  elim g _ _ := Relation.TransGen.lift (g • ·) (fun _ _ h => NormalLE.smul h g) _ _

/-! ### The pair of a block of `G` -/

/-- The isomorphism `G ≃* C_G(⊥)` onto the centralizer of the first component of a block's pair:
`Subgroup.centralizerSingletonOneEquiv`, whose type is stated with `{1}`, transported along
`Subgroup.coe_bot`. -/
private def centralizerCoeBotEquiv : G ≃* Subgroup.centralizer ((⊥ : Subgroup G) : Set G) :=
  Subgroup.centralizerSingletonOneEquiv.trans (MulEquiv.subgroupCongr (by rw [Subgroup.coe_bot]))

private theorem subtype_comp_centralizerCoeBotEquiv :
    (Subgroup.centralizer ((⊥ : Subgroup G) : Set G)).subtype.comp
      centralizerCoeBotEquiv.toMonoidHom = MonoidHom.id G := by
  ext g
  simp [centralizerCoeBotEquiv]

private theorem centralizerCoeBotEquiv_symm_toMonoidHom :
    centralizerCoeBotEquiv.symm.toMonoidHom =
      (Subgroup.centralizer ((⊥ : Subgroup G) : Set G)).subtype := by
  ext c
  simpa using congr($subtype_comp_centralizerCoeBotEquiv (centralizerCoeBotEquiv.symm c)).symm

variable (p) in
/-- The Brauer pair `(1, e_B)` of a block `B` of `R[G]`, read through `C_G(1) = G`. The Brauer pairs
containing it are the *`B`-Brauer pairs*. -/
noncomputable def ofBlock {b : Subalgebra.center R (MonoidAlgebra R G)}
    (hb : IsBlockIdempotent b) : BrauerPair R G p where
  subgroup := ⊥
  isPGroup := .of_bot
  block := Subalgebra.centerCongr (domCongr R R centralizerCoeBotEquiv) b
  isBlockIdempotent := hb.domCongr _

@[simp]
theorem subgroup_ofBlock {b : Subalgebra.center R (MonoidAlgebra R G)}
    (hb : IsBlockIdempotent b) : (ofBlock p hb).subgroup = ⊥ := (rfl)

@[simp]
theorem idempotent_ofBlock {b : Subalgebra.center R (MonoidAlgebra R G)}
    (hb : IsBlockIdempotent b) : (ofBlock p hb).idempotent = b := by
  have h : mapDomainRingHom R (Subgroup.centralizer ((⊥ : Subgroup G) : Set G)).subtype
      (domCongr R R centralizerCoeBotEquiv (b : MonoidAlgebra R G)) = b := by
    rw [domCongr_eq_mapDomainRingHom, ← RingHom.comp_apply, ← mapDomainRingHom_comp,
      subtype_comp_centralizerCoeBotEquiv, mapDomainRingHom_id, RingHom.id_apply]
  -- The `subgroup` and `block` fields hold by definition of `ofBlock`, and the coercion of the
  -- block to the group algebra is `Subalgebra.centerCongr_apply_coe`.
  exact (idempotent_def (ofBlock p hb)).trans h

/-- A block is determined by its Brauer pair `(1, e_B)`. -/
@[simp]
theorem ofBlock_inj {b b' : Subalgebra.center R (MonoidAlgebra R G)}
    {hb : IsBlockIdempotent b} {hb' : IsBlockIdempotent b'} :
    ofBlock p hb = ofBlock p hb' ↔ b = b' :=
  ⟨fun h => Subtype.ext <| by simpa using congrArg idempotent h, fun h => by subst h; rfl⟩

/-- Conjugation fixes the Brauer pair `(1, e_B)`, as `e_B` is central. -/
@[simp]
theorem smul_ofBlock (g : G) {b : Subalgebra.center R (MonoidAlgebra R G)}
    (hb : IsBlockIdempotent b) : g • ofBlock p hb = ofBlock p hb := by
  ext1
  · simp
  · rw [idempotent_smul, idempotent_ofBlock]
    exact mem_conjInvariants_iff.1 (center_le_conjInvariants ⊤ b.property) g trivial

/-- Conjugates of `B`-Brauer pairs are `B`-Brauer pairs. -/
@[simp]
theorem ofBlock_le_smul_iff {g : G} {b : Subalgebra.center R (MonoidAlgebra R G)}
    {hb : IsBlockIdempotent b} {P : BrauerPair R G p} :
    ofBlock p hb ≤ g • P ↔ ofBlock p hb ≤ P := by
  rw [← smul_le_smul_iff g (a := ofBlock p hb) (b := P), smul_ofBlock]

/-- Every Brauer pair with first component `1` is the pair `(1, e_B)` of a block `B`. -/
theorem exists_eq_ofBlock {P : BrauerPair R G p} (hP : P.subgroup = ⊥) :
    ∃ (b : Subalgebra.center R (MonoidAlgebra R G)) (hb : IsBlockIdempotent b),
      P = ofBlock p hb := by
  obtain ⟨Q, hQ, f, hf⟩ := P
  obtain rfl : Q = ⊥ := hP
  refine ⟨_, hf.domCongr centralizerCoeBotEquiv.symm, ?_⟩
  ext1
  · exact (subgroup_ofBlock _).symm
  · rw [idempotent_ofBlock, idempotent_def, ← centralizerCoeBotEquiv_symm_toMonoidHom,
      ← domCongr_eq_mapDomainRingHom (k := R)]
    exact (Subalgebra.centerCongr_apply_coe _ f).symm

end Semiring

/-! ### Transfer along containments -/

section CommRing

variable {R G : Type*} [CommRing R] [Group G] {p : ℕ}

/-- For a Brauer pair `(Q, f)` and a central idempotent `x` of `R[C_G(Q)]`, `x f` is `0` or `f`. -/
theorem mul_block_eq_zero_or_eq (P : BrauerPair R G p)
    {x : MonoidAlgebra R (Subgroup.centralizer (P.subgroup : Set G))} (hx : IsIdempotentElem x)
    (hxc : x ∈ Subalgebra.center R (MonoidAlgebra R (Subgroup.centralizer (P.subgroup : Set G)))) :
    x * P.block = 0 ∨ x * P.block = P.block := by
  have h := P.isBlockIdempotent.mul_eq_zero_or_eq_of_commute (f := ⟨x, hxc⟩) (Subtype.ext hx)
    (Commute.all _ _)
  rw [mul_comm] at h
  exact h.imp (congrArg Subtype.val) (congrArg Subtype.val)

/-- Two distinct Brauer pairs with the same first component have orthogonal blocks. -/
theorem idempotent_mul_idempotent_eq_zero {P P' : BrauerPair R G p}
    (h : P.subgroup = P'.subgroup) (hne : P ≠ P') : P.idempotent * P'.idempotent = 0 := by
  obtain ⟨Q, hQ, f, hf⟩ := P
  obtain ⟨Q', hQ', f', hf'⟩ := P'
  obtain rfl : Q = Q' := h
  have h0 : f * f' = 0 := hf.mul_eq_zero_of_ne hf' (Commute.all _ _) fun h => hne (by subst h; rfl)
  rw [idempotent_def, idempotent_def, ← map_mul]
  exact (congrArg _ (congrArg Subtype.val h0)).trans (map_zero _)

variable [Finite G] [Fact p.Prime] [CharP R p]

/-- For a Brauer pair `(Q, f)` and an idempotent `x` of `R[G]` fixed by conjugation by `Q` and
`C_G(Q)`, `Br_Q(x) f` is `0` or `f`. -/
theorem brauerProjection_mul_block_eq_zero_or_eq (P : BrauerPair R G p) {x : MonoidAlgebra R G}
    (hx : x ∈ conjInvariants R P.subgroup)
    (hxC : x ∈ conjInvariants R (Subgroup.centralizer (P.subgroup : Set G)))
    (hidem : IsIdempotentElem x) :
    brauerProjection P.subgroup x * P.block = 0 ∨
      brauerProjection P.subgroup x * P.block = P.block :=
  P.mul_block_eq_zero_or_eq (isIdempotentElem_brauerProjection P.isPGroup hx hidem)
    (brauerProjection_mem_center hxC)

/-- **A criterion for normal containment.** If `Q ≤ P ≤ N_G(Q)`, the block `f` is fixed by
conjugation by `P` and `Br_P(f) f' ≠ 0`, then `(Q, f) ⊴ (P, f')`. -/
theorem NormalLE.of_brauerProjection_mul_block_ne_zero {P P' : BrauerPair R G p}
    (hle : P.subgroup ≤ P'.subgroup)
    (hN : P'.subgroup ≤ Subgroup.normalizer (P.subgroup : Set G))
    (hinv : P.idempotent ∈ conjInvariants R P'.subgroup)
    (hne : brauerProjection P'.subgroup P.idempotent * P'.block ≠ 0) : P.NormalLE P' where
  subgroup_le := hle
  le_normalizer := hN
  mem_conjInvariants := hinv
  brauerProjection_mul_block :=
    (P'.brauerProjection_mul_block_eq_zero_or_eq hinv
      (conjInvariants_anti (Subgroup.centralizer_le (SetLike.coe_subset_coe.2 hle))
        P.idempotent_mem_conjInvariants_centralizer)
      P.isIdempotentElem_idempotent).resolve_left hne

/-- **Transfer along a normal containment.** For `(Q, f) ⊴ (P, f')` and `x ∈ R[G]^P`, the product
`Br_P(x) f'` is determined by `Br_Q(x) f`. -/
theorem NormalLE.brauerProjection_mul_block_eq {P P' : BrauerPair R G p} (h : P.NormalLE P')
    {x : MonoidAlgebra R G} (hx : x ∈ conjInvariants R P'.subgroup) :
    brauerProjection P'.subgroup x * P'.block =
      brauerProjection P'.subgroup (mapDomainRingHom R (Subgroup.centralizer
        (P.subgroup : Set G)).subtype (brauerProjection P.subgroup x * P.block)) * P'.block := by
  rw [map_mul, ← idempotent_def, brauerProjection_mul P'.isPGroup
    (mapDomainRingHom_brauerProjection_mem_conjInvariants h.le_normalizer hx) h.mem_conjInvariants,
    mapDomainRingHom_apply, Subgroup.coe_subtype,
    brauerProjection_mapDomain_subtypeVal_brauerProjection h.subgroup_le, mul_assoc,
    h.brauerProjection_mul_block]

/-- For `(Q, f) ⊴ (P, f')` and an idempotent `x` of `R[G]` fixed by conjugation by `P` and
`C_G(Q)`, `Br_Q(x) f = f` exactly when `Br_P(x) f' = f'`. -/
theorem NormalLE.brauerProjection_mul_block_iff {P P' : BrauerPair R G p} (h : P.NormalLE P')
    {x : MonoidAlgebra R G} (hx : x ∈ conjInvariants R P'.subgroup)
    (hxC : x ∈ conjInvariants R (Subgroup.centralizer (P.subgroup : Set G)))
    (hidem : IsIdempotentElem x) :
    brauerProjection P'.subgroup x * P'.block = P'.block ↔
      brauerProjection P.subgroup x * P.block = P.block := by
  have hxP : x ∈ conjInvariants R P.subgroup := conjInvariants_anti h.subgroup_le hx
  refine ⟨fun h' => (P.brauerProjection_mul_block_eq_zero_or_eq hxP hxC hidem).resolve_left
    fun h0 => P'.isBlockIdempotent.ne_zero (Subtype.ext ?_), fun h' => ?_⟩
  · rw [← h', h.brauerProjection_mul_block_eq hx, h0, map_zero, map_zero, zero_mul,
      ZeroMemClass.coe_zero]
  · rw [h.brauerProjection_mul_block_eq hx, h', ← idempotent_def, h.brauerProjection_mul_block]

/-- A central idempotent `e` of `R[G]` satisfies `Br_Q(e) f = f` at a Brauer pair exactly when it
does at any pair containing it. -/
theorem brauerProjection_mul_block_iff_of_le {P P' : BrauerPair R G p} (h : P ≤ P')
    {e : MonoidAlgebra R G} (he : e ∈ Subalgebra.center R (MonoidAlgebra R G))
    (hidem : IsIdempotentElem e) :
    brauerProjection P'.subgroup e * P'.block = P'.block ↔
      brauerProjection P.subgroup e * P.block = P.block := by
  rw [le_def] at h
  induction h with
  | single h =>
    exact h.brauerProjection_mul_block_iff (center_le_conjInvariants _ he)
      (center_le_conjInvariants _ he) hidem
  | tail _ h ih =>
    exact (h.brauerProjection_mul_block_iff (center_le_conjInvariants _ he)
      (center_le_conjInvariants _ he) hidem).trans ih

/-- **Containments between pairs normally contained in a common pair**: if `(S, c)` and `(Q, f)` are
normally contained in `(P, f')` and `S ≤ Q`, then `(S, c) ⊴ (Q, f)`. -/
theorem NormalLE.normalLE_of_subgroup_le {P₀ P P' : BrauerPair R G p} (h₀ : P₀.NormalLE P')
    (h : P.NormalLE P') (hle : P₀.subgroup ≤ P.subgroup) : P₀.NormalLE P where
  subgroup_le := hle
  le_normalizer := h.subgroup_le.trans h₀.le_normalizer
  mem_conjInvariants := conjInvariants_anti h.subgroup_le h₀.mem_conjInvariants
  brauerProjection_mul_block :=
    (h.brauerProjection_mul_block_iff h₀.mem_conjInvariants (conjInvariants_anti
      (Subgroup.centralizer_le (SetLike.coe_subset_coe.2 hle))
      P₀.idempotent_mem_conjInvariants_centralizer) P₀.isIdempotentElem_idempotent).1
      h₀.brauerProjection_mul_block

/-- For distinct Brauer pairs `(Q, f)` and `(Q, f')` with the same first component,
`Br_Q(f) f' = 0`. -/
theorem brauerProjection_idempotent_mul_block_eq_zero {P P' : BrauerPair R G p}
    (h : P.subgroup = P'.subgroup) (hne : P ≠ P') :
    brauerProjection P'.subgroup P.idempotent * P'.block = 0 := by
  rw [← brauerProjection_idempotent P', ← brauerProjection_mul P'.isPGroup
    (h ▸ P.idempotent_mem_conjInvariants) P'.idempotent_mem_conjInvariants,
    idempotent_mul_idempotent_eq_zero h hne, map_zero]

/-- A normal containment of Brauer pairs with the same first component is an equality. -/
private theorem NormalLE.eq_of_subgroup_le {P P' : BrauerPair R G p} (h : P.NormalLE P')
    (hle : P'.subgroup ≤ P.subgroup) : P = P' := by
  by_contra hne
  exact P'.isBlockIdempotent.ne_zero <| Subtype.ext <| h.brauerProjection_mul_block.symm.trans
    (brauerProjection_idempotent_mul_block_eq_zero (h.subgroup_le.antisymm hle) hne)

/-- A containment of Brauer pairs with the same first component is an equality. -/
theorem eq_of_le_of_subgroup_le {P P' : BrauerPair R G p} (h : P ≤ P')
    (hle : P'.subgroup ≤ P.subgroup) : P = P' := by
  rw [le_def] at h
  induction h with
  | single h => exact h.eq_of_subgroup_le hle
  | @tail P₁ P₂ h₁ h₂ ih =>
    have h₁' : P ≤ P₁ := le_def.2 h₁
    obtain rfl := h₂.eq_of_subgroup_le (hle.trans (subgroup_mono h₁'))
    exact ih hle

/-- Containment is a partial order on the Brauer pairs of a finite group. -/
instance instPartialOrder : PartialOrder (BrauerPair R G p) where
  le_antisymm _ _ h h' := eq_of_le_of_subgroup_le h (subgroup_mono h')

/-- The only `B`-Brauer pair with first component `1` is `(1, e_B)`. -/
theorem ofBlock_le_iff_eq_of_subgroup_eq_bot {b : Subalgebra.center R (MonoidAlgebra R G)}
    {P : BrauerPair R G p} (hb : IsBlockIdempotent b) (hP : P.subgroup = ⊥) :
    ofBlock p hb ≤ P ↔ P = ofBlock p hb :=
  ⟨fun h => (eq_of_le_of_subgroup_le h hP.le).symm, fun h => h.ge⟩

/-- A strict containment of Brauer pairs is strict on the first components. -/
theorem subgroup_strictMono : StrictMono (subgroup : BrauerPair R G p → Subgroup G) :=
  fun _ _ h => lt_of_le_not_ge (subgroup_mono h.le) fun h' =>
    h.ne (eq_of_le_of_subgroup_le h.le h')

/-- Every `B`-Brauer pair is contained in a maximal one. -/
theorem exists_le_maximal {b : Subalgebra.center R (MonoidAlgebra R G)}
    {hb : IsBlockIdempotent b} {P : BrauerPair R G p} (hP : ofBlock p hb ≤ P) :
    ∃ P', P ≤ P' ∧ Maximal (ofBlock p hb ≤ ·) P' :=
  have : WellFoundedGT (BrauerPair R G p) := subgroup_strictMono.wellFoundedGT
  exists_maximal_ge_of_wellFoundedGT _ P hP

/-- A strict containment of Brauer pairs ends in a normal containment between pairs with distinct
first components. -/
private theorem exists_le_normalLE {P P' : BrauerPair R G p} (h : P ≤ P')
    (hne : P.subgroup ≠ P'.subgroup) :
    ∃ P₁, P ≤ P₁ ∧ P₁.NormalLE P' ∧ P₁.subgroup < P'.subgroup := by
  rw [le_def] at h
  induction h with
  | single h => exact ⟨P, le_rfl, h, h.subgroup_le.lt_of_ne hne⟩
  | @tail P₁ P₂ h₁ h₂ ih =>
    by_cases h' : P₁.subgroup = P₂.subgroup
    · obtain rfl := h₂.eq_of_subgroup_le h'.ge
      exact ih hne
    · exact ⟨P₁, le_def.2 h₁, h₂, h₂.subgroup_le.lt_of_ne h'⟩

end CommRing

/-! ### Existence and uniqueness of contained pairs -/

section Artinian

variable {R G : Type*} [CommRing R] [IsArtinianRing R] [Group G] [Finite G] {p : ℕ}

/-- The Brauer pairs with first component a given `p`-subgroup `Q` are the terms of a complete
orthogonal family of block idempotents of `R[C_G(Q)]`. -/
private theorem exists_bijective_fin {Q : Subgroup G} (hQ : IsPGroup p Q) :
    ∃ (n : ℕ) (P : Fin n → {P : BrauerPair R G p // P.subgroup = Q}), Function.Bijective P ∧
      ∑ i, (P i).val.idempotent = 1 := by
  obtain ⟨n, b, hb, hbp⟩ := exists_completeOrthogonalIdempotents_isBlockIdempotent R
    (Subgroup.centralizer (Q : Set G))
  refine ⟨n, fun i => ⟨⟨Q, hQ, b i, hbp i⟩, rfl⟩, ⟨fun i j hij => ?_, ?_⟩, ?_⟩
  · have hbij : b i = b j := by simpa using congrArg Subtype.val hij
    exact (hb.existsUnique_eq_of_isPrimitiveIdempotent hbp (hbp i)).unique rfl hbij
  · rintro ⟨⟨Q', hQ', f, hf⟩, hQQ'⟩
    obtain rfl : Q' = Q := hQQ'
    obtain ⟨i, rfl, -⟩ := hb.existsUnique_eq_of_isPrimitiveIdempotent hbp hf
    exact ⟨i, rfl⟩
  · let ι : Subalgebra.center R (MonoidAlgebra R (Subgroup.centralizer (Q : Set G))) →+*
        MonoidAlgebra R G := (mapDomainRingHom R (Subgroup.centralizer (Q : Set G)).subtype).comp
      (Subalgebra.center R _).val.toRingHom
    have h : ∑ i, ι (b i) = 1 := by rw [← map_sum, hb.complete, map_one]
    -- `ι` is by definition the map which defines `BrauerPair.idempotent`.
    have hι (i : Fin n) : (⟨Q, hQ, b i, hbp i⟩ : BrauerPair R G p).idempotent = ι (b i) :=
      idempotent_def _
    rw [Finset.sum_congr rfl fun i _ => hι i, h]

/-- There are finitely many Brauer pairs with a given first component. -/
instance finite_subgroup_eq (Q : Subgroup G) :
    Finite {P : BrauerPair R G p // P.subgroup = Q} := by
  by_cases hQ : IsPGroup p Q
  · obtain ⟨n, P, hP, -⟩ := exists_bijective_fin (R := R) hQ
    exact .of_surjective P hP.2
  · have : IsEmpty {P : BrauerPair R G p // P.subgroup = Q} :=
      ⟨fun P => hQ (P.property ▸ P.val.isPGroup)⟩
    infer_instance

/-- A finite group has finitely many Brauer pairs. -/
instance instFinite : Finite (BrauerPair R G p) :=
  .of_equiv _ (Equiv.sigmaFiberEquiv (subgroup : BrauerPair R G p → Subgroup G))

/-- The blocks of the Brauer pairs with first component a given `p`-subgroup `Q`, that is, the block
idempotents of `R[C_G(Q)]`, sum to `1`. -/
theorem sum_idempotent_eq_one {Q : Subgroup G} (hQ : IsPGroup p Q)
    [Fintype {P : BrauerPair R G p // P.subgroup = Q}] :
    ∑ P : {P : BrauerPair R G p // P.subgroup = Q}, P.val.idempotent = 1 := by
  obtain ⟨n, P, hP, h⟩ := exists_bijective_fin (R := R) hQ
  rw [← h]
  exact (hP.sum_comp fun P => P.val.idempotent).symm

/-- If `Q` is a `p`-subgroup and `Br_Q(x) ≠ 0`, then `Br_Q(x) f ≠ 0` for some Brauer pair
`(Q, f)`. -/
theorem exists_brauerProjection_mul_block_ne_zero {Q : Subgroup G} (hQ : IsPGroup p Q)
    {x : MonoidAlgebra R G} (hx : brauerProjection Q x ≠ 0) :
    ∃ P : BrauerPair R G p, P.subgroup = Q ∧ brauerProjection P.subgroup x * P.block ≠ 0 := by
  by_contra! h
  have := Fintype.ofFinite {P : BrauerPair R G p // P.subgroup = Q}
  refine hx ?_
  rw [← mul_one (brauerProjection Q x), ← brauerProjection_one Q,
    ← sum_idempotent_eq_one (R := R) hQ, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun P _ => ?_
  obtain ⟨P, rfl⟩ := P
  rw [brauerProjection_idempotent, h P rfl]

/-- A subgroup of `N_G(Q)` permutes the Brauer pairs with first component `Q`. -/
@[instance_reducible]
private noncomputable def fiberMulAction {Q H : Subgroup G}
    (hH : H ≤ Subgroup.normalizer (Q : Set G)) :
    MulAction H {P : BrauerPair R G p // P.subgroup = Q} where
  smul h P := ⟨(h : G) • P.val, by
    obtain ⟨P, rfl⟩ := P
    exact subgroup_smul_eq_iff.2 (hH h.property)⟩
  one_smul P := Subtype.ext (one_smul G P.val)
  mul_smul h h' P := Subtype.ext (mul_smul (h : G) h' P.val)

variable [Fact p.Prime] [CharP R p]

/-- **Uniqueness of normally contained pairs** (Craven, Lemma 2.7, p. 23): for a Brauer pair
`(P, f')` and a subgroup `Q` of `P` normalized by `P`, there is exactly one block `f` with
`(Q, f) ⊴ (P, f')`. -/
theorem existsUnique_normalLE (P' : BrauerPair R G p) {Q : Subgroup G} (hQ : Q ≤ P'.subgroup)
    (hN : P'.subgroup ≤ Subgroup.normalizer (Q : Set G)) :
    ∃! P : BrauerPair R G p, P.subgroup = Q ∧ P.NormalLE P' := by
  classical
  have hP' : (P'.block : MonoidAlgebra R (Subgroup.centralizer (P'.subgroup : Set G))) ≠ 0 :=
    fun h => P'.isBlockIdempotent.ne_zero (Subtype.ext h)
  have := Fintype.ofFinite {P : BrauerPair R G p // P.subgroup = Q}
  let := fiberMulAction (R := R) (p := p) hN
  -- The orbits of `P` on the blocks `f` of `R[C_G(Q)]` that are not fixed points do not contribute
  -- to `1 = ∑ Br_P(f)`, so `Br_P(f) f' ≠ 0` for some `P`-stable `f`.
  have hsum : ∑ P : {P : BrauerPair R G p // P.subgroup = Q},
      brauerProjection P'.subgroup P.val.idempotent = 1 := by
    rw [← map_sum, sum_idempotent_eq_one (P'.isPGroup.to_le hQ), brauerProjection_one]
  rw [P'.isPGroup.sum_eq_sum_fixedPoints_of_nsmul_eq_zero
    (fun x => by rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]) _ fun g P => by
      -- `fiberMulAction` acts by `g • P.val` on the underlying pair.
      exact (congrArg _ (idempotent_smul (g : G) P.val)).trans
        (brauerProjection_conjRepresentation_of_mem g.property _)] at hsum
  obtain ⟨⟨P, rfl⟩, hP, hne⟩ : ∃ P ∈ Finset.univ.filter
      (· ∈ MulAction.fixedPoints P'.subgroup {P : BrauerPair R G p // P.subgroup = Q}),
      brauerProjection P'.subgroup P.val.idempotent * P'.block ≠ 0 := by
    by_contra! h
    refine hP' ((one_mul _).symm.trans ?_)
    rw [← hsum, Finset.sum_mul, Finset.sum_eq_zero h]
  have hinv : P.idempotent ∈ conjInvariants R P'.subgroup := mem_conjInvariants_iff.2 fun g hg => by
    have h := congrArg (fun P => P.val.idempotent) ((Finset.mem_filter.1 hP).2 ⟨g, hg⟩)
    exact (idempotent_smul g P).symm.trans h
  have h : P.NormalLE P' := .of_brauerProjection_mul_block_ne_zero hQ hN hinv hne
  refine ⟨P, ⟨rfl, h⟩, ?_⟩
  rintro P₁ ⟨hP₁, h₁⟩
  by_contra hne₁
  have h0 := congrArg (brauerProjection P'.subgroup) (idempotent_mul_idempotent_eq_zero hP₁ hne₁)
  rw [brauerProjection_mul P'.isPGroup h₁.mem_conjInvariants hinv, map_zero] at h0
  refine hP' ?_
  rw [← h₁.brauerProjection_mul_block, ← h.brauerProjection_mul_block, ← mul_assoc, h0, zero_mul]

/-- **Uniqueness of contained pairs** (Craven, Lemma 2.9, p. 24): for a Brauer pair `(P, f')` and a
subgroup `Q ≤ P` there is exactly one block `f` of `R[C_G(Q)]` with `(Q, f) ≤ (P, f')`. -/
theorem existsUnique_le (P' : BrauerPair R G p) {Q : Subgroup G} (hQ : Q ≤ P'.subgroup) :
    ∃! P : BrauerPair R G p, P.subgroup = Q ∧ P ≤ P' := by
  induction hD : P'.subgroup using WellFoundedLT.induction generalizing P' Q with | _ D ih
  subst hD
  obtain rfl | hlt := hQ.eq_or_lt
  · exact ⟨P', ⟨rfl, le_rfl⟩, fun P h => eq_of_le_of_subgroup_le h.2 h.1.ge⟩
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- `Q` lies in a proper normal subgroup `M` of the `p`-group `P`.
    have : Group.IsNilpotent P'.subgroup := P'.isPGroup.isNilpotent
    obtain ⟨M, hQM, hMlt, hN⟩ := Subgroup.exists_le_lt_le_normalizer hlt
    obtain ⟨P₁, ⟨hP₁, h₁⟩, -⟩ := P'.existsUnique_normalLE hMlt.le hN
    obtain ⟨P, ⟨hP, h⟩, -⟩ := ih P₁.subgroup (hP₁ ▸ hMlt) P₁ (hP₁ ▸ hQM) rfl
    exact ⟨P, hP, h.trans h₁.le⟩
  · rintro P₁ P₂ ⟨rfl, h₁⟩ ⟨hP₂, h₂⟩
    -- The last steps of the two chains start at pairs over `Q₁` and `Q₂`. The pair over `Q₁ ∩ Q₂`
    -- normally contained in `(P, f')` is contained in both.
    obtain ⟨A₁, hA₁, hN₁, hlt₁⟩ := exists_le_normalLE h₁ hlt.ne
    obtain ⟨A₂, hA₂, hN₂, hlt₂⟩ := exists_le_normalLE h₂ (hP₂ ▸ hlt.ne)
    obtain ⟨C, ⟨hC, hCN⟩, -⟩ := P'.existsUnique_normalLE
      (inf_le_left.trans hN₁.subgroup_le : A₁.subgroup ⊓ A₂.subgroup ≤ P'.subgroup)
      ((le_inf hN₁.le_normalizer hN₂.le_normalizer).trans Subgroup.inf_normalizer_le_normalizer_inf)
    have hC₁ : C.subgroup ≤ A₁.subgroup := hC ▸ inf_le_left
    have hC₂ : C.subgroup ≤ A₂.subgroup := hC ▸ inf_le_right
    obtain ⟨P, ⟨hP, hPC⟩, -⟩ := ih C.subgroup (hC₁.trans_lt hlt₁) C
      (hC ▸ le_inf (subgroup_mono hA₁) (hP₂ ▸ subgroup_mono hA₂)) rfl
    have e₁ := (ih A₁.subgroup hlt₁ A₁ (subgroup_mono hA₁) rfl).unique ⟨rfl, hA₁⟩
      ⟨hP, hPC.trans (hCN.normalLE_of_subgroup_le hN₁ hC₁).le⟩
    have e₂ := (ih A₂.subgroup hlt₂ A₂ (hP₂ ▸ subgroup_mono hA₂) rfl).unique ⟨hP₂, hA₂⟩
      ⟨hP, hPC.trans (hCN.normalLE_of_subgroup_le hN₂ hC₂).le⟩
    exact e₁.trans e₂.symm

/-- **Normal containment is containment with a normal first component**: `(Q, f) ⊴ (P, f')` exactly
when `(Q, f) ≤ (P, f')` and `P` normalizes `Q`. -/
theorem normalLE_iff_le_and_le_normalizer {P P' : BrauerPair R G p} :
    P.NormalLE P' ↔
      P ≤ P' ∧ P'.subgroup ≤ Subgroup.normalizer (P.subgroup : Set G) := by
  refine ⟨fun h => ⟨h.le, h.le_normalizer⟩, fun ⟨h, hN⟩ => ?_⟩
  obtain ⟨P₁, ⟨hP₁, h₁⟩, -⟩ := P'.existsUnique_normalLE (subgroup_mono h) hN
  obtain rfl := (P'.existsUnique_le (subgroup_mono h)).unique ⟨rfl, h⟩ ⟨hP₁, h₁.le⟩
  exact h₁

/-- Two Brauer pairs contained in a common pair are nested as soon as their first components
are. -/
theorem le_of_le_of_subgroup_le {P₁ P₂ P' : BrauerPair R G p} (h₁ : P₁ ≤ P') (h₂ : P₂ ≤ P')
    (h : P₁.subgroup ≤ P₂.subgroup) : P₁ ≤ P₂ := by
  obtain ⟨P, ⟨hP, hle⟩, -⟩ := P₂.existsUnique_le h
  exact (P'.existsUnique_le (subgroup_mono h₁)).unique ⟨rfl, h₁⟩ ⟨hP, hle.trans h₂⟩ ▸ hle

/-! ### The Brauer pairs of a block -/

section Block

variable {b : Subalgebra.center R (MonoidAlgebra R G)} {P : BrauerPair R G p}

/-- **The inclusion criterion for `B`-Brauer pairs**: `(1, e_B) ≤ (Q, f)` exactly when
`Br_Q(e_B) f = f`. -/
theorem ofBlock_le_iff (hb : IsBlockIdempotent b) :
    ofBlock p hb ≤ P ↔ brauerProjection P.subgroup (b : MonoidAlgebra R G) * P.block = P.block := by
  obtain ⟨P₀, ⟨hP₀, hle⟩, huniq⟩ := P.existsUnique_le (bot_le : ⊥ ≤ P.subgroup)
  obtain ⟨b', hb', rfl⟩ := exists_eq_ofBlock hP₀
  rw [brauerProjection_mul_block_iff_of_le hle b.property hb.isIdempotentElem_val,
    mul_block_eq_iff, idempotent_ofBlock]
  -- The first component of `ofBlock` is `⊥` by definition.
  have hBr : mapDomainRingHom R (Subgroup.centralizer ((ofBlock p hb').subgroup : Set G)).subtype
      (brauerProjection (ofBlock p hb').subgroup (b : MonoidAlgebra R G)) = b :=
    mapDomainRingHom_brauerProjection_bot _
  rw [hBr]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain rfl := (ofBlock_inj.1 (huniq _ ⟨subgroup_ofBlock hb, h⟩))
    exact hb.isIdempotentElem_val.eq
  · have h' : b * b' = b' := Subtype.ext h
    obtain rfl := hb.eq_of_commute_of_mul_ne_zero hb' (Commute.all _ _)
      (h'.trans_ne hb'.ne_zero)
    exact hle

/-- **The inclusion criterion for `B`-Brauer pairs**: `(1, e_B) ≤ (Q, f)` exactly when
`Br_Q(e_B) f ≠ 0`. -/
theorem ofBlock_le_iff_ne_zero (hb : IsBlockIdempotent b) :
    ofBlock p hb ≤ P ↔ brauerProjection P.subgroup (b : MonoidAlgebra R G) * P.block ≠ 0 := by
  rw [ofBlock_le_iff]
  refine ⟨fun h h0 => P.isBlockIdempotent.ne_zero (Subtype.ext (h.symm.trans h0)), fun h =>
    (P.brauerProjection_mul_block_eq_zero_or_eq (center_le_conjInvariants _ b.property)
      (center_le_conjInvariants _ b.property) hb.isIdempotentElem_val).resolve_left h⟩

variable (P) in
/-- **Every Brauer pair belongs to exactly one block** of `R[G]`. -/
theorem existsUnique_ofBlock_le :
    ∃! b : Subalgebra.center R (MonoidAlgebra R G),
      ∃ hb : IsBlockIdempotent b, ofBlock p hb ≤ P := by
  obtain ⟨P₀, ⟨hP₀, hle⟩, huniq⟩ := P.existsUnique_le (bot_le : ⊥ ≤ P.subgroup)
  obtain ⟨b, hb, rfl⟩ := exists_eq_ofBlock hP₀
  exact ⟨b, ⟨hb, hle⟩, fun b' ⟨hb', h⟩ => ofBlock_inj.1 (huniq _ ⟨subgroup_ofBlock hb', h⟩)⟩

/-- **The first components of the `B`-Brauer pairs** are the `p`-subgroups `Q` with
`Br_Q(e_B) ≠ 0`. -/
theorem exists_ofBlock_le_iff (hb : IsBlockIdempotent b) {Q : Subgroup G} :
    (∃ P : BrauerPair R G p, P.subgroup = Q ∧ ofBlock p hb ≤ P) ↔
      IsPGroup p Q ∧ brauerProjection Q (b : MonoidAlgebra R G) ≠ 0 := by
  refine ⟨?_, fun ⟨hQ, h⟩ => ?_⟩
  · rintro ⟨P, rfl, h⟩
    exact ⟨P.isPGroup, fun h0 => (ofBlock_le_iff_ne_zero hb).1 h (by rw [h0, zero_mul])⟩
  · obtain ⟨P, hP, hne⟩ := exists_brauerProjection_mul_block_ne_zero hQ h
    exact ⟨P, hP, (ofBlock_le_iff_ne_zero hb).2 hne⟩

end Block

end Artinian

end BrauerPair

end TauCeti
