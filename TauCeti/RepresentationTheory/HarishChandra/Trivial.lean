/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.FixedPointCount
public import TauCeti.RepresentationTheory.HarishChandra.Basic

/-!
# Harish-Chandra induction of the trivial representation

Let `P` be a subgroup of a group `G` and `π : P →* L` a homomorphism. The motivating case is a
finite reductive group: there `G`, `P` and `L` are the groups of `F`-fixed points of a connected
reductive group with a Frobenius endomorphism `F`, of an `F`-stable parabolic subgroup of it, and
of an `F`-stable Levi complement of that parabolic subgroup, so that `P = L ⋉ U`, and `π` is the
projection of `P` onto its Levi factor `L`. The inflation along `π` of the trivial representation
of `L` is the trivial representation of `P`, so Harish-Chandra induction `R^G_{L⊂P}` sends the
trivial representation of `L` to the permutation representation of `G` on the left cosets `G ⧸ P`,
whatever `L` and `π` are. This file proves that identification and uses it to compare two
subgroups `P` and `Q` of `G`.

The trivial representation is taken on any `k`-module `V` with a chosen linear equivalence
`e : V ≃ₗ[k] k`. The functor `Rep.harishChandraInd` is defined on representations in a universe
containing those of `k` and `G`, in which `k` itself need not lie, so the statements must
allow a copy of `k` such as `ULift k`; when `k` and `G` lie in one universe, `V = k` and
`e = LinearEquiv.refl k k` are available. For the same reason the identification is an
equivalence of representations and not an isomorphism in `Rep k G`: in general the induced
representation and the permutation representation lie in different universes.

An isomorphism between the Harish-Chandra inductions of the trivial representation from two
subgroups `P` and `Q` is an equivalence between the permutation representations on `G ⧸ P` and on
`G ⧸ Q`. A natural isomorphism between the two Harish-Chandra induction functors, for
homomorphisms from `P` and from `Q` to a common target group `L`, gives one by evaluation at the
trivial representation of `L`. Such a natural isomorphism is what the theorem of Howlett–Lehrer
and Dipper–Du provides in the motivating case, when `P` and `Q` are the groups of `F`-fixed points
of two `F`-stable parabolic subgroups with a common `F`-stable Levi complement, `L` is the group
of `F`-fixed points of that complement, and the defining characteristic is invertible in `k`; that
theorem is not proved here. Over a field of characteristic zero and for finite `G`, the
permutation representations on `G ⧸ P` and on `G ⧸ Q` are equivalent exactly when `P` and `Q` are
almost conjugate: they meet every conjugacy class of `G` in the same number of elements
(Gassmann's condition). So almost-conjugacy, which does not force conjugacy, is exactly the
condition for the Harish-Chandra inductions of the trivial representation from `P` and from `Q` to
be isomorphic, and it follows from a natural isomorphism between the two functors.

## Main definitions

* `TauCeti.harishChandraIndTrivialEquiv k P π e`: the equivalence of representations between
  `R^G_{L⊂P}` of the trivial representation and the permutation representation on `G ⧸ P`.
* `TauCeti.ofMulActionQuotientEquivOfHarishChandraIndTrivialIso k P π e Q π' e' i`: the
  equivalence between the permutation representations on `G ⧸ P` and `G ⧸ Q` given by an
  isomorphism `i` between the Harish-Chandra inductions of the trivial representation from `P`
  and from `Q`, over any commutative ring `k`. It sends identity, composite and inverse
  isomorphisms to identity, composite and inverse equivalences.
* `TauCeti.ofMulActionQuotientEquivOfHarishChandraIndIso k P π Q π' i`: the same equivalence for
  a natural isomorphism `i` between the two Harish-Chandra induction functors, evaluated at the
  trivial representation.

## Main statements

* `Subgroup.almostConjugate_iff_nonempty_iso_harishChandraInd_trivial`: over a field of
  characteristic zero, two subgroups of a finite group are almost conjugate exactly when the
  Harish-Chandra inductions of the trivial representation from them are isomorphic.
* `Subgroup.almostConjugate_of_harishChandraInd_iso`: two subgroups of a finite group whose
  Harish-Chandra induction functors are naturally isomorphic over a field of characteristic zero
  are almost conjugate.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), §9 and Theorem 10.1.
* R. B. Howlett and G. I. Lehrer, *On Harish-Chandra induction and restriction for modules of
  Levi subgroups*, J. Algebra **165** (1994), 172–183.
* R. Dipper and J. Du, *Harish-Chandra vertices*, J. reine angew. Math. **437** (1993), 101–130.
* F. Gassmann, *Bemerkungen zur vorstehenden Arbeit von Hurwitz*, Math. Z. **25** (1926), 665–675.
-/

public section

open CategoryTheory

universe w u v v' v'' v'''

namespace TauCeti

section CommRing

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (P : Subgroup G)
  {L : Type v'} [Group L] (π : P →* L)

section Equiv

variable {V : Type (max w u v)} [AddCommGroup V] [Module k V] (e : V ≃ₗ[k] k)

/-- **Harish-Chandra induction of the trivial representation is a permutation representation.**
For a subgroup `P` of `G` and a homomorphism `π : P →* L`, the Harish-Chandra induction of the
trivial representation of `L` on a module `V` with `e : V ≃ₗ[k] k` is equivalent to the
permutation representation of `G` on the left cosets `G ⧸ P`: the inflation of the trivial
representation along `π` is the trivial representation of `P`, whose induction to `G` is the
permutation representation by `TauCeti.indTrivialEquiv`. -/
noncomputable def harishChandraIndTrivialEquiv :
    ((Rep.harishChandraInd.{w} k P π).obj (Rep.trivial k L V)).ρ.Equiv
      (Representation.ofMulAction k G (G ⧸ P)) :=
  ((Representation.Equiv.trivialCongr P e).ind P.subtype).trans (indTrivialEquiv k P)

-- Pre-order simplification evaluates the map before `simp` unfolds `Representation.IndV.mk`.
/-- The generator computation rule for `TauCeti.harishChandraIndTrivialEquiv`: it sends
`⟦single g 1 ⊗ₜ x⟧` to `single ⟦g⁻¹⟧ (e x)`. -/
@[simp↓]
theorem harishChandraIndTrivialEquiv_apply_mk (g : G) (x : V) :
    harishChandraIndTrivialEquiv.{w} k P π e
        (Representation.IndV.mk P.subtype (Rep.res π (Rep.trivial k L V)).ρ g x) =
      MonoidAlgebra.single (QuotientGroup.mk g⁻¹ : G ⧸ P) (e x) :=
  -- The first step reads the generator in the induction of the trivial representation of `P`,
  -- which the inflation along `π` of the trivial representation of `L` is by definition.
  calc harishChandraIndTrivialEquiv.{w} k P π e
        (Representation.IndV.mk P.subtype (Rep.res π (Rep.trivial k L V)).ρ g x)
    _ = indTrivialEquiv k P ((Representation.Equiv.trivialCongr P e).ind P.subtype
          (Representation.IndV.mk P.subtype (Representation.trivial k P V) g x)) := by
      unfold harishChandraIndTrivialEquiv
      exact Representation.Equiv.trans_apply
        ((Representation.Equiv.trivialCongr P e).ind P.subtype) (indTrivialEquiv k P) _
    _ = MonoidAlgebra.single (QuotientGroup.mk g⁻¹ : G ⧸ P) (e x) := by
      rw [Representation.Equiv.ind_mk, Representation.Equiv.trivialCongr_apply,
        indTrivialEquiv_apply_mk]

/-- The computation rule for the inverse of `TauCeti.harishChandraIndTrivialEquiv` on scalar
multiples of the standard basis vectors of `k[G ⧸ P]`: it sends `single ⟦g⟧ r` to
`⟦single g⁻¹ 1 ⊗ₜ e⁻¹ r⟧`. -/
@[simp]
theorem harishChandraIndTrivialEquiv_symm_apply_single (g : G) (r : k) :
    (harishChandraIndTrivialEquiv.{w} k P π e).symm
        (MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ P) r) =
      Representation.IndV.mk P.subtype (Rep.res π (Rep.trivial k L V)).ρ g⁻¹ (e.symm r) := by
  have h := harishChandraIndTrivialEquiv_apply_mk.{w} k P π e g⁻¹ (e.symm r)
  rw [inv_inv, LinearEquiv.apply_symm_apply] at h
  rw [← h]
  exact (harishChandraIndTrivialEquiv.{w} k P π e).symm_apply_apply _

end Equiv

section Comparison

variable {V : Type (max w u v)} [AddCommGroup V] [Module k V] (e : V ≃ₗ[k] k)
  (Q : Subgroup G) {L' : Type v''} [Group L'] (π' : Q →* L')
  {V' : Type (max w u v)} [AddCommGroup V'] [Module k V'] (e' : V' ≃ₗ[k] k)

/-- **The comparison of permutation representations given by an isomorphism of induced trivial
representations.** For subgroups `P` and `Q` of `G` with homomorphisms `π : P →* L` and
`π' : Q →* L'`, an isomorphism between the Harish-Chandra inductions of the trivial
representations of `L` on `V` and of `L'` on `V'`, with `e : V ≃ₗ[k] k` and `e' : V' ≃ₗ[k] k`, is
an equivalence between the permutation representations of `G` on `G ⧸ P` and on `G ⧸ Q`. -/
noncomputable def ofMulActionQuotientEquivOfHarishChandraIndTrivialIso
    (i : (Rep.harishChandraInd.{w} k P π).obj (Rep.trivial k L V) ≅
      (Rep.harishChandraInd.{w} k Q π').obj (Rep.trivial k L' V')) :
    (Representation.ofMulAction k G (G ⧸ P)).Equiv (Representation.ofMulAction k G (G ⧸ Q)) :=
  ((harishChandraIndTrivialEquiv.{w} k P π e).symm.trans (Representation.equivOfIso i)).trans
    (harishChandraIndTrivialEquiv.{w} k Q π' e')

/-- The comparison `TauCeti.ofMulActionQuotientEquivOfHarishChandraIndTrivialIso` on scalar
multiples of the standard basis vectors of `k[G ⧸ P]`: `single ⟦g⟧ r` goes to the image of
`⟦single g⁻¹ 1 ⊗ₜ e⁻¹ r⟧` under the given isomorphism, read in `k[G ⧸ Q]` by
`TauCeti.harishChandraIndTrivialEquiv`. -/
@[simp]
theorem ofMulActionQuotientEquivOfHarishChandraIndTrivialIso_apply_single
    (i : (Rep.harishChandraInd.{w} k P π).obj (Rep.trivial k L V) ≅
      (Rep.harishChandraInd.{w} k Q π').obj (Rep.trivial k L' V')) (g : G) (r : k) :
    ofMulActionQuotientEquivOfHarishChandraIndTrivialIso.{w} k P π e Q π' e' i
        (MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ P) r) =
      harishChandraIndTrivialEquiv.{w} k Q π' e'
        (i.hom.hom (Representation.IndV.mk P.subtype (Rep.res π (Rep.trivial k L V)).ρ g⁻¹
          (e.symm r))) := by
  rw [ofMulActionQuotientEquivOfHarishChandraIndTrivialIso, Representation.Equiv.trans_apply,
    Representation.Equiv.trans_apply, harishChandraIndTrivialEquiv_symm_apply_single]
  exact congrArg _ (Representation.equivOfIso_toFun i _)

/-- The comparison given by the identity isomorphism is the identity equivalence. -/
@[simp]
theorem ofMulActionQuotientEquivOfHarishChandraIndTrivialIso_refl :
    ofMulActionQuotientEquivOfHarishChandraIndTrivialIso.{w} k P π e P π e (Iso.refl _) =
      Representation.Equiv.refl _ := by
  ext x : 2
  simp [ofMulActionQuotientEquivOfHarishChandraIndTrivialIso]

/-- The comparison given by a composite isomorphism is the composite of the comparisons,
whatever identification `e'` is used for the intermediate trivial representation. It is not a
`simp` lemma, since its left-hand side does not determine `e'`. -/
theorem ofMulActionQuotientEquivOfHarishChandraIndTrivialIso_trans
    (R : Subgroup G) {L'' : Type v'''} [Group L''] (π'' : R →* L'')
    {V'' : Type (max w u v)} [AddCommGroup V''] [Module k V''] (e'' : V'' ≃ₗ[k] k)
    (i : (Rep.harishChandraInd.{w} k P π).obj (Rep.trivial k L V) ≅
      (Rep.harishChandraInd.{w} k Q π').obj (Rep.trivial k L' V'))
    (j : (Rep.harishChandraInd.{w} k Q π').obj (Rep.trivial k L' V') ≅
      (Rep.harishChandraInd.{w} k R π'').obj (Rep.trivial k L'' V'')) :
    ofMulActionQuotientEquivOfHarishChandraIndTrivialIso.{w} k P π e R π'' e'' (i ≪≫ j) =
      (ofMulActionQuotientEquivOfHarishChandraIndTrivialIso.{w} k P π e Q π' e' i).trans
        (ofMulActionQuotientEquivOfHarishChandraIndTrivialIso.{w} k Q π' e' R π'' e'' j) := by
  ext x : 2
  simp [ofMulActionQuotientEquivOfHarishChandraIndTrivialIso]

/-- The comparison given by the inverse isomorphism is the inverse of the comparison. -/
@[simp]
theorem ofMulActionQuotientEquivOfHarishChandraIndTrivialIso_symm
    (i : (Rep.harishChandraInd.{w} k P π).obj (Rep.trivial k L V) ≅
      (Rep.harishChandraInd.{w} k Q π').obj (Rep.trivial k L' V')) :
    ofMulActionQuotientEquivOfHarishChandraIndTrivialIso.{w} k Q π' e' P π e i.symm =
      (ofMulActionQuotientEquivOfHarishChandraIndTrivialIso.{w} k P π e Q π' e' i).symm := by
  ext x : 2
  apply EquivLike.injective
    (ofMulActionQuotientEquivOfHarishChandraIndTrivialIso.{w} k P π e Q π' e' i)
  rw [Representation.Equiv.apply_symm_apply, ← Representation.Equiv.trans_apply,
    ← ofMulActionQuotientEquivOfHarishChandraIndTrivialIso_trans, Iso.symm_self_id,
    ofMulActionQuotientEquivOfHarishChandraIndTrivialIso_refl, Representation.Equiv.refl_apply]

end Comparison

section NatIso

variable (Q : Subgroup G) (π' : Q →* L)

/-- **The comparison of permutation representations given by Harish-Chandra induction.** For
subgroups `P` and `Q` of `G` with homomorphisms `π : P →* L` and `π' : Q →* L` to a common
target group `L`, a natural isomorphism between the two Harish-Chandra induction functors,
evaluated at the trivial representation of `L`, is an equivalence between the permutation
representations of `G` on `G ⧸ P` and on `G ⧸ Q`. -/
noncomputable def ofMulActionQuotientEquivOfHarishChandraIndIso
    (i : Rep.harishChandraInd.{w} k P π ≅ Rep.harishChandraInd.{w} k Q π') :
    (Representation.ofMulAction k G (G ⧸ P)).Equiv (Representation.ofMulAction k G (G ⧸ Q)) :=
  ofMulActionQuotientEquivOfHarishChandraIndTrivialIso.{w} k P π ULift.moduleEquiv Q π'
    ULift.moduleEquiv (i.app (Rep.trivial k L (ULift.{max w v} k)))

/-- The comparison `TauCeti.ofMulActionQuotientEquivOfHarishChandraIndIso` on scalar multiples of
the standard basis vectors of `k[G ⧸ P]`: `single ⟦g⟧ r` goes to the image of
`⟦single g⁻¹ 1 ⊗ₜ ULift.up r⟧` under the given natural isomorphism, read in `k[G ⧸ Q]` by
`TauCeti.harishChandraIndTrivialEquiv`. -/
@[simp]
theorem ofMulActionQuotientEquivOfHarishChandraIndIso_apply_single
    (i : Rep.harishChandraInd.{w} k P π ≅ Rep.harishChandraInd.{w} k Q π') (g : G) (r : k) :
    ofMulActionQuotientEquivOfHarishChandraIndIso.{w} k P π Q π' i
        (MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ P) r) =
      harishChandraIndTrivialEquiv.{w} k Q π' ULift.moduleEquiv
        ((i.hom.app (Rep.trivial k L (ULift.{max w v} k))).hom
          (Representation.IndV.mk P.subtype (Rep.res π (Rep.trivial k L (ULift.{max w v} k))).ρ
            g⁻¹ (ULift.up r))) := by
  rw [ofMulActionQuotientEquivOfHarishChandraIndIso,
    ofMulActionQuotientEquivOfHarishChandraIndTrivialIso_apply_single,
    ULift.moduleEquiv_symm_apply, Iso.app_hom]

/-- The comparison given by the identity natural isomorphism is the identity equivalence. -/
@[simp]
theorem ofMulActionQuotientEquivOfHarishChandraIndIso_refl :
    ofMulActionQuotientEquivOfHarishChandraIndIso.{w} k P π P π (Iso.refl _) =
      Representation.Equiv.refl _ :=
  ofMulActionQuotientEquivOfHarishChandraIndTrivialIso_refl k P π ULift.moduleEquiv

/-- The comparison given by a composite natural isomorphism is the composite of the
comparisons. -/
@[simp]
theorem ofMulActionQuotientEquivOfHarishChandraIndIso_trans (R : Subgroup G) (π'' : R →* L)
    (i : Rep.harishChandraInd.{w} k P π ≅ Rep.harishChandraInd.{w} k Q π')
    (j : Rep.harishChandraInd.{w} k Q π' ≅ Rep.harishChandraInd.{w} k R π'') :
    ofMulActionQuotientEquivOfHarishChandraIndIso.{w} k P π R π'' (i ≪≫ j) =
      (ofMulActionQuotientEquivOfHarishChandraIndIso.{w} k P π Q π' i).trans
        (ofMulActionQuotientEquivOfHarishChandraIndIso.{w} k Q π' R π'' j) := by
  unfold ofMulActionQuotientEquivOfHarishChandraIndIso
  rw [NatIso.trans_app]
  exact ofMulActionQuotientEquivOfHarishChandraIndTrivialIso_trans k P π ULift.moduleEquiv Q π'
    ULift.moduleEquiv R π'' ULift.moduleEquiv (i.app _) (j.app _)

/-- The comparison given by the inverse natural isomorphism is the inverse of the comparison. -/
@[simp]
theorem ofMulActionQuotientEquivOfHarishChandraIndIso_symm
    (i : Rep.harishChandraInd.{w} k P π ≅ Rep.harishChandraInd.{w} k Q π') :
    ofMulActionQuotientEquivOfHarishChandraIndIso.{w} k Q π' P π i.symm =
      (ofMulActionQuotientEquivOfHarishChandraIndIso.{w} k P π Q π' i).symm :=
  ofMulActionQuotientEquivOfHarishChandraIndTrivialIso_symm k P π ULift.moduleEquiv Q π'
    ULift.moduleEquiv (i.app _)

end NatIso

end CommRing

end TauCeti

namespace Subgroup

variable {k : Type u} [Field k] [CharZero k] {G : Type v} [Group G] [Finite G]
  (P : Subgroup G) {L : Type v'} [Group L] (π : P →* L) (Q : Subgroup G)

/-- **Harish-Chandra induction of the trivial representation detects almost-conjugacy.** Two
subgroups `P` and `Q` of a finite group `G` are almost conjugate, meeting every conjugacy class
of `G` in the same number of elements, exactly when the Harish-Chandra inductions of the trivial
representation from `P` and from `Q` are isomorphic representations of `G` over a field of
characteristic zero. The homomorphisms `π : P →* L` and `π' : Q →* L'` play no role. -/
theorem almostConjugate_iff_nonempty_iso_harishChandraInd_trivial {L' : Type v''} [Group L']
    (π' : Q →* L') {V V' : Type (max w u v)} [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V'] (e : V ≃ₗ[k] k) (e' : V' ≃ₗ[k] k) :
    P.AlmostConjugate Q ↔
      Nonempty ((Rep.harishChandraInd.{w} k P π).obj (Rep.trivial k L V) ≅
        (Rep.harishChandraInd.{w} k Q π').obj (Rep.trivial k L' V')) := by
  rw [TauCeti.almostConjugate_iff_nonempty_equiv_ofMulAction k P Q]
  -- `Rep.mkIso` turns an equivalence of the underlying representations into an isomorphism of
  -- the objects `(Rep.harishChandraInd k _ _).obj _`, which are `Rep.of` of their
  -- representations by `Rep.harishChandraInd_obj`.
  exact ⟨fun ⟨φ⟩ ↦ ⟨Rep.mkIso (((TauCeti.harishChandraIndTrivialEquiv k P π e).trans φ).trans
      (TauCeti.harishChandraIndTrivialEquiv k Q π' e').symm)⟩,
    fun ⟨i⟩ ↦ ⟨TauCeti.ofMulActionQuotientEquivOfHarishChandraIndTrivialIso k P π e Q π' e' i⟩⟩

/-- **Subgroups with isomorphic Harish-Chandra induction are almost conjugate.** Let `P` and `Q`
be subgroups of a finite group `G` with homomorphisms `π : P →* L` and `π' : Q →* L` to a common
target group `L`. If the two Harish-Chandra induction functors are naturally isomorphic over a
field of characteristic zero, then `P` and `Q` meet every conjugacy class of `G` in the same
number of elements. -/
theorem almostConjugate_of_harishChandraInd_iso (π' : Q →* L)
    (i : Rep.harishChandraInd.{w} k P π ≅ Rep.harishChandraInd.{w} k Q π') :
    P.AlmostConjugate Q :=
  (TauCeti.almostConjugate_iff_nonempty_equiv_ofMulAction k P Q).2
    ⟨TauCeti.ofMulActionQuotientEquivOfHarishChandraIndIso k P π Q π' i⟩

end Subgroup
