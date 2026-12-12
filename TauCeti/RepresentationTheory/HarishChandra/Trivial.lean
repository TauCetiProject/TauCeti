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

Let `P` be a subgroup of a group `G` and `π : P →* L` a homomorphism, as for a parabolic
subgroup `P = L ⋉ U` of a finite reductive group and the projection onto its Levi factor. The
inflation along `π` of the trivial representation of `L` is the trivial representation of `P`,
so Harish-Chandra induction `R^G_{L⊂P}` sends the trivial representation of `L` to the
permutation representation of `G` on the left cosets `G ⧸ P`, whatever `L` and `π` are. This
file proves that identification and uses it to compare two subgroups `P` and `Q` of `G`.

The trivial representation is taken on any `k`-module `V` with a chosen linear equivalence
`e : V ≃ₗ[k] k`. The functor `Rep.harishChandraInd` is defined on representations in a universe
containing those of `k` and `G`, in which `k` itself need not lie, so the statements must
allow a copy of `k` such as `ULift k`; when `k` and `G` lie in one universe, `V = k` and
`e = LinearEquiv.refl k k` are available. For the same reason the identification is an
equivalence of representations and not an isomorphism in `Rep k G`: in general the induced
representation and the permutation representation lie in different universes.

A natural isomorphism between the Harish-Chandra induction functors from two subgroups `P` and
`Q`, evaluated at the trivial representation, is an equivalence between the permutation
representations on `G ⧸ P` and on `G ⧸ Q`. Such a natural isomorphism is what the theorem of
Howlett–Lehrer and Dipper–Du provides for two parabolic subgroups of a finite reductive group
with a common Levi complement, when the defining characteristic is invertible in `k`; that
theorem is not proved here. Over a field of characteristic zero and for finite `G`, the
permutation representations on `G ⧸ P` and on `G ⧸ Q` are equivalent exactly when `P` and `Q`
are almost conjugate: they meet every conjugacy class of `G` in the same number of elements
(Gassmann's condition). So almost-conjugacy, which does not force conjugacy, is exactly the
condition for the Harish-Chandra inductions of the trivial representation from `P` and from `Q`
to be isomorphic, and it follows from a natural isomorphism between the two functors.

## Main definitions

* `Rep.harishChandraIndTrivialEquiv k P π e`: the equivalence of representations between
  `R^G_{L⊂P}` of the trivial representation and the permutation representation on `G ⧸ P`.
* `Rep.ofMulActionQuotientEquivOfHarishChandraIndIso k P π Q π' i`: the equivalence between the
  permutation representations on `G ⧸ P` and `G ⧸ Q` given by a natural isomorphism `i` between
  the two Harish-Chandra induction functors.

## Main statements

* `Rep.almostConjugate_iff_nonempty_iso_harishChandraInd_trivial`: over a field of
  characteristic zero, two subgroups of a finite group are almost conjugate exactly when the
  Harish-Chandra inductions of the trivial representation from them are isomorphic.
* `Rep.almostConjugate_of_harishChandraInd_iso`: subgroups with naturally isomorphic
  Harish-Chandra induction functors are almost conjugate.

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

universe w u v v' v''

namespace Rep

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
    ((harishChandraInd.{w} k P π).obj (trivial k L V)).ρ.Equiv
      (Representation.ofMulAction k G (G ⧸ P)) :=
  (Representation.Equiv.ind P.subtype
      (Representation.Equiv.mk (ρ := (Representation.trivial k L V).comp π)
        (σ := Representation.trivial k P k) e fun p ↦ LinearMap.ext fun x ↦ by simp)).trans
    (TauCeti.indTrivialEquiv k P)

-- Pre-order simplification evaluates the map before `simp` unfolds `Representation.IndV.mk`.
/-- The generator computation rule for `Rep.harishChandraIndTrivialEquiv`: it sends
`⟦single g 1 ⊗ₜ x⟧` to `single ⟦g⁻¹⟧ (e x)`. -/
@[simp↓]
theorem harishChandraIndTrivialEquiv_apply_mk (g : G) (x : V) :
    harishChandraIndTrivialEquiv.{w} k P π e
        (Representation.IndV.mk P.subtype (res π (trivial k L V)).ρ g x) =
      MonoidAlgebra.single (QuotientGroup.mk g⁻¹ : G ⧸ P) (e x) :=
  -- The first map of the composite sends the generator to `⟦single g 1 ⊗ₜ e x⟧`.
  (congrArg (TauCeti.indTrivialEquiv k P) (Representation.Equiv.ind_mk P.subtype _ g x)).trans
    (TauCeti.indTrivialEquiv_apply_mk k P g (e x))

/-- The computation rule for the inverse of `Rep.harishChandraIndTrivialEquiv` on the standard
basis of `k[G ⧸ P]`: it sends `single ⟦g⟧ r` to `⟦single g⁻¹ 1 ⊗ₜ e⁻¹ r⟧`. -/
@[simp]
theorem harishChandraIndTrivialEquiv_symm_apply_single (g : G) (r : k) :
    (harishChandraIndTrivialEquiv.{w} k P π e).symm
        (MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ P) r) =
      Representation.IndV.mk P.subtype (res π (trivial k L V)).ρ g⁻¹ (e.symm r) := by
  have h := harishChandraIndTrivialEquiv_apply_mk.{w} k P π e g⁻¹ (e.symm r)
  rw [inv_inv, LinearEquiv.apply_symm_apply] at h
  exact (harishChandraIndTrivialEquiv.{w} k P π e).toLinearEquiv.symm_apply_eq.mpr h.symm

end Equiv

section Comparison

variable (Q : Subgroup G) (π' : Q →* L)

/-- **The comparison of permutation representations given by Harish-Chandra induction.** A
natural isomorphism between the Harish-Chandra induction functors from two subgroups `P` and `Q`
of `G` with the same quotient `L`, evaluated at the trivial representation of `L`, is an
equivalence between the permutation representations of `G` on `G ⧸ P` and on `G ⧸ Q`. -/
noncomputable def ofMulActionQuotientEquivOfHarishChandraIndIso
    (i : harishChandraInd.{w} k P π ≅ harishChandraInd.{w} k Q π') :
    (Representation.ofMulAction k G (G ⧸ P)).Equiv (Representation.ofMulAction k G (G ⧸ Q)) :=
  ((harishChandraIndTrivialEquiv.{w} k P π ULift.moduleEquiv).symm.trans
      (Representation.equivOfIso (i.app (trivial k L (ULift.{max w v} k))))).trans
    (harishChandraIndTrivialEquiv.{w} k Q π' ULift.moduleEquiv)

/-- The comparison `Rep.ofMulActionQuotientEquivOfHarishChandraIndIso` on the standard basis of
`k[G ⧸ P]`: the basis vector `single ⟦g⟧ r` goes to the image of `⟦single g⁻¹ 1 ⊗ₜ r⟧` under the
given natural isomorphism, read in `k[G ⧸ Q]` by `Rep.harishChandraIndTrivialEquiv`. -/
theorem ofMulActionQuotientEquivOfHarishChandraIndIso_apply_single
    (i : harishChandraInd.{w} k P π ≅ harishChandraInd.{w} k Q π') (g : G) (r : k) :
    ofMulActionQuotientEquivOfHarishChandraIndIso.{w} k P π Q π' i
        (MonoidAlgebra.single (QuotientGroup.mk g : G ⧸ P) r) =
      harishChandraIndTrivialEquiv.{w} k Q π' ULift.moduleEquiv
        ((i.hom.app (trivial k L (ULift.{max w v} k))).hom
          (Representation.IndV.mk P.subtype (res π (trivial k L (ULift.{max w v} k))).ρ g⁻¹
            (ULift.up r))) := by
  rw [ofMulActionQuotientEquivOfHarishChandraIndIso, Representation.Equiv.trans_apply,
    Representation.Equiv.trans_apply, harishChandraIndTrivialEquiv_symm_apply_single,
    ULift.moduleEquiv_symm_apply]
  -- `Representation.equivOfIso j` applies as `j.hom.hom` by definition, and `(i.app X).hom` is
  -- `i.hom.app X` by definition.
  rfl

end Comparison

end CommRing

section AlmostConjugate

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
      Nonempty ((harishChandraInd.{w} k P π).obj (trivial k L V) ≅
        (harishChandraInd.{w} k Q π').obj (trivial k L' V')) := by
  rw [TauCeti.almostConjugate_iff_nonempty_equiv_ofMulAction k P Q]
  -- `Rep.mkIso` and `Representation.equivOfIso` pass between equivalences of the underlying
  -- representations and isomorphisms of the objects `(harishChandraInd k _ _).obj _`, which
  -- are `Rep.of` of their representations by `Rep.harishChandraInd_obj`.
  exact ⟨fun ⟨φ⟩ ↦ ⟨mkIso (((harishChandraIndTrivialEquiv k P π e).trans φ).trans
      (harishChandraIndTrivialEquiv k Q π' e').symm)⟩,
    fun ⟨i⟩ ↦ ⟨((harishChandraIndTrivialEquiv k P π e).symm.trans
      (Representation.equivOfIso i)).trans (harishChandraIndTrivialEquiv k Q π' e')⟩⟩

/-- **Subgroups with isomorphic Harish-Chandra induction are almost conjugate.** If the
Harish-Chandra induction functors from two subgroups `P` and `Q` of a finite group `G` with the
same quotient `L` are naturally isomorphic over a field of characteristic zero, then `P` and `Q`
meet every conjugacy class of `G` in the same number of elements. -/
theorem almostConjugate_of_harishChandraInd_iso (π' : Q →* L)
    (i : harishChandraInd.{w} k P π ≅ harishChandraInd.{w} k Q π') : P.AlmostConjugate Q :=
  (TauCeti.almostConjugate_iff_nonempty_equiv_ofMulAction k P Q).2
    ⟨ofMulActionQuotientEquivOfHarishChandraIndIso k P π Q π' i⟩

end AlmostConjugate

end Rep
