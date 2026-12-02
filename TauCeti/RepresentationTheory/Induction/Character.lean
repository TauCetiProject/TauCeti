/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.LinearAlgebra.Trace.Pi
public import TauCeti.RepresentationTheory.Induction.ClassFunction
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.FieldTheory.IsAlgClosed.Basic
-- Non-public: Schur's lemma and the scalar character formula are used only inside a proof.
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Characters of induced representations

This file proves the coset-representative formula for the character of a representation induced
from a finite-index subgroup. The formula is valid over any field and has no division by the
subgroup order.

## Main result

* `TauCeti.character_indFDRep` identifies the character of `TauCeti.indFDRep` with the
  character of Mathlib's `Representation.ind`, the two differing only by the small carrier model.
* `TauCeti.character_indFDRep_sum_quotient` expresses an induced character as a sum over left
  cosets.
* `TauCeti.character_indFDRep_eq_zero_of_notMem`: an induced character vanishes outside a normal
  subgroup of finite index.
* `Subgroup.indClassFun_ofFDRep_character` and `Subgroup.indClassFunction_ofFDRep` identify that
  coset sum with `Subgroup.indClassFun`, the induced class function.
* `TauCeti.character_ind` rewrites the coset sum as an average over the whole group when the
  subgroup order is invertible in the coefficient field; it is the specialization of
  `Subgroup.indClassFun_eq_natCard_inv_mul_sum` to a character.
* `TauCeti.character_indFDRep_mulEquiv`: induced characters are natural under a group isomorphism
  carrying one finite-index subgroup onto another; it is the specialization of
  `Subgroup.indClassFun_mulEquiv` to a character.
* `FDRep.center_le_of_character_eq_indClassFun`: over an algebraically closed field of
  characteristic zero, a subgroup from which the character of a simple representation is induced
  contains the centre.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Chapter 7.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v

namespace Rep

variable {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}

private abbrev RightCosets (S : Subgroup G) := Quotient (QuotientGroup.rightRel S)

/-- A character is a class function, so `Function.indTerm` applies to it. -/
private theorem character_mem_classFunction {V : Type u} [AddCommGroup V] [Module k V]
    (ρ : Representation k S V) : ρ.character ∈ ClassFunction k S :=
  ClassFunction.mem_iff.mpr ρ.char_conj

open scoped Classical in
/-- The trace of the induced action, computed on the right-coset model. -/
private theorem trace_ind_eq_sum_rightCosets [S.FiniteIndex] [Fintype (RightCosets S)]
    (A : Rep.{u} k S) [FiniteDimensional k A] (g : G) :
    LinearMap.trace k (Rep.ind S.subtype A) ((Rep.ind S.subtype A).ρ g) =
      ∑ q : RightCosets S,
        if Quotient.mk'' (q.out * g) = q then
          LinearMap.trace k A (A.ρ (rightCosetFactor (S := S) (q.out * g)))
        else 0 := by
  let e := Representation.indVEquivPi A.ρ
  rw [← LinearMap.trace_conj' ((Rep.ind S.subtype A).ρ g) e]
  have hT (x : RightCosets S → A) (q : RightCosets S) :
      e.conj ((Rep.ind S.subtype A).ρ g) x q =
        A.ρ (rightCosetFactor (S := S) (q.out * g))
          (x (Quotient.mk'' (q.out * g))) := by
    have he : Representation.indVEquivPi A.ρ (e.symm x) = x := by
      simpa only [e] using e.apply_symm_apply x
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [Representation.indVEquivPi_ind_apply]
    exact congrArg (A.ρ (rightCosetFactor (S := S) (q.out * g)))
      (congrFun he (Quotient.mk'' (q.out * g)))
  rw [LinearMap.trace_pi]
  apply Finset.sum_congr rfl
  intro q _
  have hblock :
      LinearMap.proj q ∘ₗ e.conj ((Rep.ind S.subtype A).ρ g) ∘ₗ
        LinearMap.single k (fun _ : RightCosets S => A) q =
      if Quotient.mk'' (q.out * g) = q then
        A.ρ (rightCosetFactor (S := S) (q.out * g)) else 0 := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, hT]
    by_cases hq : Quotient.mk'' (q.out * g) = q <;> simp [hq]
  rw [hblock]
  split_ifs <;> simp

open scoped Classical in
/-- The trace computation expressed as the standard character summand, still indexed by right
cosets. -/
private theorem trace_ind_eq_sum_terms [S.FiniteIndex] [Fintype (RightCosets S)]
    (A : Rep.{u} k S) [FiniteDimensional k A] (g : G) :
    LinearMap.trace k (Rep.ind S.subtype A) ((Rep.ind S.subtype A).ρ g) =
      ∑ q : RightCosets S, Function.indTerm A.ρ.character g q.out⁻¹ := by
  rw [trace_ind_eq_sum_rightCosets A g]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : Quotient.mk'' (q.out * g) = q
  · have hmem : q.out * g * q.out⁻¹ ∈ S := by
      have hq' :
          Quotient.mk'' (q.out * g) = (Quotient.mk'' q.out : RightCosets S) :=
        hq.trans (Quotient.out_eq' q).symm
      have hinv : q.out * g⁻¹ * q.out⁻¹ ∈ S := by
        simpa [mul_assoc] using
          (QuotientGroup.rightRel_apply.mp (Quotient.exact' hq'))
      simpa [mul_assoc] using S.inv_mem hinv
    rw [ite_eq_left hq, Function.indTerm_apply, dite_eq_left (by simpa [mul_assoc] using hmem)]
    have hfactor :
        rightCosetFactor (S := S) (q.out * g) =
          ⟨q.out * g * q.out⁻¹, hmem⟩ := by
      apply Subtype.ext
      have hout :
          Quotient.out (Quotient.mk'' (q.out * g) : RightCosets S) = q.out :=
        congrArg Quotient.out hq
      calc
        (rightCosetFactor (S := S) (q.out * g) : G) =
            (rightCosetFactor (S := S) (q.out * g) : G) *
              Quotient.out (Quotient.mk'' (q.out * g) : RightCosets S) * q.out⁻¹ := by
                rw [hout]
                simp
        _ = q.out * g * q.out⁻¹ := by rw [rightCosetFactor_mul_out]
    rw [hfactor]
    simp only [Representation.character, inv_inv]
  · have hmem : q.out * g * q.out⁻¹ ∉ S := by
      intro h
      apply hq
      refine (Quotient.sound' ?_).trans (Quotient.out_eq' q)
      rw [QuotientGroup.rightRel_apply]
      simpa [mul_assoc] using S.inv_mem h
    rw [ite_eq_right hq, Function.indTerm_apply, dite_eq_right (by simpa [mul_assoc] using hmem)]

end Rep

/-- **The character of `TauCeti.indFDRep` is Mathlib's induced character.** Passing to the
finite-dimensional model only replaces the carrier of `Representation.ind` by a small one, which
`TauCeti.indFDRepForgetEquiv` compares with it. -/
theorem character_indFDRep {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    [S.FiniteIndex] (A : FDRep k S) (g : G) :
    (indFDRep (k := k) (G := G) A).character g =
      (Representation.ind S.subtype A.ρ).character g := by
  refine Eq.trans ?_ (congrArg
    (fun τ : Representation k S A => (Representation.ind S.subtype τ).character g)
    (FDRep.forget₂_ρ A))
  exact (FDRep.character_forget₂_obj (indFDRep (k := k) (G := G) A) g).symm.trans
    (congrFun (Representation.char_iso (indFDRepForgetEquiv A)) g)

open scoped Classical in
/-- The induced character at `g` is the sum of the original character over those left coset
representatives `t` for which `t⁻¹ g t` belongs to the subgroup. -/
theorem character_indFDRep_sum_quotient {k : Type u} {G : Type v} [Field k] [Group G]
    {S : Subgroup G} [S.FiniteIndex] (A : FDRep k S) (g : G) :
    (indFDRep (k := k) (G := G) A).character g =
      letI := Fintype.ofFinite (G ⧸ S)
      ∑ t : G ⧸ S,
        if h : (Quotient.out t)⁻¹ * g * Quotient.out t ∈ S then
          A.character ⟨(Quotient.out t)⁻¹ * g * Quotient.out t, h⟩
        else 0 := by
  have hindCharacter :
    (indFDRep (k := k) (G := G) A).character g =
        (Rep.ind S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A)).ρ.character g :=
    (FDRep.character_forget₂_obj (indFDRep (k := k) (G := G) A) g).symm.trans (congrFun
      (Representation.char_iso (indFDRepForgetEquiv A)) g)
  let := Fintype.ofFinite (G ⧸ S)
  let A' : Rep.{u} k S := (forget₂ (FDRep k S) (Rep k S)).obj A
  let : DecidableRel (QuotientGroup.rightRel S) := Classical.decRel _
  let : Fintype (Rep.RightCosets S) := QuotientGroup.fintypeQuotientRightRel
  have hforgetCharacter (s : S) : A'.ρ.character s = A.character s :=
    FDRep.character_forget₂_obj A s
  have hcharacter :
      (indFDRep (k := k) (G := G) A).character g =
        LinearMap.trace k (Rep.ind S.subtype A') ((Rep.ind S.subtype A').ρ g) := by
    rw [hindCharacter, Representation.character]
  rw [hcharacter, Rep.trace_ind_eq_sum_terms A' g]
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel S
  calc
    (∑ q : Rep.RightCosets S, Function.indTerm A'.ρ.character g q.out⁻¹) =
        ∑ t : G ⧸ S, Function.indTerm A'.ρ.character g t.out := by
      apply Fintype.sum_equiv e
      intro q
      refine Function.indTerm_eq_of_mk_eq _ (Rep.character_mem_classFunction A'.ρ) _ _ _ ?_
      have heq : e q = QuotientGroup.mk q.out⁻¹ :=
        QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply q
      exact heq.symm.trans (Quotient.out_eq' (e q)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Function.indTerm_apply]
      by_cases hmem : t.out⁻¹ * g * t.out ∈ S
      · rw [dite_eq_left hmem, dite_eq_left hmem, hforgetCharacter]
      · rw [dite_eq_right hmem, dite_eq_right hmem]

/-- **An induced character vanishes outside a normal subgroup.** For a normal subgroup `S` of
finite index, the character of a representation induced from `S` is supported on `S`, so computing
it only takes describing its values on `S`. -/
@[simp]
theorem character_indFDRep_eq_zero_of_notMem {k : Type u} {G : Type v} [Field k] [Group G]
    {S : Subgroup G} [S.Normal] [S.FiniteIndex] (A : FDRep k S) {g : G} (hg : g ∉ S) :
    (indFDRep (k := k) (G := G) A).character g = 0 := by
  classical
  rw [character_indFDRep_sum_quotient]
  refine Finset.sum_eq_zero fun t _ => dite_eq_right fun hmem => hg ?_
  simpa [mul_assoc] using ‹S.Normal›.conj_mem _ hmem (Quotient.out t)

section ClassFun

variable {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}

/-- The character of an induced representation is the induced class function of its character. -/
@[simp]
theorem _root_.Subgroup.indClassFun_ofFDRep_character (S : Subgroup G) [S.FiniteIndex]
    (A : FDRep k S) :
    Subgroup.indClassFun S A.character = (indFDRep (k := k) (G := G) A).character := by
  funext g
  rw [Subgroup.indClassFun_apply]
  exact (character_indFDRep_sum_quotient A g).symm

/-- Inducing the class function of a finite-dimensional representation gives the class function of
the induced representation. -/
@[simp]
theorem _root_.Subgroup.indClassFunction_ofFDRep (S : Subgroup G) [S.FiniteIndex] (A : FDRep k S) :
    Subgroup.indClassFunction S (ClassFunction.ofFDRep A) =
      ClassFunction.ofFDRep (indFDRep (k := k) (G := G) A) := by
  have hcoe : ((ClassFunction.ofFDRep A : ClassFunction k S) : S → k) = A.character :=
    funext fun s => ClassFunction.ofFDRep_apply A s
  refine Subtype.ext (funext fun g => ?_)
  rw [Subgroup.indClassFunction_apply, hcoe, Subgroup.indClassFun_ofFDRep_character,
    ClassFunction.ofFDRep_apply]

open scoped Classical in
/-- The induced character at `g`, written as an average over the whole group. The subgroup
order must be invertible in the coefficient field; without this hypothesis,
`character_indFDRep_sum_quotient` is the division-free formula to use.

This is the specialization of `Subgroup.indClassFun_eq_natCard_inv_mul_sum` to a character. -/
theorem character_ind [Fintype G] (hS : IsUnit (Nat.card S : k)) (A : FDRep k S) (g : G) :
    (indFDRep (k := k) (G := G) A).character g =
      (Nat.card S : k)⁻¹ * ∑ x : G,
        if h : x⁻¹ * g * x ∈ S then A.character ⟨x⁻¹ * g * x, h⟩ else 0 := by
  rw [← Subgroup.indClassFun_ofFDRep_character S A]
  exact Subgroup.indClassFun_eq_natCard_inv_mul_sum S hS
    (ClassFunction.mem_iff.mpr fun s t => A.char_conj s t) g

/-- **Induced characters are natural under group isomorphisms.** If `φ : G ≃* G'` carries the
finite-index subgroup `S` onto `S'` and the characters of `A` and `A'` agree along `φ`, then so do
the characters of the induced representations. The subgroup `S'` then has finite index too. -/
theorem character_indFDRep_mulEquiv [S.FiniteIndex] {G' : Type*} [Group G'] {S' : Subgroup G'}
    (φ : G ≃* G') (hφ : ∀ g, φ g ∈ S' ↔ g ∈ S) (A : FDRep k S) (A' : FDRep k S')
    (hA : ∀ s : S, A'.character ⟨φ s, (hφ s).2 s.property⟩ = A.character s) (g : G) :
    haveI : S'.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ S'
      (Finite.of_surjective _ (Subgroup.mk_mulEquiv_out_bijective φ hφ).surjective)
    (indFDRep (k := k) (G := G') A').character (φ g) =
      (indFDRep (k := k) (G := G) A).character g := by
  have : S'.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ S'
    (Finite.of_surjective _ (Subgroup.mk_mulEquiv_out_bijective φ hφ).surjective)
  rw [← Subgroup.indClassFun_ofFDRep_character, ← Subgroup.indClassFun_ofFDRep_character,
    Subgroup.indClassFun_mulEquiv S φ hφ A'.char_conj]
  simp only [hA]

end ClassFun

section Center

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- **An irreducible induced character forces its subgroup to contain the centre.** Over an
algebraically closed field of characteristic zero, if the character of a simple representation `W`
is induced from a finite-index subgroup `H`, then `H` contains the centre of `G`: by Schur's lemma
a central element acts on `W` by a nonzero scalar, so the character does not vanish there, whereas
an induced class function vanishes at every central element outside `H`. -/
theorem _root_.FDRep.center_le_of_character_eq_indClassFun [IsAlgClosed k] [CharZero k]
    (W : FDRep k G) [Simple W] {H : Subgroup G} [H.FiniteIndex] {f : H → k}
    (hW : W.character = H.indClassFun f) : Subgroup.center G ≤ H := by
  intro z hz
  have hirr := FDRep.isIrreducible_of_simple W
  let : Nontrivial W := hirr.nontrivial
  obtain ⟨c, hc⟩ := hirr.exists_forall_apply_eq_smul (W.ρ z) fun g v => by
    have hzg : Commute z g := (Subgroup.mem_center_iff.mp hz g).symm
    exact LinearMap.congr_fun (hzg.map W.ρ).eq v
  have hc0 : c ≠ 0 := by
    intro h
    have hz0 : W.ρ z = 0 := LinearMap.ext fun v => by simp [hc v, h]
    exact (Units.ne_zero (Representation.asGroupHom W.ρ z))
      (by rwa [Representation.asGroupHom_apply])
  have hchar : W.character z ≠ 0 := by
    -- `FDRep.character` is by definition the character of the underlying representation.
    have hρ : W.character z = Representation.character W.ρ z := rfl
    rw [hρ, Representation.character_eq_finrank_mul_of_apply_eq_smul W.ρ hc]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := k) (M := W)).ne') hc0
  by_contra h
  apply hchar
  rw [hW, H.indClassFun_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  have ht : t.out⁻¹ * z * t.out = z := by
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp hz t.out, ← mul_assoc, inv_mul_cancel, one_mul]
  exact dite_eq_right (fun hz' => h (ht ▸ hz'))

end Center

end TauCeti
