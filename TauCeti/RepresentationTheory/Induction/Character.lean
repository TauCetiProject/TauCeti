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
import TauCeti.LinearAlgebra.Pi
import TauCeti.RepresentationTheory.FiniteIndex
-- Non-public: Schur's lemma and the scalar character formula are used only inside a proof.
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.Induction.InnerConjugation
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Characters of induced representations

The character of a representation induced from a finite-index subgroup is a sum over fixed
cosets, with no division by the subgroup order. The formula holds for free modules of any rank
over a commutative ring. In infinite rank both characters vanish by the definition of trace.

## Main results

* `Representation.character_ind_subtype` computes the character of `Representation.ind S.subtype ρ`
  as `S.indClassFun ρ.character` for a free module over a commutative ring.
* `Representation.character_coind_subtype` computes the character of
  `Representation.coind S.subtype ρ` in the same way, coinduction from a finite-index subgroup being
  equivalent to induction.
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
* `TauCeti.ofCharacter_ind_of_injective`: for a representation on a free module, induction along
  an injection with finite-index range induces the character from that range.
* `FDRep.center_le_of_character_eq_indClassFun`: over an algebraically closed field, a subgroup
  from which the character of a simple representation of nonzero degree in the field is induced
  contains the centre.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Chapter 7.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v

/-- **The character of a representation induced from a finite-index subgroup** on a free module
of any rank is the induced class function of its character. In right-coset coordinates only
fixed cosets contribute diagonal blocks. Inverting their representatives gives the left-coset
sum defining `Subgroup.indClassFun`. -/
theorem _root_.Representation.character_ind_subtype {k G V : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [S.FiniteIndex] [AddCommGroup V] [Module k V] [Module.Free k V]
    (ρ : Representation k S V) (g : G) :
    (Representation.ind S.subtype ρ).character g = S.indClassFun ρ.character g := by
  classical
  let e := Representation.indVEquivPi ρ
  by_cases hV : Module.Finite k V
  · let := Fintype.ofFinite (G ⧸ S)
    let : Fintype (Quotient (QuotientGroup.rightRel S)) := QuotientGroup.fintypeQuotientRightRel
    rw [Representation.character, ← LinearMap.trace_conj' _ e, LinearMap.trace_pi,
      ← S.sum_rightCosets_indTerm_eq_indClassFun (ClassFunction.mem_iff.mpr ρ.char_conj) g]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hblock :
        LinearMap.proj q ∘ₗ e.conj (Representation.ind S.subtype ρ g) ∘ₗ
          LinearMap.single k (fun _ : Quotient (QuotientGroup.rightRel S) ↦ V) q =
        if h : q.out * g * q.out⁻¹ ∈ S then ρ ⟨q.out * g * q.out⁻¹, h⟩ else 0 := by
      ext v
      simp only [e, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
        Representation.indVEquivPi_conj_ind_apply, S.rightCosetPerm_out]
      split_ifs with h
      · have hq := (S.out_mul_mul_out_inv_mem_iff g q).mp h
        rw [hq, Pi.single_eq_same, Rep.rightCosetFactor_eq_of_fixed S g q hq]
      · rw [Pi.single_eq_of_ne (mt (S.out_mul_mul_out_inv_mem_iff g q).mpr h), map_zero,
          LinearMap.zero_apply]
    rw [hblock, Function.indTerm_apply]
    simp only [inv_inv, apply_dite (LinearMap.trace k V), map_zero, Representation.character]
  · -- Evaluation at the identity coset is onto, so the induced module is not finite either.
    have hind : ¬Module.Finite k (Representation.IndV S.subtype ρ) := fun _ ↦
      hV (LinearMap.finite_of_surjective_pi e.toLinearMap e.surjective (Quotient.mk _ 1))
    simp [Subgroup.indClassFun_apply, Representation.character,
      TauCeti.LinearMap.trace_eq_zero_of_not_finite hV,
      TauCeti.LinearMap.trace_eq_zero_of_not_finite hind]

/-- **The character of a representation coinduced from a finite-index subgroup** on a free module
of any rank is the induced class function of its character: coinduction from a finite-index
subgroup is equivalent to induction (`Representation.indCoindEquiv`). -/
theorem _root_.Representation.character_coind_subtype {k G V : Type*} [CommRing k] [Group G]
    {S : Subgroup G} [S.FiniteIndex] [AddCommGroup V] [Module k V] [Module.Free k V]
    (ρ : Representation k S V) (g : G) :
    (Representation.coind S.subtype ρ).character g = S.indClassFun ρ.character g := by
  classical
  rw [← Representation.char_iso (Representation.indCoindEquiv ρ),
    Representation.character_ind_subtype]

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
  rw [character_indFDRep, Representation.character_ind_subtype, funext (FDRep.character_ρ A),
    Subgroup.indClassFun_apply]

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

/-- **The character of a representation induced along an injective homomorphism.** Along an
injective `φ : G →* H` whose range has finite index, the character of `Representation.ind φ ρ`
is induced from the character of `ρ` transported to the range along `MonoidHom.ofInjective`.
The carrier of `ρ` may be a free module of any rank over a commutative ring. -/
theorem ofCharacter_ind_of_injective {k : Type u} {G : Type v} [CommRing k] [Group G]
    {H : Type*} [Group H] {V : Type*} [AddCommGroup V] [Module k V] [Module.Free k V]
    {φ : G →* H} (hφ : Function.Injective φ) [φ.range.FiniteIndex] (ρ : Representation k G V) :
    ClassFunction.ofCharacter (Representation.ind φ ρ) =
      Subgroup.indClassFunction φ.range
        (ClassFunction.comap (MonoidHom.ofInjective hφ).symm.toMonoidHom
          (ClassFunction.ofCharacter ρ)) := by
  set e := MonoidHom.ofInjective hφ
  have hφe : φ.range.subtype.comp e.toMonoidHom = φ := MonoidHom.ext fun _ => rfl
  have hchar := Representation.char_iso (Representation.indCompMulEquiv φ.range.subtype e ρ)
  rw [hφe] at hchar
  rw [MonoidHom.comap_ofCharacter]
  refine Subtype.ext (funext fun h => ?_)
  rw [ClassFunction.ofCharacter_apply, hchar, Representation.character_ind_subtype,
    Subgroup.indClassFunction_apply,
    funext (ClassFunction.ofCharacter_apply (ρ.comp e.symm.toMonoidHom))]

/-- **An induced character vanishes outside a normal subgroup.** For a normal subgroup `S` of
finite index, the character of a representation induced from `S` is supported on `S`, so computing
it only takes describing its values on `S`. -/
@[simp]
theorem character_indFDRep_eq_zero_of_notMem {k : Type u} {G : Type v} [Field k] [Group G]
    {S : Subgroup G} [S.Normal] [S.FiniteIndex] (A : FDRep k S) {g : G} (hg : g ∉ S) :
    (indFDRep (k := k) (G := G) A).character g = 0 := by
  rw [← Subgroup.indClassFun_ofFDRep_character]
  exact Subgroup.indClassFun_apply_of_notMem S A.character hg

section Center

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- **An irreducible induced character forces its subgroup to contain the centre.** Over an
algebraically closed field, if the degree of a simple representation `W` is nonzero in the field
and its character is induced from a finite-index subgroup `H`, then `H` contains the centre of
`G`: by Schur's lemma a central element acts on `W` by a nonzero scalar, so the character does not
vanish there, whereas an induced class function vanishes at every central element outside `H`. -/
theorem _root_.FDRep.center_le_of_character_eq_indClassFun [IsAlgClosed k]
    (W : FDRep k G) [Simple W] (hdim : (Module.finrank k W : k) ≠ 0)
    {H : Subgroup G} [H.FiniteIndex] {f : H → k}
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
    exact mul_ne_zero hdim hc0
  by_contra h
  apply hchar
  rw [hW, H.indClassFun_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  have ht : t.out⁻¹ * z * t.out = z := by
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp hz t.out, ← mul_assoc, inv_mul_cancel, one_mul]
  exact dite_eq_right (fun hz' => h (ht ▸ hz'))

end Center

/-- Induction of class functions preserves the `Z`-span of characters. -/
theorem _root_.Subgroup.indClassFun_mem_span_character {k Z G : Type*} [Field k] [CommSemiring Z]
    [Algebra Z k] [Group G] (S : Subgroup G) [S.FiniteIndex] {f : S → k}
    (hf : f ∈ Submodule.span Z (Set.range (FDRep.character : FDRep k S → S → k))) :
    S.indClassFun f ∈ Submodule.span Z (Set.range (FDRep.character : FDRep k G → G → k)) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨V, rfl⟩ := hg
    exact Submodule.subset_span ⟨indFDRep V, (S.indClassFun_ofFDRep_character V).symm⟩
  | zero => rw [S.indClassFun_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [S.indClassFun_add]; exact add_mem hx hy
  | smul t x _ hx => rw [S.indClassFun_smul]; exact Submodule.smul_mem _ t hx

end TauCeti
