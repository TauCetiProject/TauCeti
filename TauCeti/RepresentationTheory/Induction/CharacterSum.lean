/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.RepresentationTheory.Induction.ClassFunction
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Character sums and induction

Let `G` be a finite group and `k` a field of characteristic zero. For a representation `τ` of `G`
with character `χ`, the character sum of `τ` acting in a representation `ρ` is
`∑ g, χ(g⁻¹) • ρ g`. This file shows that it vanishes exactly when `χ` is orthogonal to the
character of `ρ` (for finite-dimensional `ρ`), and transports the vanishing along induction from a
subgroup `S`: by Frobenius reciprocity, the sum of an induced character `Ind_S^G χ` vanishes in `ρ`
exactly when the sum of `χ` vanishes in the restriction of `ρ` to `S`.

The last statement is also given for linear maps `A g` that only act like a representation on the
orbit of one vector `v`, `A g (A x v) = A (g * x) v`, with no finiteness on the ambient space. This
is the form used for functions on an adelic group, where `A g` is a right translation and `v` a
form: the orbit of `v` is a quotient of the regular representation of `G`.

## Main results

* `Representation.sum_character_inv_smul_eq_zero_iff`: `∑ g, χ_τ(g⁻¹) • ρ g = 0` if and only if
  `∑ g, χ_τ(g⁻¹) χ_ρ(g) = 0`.
* `Representation.sum_indClassFun_character_inv_smul_eq_zero_iff`: the character sum of an induced
  character vanishes in `ρ` if and only if the character sum of the original character vanishes in
  the restriction of `ρ`.
* `Representation.sum_indClassFun_character_inv_smul_apply_eq_zero_iff`: the same on the orbit of
  a vector: the character sum of `Ind_S^G χ` kills `v` if and only if the character sum of `χ` over
  `S` kills every translate `A y v`.

## Implementation notes

The vanishing criterion is proved through the representation `Hom(W, V)`: orthogonality of the
characters means that it has no invariants, so the sum of its operators vanishes, and contracting
that sum against a basis of `W` gives the character sum.

## References

Adapted from `New.IsChar.asAlgebraHom_groupAlgElem_eq_zero_iff` in
`src/Lib/General/Groups/CharacterTheory.lean` and `New.sum_evalGL_prod_eq_zero_iff` in
`src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6` (Apache 2.0),
which descends from lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the group is
`GL_n(k)`, the subgroup a parabolic subgroup and the character a product of Hall-algebra
characters of its blocks, over `ℂ`; the vanishing criterion is proved with a tensor product.

* J.-P. Serre, *Linear Representations of Finite Groups*, §§2.6, 7.2.
-/

public section

namespace Representation

open Module LinearMap

universe u

variable {k V W : Type*} {G : Type u} [Field k] [CharZero k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- **The character sum vanishes iff the characters are orthogonal.** Over a field of
characteristic zero, for a finite-dimensional representation `ρ` of a finite group, the character
sum `∑ g, χ_τ(g⁻¹) • ρ g` of `τ` acting in `ρ` vanishes exactly when
`∑ g, χ_τ(g⁻¹) χ_ρ(g) = 0`. The representation `τ` need not be finite-dimensional (otherwise its
character is `0`). -/
theorem sum_character_inv_smul_eq_zero_iff [FiniteDimensional k V] (ρ : Representation k G V)
    (τ : Representation k G W) :
    ∑ g, τ.character g⁻¹ • ρ g = 0 ↔ ∑ g, τ.character g⁻¹ * ρ.character g = 0 := by
  refine ⟨fun h ↦ ?_, fun hpair ↦ ?_⟩
  · have := congrArg (LinearMap.trace k V) h
    simpa [map_sum, map_smul, character] using this
  by_cases hW : FiniteDimensional k W
  swap
  · have h0 : τ.character = 0 := by
      funext g
      simp [character, TauCeti.LinearMap.trace_eq_zero_of_not_finite hW]
    simp [h0]
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let : Invertible (Nat.card G : k) := invertibleOfNonzero hG
  let σ : Representation k G (W →ₗ[k] V) := linHom τ ρ
  have hinv : σ.invariants = ⊥ := by
    have h := card_inv_mul_sum_char_eq_finrank σ
    have h0 : ∑ g, σ.character g = 0 := by simpa only [σ, character_linHom] using hpair
    rw [h0, mul_zero, eq_comm, Nat.cast_eq_zero] at h
    exact Submodule.finrank_eq_zero.mp h
  have hnorm (f : W →ₗ[k] V) : ∑ g, σ g f = 0 := by
    have hf : σ.norm f ∈ σ.invariants :=
      (mem_invariants σ _).mpr fun g ↦ σ.self_norm_apply g f
    rw [hinv, Submodule.mem_bot] at hf
    simpa [norm, LinearMap.sum_apply] using hf
  let b := Module.finBasis k W
  ext v
  have htr (g : G) : τ.character g⁻¹ = ∑ i, b.coord i (τ g⁻¹ (b i)) := by
    rw [character, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
    simp [LinearMap.toMatrix_apply]
  calc (∑ g, τ.character g⁻¹ • ρ g) v
      = ∑ i, (∑ g, σ g ((b.coord i).smulRight v)) (b i) := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, htr, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
        simp [σ, linHom_apply]
    _ = 0 := by simp [hnorm]

open scoped Classical in
/-- **Frobenius reciprocity for character sums.** Over a field of characteristic zero, let `ρ` be a
finite-dimensional representation of a finite group `G`. For a subgroup `S` and a
finite-dimensional representation `τ` of `S`, the character sum of the induced character acting in
`ρ` vanishes exactly when the character sum of `τ` acting in the restriction of `ρ` to `S` does. -/
theorem sum_indClassFun_character_inv_smul_eq_zero_iff [FiniteDimensional k V]
    (ρ : Representation k G V) {S : Subgroup G} (τ : FDRep k S) :
    ∑ g, Subgroup.indClassFun S τ.character g⁻¹ • ρ g = 0 ↔
      ∑ s : S, τ.character s⁻¹ • ρ s = 0 := by
  have hG : IsUnit (Nat.card G : k) := (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  have hS : (Nat.card S : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hres := sum_character_inv_smul_eq_zero_iff (ρ.comp S.subtype) τ.ρ
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype] at hres
  rw [Subgroup.indClassFun_ofFDRep_character]
  refine (sum_character_inv_smul_eq_zero_iff ρ (TauCeti.indFDRep τ).ρ).trans
    (Iff.trans ?_ hres.symm)
  have hfr := TauCeti.frobenius_reciprocity_classFunction hG
    (TauCeti.ClassFunction.ofCharacter τ.ρ) (TauCeti.ClassFunction.ofCharacter ρ)
  simp only [TauCeti.ClassFunction.ofCharacter_apply] at hfr
  rw [show ((TauCeti.ClassFunction.ofCharacter τ.ρ : TauCeti.ClassFunction k S) : S → k) =
    character τ.ρ from funext (TauCeti.ClassFunction.ofCharacter_apply τ.ρ)] at hfr
  have hind : character (TauCeti.indFDRep τ).ρ = Subgroup.indClassFun S (character τ.ρ) :=
    (Subgroup.indClassFun_ofFDRep_character S τ).symm
  have hinvG : ∑ g : G, character (TauCeti.indFDRep τ).ρ g⁻¹ * ρ.character g =
      ∑ g : G, Subgroup.indClassFun S (character τ.ρ) g * ρ.character g⁻¹ :=
    Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ by rw [hind]; simp
  have hinvS : ∑ s : S, character τ.ρ s⁻¹ * character (ρ.comp S.subtype) s =
      ∑ s : S, character τ.ρ s * ρ.character ((s : G)⁻¹) :=
    Fintype.sum_equiv (Equiv.inv S) _ _ fun s ↦ by simp [character]
  rw [hinvG, hinvS]
  constructor <;> intro h
  · simpa [h, hS] using hfr.symm
  · rw [h, mul_zero] at hfr
    exact (mul_eq_zero.mp hfr).resolve_left (inv_ne_zero hG.ne_zero)

open scoped Classical in
/-- **Frobenius reciprocity for character sums on an orbit.** Over a field of characteristic zero,
let `G` be a finite group and `A g` linear maps that act on the orbit of `v` like a representation:
`A g (A x v) = A (g * x) v`. For a subgroup `S` and a finite-dimensional representation `τ` of `S`,
the character sum of the induced character kills `v` exactly when the character sum of `τ` kills
every translate `A y v`. The space `V` need not be finite-dimensional. -/
theorem sum_indClassFun_character_inv_smul_apply_eq_zero_iff {S : Subgroup G} (τ : FDRep k S)
    (A : G → Module.End k V) {v : V} (hA : ∀ g x, A g (A x v) = A (g * x) v) :
    ∑ g, Subgroup.indClassFun S τ.character g⁻¹ • A g v = 0 ↔
      ∀ y, ∑ s : S, τ.character s⁻¹ • A (s * y) v = 0 := by
  -- The orbit of `v` is a quotient `Q` of the regular representation, through `L`.
  let L : MonoidAlgebra k G →ₗ[k] V := Finsupp.linearCombination k (fun g ↦ A g v) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hLs (x : G) (c : k) : L (MonoidAlgebra.single x c) = c • A x v := by
    simp [L, Finsupp.linearCombination_single]
  have hL (g : G) (a : MonoidAlgebra k G) : L (leftRegular k G g a) = A g (L a) := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single x c => simp [hLs, ofMulAction_single, hA]
  have h_ker (g : G) : LinearMap.ker L ≤ (LinearMap.ker L).comap (leftRegular k G g) :=
    fun a ha ↦ by simp_all [LinearMap.mem_ker]
  let ρQ := (leftRegular k G).quotient (LinearMap.ker L) h_ker
  let Lb := (LinearMap.ker L).liftQ L le_rfl
  have hLb : Function.Injective Lb :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let e (y : G) : MonoidAlgebra k G ⧸ LinearMap.ker L :=
    Submodule.Quotient.mk (MonoidAlgebra.single y 1)
  have hsum {H : Type u} [Fintype H] (f : H → G) (c : H → k) (y : G) :
      Lb ((∑ h, c h • ρQ (f h)) (e y)) = ∑ h, c h • A (f h * y) v := by
    simp [ρQ, Lb, e, hLs, LinearMap.sum_apply, ofMulAction_single]
  -- A map out of `Q` vanishes once it vanishes at the classes of the points.
  have hext (T : Module.End k (MonoidAlgebra k G ⧸ LinearMap.ker L)) (hT : ∀ y, T (e y) = 0) :
      T = 0 := by
    refine Submodule.linearMap_qext _ (MonoidAlgebra.lhom_ext' fun y ↦ LinearMap.ext_ring ?_)
    simpa [e] using hT y
  have hzero {H : Type u} [Fintype H] (f : H → G) (c : H → k) :
      ∑ h, c h • ρQ (f h) = 0 ↔ ∀ y, ∑ h, c h • A (f h * y) v = 0 := by
    refine ⟨fun h y ↦ by rw [← hsum, h]; simp, fun h ↦ hext _ fun y ↦ hLb ?_⟩
    rw [hsum, h, map_zero]
  have hB := sum_indClassFun_character_inv_smul_eq_zero_iff ρQ τ
  rw [hzero (H := G) (fun g ↦ g), hzero (H := S) Subtype.val] at hB
  rw [← hB]
  refine ⟨fun h y ↦ ?_, fun h ↦ by simpa using h 1⟩
  -- The induced character is a class function, so the case `y = 1` gives every `y`.
  have hcl (g : G) : Subgroup.indClassFun S τ.character (y * g * y⁻¹)⁻¹ =
      Subgroup.indClassFun S τ.character g⁻¹ := by
    rw [show (y * g * y⁻¹)⁻¹ = y * g⁻¹ * y⁻¹ by group]
    exact Subgroup.indClassFun_conj S (fun a b ↦ τ.char_conj a b) _ _
  calc ∑ g, Subgroup.indClassFun S τ.character g⁻¹ • A (g * y) v
      = ∑ g, Subgroup.indClassFun S τ.character (y * g * y⁻¹)⁻¹ • A (y * g * y⁻¹ * y) v :=
        (Fintype.sum_equiv (MulAut.conj y).toEquiv _ _ fun g ↦ by simp).symm
    _ = ∑ g, Subgroup.indClassFun S τ.character g⁻¹ • A y (A g v) :=
        Finset.sum_congr rfl fun g _ ↦ by rw [hcl, show y * g * y⁻¹ * y = y * g by group, hA]
    _ = A y (∑ g, Subgroup.indClassFun S τ.character g⁻¹ • A g v) := by simp [map_sum]
    _ = 0 := by rw [h, map_zero]

end Representation
