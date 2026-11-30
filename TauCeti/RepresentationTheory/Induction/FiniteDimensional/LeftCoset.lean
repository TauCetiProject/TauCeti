/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

/-!
# Induction in free left-coset coordinates

For a subgroup `S ≤ G`, identify the coinvariant carrier of `Ind_S^G A`
with `G ⧸ S →₀ A`. The coordinate at `g⁻¹S` is the right-coset coordinate at `Sg`;
the representatives are therefore the inverses of those used by
`TauCeti.Rep.indSubtypeEquivPi`. This convention matters because Mathlib's induced
action sends `⟦h ⊗ a⟧` to `⟦h g⁻¹ ⊗ a⟧`.

The action formula expresses the usual permutation of left cosets with a correction
by the subgroup action. The generator and inverse-single formulas identify the
actual coinvariant vectors, and the naturality formula makes the coordinates usable
for induced intertwiners. No finiteness assumption on the coefficient module or on
the group is needed.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §7.1.
* Built from `Representation.indVEquivFinsupp` via `Finsupp.domLCongr` and
  `QuotientGroup.quotientRightRelEquivQuotientLeftRel`.
-/

public section

open CategoryTheory

universe u v w

namespace Rep

open TauCeti.Rep

variable {k : Type u} {G : Type v} [CommRing k] [Group G]
variable {S : Subgroup G}

/-- The free left-coset model of induction, derived from `Representation.indVEquivFinsupp`
using `Finsupp.domLCongr` along coset inversion. -/
noncomputable def indLeftCosetCoinvariantEquiv (A : Rep.{max w u} k S) :
    ind S.subtype A ≃ₗ[k] (G ⧸ S →₀ A) :=
  (Representation.indVEquivFinsupp A.ρ S.subtype_injective).trans
    (Finsupp.domLCongr
      ((quotientRightRelRangeEquiv S).trans (QuotientGroup.quotientRightRelEquivQuotientLeftRel S)))

-- Normalize the induced carrier and generator so simp can match them in importing modules.
/-- An arbitrary coinvariant generator becomes a single vector at `g⁻¹S`; its value is corrected
by the inverse of the right-coset factor of `g`. -/
@[simp]
theorem indLeftCosetCoinvariantEquiv_mk (A : Rep.{max w u} k S) (g : G) (a : A) :
    (dsimp% only [Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply]
      (indLeftCosetCoinvariantEquiv A (Representation.IndV.mk S.subtype A.ρ g a))) =
      Finsupp.single ((g⁻¹ : G) : G ⧸ S) (A.ρ (rightCosetFactor (S := S) g)⁻¹ a) := by
  dsimp only [indLeftCosetCoinvariantEquiv]
  rw [LinearEquiv.trans_apply]
  have hmk := Representation.indVEquivFinsupp_mk A.ρ S.subtype_injective g a
  dsimp only [Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply] at hmk
  have hq : (QuotientGroup.quotientRightRelEquivQuotientLeftRel S) (Quotient.mk'' g) =
      ((g⁻¹ : G) : G ⧸ S) := by
    simp
  rw [hmk, Finsupp.domLCongr_single, Equiv.trans_apply, quotientRightRelRangeEquiv_mk, hq,
    rightCosetFactorHom_subtype]

-- This comparison is not a simp rule: computations should stay in the left-coset model.
/-- The coordinate at a left coset is the existing right-coset coordinate at its inverse. -/
theorem indLeftCosetCoinvariantEquiv_apply [S.FiniteIndex] (A : Rep.{max w u} k S)
    (x : ind S.subtype A) (q : G ⧸ S) :
    indLeftCosetCoinvariantEquiv A x q =
      indSubtypeEquivPi A x
        ((QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm q) := by
  classical
  let f₁ : Representation.IndV S.subtype A.ρ →ₗ[k] A :=
    (Finsupp.lapply q).comp (indLeftCosetCoinvariantEquiv A).toLinearMap
  let f₂ : Representation.IndV S.subtype A.ρ →ₗ[k] A :=
    (LinearMap.proj ((QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm q)).comp
      (indSubtypeEquivPi A).toLinearMap
  refine LinearMap.congr_fun
    (Representation.IndV.hom_ext S.subtype A.ρ (f := f₁) (g := f₂) fun g ↦
      LinearMap.ext fun a ↦ ?_) x
  dsimp only [f₁, f₂]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe]
  conv_rhs =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      indSubtypeEquivPi_mk]
  rw [show indLeftCosetCoinvariantEquiv A (Representation.IndV.mk S.subtype A.ρ g a) =
      Finsupp.single ((g⁻¹ : G) : G ⧸ S) (A.ρ (rightCosetFactor (S := S) g)⁻¹ a) from
      indLeftCosetCoinvariantEquiv_mk A g a,
    Finsupp.single_apply]
  by_cases hq : ((g⁻¹ : G) : G ⧸ S) = q
  · subst hq
    simp only [↓reduceIte, QuotientGroup.quotientRightRelEquivQuotientLeftRel_symm_mk, inv_inv,
      eq_inv_mul_of_mul_eq (rightCosetFactor_mul_out g), ← Subgroup.coe_inv,
      _root_.Rep.indToCoindAux_mul_snd, _root_.Rep.indToCoindAux_self]
  · have hrel :
        ¬(QuotientGroup.rightRel S).r
          ((QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm q).out g := by
      intro h
      apply hq
      have hmk := Quotient.sound h
      have hsymm : Quotient.mk'' g =
          (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm q := by
        simpa using hmk.symm
      have happ := congrArg (QuotientGroup.quotientRightRelEquivQuotientLeftRel S) hsymm
      rw [Equiv.apply_symm_apply] at happ
      simpa using happ
    simp only [hq, ↓reduceIte, _root_.Rep.indToCoindAux_of_not_rel _ _ _ hrel]

/-- The induced action permutes left cosets by `g⁻¹` and applies the corresponding
subgroup correction to each value. -/
theorem indLeftCosetCoinvariantEquiv_ρ_apply [S.FiniteIndex] (A : Rep.{max w u} k S) (g : G)
    (x : ind S.subtype A) (q : G ⧸ S) :
    indLeftCosetCoinvariantEquiv A ((ind S.subtype A).ρ g x) q =
      A.ρ (rightCosetFactor (S := S)
        (((QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm q).out * g))
        (indLeftCosetCoinvariantEquiv A x (g⁻¹ • q)) := by
  rw [indLeftCosetCoinvariantEquiv_apply, indSubtypeEquivPi_ρ_apply,
    indLeftCosetCoinvariantEquiv_apply]
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel S
  have hq : q = (((e.symm q).out⁻¹ : G) : G ⧸ S) := by
    rw [← QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply, e.apply_symm_apply]
  congr 2
  apply congrArg (indSubtypeEquivPi A x)
  conv_rhs => rw [hq]
  rw [MulAction.Quotient.smul_coe, smul_eq_mul,
    QuotientGroup.quotientRightRelEquivQuotientLeftRel_symm_mk, mul_inv_rev, inv_inv, inv_inv]

/-- Induced intertwiners act on the values of the free left-coset model. -/
theorem indLeftCosetCoinvariantEquiv_indMap {A B : Rep.{max w u} k S} (f : A ⟶ B)
    (x : ind S.subtype A) (q : G ⧸ S) :
    indLeftCosetCoinvariantEquiv B ((indMap S.subtype f).hom x) q =
      f.hom (indLeftCosetCoinvariantEquiv A x q) := by
  dsimp only [indLeftCosetCoinvariantEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, indMap_hom_eq_ind,
    Representation.IntertwiningMap.indVEquivFinsupp_ind_apply]
  simp [Finsupp.domLCongr_apply]

-- Normalize the induced carrier in the statement so simp can match it after reducing `Rep.ind`.
/-- The inverse left-coset model sends a single vector to its chosen coinvariant generator. -/
@[simp]
theorem indLeftCosetCoinvariantEquiv_symm_single (A : Rep.{max w u} k S)
    (q : G ⧸ S) (a : A) :
    (dsimp% only ((indLeftCosetCoinvariantEquiv A).symm (Finsupp.single q a))) =
      Representation.IndV.mk S.subtype A.ρ
        ((QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm q).out a := by
  apply (indLeftCosetCoinvariantEquiv A).injective
  rw [LinearEquiv.apply_symm_apply]
  simp only [Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply,
    indLeftCosetCoinvariantEquiv_mk, rightCosetFactor_out, inv_one, map_one, one_apply_eq_self]
  rw [← QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply, Equiv.apply_symm_apply]

end Rep
