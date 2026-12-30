/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# Induction in free left-coset coordinates

For any subgroup `S ≤ G`, identify the coinvariant carrier of `Ind_S^G A` with the
finitely supported functions `G ⧸ S →₀ A`. The coordinate at `g⁻¹S` is the right-coset
coordinate at `Sg` in `Representation.IndV.ofCosetFinsupp`. This convention matters
because Mathlib's induced action sends `⟦h ⊗ a⟧` to `⟦h g⁻¹ ⊗ a⟧`.

The action formula expresses the usual permutation of left cosets with a correction
by the subgroup action. The generator and inverse-single formulas identify the
actual coinvariant vectors, and the naturality formula makes the coordinates usable
for induced intertwiners. Only the comparison with the product of copies of `A`
in `Representation.indVEquivPi` requires finite index.

The same relabelling of Tau Ceti's right-coset model `TauCeti.Rep.coindSubtypeEquivPi` gives
left-coset coordinates `Representation.coindVEquivPi : coindV S.subtype ρ ≃ₗ[k] (G ⧸ S → V)` for
coinduction, with no finiteness assumption on `S`. In them `g` permutes the cosets by
`q ↦ g⁻¹ • q` and acts blockwise by the right-coset factors
(`Representation.coindVEquivPi_conj_coind`). An element of the normal core of `S` fixes every coset,
so it acts diagonally (`Representation.coindVEquivPi_conj_coind_of_mem_normalCore`).

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §7.1.
* `Representation.IndV.ofCosetFinsupp` and `Representation.IndV.retract_ind_ofCosetFinsupp`
  give the right-coset decomposition and its coordinates.
-/

public section

open CategoryTheory

universe u v w

namespace Rep

open QuotientGroup TauCeti.Rep

variable {k : Type u} {G : Type v} [CommRing k] [Group G]
variable {S : Subgroup G}

/-- The free left-coset model of induction, relabelling the direct sum over right cosets
by `Sg ↦ g⁻¹S`. -/
noncomputable def indLeftCosetCoinvariantEquiv (A : Rep.{max w u} k S) :
    ind S.subtype A ≃ₗ[k] (G ⧸ S →₀ A) :=
  let e := Equiv.cast (congrArg (fun H : Subgroup G ↦ Quotient (rightRel H)) S.range_subtype)
  -- Keep the proof at `Function.Bijective` so both `ofBijective` evaluation lemmas match.
  (LinearEquiv.ofBijective (Representation.IndV.ofCosetFinsupp S.subtype A.ρ)
    (show Function.Bijective (Representation.IndV.ofCosetFinsupp S.subtype A.ρ) from
      ⟨Representation.IndV.ofCosetFinsupp_injective S.subtype_injective A.ρ,
        Representation.IndV.ofCosetFinsupp_surjective S.subtype A.ρ⟩)).symm.trans
    (Finsupp.domLCongr (e.trans (quotientRightRelEquivQuotientLeftRel S)))

/-- Replacing the range of the subgroup inclusion by the subgroup preserves `Quotient.out`. -/
private theorem out_cast_rightRel {T : Subgroup G} (h : T = S) (q : Quotient (rightRel S)) :
    ((Equiv.cast (congrArg (fun H : Subgroup G ↦ Quotient (rightRel H)) h)).symm q).out =
      q.out := by
  subst T
  rfl

/-- Read a coordinate by translating its representative to the identity and retracting. -/
private theorem indLeftCosetCoinvariantEquiv_apply_eq_retract (A : Rep.{max w u} k S)
    (x : ind S.subtype A) (q : G ⧸ S) :
    indLeftCosetCoinvariantEquiv A x q =
      Representation.IndV.retract S.subtype_injective A.ρ
        (Representation.ind S.subtype A.ρ
          ((quotientRightRelEquivQuotientLeftRel S).symm q).out x) := by
  rw [indLeftCosetCoinvariantEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    ← Representation.IndV.retract_ind_ofCosetFinsupp S.subtype_injective A.ρ,
    LinearEquiv.apply_ofBijective_symm_apply, Equiv.symm_trans_apply,
    out_cast_rightRel S.range_subtype]

/-- The induced action permutes left cosets by `g⁻¹` and applies the corresponding
subgroup correction to each value. -/
theorem indLeftCosetCoinvariantEquiv_ρ_apply (A : Rep.{max w u} k S) (g : G)
    (x : ind S.subtype A) (q : G ⧸ S) :
    indLeftCosetCoinvariantEquiv A ((ind S.subtype A).ρ g x) q =
      A.ρ (rightCosetFactor (S := S)
        (((quotientRightRelEquivQuotientLeftRel S).symm q).out * g))
        (indLeftCosetCoinvariantEquiv A x (g⁻¹ • q)) := by
  rw [indLeftCosetCoinvariantEquiv_apply_eq_retract, indLeftCosetCoinvariantEquiv_apply_eq_retract,
    quotientRightRelEquivQuotientLeftRel_symm_smul]
  symm
  rw [← Representation.IndV.retract_ind_apply, ← mul_apply_eq_comp, ← map_mul,
    Subgroup.coe_subtype, rightCosetFactor_mul_out, map_mul, mul_apply_eq_comp]

/-- Induced intertwiners act on the values of the free left-coset model. -/
theorem indLeftCosetCoinvariantEquiv_indMap {A B : Rep.{max w u} k S} (f : A ⟶ B)
    (x : ind S.subtype A) (q : G ⧸ S) :
    indLeftCosetCoinvariantEquiv B ((indMap S.subtype f).hom x) q =
      f.hom (indLeftCosetCoinvariantEquiv A x q) := by
  rw [indLeftCosetCoinvariantEquiv_apply_eq_retract, indLeftCosetCoinvariantEquiv_apply_eq_retract,
    indMap_hom, ← (f.hom.ind S.subtype).isIntertwining, Representation.IntertwiningMap.retract_ind]

-- Normalize the induced carrier in the statement so simp can match it after reducing `Rep.ind`.
/-- The inverse left-coset model sends a single vector to its chosen coinvariant generator. -/
@[simp]
theorem indLeftCosetCoinvariantEquiv_symm_single (A : Rep.{max w u} k S)
    (q : G ⧸ S) (a : A) :
    (dsimp% only ((indLeftCosetCoinvariantEquiv A).symm (Finsupp.single q a))) =
      Representation.IndV.mk S.subtype A.ρ
        ((quotientRightRelEquivQuotientLeftRel S).symm q).out a := by
  rw [indLeftCosetCoinvariantEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    Finsupp.domLCongr_symm, Finsupp.domLCongr_single, LinearEquiv.ofBijective_apply,
    Representation.IndV.ofCosetFinsupp_single, Equiv.symm_trans_apply,
    out_cast_rightRel S.range_subtype]

-- Normalize the induced carrier and generator so simp can match them in importing modules.
/-- An arbitrary coinvariant generator becomes a single vector at `g⁻¹S`; its value is corrected
by the inverse of the right-coset factor of `g`. -/
@[simp]
theorem indLeftCosetCoinvariantEquiv_mk (A : Rep.{max w u} k S) (g : G) (a : A) :
    (dsimp% only [Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply]
      (indLeftCosetCoinvariantEquiv A (Representation.IndV.mk S.subtype A.ρ g a))) =
      Finsupp.single ((g⁻¹ : G) : G ⧸ S) (A.ρ (rightCosetFactor (S := S) g)⁻¹ a) := by
  change indLeftCosetCoinvariantEquiv A (Representation.IndV.mk S.subtype A.ρ g a) = _
  apply (indLeftCosetCoinvariantEquiv A).symm.injective
  rw [LinearEquiv.symm_apply_apply, indLeftCosetCoinvariantEquiv_symm_single,
    quotientRightRelEquivQuotientLeftRel_symm_mk, inv_inv, ← Representation.IndV.mk_map_mul,
    Subgroup.coe_subtype, rightCosetFactor_mul_out]

-- This comparison is not a simp rule: computations should stay in the left-coset model.
/-- At finite index, the coordinate at a left coset is the product coordinate at its inverse. -/
theorem indLeftCosetCoinvariantEquiv_apply [S.FiniteIndex] (A : Rep.{max w u} k S)
    (x : ind S.subtype A) (q : G ⧸ S) :
    indLeftCosetCoinvariantEquiv A x q =
      Representation.indVEquivPi A.ρ x ((quotientRightRelEquivQuotientLeftRel S).symm q) := by
  obtain ⟨v, rfl⟩ := (indLeftCosetCoinvariantEquiv A).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, add_apply, Pi.add_apply, hv, hw]
  | single r a =>
    classical
    rw [indLeftCosetCoinvariantEquiv_symm_single, Representation.indVEquivPi_mk]
    by_cases h : q = r
    · subst r
      rw [Finsupp.single_eq_same, indToCoindAux_self]
    · rw [Finsupp.single_eq_of_ne h, indToCoindAux_of_not_rel]
      exact fun hr ↦ h ((quotientRightRelEquivQuotientLeftRel S).symm.injective
        (Quotient.out_equiv_out.1 hr))

end Rep

namespace Representation

open QuotientGroup TauCeti.Rep

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
variable (S : Subgroup G) (ρ : Representation k S V)

/-- **The coset coordinates of a coinduced vector.** The right-coset model
`TauCeti.Rep.coindSubtypeEquivPi`, which evaluates `f` at the chosen representative of each right
coset `S t`, relabelled by the left coset `t⁻¹ S` through
`QuotientGroup.quotientRightRelEquivQuotientLeftRel`. -/
noncomputable def coindVEquivPi : coindV S.subtype ρ ≃ₗ[k] (G ⧸ S → V) :=
  (coindSubtypeEquivPi (Rep.of ρ)).trans
    (LinearEquiv.funCongrLeft k V (quotientRightRelEquivQuotientLeftRel S).symm)

/-- The coordinate of `f` at the left coset `q` is its coordinate at the matching right coset in
the right-coset model, by definition of `Representation.coindVEquivPi`. -/
private theorem coindVEquivPi_apply_eq (f : coindV S.subtype ρ) (q : G ⧸ S) :
    coindVEquivPi S ρ f q =
      coindSubtypeEquivPi (Rep.of ρ) f ((quotientRightRelEquivQuotientLeftRel S).symm q) :=
  (rfl)

/-- The coordinate of `f` at the left coset `q` is its value at the chosen representative of the
right coset `S t` with `t⁻¹ S = q`. -/
@[simp]
theorem coindVEquivPi_apply (f : coindV S.subtype ρ) (q : G ⧸ S) :
    coindVEquivPi S ρ f q = f.val ((quotientRightRelEquivQuotientLeftRel S).symm q).out :=
  (coindVEquivPi_apply_eq S ρ f q).trans (coindSubtypeEquivPi_apply (Rep.of ρ) f _)

/-- The coinduced vector with coordinates `u` takes at `x` the value at the left coset of `x⁻¹`,
moved by the right-coset factor of `x`. -/
@[simp]
theorem coindVEquivPi_symm_apply (u : G ⧸ S → V) (x : G) :
    ((coindVEquivPi S ρ).symm u).val x = ρ (rightCosetFactor x) (u ((x⁻¹ : G) : G ⧸ S)) :=
  coindSubtypeEquivPi_symm_apply (Rep.of ρ) _ x

/-- **Coinduction in coset coordinates.** In the coordinates `Representation.coindVEquivPi`, `g`
permutes the cosets by `q ↦ g⁻¹ • q` and then acts on the coordinate at `q` by the right-coset
factor of `t * g`, where `t` is the representative used for `q`. -/
theorem coindVEquivPi_conj_coind (g : G) :
    (coindVEquivPi S ρ).conj (coind S.subtype ρ g) =
      (LinearMap.pi fun q : G ⧸ S => (ρ (rightCosetFactor
        (((quotientRightRelEquivQuotientLeftRel S).symm q).out * g))).comp (LinearMap.proj q)) ∘ₗ
        LinearMap.funLeft k V (g⁻¹ • · : G ⧸ S → G ⧸ S) := by
  ext u q
  obtain ⟨f, rfl⟩ := (coindVEquivPi S ρ).surjective u
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearEquiv.symm_apply_apply, LinearMap.funLeft_apply,
    LinearMap.pi_apply, LinearMap.proj_apply]
  rw [coindVEquivPi_apply_eq, coindVEquivPi_apply_eq,
    quotientRightRelEquivQuotientLeftRel_symm_smul]
  exact coindSubtypeEquivPi_ρ_apply (Rep.of ρ) g f _

/-- **Elements of the normal core act diagonally on a coinduced representation.** If every conjugate
of `g` lies in `S`, then `g` fixes every coset, and in the coordinates
`Representation.coindVEquivPi` it acts on the coordinate at `q` by `ρ (t * g * t⁻¹)`, where `t` is
the representative used for `q`. -/
theorem coindVEquivPi_conj_coind_of_mem_normalCore {g : G} (hg : g ∈ S.normalCore) :
    (coindVEquivPi S ρ).conj (coind S.subtype ρ g) =
      LinearMap.piMap fun q : G ⧸ S ↦
        ρ ⟨((quotientRightRelEquivQuotientLeftRel S).symm q).out * g *
          ((quotientRightRelEquivQuotientLeftRel S).symm q).out⁻¹, hg _⟩ := by
  rw [coindVEquivPi_conj_coind]
  ext u q
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
    LinearMap.funLeft_apply, LinearMap.coe_piMap, Pi.map_apply,
    smul_eq_self_of_mem_normalCore (inv_mem hg)]
  congr 2
  refine rightCosetFactor_eq_of_fixed S g _ ?_
  rw [← S.out_mul_mul_out_inv_mem_iff]
  exact hg _

end Representation
