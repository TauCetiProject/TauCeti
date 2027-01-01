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

For a finite-index subgroup `S ≤ G`, identify the coinvariant carrier of `Ind_S^G A`
with `G ⧸ S →₀ A`. The coordinate at `g⁻¹S` is the right-coset coordinate at `Sg`;
the representatives are therefore the inverses of those used by
`Representation.indVEquivPi`. This convention matters because Mathlib's induced
action sends `⟦h ⊗ a⟧` to `⟦h g⁻¹ ⊗ a⟧`.

The action formula expresses the usual permutation of left cosets with a correction
by the subgroup action. The generator and inverse-single formulas identify the
actual coinvariant vectors, and the naturality formula makes the coordinates usable
for induced intertwiners. No finiteness assumption on the coefficient module or on
the group is needed.

The same relabelling of Tau Ceti's right-coset model `TauCeti.Rep.coindSubtypeEquivPi` gives
left-coset coordinates `Representation.coindVEquivPi : coindV S.subtype ρ ≃ₗ[k] (G ⧸ S → V)` for
coinduction, with no finiteness assumption on `S`. In them `g` permutes the cosets by
`q ↦ g⁻¹ • q` and acts blockwise by the right-coset factors
(`Representation.coindVEquivPi_conj_coind`). An element of the normal core of `S` fixes every coset,
so it acts diagonally (`Representation.coindVEquivPi_conj_coind_of_mem_normalCore`).

Through these coordinates, coinduction from a subgroup of finite index preserves finite free
modules (`Representation.free_coindV`, `Representation.moduleFinite_coindV`). Conversely, if the
coinduced module of a nonzero free module is finite, then `S` has finite index
(`Representation.finiteIndex_of_moduleFinite_coindV`).

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §7.1.
* Mathlib's finite-index comparison `Rep.indCoindIso` and Tau Ceti's
  right-coset model `Representation.indVEquivPi` supply the underlying maps.
-/

public section

open CategoryTheory

universe u v w

namespace Rep

open TauCeti.Rep

variable {k : Type u} {G : Type v} [CommRing k] [Group G]
variable {S : Subgroup G} [S.FiniteIndex]

/-- The free left-coset model of induction, using inversion to turn the existing
right-coset coordinates into left-coset coordinates. -/
noncomputable def indLeftCosetCoinvariantEquiv (A : Rep.{max w u} k S) :
    ind S.subtype A ≃ₗ[k] (G ⧸ S →₀ A) :=
  (Representation.indVEquivPi A.ρ).trans
    ((LinearEquiv.funCongrLeft k A
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm).trans
        (Finsupp.linearEquivFunOnFinite k A (G ⧸ S)).symm)

-- This comparison is not a simp rule: computations should stay in the left-coset model.
/-- The coordinate at a left coset is the existing right-coset coordinate at its inverse. -/
theorem indLeftCosetCoinvariantEquiv_apply (A : Rep.{max w u} k S)
    (x : ind S.subtype A) (q : G ⧸ S) :
    indLeftCosetCoinvariantEquiv A x q =
      Representation.indVEquivPi A.ρ x
        ((QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm q) :=
  (rfl)

/-- The induced action permutes left cosets by `g⁻¹` and applies the corresponding
subgroup correction to each value. -/
theorem indLeftCosetCoinvariantEquiv_ρ_apply (A : Rep.{max w u} k S) (g : G)
    (x : ind S.subtype A) (q : G ⧸ S) :
    indLeftCosetCoinvariantEquiv A ((ind S.subtype A).ρ g x) q =
      A.ρ (rightCosetFactor (S := S)
        (((QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm q).out * g))
        (indLeftCosetCoinvariantEquiv A x (g⁻¹ • q)) := by
  rw [indLeftCosetCoinvariantEquiv_apply, Representation.indVEquivPi_ind_apply,
    indLeftCosetCoinvariantEquiv_apply,
    QuotientGroup.quotientRightRelEquivQuotientLeftRel_symm_smul]

/-- Induced intertwiners act on the values of the free left-coset model. -/
theorem indLeftCosetCoinvariantEquiv_indMap {A B : Rep.{max w u} k S} (f : A ⟶ B)
    (x : ind S.subtype A) (q : G ⧸ S) :
    indLeftCosetCoinvariantEquiv B ((indMap S.subtype f).hom x) q =
      f.hom (indLeftCosetCoinvariantEquiv A x q) := by
  rw [indLeftCosetCoinvariantEquiv_apply, indLeftCosetCoinvariantEquiv_apply,
    indVEquivPi_indMap]

-- Normalize the induced carrier and generator so simp can match them in importing modules.
/-- An arbitrary coinvariant generator becomes a single vector at `g⁻¹S`; its value is corrected
by the inverse of the right-coset factor of `g`. -/
@[simp]
theorem indLeftCosetCoinvariantEquiv_mk (A : Rep.{max w u} k S) (g : G) (a : A) :
    (dsimp% only [Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply]
      (indLeftCosetCoinvariantEquiv A (Representation.IndV.mk S.subtype A.ρ g a))) =
      Finsupp.single ((g⁻¹ : G) : G ⧸ S) (A.ρ (rightCosetFactor (S := S) g)⁻¹ a) := by
  classical
  ext p
  obtain ⟨p, rfl⟩ := (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).surjective p
  rw [indLeftCosetCoinvariantEquiv_apply, Equiv.symm_apply_apply]
  let : DecidableRel (QuotientGroup.rightRel S) := Classical.decRel _
  have hmodel := Representation.indVEquivPi_mk A.ρ g a p
  dsimp only [Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply] at hmodel
  rw [hmodel]
  by_cases hp : p = Quotient.mk'' g
  · subst p
    rw [eq_inv_mul_of_mul_eq (rightCosetFactor_mul_out g), ← Subgroup.coe_inv,
      indToCoindAux_mul_snd, indToCoindAux_self]
    simp
  · have hrel : ¬(QuotientGroup.rightRel S).r p.out g := by
      intro h
      exact hp (by simpa using Quotient.sound h)
    rw [indToCoindAux_of_not_rel _ _ _ hrel, Finsupp.single_eq_of_ne]
    exact (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).injective.ne hp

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
  rw [QuotientGroup.mk_inv_out_quotientRightRelEquivQuotientLeftRel_symm]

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

/-- Coinduction from a subgroup of finite index preserves free modules. -/
instance free_coindV [S.FiniteIndex] [Module.Free k V] : Module.Free k (coindV S.subtype ρ) :=
  .of_equiv (coindVEquivPi S ρ).symm

/-- Coinduction from a subgroup of finite index preserves finite modules. -/
instance moduleFinite_coindV [S.FiniteIndex] [Module.Finite k V] :
    Module.Finite k (coindV S.subtype ρ) :=
  .equiv (coindVEquivPi S ρ).symm

/-- If the coinduced module of a nonzero free module is finite, then `S` has finite index: the
coinduced module is `G ⧸ S → V` (`Representation.coindVEquivPi`), which maps onto `G ⧸ S → k`. -/
theorem finiteIndex_of_moduleFinite_coindV [Nontrivial V] [Module.Free k V]
    [Module.Finite k (coindV S.subtype ρ)] : S.FiniteIndex := by
  classical
  have : Module.Finite k (G ⧸ S → V) := .equiv (coindVEquivPi S ρ)
  have : Nontrivial k := Module.nontrivial k V
  let b := Module.Free.chooseBasis k V
  obtain ⟨i⟩ := b.index_nonempty
  have : Module.Finite k (G ⧸ S → k) := .of_surjective (LinearMap.compLeft (b.coord i) (G ⧸ S))
    fun u ↦ ⟨fun q ↦ u q • b i, funext fun q ↦ by simp⟩
  have : Finite (G ⧸ S) := (Pi.linearIndependent_single_one (G ⧸ S) k).finite
  exact Subgroup.finiteIndex_of_finite_quotient

end Representation
