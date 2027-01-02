/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.Character.Basic
public import TauCeti.RingTheory.FormalGroup.LubinTate.TorsionField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.AdicCompletion.Topology
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

/-!
# The Lubin–Tate character and the Lubin–Tate tower

Let `O` be a complete discrete valuation ring with fraction field `K`, uniformizer `π` and finite
residue field, let `f` be a Lubin–Tate polynomial for `π`, and let `L/K` be an extension over which
every iterate `f^{∘m}` splits. The roots of `f^{∘m}` generate the `m`-th division field
(`TauCeti.LubinTate.divisionField`), and the union `K_π` of all of them is the field of the
Lubin–Tate tower (`TauCeti.LubinTate.torsionField`), an abelian Galois extension of `K`. This file
describes the Galois theory of the tower through the Lubin–Tate character `χ_π : Gal(L/K) →* Oˣ`:

* `χ_π(σ) ≡ 1` modulo `𝔪 ^ m` exactly when `σ` fixes the `m`-th division field, and the kernel of
  `χ_π` is the subgroup fixing `K_π`;
* `χ_π` is surjective when `L/K` is normal, and it maps the subgroup fixing the `m`-th division
  field onto the `m`-th step `1 + 𝔪 ^ m` of the unit filtration;
* `χ_π` is an isomorphism of topological groups `Gal(K_π/K) ≃ₜ* Oˣ`.

Surjectivity is a compactness argument. A given unit is attained modulo each `𝔪 ^ m`, since the
Galois group of the `m`-th division field is `(O ⧸ 𝔪 ^ m)ˣ`
(`TauCeti.IsLubinTatePolynomial.autAdjoinEquivUnits`). The automorphisms attaining it modulo
`𝔪 ^ m` form a decreasing sequence of nonempty closed subsets of the compact group `Gal(L/K)`.

## Main definitions

* `TauCeti.IsLubinTatePolynomial.autTorsionFieldEquivUnits`: the isomorphism
  `Gal(K_π/K) ≃ₜ* Oˣ`.

## Main results

* `TauCeti.IsLubinTatePolynomial.comap_character_unitFiltration`,
  `TauCeti.IsLubinTatePolynomial.ker_character`: the preimages of the unit filtration, and the
  kernel, are the subgroups fixing the division fields and `K_π`.
* `TauCeti.IsLubinTatePolynomial.fixedField_ker_character`: the fixed field of the kernel is `K_π`.
* `TauCeti.IsLubinTatePolynomial.coe_autAdjoinEquivUnits_eq_mk_character`: at each finite level the
  character is the isomorphism of `autAdjoinEquivUnits`.
* `TauCeti.IsLubinTatePolynomial.character_surjective`,
  `TauCeti.IsLubinTatePolynomial.map_character_fixingSubgroup_divisionField`: the images of
  `Gal(L/K)` and of the subgroups fixing the division fields.
* `TauCeti.IsLubinTatePolynomial.coe_autTorsionFieldEquivUnits_eq_iff`,
  `TauCeti.IsLubinTatePolynomial.autTorsionFieldEquivUnits_symm_apply`: `σ ∈ Gal(K_π/K)`
  corresponds to `u` exactly when it acts on the roots of all iterates as `[u]_f`.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, Theorem 2.
* T. Yoshida, *Local class field theory via Lubin–Tate theory*, Ann. Fac. Sci. Toulouse Math.
  (6) 17 (2008), 411–438, §3.
-/

public section

noncomputable section

open Polynomial IsLocalRing IntermediateField

namespace TauCeti

open LubinTate

namespace IsLubinTatePolynomial

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {π : O} {f : O[X]} (K : Type*) {L : Type*} [Field K]
  [Algebra O K] [Field L] [Algebra O L] [Algebra K L] [IsScalarTower O K L]

variable (hπ : Irreducible π) (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
  (hL : ∀ m, ((f.comp^[m] X).map (algebraMap O L)).Splits)
include hπ hf hL

/-! ### The kernel and the congruence subgroups -/

section Kernel

variable [FaithfulSMul O L]

/-- The automorphisms whose Lubin–Tate character value lies in the `m`-th step `1 + 𝔪 ^ m` of the
unit filtration are those fixing the `m`-th division field. -/
theorem comap_character_unitFiltration (m : ℕ) :
    (IsLocalRing.unitFiltration O m).comap (character K hπ hf hL) =
      (divisionField K L f m).fixingSubgroup := by
  ext σ
  rw [Subgroup.mem_comap, character_mem_unitFiltration_iff,
    mem_fixingSubgroup_divisionField_iff]

/-- **The kernel of the Lubin–Tate character** is the subgroup fixing the torsion field. -/
theorem ker_character :
    (character K hπ hf hL).ker = (torsionField K L f).fixingSubgroup := by
  ext σ
  rw [mem_ker_character_iff, mem_fixingSubgroup_torsionField_iff]

/-- **The fixed field of the kernel of the Lubin–Tate character** is the torsion field, when `L/K`
is Galois; for example when `L` is a separable closure of `K`. -/
theorem fixedField_ker_character [IsGalois K L] :
    fixedField (character K hπ hf hL).ker = torsionField K L f := by
  rw [ker_character, InfiniteGalois.fixedField_fixingSubgroup]

end Kernel

/-! ### Surjectivity -/

section Surjective

variable [IsFractionRing O K]

/-- **The Lubin–Tate character at finite level.** If `σ ∈ Gal(L/K)` restricts to
`τ ∈ Gal(K(t)/K)`, for a root `t` of the `m`-th iterate of `f` which is not a root of the
`(m - 1)`-st, then the isomorphism `Gal(K(t)/K) ≃* (O ⧸ 𝔪 ^ m)ˣ` sends `τ` to the class of
`χ_π(σ)`. -/
theorem coe_autAdjoinEquivUnits_eq_mk_character {m : ℕ} {t : L}
    (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0) {σ : Gal(L/K)}
    {τ : Gal(K⟮t⟯/K)} (h : ∀ x : K⟮t⟯, σ x = τ x) :
    haveI : FaithfulSMul O L := .trans O K L
    (autAdjoinEquivUnits K hπ hf ht ht' τ : O ⧸ maximalIdeal O ^ m) =
      Ideal.Quotient.mk _ (character K hπ hf hL σ : O) := by
  have : FaithfulSMul O L := .trans O K L
  rw [coe_autAdjoinEquivUnits_eq_mk_iff, ← h, AdjoinSimple.coe_gen,
    apply_eq_aevalRoot_character hπ hf hL σ ht]

/-- Every unit of `O` is a value of the Lubin–Tate character modulo each `𝔪 ^ m`. -/
private theorem exists_character_sub_mem [Normal K L] (u : Oˣ) (m : ℕ) :
    haveI : FaithfulSMul O L := .trans O K L
    ∃ σ : Gal(L/K), (character K hπ hf hL σ : O) - u ∈ maximalIdeal O ^ m := by
  have : FaithfulSMul O L := .trans O K L
  obtain _ | m := m
  · exact ⟨1, by simp⟩
  obtain ⟨t, ht, ht'⟩ := exists_aeval_iterate_succ_eq_zero_and_ne_zero
    (by simpa using hπ.ne_zero) hπ.not_isUnit hf (hL (m + 1))
  have := isGalois_adjoin K hπ hf ht ht'
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := K⟮t⟯) L
    ((autAdjoinEquivUnits K hπ hf ht ht').symm
      (Units.map (Ideal.Quotient.mk (maximalIdeal O ^ (m + 1))) u))
  refine ⟨σ, Ideal.Quotient.eq.mp ?_⟩
  rw [← coe_autAdjoinEquivUnits_eq_mk_character K hπ hf hL ht ht'
    fun x ↦ (AlgEquiv.restrictNormalHom_apply K⟮t⟯ σ x).symm, hσ, MulEquiv.apply_symm_apply,
    Units.coe_map, MonoidHom.coe_ofClass]

/-- **The Lubin–Tate character is surjective** on `Gal(L/K)` for a normal extension `L/K`; for
example when `L` is a separable closure of `K`. -/
theorem character_surjective [Normal K L] :
    haveI : FaithfulSMul O L := .trans O K L
    Function.Surjective (character K hπ hf hL) := by
  have : FaithfulSMul O L := .trans O K L
  intro u
  let _ : TopologicalSpace O := (maximalIdeal O).adicTopology
  have hO : IsAdic (maximalIdeal O) := rfl
  have : IsTopologicalRing O := (maximalIdeal O).nonarchimedean.toIsTopologicalRing
  -- The automorphisms attaining `u` modulo `𝔪 ^ m` form a decreasing sequence of nonempty closed
  -- subsets of a compact space, so they have a common element.
  let C (m : ℕ) : Set Gal(L/K) := {σ | (character K hπ hf hL σ : O) - u ∈ maximalIdeal O ^ m}
  have hC (m : ℕ) : IsClosed (C m) := (hO.isClosed_pow m).preimage
    ((Units.continuous_val.comp (continuous_character hπ hf hL hO)).sub continuous_const)
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun m σ hσ ↦ Ideal.pow_le_pow_right m.le_succ hσ)
    (exists_character_sub_mem K hπ hf hL u) (hC 0).isCompact hC
  refine ⟨σ, Units.ext ((IsHausdorff.eq_iff_smodEq (I := maximalIdeal O)).mpr fun m ↦
    SModEq.sub_mem.mpr ?_)⟩
  rw [smul_eq_mul, Ideal.mul_top]
  exact Set.mem_iInter.mp hσ m

/-- **The image of the Galois group of a division field.** The Lubin–Tate character maps the
subgroup of `Gal(L/K)` fixing the `m`-th division field onto the `m`-th step `1 + 𝔪 ^ m` of the
unit filtration, which is all of `Oˣ` for `m = 0`. -/
theorem map_character_fixingSubgroup_divisionField [Normal K L] (m : ℕ) :
    haveI : FaithfulSMul O L := .trans O K L
    (divisionField K L f m).fixingSubgroup.map (character K hπ hf hL) =
      IsLocalRing.unitFiltration O m := by
  have : FaithfulSMul O L := .trans O K L
  rw [← comap_character_unitFiltration K hπ hf hL,
    Subgroup.map_comap_eq_self_of_surjective (character_surjective K hπ hf hL)]

end Surjective

/-! ### The Galois group of the tower -/

section Tower

-- In this section `L` and `f` are given explicitly to `splits_map_iterate_torsionField`: unifying
-- them against the expected statement about `torsionField K L f` is slow.
/-- The Lubin–Tate character of `Gal(K_π/K)` is injective. -/
private theorem character_torsionField_injective [FaithfulSMul O (torsionField K L f)] :
    Function.Injective
      (character K hπ hf fun m ↦ splits_map_iterate_torsionField K (L := L) (f := f) (hL m)) := by
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ AlgEquiv.coe_toAlgHom_injective ?_
  have hσ := (mem_ker_character_iff hπ hf _).mp hσ
  refine algHom_ext_of_eq_adjoin K (torsionField_eq_adjoin K L f) ?_
  rintro s ⟨m, hs⟩
  exact hσ m _ (Subtype.val_injective (by simpa [← IntermediateField.aeval_coe] using hs))

variable [IsFractionRing O K] [TopologicalSpace O] (hO : IsAdic (maximalIdeal O))

/-- **The Galois group of the Lubin–Tate tower.** Let `O` be a complete discrete valuation ring
with fraction field `K`, uniformizer `π` and residue field of cardinality `q`, carrying its adic
topology, and let `K_π` be the field generated over `K` by the roots of all iterates of a
Lubin–Tate polynomial for `π`. Then the Lubin–Tate character is an isomorphism of topological
groups `Gal(K_π/K) ≃ₜ* Oˣ`. See
`TauCeti.IsLubinTatePolynomial.apply_eq_aevalRoot_autTorsionFieldEquivUnits` for the action on
torsion points. -/
def autTorsionFieldEquivUnits : Gal(torsionField K L f/K) ≃ₜ* Oˣ :=
  have : FaithfulSMul O (torsionField K L f) := .trans O K _
  have := isAbelianGalois_torsionField K L hπ hf
  have : T2Space O := hO.isHausdorff_iff.mp inferInstance
  ContinuousMulEquiv.ofBijectiveOfCompact
    (character K hπ hf fun m ↦ splits_map_iterate_torsionField K (L := L) (f := f) (hL m))
    (continuous_character hπ hf _ hO)
    ⟨character_torsionField_injective K hπ hf hL, character_surjective K hπ hf _⟩

/-- The isomorphism `Gal(K_π/K) ≃ₜ* Oˣ` is the Lubin–Tate character of `Gal(K_π/K)`. -/
@[simp]
theorem autTorsionFieldEquivUnits_apply (σ : Gal(torsionField K L f/K)) :
    haveI : FaithfulSMul O (torsionField K L f) := .trans O K _
    autTorsionFieldEquivUnits K hπ hf hL hO σ =
      character K hπ hf (fun m ↦ splits_map_iterate_torsionField K (L := L) (f := f) (hL m)) σ := by
  have := isAbelianGalois_torsionField K L hπ hf
  have : T2Space O := hO.isHausdorff_iff.mp inferInstance
  exact congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) σ

/-- `σ ∈ Gal(K_π/K)` corresponds to `a` exactly when it acts on the roots of every iterate of `f`
as `[a]_f`. -/
theorem coe_autTorsionFieldEquivUnits_eq_iff {σ : Gal(torsionField K L f/K)} {a : O} :
    (autTorsionFieldEquivUnits K hπ hf hL hO σ : O) = a ↔
      ∀ (m : ℕ) (s : torsionField K L f) (hs : aeval s (f.comp^[m] X) = 0),
        σ s = (hf.isDistinguishedAt_iterate m).aevalRoot hs
          ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries := by
  have : FaithfulSMul O (torsionField K L f) := .trans O K _
  rw [autTorsionFieldEquivUnits_apply, coe_character_eq_iff]

/-- `σ ∈ Gal(K_π/K)` acts on the roots of every iterate of `f` through the unit attached to it by
`TauCeti.IsLubinTatePolynomial.autTorsionFieldEquivUnits`. -/
theorem apply_eq_aevalRoot_autTorsionFieldEquivUnits (σ : Gal(torsionField K L f/K)) {m : ℕ}
    {s : torsionField K L f} (hs : aeval s (f.comp^[m] X) = 0) :
    σ s = (hf.isDistinguishedAt_iterate m).aevalRoot hs ((hf.isLubinTateSeries.formalModule hπ).act
      (autTorsionFieldEquivUnits K hπ hf hL hO σ : O)).toPowerSeries :=
  (coe_autTorsionFieldEquivUnits_eq_iff K hπ hf hL hO).mp rfl m s hs

/-- The automorphism of `K_π/K` attached to a unit `u` of `O` acts by `[u]_f` on the roots of every
iterate of `f`. -/
theorem autTorsionFieldEquivUnits_symm_apply (u : Oˣ) {m : ℕ} {s : torsionField K L f}
    (hs : aeval s (f.comp^[m] X) = 0) :
    (autTorsionFieldEquivUnits K hπ hf hL hO).symm u s =
      (hf.isDistinguishedAt_iterate m).aevalRoot hs
        ((hf.isLubinTateSeries.formalModule hπ).act (u : O)).toPowerSeries := by
  rw [apply_eq_aevalRoot_autTorsionFieldEquivUnits K hπ hf hL hO _ hs,
    ContinuousMulEquiv.apply_symm_apply]

/-- The Lubin–Tate character of `Gal(L/K)` factors through the isomorphism
`Gal(K_π/K) ≃ₜ* Oˣ`: if `σ ∈ Gal(L/K)` restricts to `τ ∈ Gal(K_π/K)`, then `τ` corresponds
to `χ_π(σ)`. -/
theorem autTorsionFieldEquivUnits_eq_character {σ : Gal(L/K)}
    {τ : Gal(torsionField K L f/K)} (h : ∀ x : torsionField K L f, σ x = τ x) :
    haveI : FaithfulSMul O L := .trans O K L
    autTorsionFieldEquivUnits K hπ hf hL hO τ = character K hπ hf hL σ := by
  have : FaithfulSMul O L := .trans O K L
  have : FaithfulSMul O (torsionField K L f) := .trans O K _
  rw [autTorsionFieldEquivUnits_apply]
  exact (character_eq_of_commutes hπ hf
    (fun m ↦ splits_map_iterate_torsionField K (L := L) (f := f) (hL m)) hL
    ((torsionField K L f).val.restrictScalars O) h).symm

end Tower

end IsLubinTatePolynomial

end TauCeti
