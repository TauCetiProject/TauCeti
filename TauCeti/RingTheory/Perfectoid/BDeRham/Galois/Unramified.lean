/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.Algebra.Module.Lattice.GaloisStable.Equiv
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Action
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.Ring.Action.Invariant
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.Complex.DeRhamInvariants
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.Unramified.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.Unramified.TateTwist
import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Invariants

/-!
# Galois-stable `B_dR⁺`-lattices over the completed maximal unramified extension

Let `ℚ_p^{ur}` be the maximal unramified extension of `ℚ_p` inside `PadicAlgCl p`, `M` a finite
extension of `ℚ_p^{ur}`, and `G_M = Gal(PadicAlgCl p / M)`. For example, `M = K ℚ_p^{ur}` for a
finite extension `K` of `ℚ_p`, and then `G_M` is the inertia group of `K`. This file computes the
`G_M`-invariants of `B_dR⁺`, and those of `B_dR` modulo `B_dR⁺`-submodules, and deduces that
`G_M`-stable `B_dR⁺`-lattices are the same as filtrations.

By the Ax–Sen–Tate theorem the `G_M`-invariants of `ℂ_p` are the completion of `M`, the closure of
`M` in `ℂ_p`. In contrast to finite extensions of `ℚ_p`, this field is not contained in
`PadicAlgCl p`, so its elements have to be lifted to `B_dR⁺` in a different way. For
`M = ℚ_p^{ur}`, the Frobenius is surjective modulo `p` on the invariants of `𝓞_ℂ_[p]`, so these lift
to invariants of `A_inf` (`WittVector.exists_forall_smul_eq_and_fontaineTheta_eq`). In general, the
invariants of `ℂ_p` are the span of `M` over the completion of `ℚ_p^{ur}`, and `M` lifts since
`PadicAlgCl p` does. Together with Tate's theorem that `ℂ_p(i)` has no nonzero `G_M`-invariants for
`i ≠ 0`, this determines the invariants of `B_dR⁺` and of the quotients of `B_dR`.

## Main definitions

* `TauCeti.PadicComplexInt.fixedPointsBDeRhamPlusEquiv`: the residue map identifies the
  `G_M`-invariants of `B_dR⁺` with those of `ℂ_p`.
* `TauCeti.PadicComplexInt.bDeRhamLatticeOfTypeEquiv`: the bijection between `G_M`-stable
  `B_dR⁺`-lattices with elementary divisors `-wⱼ` in `B_dR ⊗[L] D` and filtrations of `D` of type
  `w`, for every field `L` mapping onto the `G_M`-invariants of `B_dR⁺`.
* `TauCeti.PadicComplexInt.algebraFixedPointsBDeRhamPlus`: the completion of `M`, as the field of
  `G_M`-invariants of `ℂ_p`, embeds in `B_dR⁺`.
* `TauCeti.PadicComplexInt.algebraFixedPointsBDeRham`: the resulting embedding of the completion of
  `M` in `B_dR = BDeRham 𝓞_ℂ_[p] p`.
* `TauCeti.PadicComplexInt.bDeRhamLatticeOfTypeEquivFixedPoints`: the bijection for `L` the
  completion of `M` with these embeddings.

## Main results

* `TauCeti.PadicComplexInt.exists_forall_smul_eq_and_bDeRhamPlusResidue_eq`: the `G_M`-invariants
  of `ℂ_p` lift to `G_M`-invariants of `B_dR⁺`.
* `TauCeti.PadicComplexInt.exists_sub_algebraMap_mem_of_forall_smul_sub_mem`: `G_M`-invariant
  classes of `B_dR` modulo a `B_dR⁺`-submodule come from `G_M`-invariants of `B_dR⁺`.
* `TauCeti.PadicComplexInt.mem_range_algebraMap_fixedPoints_bDeRhamPlus_iff`: the image of the
  completion of `M` in `B_dR⁺` is the ring of `G_M`-invariants.
* `TauCeti.PadicComplexInt.mem_range_algebraMap_fixedPoints_bDeRham_iff`: the image of the
  completion of `M` in `B_dR` is the ring of `G_M`-invariants.
* `TauCeti.PadicComplexInt.exists_sub_algebraMap_fixedPoints_mem_ideal`: `G_M`-invariant classes of
  `B_dR⁺` modulo an ideal come from the completion of `M`.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 19.4.2.
* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §1.5.
-/

public section

open IntermediateField _root_.PadicComplex

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime]

local notation "U" => maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)
local notation "O" => 𝓞_ℂ_[p]

/-- Every element of `ℂ_p` fixed by `Gal(PadicAlgCl p / ℚ_p^{ur})` is the residue of an element of
`B_dR⁺` with the same property. -/
private theorem exists_forall_smul_eq_and_bDeRhamPlusResidue_eq_of_maximalUnramified {y : ℂ_[p]}
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[U] PadicAlgCl p, σ • y = y) :
    ∃ b : BDeRhamPlus O p, (∀ σ : PadicAlgCl p ≃ₐ[U] PadicAlgCl p, σ • b = b) ∧
      bDeRhamPlusResidue O p ℂ_[p] b = y := by
  obtain ⟨n, hn⟩ := exists_pow_mul_norm_le_one (p := p) y
  let x : O := ⟨(p : ℂ_[p]) ^ n * y, PadicComplexInt.mem_iff_norm_le_one.mpr hn⟩
  have hx (σ : PadicAlgCl p ≃ₐ[U] PadicAlgCl p) : σ • x = x := Subtype.ext <| by
    rw [smul_eq_galoisEquiv, galoisEquiv_apply_coe, algEquiv_smul_mul, hy σ]
    congr 1
    simp [algEquiv_smul_eq_toRingHom]
  obtain ⟨w, hw, hwx⟩ := WittVector.exists_forall_smul_eq_and_fontaineTheta_eq
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    (fun _ ↦ exists_forall_smul_eq_and_natCast_dvd_sub_pow) hx
  refine ⟨PadicAlgCl.toBDeRhamPlus p ((p : PadicAlgCl p) ^ n)⁻¹ * toBDeRhamPlus O p w,
    fun σ ↦ ?_, ?_⟩
  · rw [smul_mul', PadicAlgCl.smul_toBDeRhamPlus, BDeRhamPlus.smul_toBDeRhamPlus, hw]
    simp
  · rw [map_mul, PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus, bDeRhamPlusResidue_toBDeRhamPlus,
      hwx]
    have h0 : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    simp [x, PadicComplex.coe_eq, h0]

variable {M : IntermediateField (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) (PadicAlgCl p)}
  [FiniteDimensional (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) M]

/-- **Lifting invariants of `ℂ_p` to `B_dR⁺`.** For `M` finite over `ℚ_p^{ur}`, every element of
`ℂ_p` fixed by `G_M` is the residue of an element of `B_dR⁺` fixed by `G_M`. -/
theorem exists_forall_smul_eq_and_bDeRhamPlusResidue_eq {y : ℂ_[p]}
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • y = y) :
    ∃ b : BDeRhamPlus O p, (∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • b = b) ∧
      bDeRhamPlusResidue O p ℂ_[p] b = y := by
  -- The residues of invariants form a subring. It contains `M` and the completion of `ℚ_p^{ur}`.
  let S : Subring ℂ_[p] :=
    (FixedPoints.subring (BDeRhamPlus O p) (PadicAlgCl p ≃ₐ[M] PadicAlgCl p)).map
      (bDeRhamPlusResidue O p ℂ_[p])
  suffices h : y ∈ S by
    obtain ⟨b, hb, h⟩ := Subring.mem_map.mp h
    exact ⟨b, FixedPoints.mem_subring.mp hb, h⟩
  refine Submodule.span_induction ?_ S.zero_mem (fun _ _ _ _ ↦ S.add_mem)
    (fun c v _ hv ↦ ?_) (mem_span_range_coe_of_forall_smul_eq hy)
  · rintro _ ⟨m, rfl⟩
    refine Subring.mem_map.mpr ⟨PadicAlgCl.toBDeRhamPlus p m,
      FixedPoints.mem_subring.mpr fun σ ↦ ?_,
      PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p m⟩
    rw [PadicAlgCl.smul_toBDeRhamPlus]
    exact congrArg _ (σ.commutes m)
  · obtain ⟨b, hb, h⟩ := exists_forall_smul_eq_and_bDeRhamPlusResidue_eq_of_maximalUnramified
      (FixedPoints.mem_subfield.mp c.property)
    rw [Subfield.smul_def, smul_eq_mul]
    refine S.mul_mem ?_ hv
    exact Subring.mem_map.mpr ⟨b, FixedPoints.mem_subring.mpr fun σ ↦ by
      rw [← restrictScalars_smul_bDeRhamPlus (K := U), hb], h⟩

omit [FiniteDimensional (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) M] in
/-- The residue map is equivariant for `G_M` acting on `ℂ_p` through `Gal(PadicAlgCl p / ℚ_p)`. -/
private theorem bDeRhamPlusResidue_smul_eq_restrictScalarsHom_smul
    (σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p) (b : BDeRhamPlus O p) :
    bDeRhamPlusResidue O p ℂ_[p] (σ • b) =
      AlgEquiv.restrictScalarsHom ℚ_[p] σ • bDeRhamPlusResidue O p ℂ_[p] b := by
  rw [bDeRhamPlusResidue_smul, AlgEquiv.restrictScalarsHom_apply,
    UniformSpace.Completion.algEquiv_restrictScalars_smul]

/-- Tate's vanishing theorem over `M`, for `G_M` acting through `Gal(PadicAlgCl p / ℚ_p)`. -/
private theorem eq_zero_of_forall_twist_mul_restrictScalarsHom_smul_eq (n : ℤ) (hn : n ≠ 0)
    (y : ℂ_[p]) (hy : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p,
      twist n (AlgEquiv.restrictScalarsHom ℚ_[p] σ).toRingEquiv *
        AlgEquiv.restrictScalarsHom ℚ_[p] σ • y = y) : y = 0 := by
  refine eq_zero_of_forall_twist_mul_smul_eq_maximalUnramifiedExtension (M := M) hn fun σ ↦ ?_
  simpa only [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.toRingEquiv_restrictScalars,
    UniformSpace.Completion.algEquiv_restrictScalars_smul] using hy σ

section Invariants

variable {B : Type*} [Field B] [Algebra (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [MulSemiringAction (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) B]
  [SMulDistribClass (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) (BDeRhamPlus 𝓞_ℂ_[p] p) B]

/-- **Invariants of `B_dR` modulo `B_dR⁺`-submodules.** Let `M` be finite over `ℚ_p^{ur}` and `B`
the fraction field of `B_dR⁺`. Modulo every `B_dR⁺`-submodule of `B`, each `G_M`-invariant class of
`B` is represented by a `G_M`-invariant element of `B_dR⁺`. -/
theorem exists_sub_algebraMap_mem_of_forall_smul_sub_mem (S : Submodule (BDeRhamPlus O p) B) {x : B}
    (hx : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • x - x ∈ S) :
    ∃ b : BDeRhamPlus O p, (∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • b = b) ∧
      x - algebraMap (BDeRhamPlus O p) B b ∈ S := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
  exact PadicComplex.exists_sub_algebraMap_mem_of_smul_sub_mem_of_tate
    (Γ := PadicAlgCl p ≃ₐ[M] PadicAlgCl p)
    (F := {b | ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • b = b})
    (AlgEquiv.restrictScalarsHom ℚ_[p]) eq_zero_of_forall_twist_mul_restrictScalarsHom_smul_eq
    (bDeRhamPlusResidue O p ℂ_[p]) bDeRhamPlusResidue_smul_eq_restrictScalarsHom_smul
    (PadicAlgCl.toBDeRhamPlus p) (PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p)
    (smul_bDeRhamLogarithm hε.untilt_eq_one) (irreducible_bDeRhamLogarithm hε)
    (fun σ r ↦ (algebraMap.smul' σ r B).symm) (fun _ hb ↦ hb)
    (fun y hy ↦ exists_forall_smul_eq_and_bDeRhamPlusResidue_eq fun σ ↦ by
      simpa only [AlgEquiv.restrictScalarsHom_apply,
        UniformSpace.Completion.algEquiv_restrictScalars_smul] using hy σ) S hx

/-- If `B_dR⁺` is an algebra over `L` such that the image of `L` contains the `G_M`-invariants, then
modulo every `B_dR⁺`-submodule of `B_dR` each `G_M`-invariant class comes from `L`. -/
theorem exists_sub_algebraMap_mem_of_fixedPoints_subset_range {L : Type*} [CommSemiring L]
    [Algebra L (BDeRhamPlus 𝓞_ℂ_[p] p)] [Algebra L B] [IsScalarTower L (BDeRhamPlus 𝓞_ℂ_[p] p) B]
    (hL : ∀ b : BDeRhamPlus 𝓞_ℂ_[p] p, (∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • b = b) →
      b ∈ Set.range (algebraMap L (BDeRhamPlus 𝓞_ℂ_[p] p)))
    (S : Submodule (BDeRhamPlus O p) B) (x : B)
    (hx : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • x - x ∈ S) :
    ∃ a : L, x - algebraMap L B a ∈ S := by
  obtain ⟨b, hb, h⟩ := exists_sub_algebraMap_mem_of_forall_smul_sub_mem S hx
  obtain ⟨a, rfl⟩ := hL b hb
  exact ⟨a, by rwa [IsScalarTower.algebraMap_apply L (BDeRhamPlus O p) B]⟩

end Invariants

variable (M) in
/-- **The invariants of `B_dR⁺`.** For `M` finite over `ℚ_p^{ur}`, the residue map `B_dR⁺ → ℂ_p`
restricts to an isomorphism from the ring of `G_M`-invariants of `B_dR⁺` to the field of
`G_M`-invariants of `ℂ_p`, which is the closure of `M` in `ℂ_p`. -/
noncomputable def fixedPointsBDeRhamPlusEquiv :
    FixedPoints.subring (BDeRhamPlus 𝓞_ℂ_[p] p) (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ≃+*
      FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p] :=
  RingEquiv.ofBijective
    (((bDeRhamPlusResidue O p ℂ_[p]).comp (FixedPoints.subring _ _).subtype).codRestrict
      (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) fun b ↦
        FixedPoints.mem_subfield.mpr fun σ ↦
          (bDeRhamPlusResidue_smul σ (b : BDeRhamPlus O p)).symm.trans
            (congrArg _ (FixedPoints.mem_subring.mp b.property σ)))
    ⟨(injective_iff_map_eq_zero _).mpr fun b hb ↦ by
      obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
      exact Subtype.ext <| PadicComplex.eq_zero_of_forall_smul_eq_of_map_eq_zero
        (Γ := PadicAlgCl p ≃ₐ[M] PadicAlgCl p)
        (AlgEquiv.restrictScalarsHom ℚ_[p]) eq_zero_of_forall_twist_mul_restrictScalarsHom_smul_eq
        (bDeRhamPlusResidue O p ℂ_[p]) bDeRhamPlusResidue_smul_eq_restrictScalarsHom_smul
        (PadicAlgCl.toBDeRhamPlus p) (PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p)
        (smul_bDeRhamLogarithm hε.untilt_eq_one) (irreducible_bDeRhamLogarithm hε)
        (FixedPoints.mem_subring.mp b.property) (congrArg Subtype.val hb),
    fun y ↦ by
      obtain ⟨b, hb, hby⟩ := exists_forall_smul_eq_and_bDeRhamPlusResidue_eq
        (FixedPoints.mem_subfield.mp y.property)
      exact ⟨⟨b, FixedPoints.mem_subring.mpr hb⟩, Subtype.ext hby⟩⟩

/-- `fixedPointsBDeRhamPlusEquiv` is given by the residue map `B_dR⁺ → ℂ_p`. -/
@[simp]
theorem coe_fixedPointsBDeRhamPlusEquiv_apply
    (b : FixedPoints.subring (BDeRhamPlus 𝓞_ℂ_[p] p) (PadicAlgCl p ≃ₐ[M] PadicAlgCl p)) :
    (fixedPointsBDeRhamPlusEquiv M b : ℂ_[p]) = bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p] b :=
  (rfl)

/-- The inverse of `fixedPointsBDeRhamPlusEquiv` sends an invariant of `ℂ_p` to a lift of it. -/
@[simp]
theorem bDeRhamPlusResidue_fixedPointsBDeRhamPlusEquiv_symm_apply
    (y : FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) :
    bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p] ((fixedPointsBDeRhamPlusEquiv M).symm y).val = y := by
  rw [← coe_fixedPointsBDeRhamPlusEquiv_apply, RingEquiv.apply_symm_apply]

section CompletionAlgebra

variable {B : Type*}

/-- **The completion of `M` in `B_dR⁺`.** For `M` finite over `ℚ_p^{ur}`, the field of
`G_M`-invariants of `ℂ_p`, which is the completion of `M`, embeds in `B_dR⁺` by the inverse of
`fixedPointsBDeRhamPlusEquiv`: an invariant of `ℂ_p` goes to its unique `G_M`-invariant lift. -/
noncomputable instance algebraFixedPointsBDeRhamPlus :
    Algebra (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p])
      (BDeRhamPlus 𝓞_ℂ_[p] p) :=
  ((FixedPoints.subring (BDeRhamPlus O p) (PadicAlgCl p ≃ₐ[M] PadicAlgCl p)).subtype.comp
    (fixedPointsBDeRhamPlusEquiv M).symm.toRingHom).toAlgebra

/-- The completion of `M` maps to `B_dR⁺` by the inverse of `fixedPointsBDeRhamPlusEquiv`. -/
theorem algebraMap_fixedPoints_bDeRhamPlus_apply
    (y : FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) :
    algebraMap _ (BDeRhamPlus 𝓞_ℂ_[p] p) y = ((fixedPointsBDeRhamPlusEquiv M).symm y).val :=
  (rfl)

/-- The embedding of the completion of `M` in `B_dR⁺` is a section of the residue map. -/
@[simp]
theorem bDeRhamPlusResidue_algebraMap_fixedPoints
    (y : FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) :
    bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p] (algebraMap _ (BDeRhamPlus 𝓞_ℂ_[p] p) y) = y := by
  rw [algebraMap_fixedPoints_bDeRhamPlus_apply,
    bDeRhamPlusResidue_fixedPointsBDeRhamPlusEquiv_symm_apply]

/-- **The image of the completion of `M` in `B_dR⁺`** is the ring of `G_M`-invariants. -/
theorem mem_range_algebraMap_fixedPoints_bDeRhamPlus_iff {b : BDeRhamPlus 𝓞_ℂ_[p] p} :
    b ∈ Set.range (algebraMap (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p])
      (BDeRhamPlus 𝓞_ℂ_[p] p)) ↔ ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • b = b := by
  refine ⟨?_, fun hb ↦ ⟨fixedPointsBDeRhamPlusEquiv M ⟨b, FixedPoints.mem_subring.mpr hb⟩, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [algebraMap_fixedPoints_bDeRhamPlus_apply]
    exact FixedPoints.mem_subring.mp ((fixedPointsBDeRhamPlusEquiv M).symm y).property
  · rw [algebraMap_fixedPoints_bDeRhamPlus_apply, RingEquiv.symm_apply_apply]

/-- **The completion of `M` in `B_dR`.** The completion of `M` embeds in `B_dR` through its
embedding `algebraFixedPointsBDeRhamPlus` in `B_dR⁺`. -/
noncomputable instance algebraFixedPointsBDeRham :
    Algebra (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) (BDeRham 𝓞_ℂ_[p] p) :=
  ((algebraMap (BDeRhamPlus O p) (BDeRham O p)).comp
    (algebraMap (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p])
      (BDeRhamPlus O p))).toAlgebra

/-- The embeddings of the completion of `M` in `B_dR⁺` and `B_dR` are compatible. -/
instance isScalarTower_fixedPoints_bDeRhamPlus_bDeRham :
    IsScalarTower (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p])
      (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) :=
  .of_algebraMap_eq' (RingHom.algebraMap_toAlgebra _)

/-- The completion of `M` maps to `B_dR` by the inverse of `fixedPointsBDeRhamPlusEquiv`, followed
by `B_dR⁺ → B_dR`. -/
theorem algebraMap_fixedPoints_bDeRham_apply
    (y : FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) :
    algebraMap _ (BDeRham 𝓞_ℂ_[p] p) y = algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)
      ((fixedPointsBDeRhamPlusEquiv M).symm y).val := by
  rw [IsScalarTower.algebraMap_apply _ (BDeRhamPlus O p) (BDeRham O p),
    algebraMap_fixedPoints_bDeRhamPlus_apply]

/-- `G_M` acts on `B_dR⁺` linearly over the completion of `M`. -/
instance smulCommClass_fixedPoints_bDeRhamPlus :
    SMulCommClass (PadicAlgCl p ≃ₐ[M] PadicAlgCl p)
      (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p])
      (BDeRhamPlus 𝓞_ℂ_[p] p) where
  smul_comm σ y b := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul',
      mem_range_algebraMap_fixedPoints_bDeRhamPlus_iff.mp ⟨y, rfl⟩ σ]

section

variable [Semiring B] [Algebra (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [Algebra (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) B]
  [IsScalarTower (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p])
    (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [MulSemiringAction (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) B]
  [SMulDistribClass (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) (BDeRhamPlus 𝓞_ℂ_[p] p) B]

/-- `G_M` acts linearly over the completion of `M` on every `B_dR⁺`-algebra with a compatible
action, for example on `B_dR`, the fraction field of `B_dR⁺`. -/
instance smulCommClass_fixedPoints_bDeRham :
    SMulCommClass (PadicAlgCl p ≃ₐ[M] PadicAlgCl p)
      (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) B :=
  MulSemiringAction.smulCommClass_of_smulDistribClass
    (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) (BDeRhamPlus O p)
    (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) B

/-- The completion of `M` acts `G_M`-equivariantly on every `B_dR⁺`-algebra with a compatible
action, for example on `B_dR`, the fraction field of `B_dR⁺`. -/
instance smulCommClass_fixedPoints_galois_bDeRham :
    SMulCommClass (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p])
      (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) B :=
  .symm _ _ _

end

/-- **The invariants of `B_dR`.** The image of the completion of `M` in `B_dR` is the ring of
`G_M`-invariants. -/
theorem mem_range_algebraMap_fixedPoints_bDeRham_iff {x : BDeRham 𝓞_ℂ_[p] p} :
    x ∈ Set.range (algebraMap (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p])
      (BDeRham 𝓞_ℂ_[p] p)) ↔ ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • x = x := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩ σ
    rw [IsScalarTower.algebraMap_apply _ (BDeRhamPlus O p) (BDeRham O p),
      BDeRham.smul_algebraMap_eq_algebraMap_smul,
      mem_range_algebraMap_fixedPoints_bDeRhamPlus_iff.mp ⟨y, rfl⟩ σ]
  · let : Field (BDeRham O p) := (bDeRham_isField p ℂ_[p] O).toField
    have : IsFractionRing (BDeRhamPlus O p) (BDeRham O p) := bDeRham_isFractionRing p ℂ_[p] O
    obtain ⟨y, hy⟩ := exists_sub_algebraMap_mem_of_fixedPoints_subset_range
      (fun _ ↦ mem_range_algebraMap_fixedPoints_bDeRhamPlus_iff.mpr) ⊥ x
      fun σ ↦ (Submodule.mem_bot _).mpr (sub_eq_zero.mpr (hx σ))
    exact ⟨y, (sub_eq_zero.mp ((Submodule.mem_bot _).mp hy)).symm⟩

/-- Modulo every ideal of `B_dR⁺`, each `G_M`-invariant class comes from the completion of `M`. -/
theorem exists_sub_algebraMap_fixedPoints_mem_ideal (I : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p))
    (a : BDeRhamPlus 𝓞_ℂ_[p] p) (ha : ∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • a - a ∈ I) :
    ∃ c : FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p],
      a - algebraMap _ (BDeRhamPlus 𝓞_ℂ_[p] p) c ∈ I := by
  let : Field (BDeRham O p) := (bDeRham_isField p ℂ_[p] O).toField
  have : IsFractionRing (BDeRhamPlus O p) (BDeRham O p) := bDeRham_isFractionRing p ℂ_[p] O
  exact MulSemiringAction.exists_sub_algebraMap_mem_ideal_of_forall_submodule
    (IsFractionRing.injective (BDeRhamPlus O p) (BDeRham O p))
    (exists_sub_algebraMap_mem_of_fixedPoints_subset_range fun _ ↦
      mem_range_algebraMap_fixedPoints_bDeRhamPlus_iff.mpr) I a ha

end CompletionAlgebra

section Lattice

variable {L B D : Type*} [Field L] [Algebra L (BDeRhamPlus 𝓞_ℂ_[p] p)]
  [Field B] [Algebra L B] [Algebra (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [IsScalarTower L (BDeRhamPlus 𝓞_ℂ_[p] p) B] [IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [MulSemiringAction (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) B]
  [SMulDistribClass (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  (hL : ∀ b : BDeRhamPlus 𝓞_ℂ_[p] p, (∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, σ • b = b) →
    b ∈ Set.range (algebraMap L (BDeRhamPlus 𝓞_ℂ_[p] p)))

variable [SMulCommClass L (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) B] [AddCommGroup D] [Module L D]
  [FiniteDimensional L D] {ϖ : BDeRhamPlus 𝓞_ℂ_[p] p} (hϖ : Irreducible ϖ)

open TensorProduct in
/-- **Galois-stable `B_dR⁺`-lattices and filtrations.** Let `M` be finite over `ℚ_p^{ur}`, and let
`L` be a field mapping onto the `G_M`-invariants of `B_dR⁺`, for example the completion of `M`
(`bDeRhamLatticeOfTypeEquivFixedPoints`). For a finite-dimensional `L`-vector space `D` and a
uniformizer `t` of `B_dR⁺`, sending `Λ` to `Fⁱ = {d | t⁻ⁱ ⊗ d ∈ Λ}` is a bijection from the
`G_M`-stable `B_dR⁺`-lattices in `B_dR ⊗[L] D` with elementary divisors `-wⱼ` relative to
`B_dR⁺ ⊗[L] D` to the filtrations of `D` of type `w`. This is `TauCeti.stableLatticeOfTypeEquiv`
for `B_dR⁺`. -/
noncomputable def bDeRhamLatticeOfTypeEquiv {ι : Type*} [Fintype ι] (w : ι → ℤ) :
    {Λ : Submodule (BDeRhamPlus 𝓞_ℂ_[p] p) (B ⊗[L] D) //
      (∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, ∀ v ∈ Λ, σ • v ∈ Λ) ∧ ∃ _ : Λ.IsFullLattice B,
        (standardLattice L (BDeRhamPlus 𝓞_ℂ_[p] p) B D).latticeElementaryDivisors B Λ =
          Finset.univ.val.map fun j ↦ -w j} ≃
      {F : ℤ → Submodule L D // HasFiltrationType F w} :=
  stableLatticeOfTypeEquiv (exists_sub_algebraMap_mem_of_fixedPoints_subset_range hL) hϖ w

/-- `bDeRhamLatticeOfTypeEquiv` sends `Λ` to the filtration `Fⁱ = {d | t⁻ⁱ ⊗ d ∈ Λ}`. -/
@[simp]
theorem coe_bDeRhamLatticeOfTypeEquiv_apply {ι : Type*} [Fintype ι] (w : ι → ℤ) (Λ) :
    (bDeRhamLatticeOfTypeEquiv (B := B) (D := D) hL hϖ w Λ : ℤ → Submodule L D) =
      rationalFiltration ϖ Λ.val :=
  coe_stableLatticeOfTypeEquiv_apply _ hϖ w Λ

/-- The inverse of `bDeRhamLatticeOfTypeEquiv` sends `F` to `∑ᵢ t⁻ⁱ B_dR⁺ ⊗ Fⁱ`. -/
@[simp]
theorem coe_bDeRhamLatticeOfTypeEquiv_symm_apply {ι : Type*} [Fintype ι] (w : ι → ℤ) (F) :
    ((bDeRhamLatticeOfTypeEquiv (B := B) (D := D) hL hϖ w).symm F).val =
      filtrationLattice B ϖ F.val :=
  coe_stableLatticeOfTypeEquiv_symm_apply _ hϖ w F

end Lattice

section CompletionLattice

variable {B D : Type*} [Field B] [Algebra (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [Algebra (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) B]
  [IsScalarTower (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p])
    (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [MulSemiringAction (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) B]
  [SMulDistribClass (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) (BDeRhamPlus 𝓞_ℂ_[p] p) B]
  [AddCommGroup D] [Module (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) D]
  [FiniteDimensional (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) D]
  {ϖ : BDeRhamPlus 𝓞_ℂ_[p] p} (hϖ : Irreducible ϖ)

local notation "L" => FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]

open TensorProduct in
/-- **Galois-stable `B_dR⁺`-lattices over the completion of `M`.** This is
`bDeRhamLatticeOfTypeEquiv` for `L` the field of `G_M`-invariants of `ℂ_p`, the completion of `M`,
embedded in `B_dR⁺` by `algebraFixedPointsBDeRhamPlus`. It applies to `B = BDeRham 𝓞_ℂ_[p] p`, with
the embedding `algebraFixedPointsBDeRham`: this is a field by `bDeRham_isField` and the fraction
field of `B_dR⁺` by `bDeRham_isFractionRing`. -/
noncomputable def bDeRhamLatticeOfTypeEquivFixedPoints {ι : Type*} [Fintype ι] (w : ι → ℤ) :
    {Λ : Submodule (BDeRhamPlus 𝓞_ℂ_[p] p) (B ⊗[L] D) //
      (∀ σ : PadicAlgCl p ≃ₐ[M] PadicAlgCl p, ∀ v ∈ Λ, σ • v ∈ Λ) ∧ ∃ _ : Λ.IsFullLattice B,
        (standardLattice L (BDeRhamPlus 𝓞_ℂ_[p] p) B D).latticeElementaryDivisors B Λ =
          Finset.univ.val.map fun j ↦ -w j} ≃
      {F : ℤ → Submodule L D // HasFiltrationType F w} :=
  bDeRhamLatticeOfTypeEquiv (fun _ ↦ mem_range_algebraMap_fixedPoints_bDeRhamPlus_iff.mpr) hϖ w

/-- `bDeRhamLatticeOfTypeEquivFixedPoints` sends `Λ` to the filtration `Fⁱ = {d | t⁻ⁱ ⊗ d ∈ Λ}`. -/
@[simp]
theorem coe_bDeRhamLatticeOfTypeEquivFixedPoints_apply {ι : Type*} [Fintype ι] (w : ι → ℤ) (Λ) :
    (bDeRhamLatticeOfTypeEquivFixedPoints (M := M) (B := B) (D := D) hϖ w Λ : ℤ → Submodule L D) =
      rationalFiltration ϖ Λ.val :=
  coe_bDeRhamLatticeOfTypeEquiv_apply _ hϖ w Λ

/-- The inverse of `bDeRhamLatticeOfTypeEquivFixedPoints` sends `F` to `∑ᵢ t⁻ⁱ B_dR⁺ ⊗ Fⁱ`. -/
@[simp]
theorem coe_bDeRhamLatticeOfTypeEquivFixedPoints_symm_apply {ι : Type*} [Fintype ι] (w : ι → ℤ)
    (F) : ((bDeRhamLatticeOfTypeEquivFixedPoints (M := M) (B := B) (D := D) hϖ w).symm F).val =
      filtrationLattice B ϖ F.val :=
  coe_bDeRhamLatticeOfTypeEquiv_symm_apply _ hϖ w F

end CompletionLattice

end TauCeti.PadicComplexInt
