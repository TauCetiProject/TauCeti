/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Schur

import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.RingTheory.Deformation.Complete.StrictClass

/-!
# Stabilizers of lifts of Schur representations

A lift of a Schur residual representation is itself Schur (`MonoidHom.IsSchur.of_map`).
For Artinian coefficients this identifies the stabilizer under strict conjugation with the
scalar matrices coming from principal units. In particular stabilizers map onto stabilizers
along surjections. This allows conjugators on the two sides of a fibre product to be made
compatible without changing the lifts they relate. Thus a strict class over a fibre product
with surjective second leg is determined by its projections
(`TauCeti.Deformation.StrictClass.pullback_ext_of_isSchur`), the uniqueness step in
Schlessinger's condition (H4).

## References

* B. Mazur, *Deforming Galois representations*, in *Galois groups over `ℚ`*, MSRI Publ. 16
  (1989), 385–437, §1.2, Lemmas 1–2 and the following remark.
* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3.1, Lemma 3.5.
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), Theorem 2.11.
-/

public section

open Matrix MulAction IsLocalRing CategoryTheory

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ k G n : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
  [Monoid G] [TopologicalSpace G] [Fintype n] [DecidableEq n]
  {ρbar : G →* GL n k} {A B : ArtinLocalAlg Λ k}

namespace Lift

/-- A strict conjugator fixes a lift of a Schur representation exactly when it is the scalar
matrix of a principal unit. This also holds in rank zero, where one can take the unit `1`. -/
theorem mem_stabilizer_iff_of_isSchur (ρ : Lift ρbar A) (hρ : ρbar.IsSchur)
    {a : A.strictKernel n} :
    a ∈ stabilizer (A.strictKernel n) ρ ↔
      ∃ u : (maximalIdeal A.obj.left).principalUnitGroup,
        GeneralLinearGroup.scalar n u.val = a := by
  have h : equivContinuousLift (a • ρ) = strictKernelEquivComplete A a •
      equivContinuousLift ρ := by
    apply ContinuousLift.ext
    intro g
    have he (σ : Lift ρbar A) : equivContinuousLift σ g = σ g :=
      GeneralLinearGroup.ext fun i j ↦ equivContinuousLift_apply σ g i j
    -- The Artinian inclusion preserves the carrier, hence also GL multiplication and inversion.
    rw [he, ContinuousLift.smul_apply, coe_strictKernelEquivComplete, he]
    exact smul_apply a ρ g
  rw [mem_stabilizer_iff, ← equivContinuousLift.injective.eq_iff, h,
    ← mem_stabilizer_iff]
  have hs := (equivContinuousLift ρ).mem_stabilizer_iff_of_isSchur hρ
    (a := strictKernelEquivComplete A a)
  rw [coe_strictKernelEquivComplete] at hs
  -- The two coefficient objects have the same principal units.
  exact hs

/-- The strict stabilizer of a lift of a Schur residual representation maps onto the strict
stabilizer of its pushforward along any surjective coefficient morphism. -/
theorem map_stabilizer_of_isSchur (ρ : Lift ρbar A) (hρ : ρbar.IsSchur) (f : A ⟶ B)
    (hf : Function.Surjective f.hom.left.hom) :
    (stabilizer (A.strictKernel n) ρ).map (strictKernelMap n f) =
      stabilizer (B.strictKernel n) (ρ.map f) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    rw [mem_stabilizer_iff, ← map_smul, mem_stabilizer_iff.mp ha]
  intro b hb
  obtain ⟨⟨u, hu⟩, he⟩ := ((ρ.map f).mem_stabilizer_iff_of_isSchur hρ).mp hb
  obtain ⟨v, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom
    (f.hom.left.hom : A.obj.left →+* B.obj.left) hf (.of_surjective _ hf) u
  have hmap : GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)
      (GeneralLinearGroup.scalar n v) = b := (GeneralLinearGroup.map_scalar _ _).trans he
  have hv₁ : v ∈ (maximalIdeal A.obj.left).principalUnitGroup := by
    apply mem_principalUnitGroup_maximalIdeal_iff.mpr
    apply Units.ext
    simpa using congrArg Units.val (mem_principalUnitGroup_maximalIdeal_iff.mp hu)
  have hv : GeneralLinearGroup.scalar n v ∈ A.strictKernel n := by
    rw [mem_strictKernel_iff, ← map_augmentation_map f, hmap]
    exact mem_strictKernel_iff.mp b.property
  refine ⟨⟨_, hv⟩, (ρ.mem_stabilizer_iff_of_isSchur hρ).mpr ⟨⟨v, hv₁⟩, rfl⟩, Subtype.ext ?_⟩
  rw [coe_strictKernelMap_apply]
  exact hmap

end Lift

section Pullback

variable {A₁ A₂ : ArtinLocalAlg Λ k} (f : A₁ ⟶ A) (g : A₂ ⟶ A)
  (hg : Function.Surjective g.hom.left.hom)

/-- Strict classes over a fibre product are determined by their projections if the surjective
second leg maps stabilizers onto stabilizers. This includes pullbacks over the residue field,
where the target strict kernel is trivial, without any Schur assumption. -/
theorem StrictClass.pullback_ext_of_map_stabilizer
    (hs : ∀ τ : Lift ρbar A₂, (stabilizer (A₂.strictKernel n) τ).map (strictKernelMap n g) =
      stabilizer (A.strictKernel n) (τ.map g))
    {x y : StrictClass ρbar (pullback f g hg)}
    (h₁ : x.map (pullbackFst f g hg) = y.map (pullbackFst f g hg))
    (h₂ : x.map (pullbackSnd f g hg) = y.map (pullbackSnd f g hg)) : x = y := by
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective x
  obtain ⟨ρ', rfl⟩ := StrictClass.mk_surjective y
  simp only [StrictClass.map_mk, StrictClass.mk_eq_mk_iff] at h₁ h₂ ⊢
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hproj (τ : Lift ρbar (pullback f g hg)) :
      (τ.map (pullbackFst f g hg)).map f = (τ.map (pullbackSnd f g hg)).map g := by
    rw [← Lift.map_comp, ← Lift.map_comp, pullback_condition]
  -- The discrepancy of the conjugators fixes the common reduction of the source lift.
  have h : (strictKernelMap n g b)⁻¹ * strictKernelMap n f a ∈
      stabilizer (A.strictKernel n) ((ρ.map (pullbackSnd f g hg)).map g) := by
    apply (smul_eq_smul_iff_inv_mul_mem_stabilizer _ _ _).mp
    calc
      _ = (ρ'.map (pullbackSnd f g hg)).map g := by rw [← Lift.map_smul, hb]
      _ = (ρ'.map (pullbackFst f g hg)).map f := (hproj ρ').symm
      _ = _ := by rw [← hproj ρ, ← Lift.map_smul, ha]
  rw [← hs] at h
  obtain ⟨d, hd, he⟩ := h
  -- Correct the second conjugator by this stabilizer element, then glue.
  have hab : strictKernelMap n f a = strictKernelMap n g (b * d) := by
    rw [map_mul, he, mul_inv_cancel_left]
  obtain ⟨c, hc₁, hc₂⟩ := exists_strictKernelMap_pullback_eq f g hg hab
  refine ⟨c, Lift.pullback_ext f g hg ?_ ?_⟩
  · rw [Lift.map_smul, hc₁, ha]
  · rw [Lift.map_smul, hc₂, mul_smul, mem_stabilizer_iff.mp hd, hb]

/-- **Uniqueness of gluing strict classes.** If the residual representation is Schur, two
strict classes over a fibre product with surjective second leg agree as soon as both projections
agree. Taking the two legs to be the same small extension gives injectivity in (H4). -/
theorem StrictClass.pullback_ext_of_isSchur (hρ : ρbar.IsSchur)
    {x y : StrictClass ρbar (pullback f g hg)}
    (h₁ : x.map (pullbackFst f g hg) = y.map (pullbackFst f g hg))
    (h₂ : x.map (pullbackSnd f g hg) = y.map (pullbackSnd f g hg)) : x = y :=
  StrictClass.pullback_ext_of_map_stabilizer f g hg
    (fun τ ↦ τ.map_stabilizer_of_isSchur hρ g hg) h₁ h₂

end Pullback

end TauCeti.Deformation
