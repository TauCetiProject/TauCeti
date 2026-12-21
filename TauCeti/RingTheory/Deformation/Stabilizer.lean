/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Schur
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Pullback
import TauCeti.RingTheory.SimpleModule.LocalRing

/-!
# Stabilizers of lifts of Schur representations

If the reduction of a representation over a local ring is Schur, its endomorphisms over the
ring itself are scalar (`MonoidHom.IsSchur.of_map`). This needs neither absolute irreducibility
nor a Noetherian hypothesis. Subtracting a diagonal entry times the identity normalizes an
endomorphism without dividing by the rank. If the remaining entries generate a nonzero ideal,
a nonzero linear map from that ideal to the residue field gives a nonzero residual endomorphism
with a zero diagonal entry, contradicting the Schur hypothesis.

For Artinian coefficients this identifies the stabilizer under strict conjugation with the
scalar matrices in the strict kernel. In particular stabilizers map onto stabilizers along
surjections. This allows conjugators on the two sides of a fibre product to be made compatible
without changing the lifts they relate. Thus a strict class over a fibre product is determined
by its projections (`TauCeti.Deformation.StrictClass.pullback_ext_of_isSchur`), the uniqueness
step in Schlessinger's condition (H4).

## References

* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3.1, Lemma 3.5.
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), Theorem 2.11.
-/

public section

open Matrix

namespace MonoidHom.IsSchur

variable {G A k n : Type*} [Monoid G] [CommRing A] [IsLocalRing A] [Field k]
  [Fintype n] [DecidableEq n] {ρ : G →* GL n A}

private theorem eq_zero_of_commute_of_apply_eq_zero (π : A →+* k) (hπ : Function.Surjective π)
    (hρ : ((GeneralLinearGroup.map π).comp ρ).IsSchur) {X : Matrix n n A}
    (hX : ∀ g, Commute X (ρ g : Matrix n n A)) (i₀ : n) (h₀ : X i₀ i₀ = 0) : X = 0 := by
  let := π.toAlgebra
  have : IsSimpleModule A k :=
    (isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective (S := k) hπ).mpr inferInstance
  let I := Submodule.span A (Set.range (Function.uncurry X))
  have hmem (p : n × n) : Function.uncurry X p ∈ I := Submodule.subset_span ⟨p, rfl⟩
  let x (i j : n) : I := ⟨X i j, hmem (i, j)⟩
  suffices Subsingleton I from Matrix.ext fun i j ↦
    congrArg Subtype.val (Subsingleton.elim (x i j) 0)
  by_contra! hI
  have : Module.Finite A I := Module.Finite.span_of_finite A (Set.finite_range _)
  obtain ⟨f, hf⟩ := TauCeti.IsLocalRing.exists_linearMap_ne_zero_of_isSimpleModule
    (R := A) (M := I) (N := k)
  -- Apply `f` to the commutation equations inside the ideal, not to the reductions of its entries.
  let Y : Matrix n n k := Matrix.of fun i j ↦ f (x i j)
  have hY (g : G) : Commute Y (((GeneralLinearGroup.map π).comp ρ) g : Matrix n n k) := by
    refine Matrix.ext fun i j ↦ ?_
    have he : ∑ l, (ρ g l j) • x i l = ∑ l, (ρ g i l) • x l j := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_mul, x]
      simpa only [Matrix.mul_apply, mul_comm (X i _)] using congr_fun₂ (hX g).eq i j
    simpa only [Matrix.mul_apply, MonoidHom.comp_apply, GeneralLinearGroup.map_apply, Y,
      Matrix.of_apply, map_sum, map_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      mul_comm (f (x i _))] using congrArg f he
  obtain ⟨c, hc⟩ := hρ.mem_range_scalar hY
  have hx₀ : x i₀ i₀ = 0 := Subtype.ext h₀
  have hc₀ : c = 0 := by simpa [Y, hx₀] using congr_fun₂ hc i₀ i₀
  rw [hc₀, map_zero] at hc
  exact hf (LinearMap.ext_on_range ((Submodule.span_range_subtype_eq_top_iff I hmem).mpr rfl)
    fun p ↦ (congr_fun₂ hc p.1 p.2).symm)

/-- A representation over a commutative local ring is Schur if its reduction along a surjection
onto a field is Schur. In particular this applies to both Artinian and complete local lifts. -/
theorem of_map (π : A →+* k) (hπ : Function.Surjective π)
    (hρ : ((GeneralLinearGroup.map π).comp ρ).IsSchur) : ρ.IsSchur := by
  rcases isEmpty_or_nonempty n with h | h
  · exact isSchur_of_subsingleton ρ
  obtain ⟨i⟩ := h
  rw [isSchur_iff]
  intro M hM
  refine ⟨M i i, (sub_eq_zero.mp ?_).symm⟩
  exact eq_zero_of_commute_of_apply_eq_zero π hπ hρ
    (fun g ↦ (hM g).sub_left (scalar_commute _ (Commute.all _) _)) i (by simp)

end MonoidHom.IsSchur

namespace TauCeti.Deformation

open CategoryTheory ArtinLocalAlg MulAction

variable {Λ k G n : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
  [Monoid G] [TopologicalSpace G] [Fintype n] [DecidableEq n]
  {ρbar : G →* GL n k} {A B : ArtinLocalAlg Λ k}

namespace Lift

/-- A strict conjugator fixes a lift of a Schur representation exactly when it is scalar. -/
theorem mem_stabilizer_iff_of_isSchur (ρ : Lift ρbar A) (hρ : ρbar.IsSchur)
    {a : A.strictKernel n} :
    a ∈ stabilizer (A.strictKernel n) ρ ↔
      (a : GL n A.obj.left) ∈ (GeneralLinearGroup.scalar n).range := by
  rw [mem_stabilizer_iff]
  constructor
  · intro ha
    have hs : ρ.toMonoidHom.IsSchur := MonoidHom.IsSchur.of_map
      (A.augmentation : A.obj.left →+* k) A.augmentation_surjective
      (by rw [ρ.map_augmentation_comp']; exact hρ)
    apply hs.mem_range_scalar_of_commute
    intro g
    have h := DFunLike.congr_fun ha g
    rw [smul_apply, mul_inv_eq_iff_eq_mul] at h
    exact h
  · rintro ⟨u, hu⟩
    refine Lift.ext fun g ↦ ?_
    rw [smul_apply, mul_inv_eq_iff_eq_mul, ← hu, GeneralLinearGroup.scalar_commute]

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
  obtain ⟨u, hu⟩ := ((ρ.map f).mem_stabilizer_iff_of_isSchur hρ).mp hb
  obtain ⟨v, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom
    (f.hom.left.hom : A.obj.left →+* B.obj.left) hf (.of_surjective _ hf) u
  have hmap : GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)
      (GeneralLinearGroup.scalar n v) = b := (GeneralLinearGroup.map_scalar _ _).trans hu
  have hv : GeneralLinearGroup.scalar n v ∈ A.strictKernel n := by
    rw [mem_strictKernel_iff, ← map_augmentation_map f, hmap]
    exact mem_strictKernel_iff.mp b.property
  refine ⟨⟨_, hv⟩, (ρ.mem_stabilizer_iff_of_isSchur hρ).mpr ⟨v, rfl⟩, Subtype.ext ?_⟩
  rw [coe_strictKernelMap_apply]
  exact hmap

end Lift

section Pullback

variable {A₁ A₂ : ArtinLocalAlg Λ k} (f : A₁ ⟶ A) (g : A₂ ⟶ A)
  (hg : Function.Surjective g.hom.left.hom)

/-- Compatible strict changes of basis glue to a strict change of basis over the fibre product. -/
theorem ArtinLocalAlg.exists_strictKernelMap_pullback_eq {a : A₁.strictKernel n}
    {b : A₂.strictKernel n} (hab : strictKernelMap n f a = strictKernelMap n g b) :
    ∃ c : (pullback f g hg).strictKernel n, strictKernelMap n (pullbackFst f g hg) c = a ∧
      strictKernelMap n (pullbackSnd f g hg) c = b := by
  have h := congrArg Subtype.val hab
  rw [coe_strictKernelMap_apply, coe_strictKernelMap_apply] at h
  let p := (f.hom.left.hom : A₁.obj.left →+* A.obj.left)
  let q := (g.hom.left.hom : A₂.obj.left →+* A.obj.left)
  -- The underlying ring of the algebra pullback is the ring pullback, and `GL.map` is
  -- `Units.map` of the entrywise ring map. Use the ring-level gluing equivalence.
  let c : GL n (pullback f g hg).obj.left := (p.pullbackGLEquiv q n).symm ⟨(a, b), h⟩
  have hc₁ : GeneralLinearGroup.map ((pullbackFst f g hg).hom.left.hom :
      (pullback f g hg).obj.left →+* A₁.obj.left) c = a := by
    refine Eq.trans ?_
      (RingHom.unitsMap_pullbackFst_pullbackGLEquiv_symm (n := n) p q ⟨(a, b), h⟩)
    exact GeneralLinearGroup.ext fun i j ↦ pullbackFst_hom_left_hom_apply f g hg (c i j)
  have hc₂ : GeneralLinearGroup.map ((pullbackSnd f g hg).hom.left.hom :
      (pullback f g hg).obj.left →+* A₂.obj.left) c = b := by
    refine Eq.trans ?_
      (RingHom.unitsMap_pullbackSnd_pullbackGLEquiv_symm (n := n) p q ⟨(a, b), h⟩)
    exact GeneralLinearGroup.ext fun i j ↦ pullbackSnd_hom_left_hom_apply f g hg (c i j)
  have hc : c ∈ (pullback f g hg).strictKernel n := by
    rw [mem_strictKernel_iff, ← map_augmentation_map (pullbackFst f g hg), hc₁]
    exact mem_strictKernel_iff.mp a.property
  exact ⟨⟨c, hc⟩, Subtype.ext ((coe_strictKernelMap_apply _ _).trans hc₁),
    Subtype.ext ((coe_strictKernelMap_apply _ _).trans hc₂)⟩

/-- Lifts over a fibre product are determined by their two projections. -/
theorem Lift.pullback_ext {ρ ρ' : Lift ρbar (pullback f g hg)}
    (h₁ : ρ.map (pullbackFst f g hg) = ρ'.map (pullbackFst f g hg))
    (h₂ : ρ.map (pullbackSnd f g hg) = ρ'.map (pullbackSnd f g hg)) : ρ = ρ' := by
  refine Lift.ext fun σ ↦ GeneralLinearGroup.ext fun i j ↦
    ArtinLocalAlg.pullback_ext f g hg ?_ ?_
  · simpa using GeneralLinearGroup.ext_iff _ _ |>.mp (DFunLike.congr_fun h₁ σ) i j
  · simpa using GeneralLinearGroup.ext_iff _ _ |>.mp (DFunLike.congr_fun h₂ σ) i j

/-- **Uniqueness of gluing strict classes.** If the residual representation is Schur, two
strict classes over a fibre product with a surjective leg agree as soon as both projections
agree. Taking the two legs to be the same small extension gives injectivity in (H4). -/
theorem StrictClass.pullback_ext_of_isSchur (hρ : ρbar.IsSchur)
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
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, ← Lift.map_smul, hb]
    rw [← hproj ρ, ← Lift.map_smul, ha, hproj]
  rw [← Lift.map_stabilizer_of_isSchur _ hρ g hg] at h
  obtain ⟨d, hd, he⟩ := h
  -- Correct the second conjugator by this stabilizer element, then glue.
  have hab : strictKernelMap n f a = strictKernelMap n g (b * d) := by
    rw [map_mul, he, mul_inv_cancel_left]
  obtain ⟨c, hc₁, hc₂⟩ := exists_strictKernelMap_pullback_eq f g hg hab
  refine ⟨c, Lift.pullback_ext f g hg ?_ ?_⟩
  · rw [Lift.map_smul, hc₁, ha]
  · rw [Lift.map_smul, hc₂, mul_smul, mem_stabilizer_iff.mp hd, hb]

end Pullback

end TauCeti.Deformation
