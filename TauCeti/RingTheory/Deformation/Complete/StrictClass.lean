/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Matrix.Schur
public import TauCeti.RingTheory.Deformation.Problem.Complete
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.CategoryTheory.Subfunctor.Image
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RingTheory.AdicCompletion.Chevalley
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Strict classes over complete coefficient rings

Continuous lifts to a complete Noetherian local coefficient algebra admit strict conjugation
by matrices reducing to the identity. Their orbits form the deformation functor on complete
coefficient rings. A deformation problem on Artinian coefficients cuts out a subfunctor:
a class satisfies the problem when its representative satisfies it at every Artinian truncation.
Strict conjugation preserves this condition.

`CompleteLocalAlg.exists_strictKernelTruncation_eq` glues compatible strict matrices over
the truncations. By `ContinuousLift.exists_smul_eq_of_forall_truncation`, two continuous lifts
are strictly conjugate if they are strictly conjugate at every truncation.

The conjugation action follows the Artinian API in `TauCeti.RingTheory.Deformation.Lift`, and it
commutes with the restriction `TauCeti.Deformation.ContinuousLift.restrict` along a continuous
homomorphism.
Continuity is checked at each truncation, using the existing `ContinuousLift` interface.

## References

* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*,
  Invent. Math. 178 (2009), §4.1.
-/

public section

open CategoryTheory Matrix

universe u v w w' x

namespace TauCeti.Deformation

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]

namespace CompleteLocalAlg

variable (n) in
/-- The strict kernel of a complete coefficient algebra: matrices reducing to the identity. -/
def strictKernel (A : CompleteLocalAlg Λ k) : Subgroup (GL n A.obj.left) :=
  (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)).ker

@[simp]
theorem mem_strictKernel_iff {A : CompleteLocalAlg Λ k} {a : GL n A.obj.left} :
    a ∈ A.strictKernel n ↔ GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) a = 1 :=
  MonoidHom.mem_ker

@[simp]
theorem augmentation_strictKernel_apply {A : CompleteLocalAlg Λ k} (a : A.strictKernel n)
    (i j : n) :
    A.augmentation (a.val i j) = (1 : Matrix n n k) i j := by
  have h := congrArg (fun g : GL n k ↦ g i j) (mem_strictKernel_iff.mp a.property)
  simpa only [GeneralLinearGroup.map_apply, RingHom.coe_coe, GeneralLinearGroup.coe_one] using h

variable (n) in
/-- Entrywise pushforward of strict matrices along a morphism of complete coefficient algebras. -/
def strictKernelMap {A B : CompleteLocalAlg Λ k} (f : A ⟶ B) :
    A.strictKernel n →* B.strictKernel n :=
  ((GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)).comp
    (A.strictKernel n).subtype).codRestrict _ fun a ↦ by
      rw [mem_strictKernel_iff, MonoidHom.comp_apply, Subgroup.subtype_apply,
        map_augmentation_map]
      exact a.property

@[simp]
theorem coe_strictKernelMap_apply {A B : CompleteLocalAlg Λ k} (f : A ⟶ B)
    (a : A.strictKernel n) : (strictKernelMap n f a : GL n B.obj.left) =
      GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) a :=
  (rfl)

@[simp]
theorem strictKernelMap_id {A : CompleteLocalAlg Λ k} (a : A.strictKernel n) :
    strictKernelMap n (𝟙 A) a = a :=
  Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by simp

theorem strictKernelMap_comp {A B C : CompleteLocalAlg Λ k} (f : A ⟶ B) (g : B ⟶ C)
    (a : A.strictKernel n) :
    strictKernelMap n (f ≫ g) a = strictKernelMap n g (strictKernelMap n f a) :=
  Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by simp

/-- Reduction of a strict matrix to an Artinian truncation. -/
noncomputable def strictKernelTruncation {A : CompleteLocalAlg Λ k} (a : A.strictKernel n)
    (m : ℕ) : (A.truncation m).strictKernel n :=
  ⟨GeneralLinearGroup.map
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A.obj.left ^ (m + 1))) a,
    (ArtinLocalAlg.mem_strictKernel_iff (A := A.truncation m)).mpr <|
      GeneralLinearGroup.ext fun i j ↦ by
        -- The truncation carrier is the quotient ring, through the coefficient-category wrapper.
        erw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply,
          A.augmentation_truncation_mk]
        exact congrArg (fun b : GL n k ↦ b i j)
          (CompleteLocalAlg.mem_strictKernel_iff.mp a.property)⟩

@[simp]
theorem coe_strictKernelTruncation {A : CompleteLocalAlg Λ k} (a : A.strictKernel n) (m : ℕ) :
    (strictKernelTruncation a m : GL n (A.truncation m).obj.left) =
      GeneralLinearGroup.map
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A.obj.left ^ (m + 1))) a :=
  (rfl)

variable {A B : CompleteLocalAlg Λ k}

/-- Reduction of strict matrices preserves multiplication. -/
@[simp]
theorem strictKernelTruncation_mul (a b : A.strictKernel n) (m : ℕ) :
    strictKernelTruncation (a * b) m = strictKernelTruncation a m * strictKernelTruncation b m := by
  apply Subtype.ext
  -- The truncation carrier is the quotient on which the general linear group map acts.
  simp only [Subgroup.coe_mul, coe_strictKernelTruncation]
  exact map_mul _ _ _

/-- Reduction of strict matrices is natural in the coefficient algebra. -/
@[simp]
theorem strictKernelMap_truncationHom_strictKernelTruncation (a : A.strictKernel n)
    (f : A ⟶ B) {m l : ℕ} (h : m ≤ l) :
    ArtinLocalAlg.strictKernelMap n (truncationHom f h) (strictKernelTruncation a l) =
      strictKernelTruncation (strictKernelMap n f a) m := by
  refine Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ ?_
  simp only [ArtinLocalAlg.coe_strictKernelMap_apply, coe_strictKernelTruncation,
    coe_strictKernelMap_apply, GeneralLinearGroup.map_apply]
  exact truncationHom_hom_left_hom_mk f h _

/-- Reduction of a strict matrix commutes with the transition maps. -/
@[simp]
theorem strictKernelMap_truncationMap_strictKernelTruncation (a : A.strictKernel n)
    {m l : ℕ} (h : m ≤ l) :
    ArtinLocalAlg.strictKernelMap n (A.truncationMap h) (strictKernelTruncation a l) =
      strictKernelTruncation a m := by
  refine Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ ?_
  simp only [ArtinLocalAlg.coe_strictKernelMap_apply, coe_strictKernelTruncation,
    GeneralLinearGroup.map_apply]
  exact A.truncationMap_hom_left_hom_mk h _

-- In the separation and gluing proofs below, the carrier of A.truncation m is definitionally
-- A.obj.left ⧸ 𝔪 ^ (m + 1). Thus the matrix equalities over the quotient also hold over the
-- truncation, where we can apply its augmentation.
/-- All truncations together distinguish strict matrices. -/
theorem strictKernel_ext_of_truncation {a b : A.strictKernel n}
    (h : ∀ m, strictKernelTruncation a m = strictKernelTruncation b m) : a = b := by
  refine Subtype.ext <| Units.ext <| matrix_eq_of_forall_map_mk_eq fun m ↦ ?_
  have hm := congrArg (fun c : (A.truncation m).strictKernel n ↦ c.val.val) (h m)
  simp only [coe_strictKernelTruncation, GeneralLinearGroup.val_map_apply] at hm
  exact hm

/-- A matrix reducing to the identity is automatically invertible and strict. -/
theorem exists_strictKernel_of_augmentation_eq_one (M : Matrix n n A.obj.left)
    (h : ∀ i j, A.augmentation (M i j) = (1 : Matrix n n k) i j) :
    ∃ a : A.strictKernel n, a.val.val = M := by
  let : IsLocalHom A.augmentation.toRingHom := .of_surjective _ A.augmentation_surjective
  have hu := (Matrix.isUnit_map_iff A.augmentation.toRingHom M).mp
    ((show M.map A.augmentation.toRingHom = 1 from Matrix.ext h).symm ▸ isUnit_one)
  exact ⟨⟨hu.unit, mem_strictKernel_iff.mpr (GeneralLinearGroup.ext fun i j ↦ by
    rw [GeneralLinearGroup.map_apply]
    exact h i j)⟩, rfl⟩

/-- A compatible sequence of strict matrices comes from a strict matrix over the complete
ring. -/
theorem exists_strictKernelTruncation_eq (a : ∀ m, (A.truncation m).strictKernel n)
    (ha : ∀ ⦃m l : ℕ⦄ (h : m ≤ l),
      ArtinLocalAlg.strictKernelMap n (A.truncationMap h) (a l) = a m) :
    ∃ b : A.strictKernel n, ∀ m, strictKernelTruncation b m = a m := by
  obtain ⟨M, hM⟩ := exists_map_mk_eq (A := A) (fun m ↦ (a m).val.val)
    (fun _ _ h ↦ by
      have he := congrArg (fun c ↦ c.val.val) (ha h)
      simpa only [ArtinLocalAlg.coe_strictKernelMap_apply,
        GeneralLinearGroup.val_map_apply, RingHom.coe_coe] using he)
  obtain ⟨b, hb⟩ := exists_strictKernel_of_augmentation_eq_one (A := A) M fun i j ↦ by
    rw [← A.augmentation_truncation_mk 0]
    exact (congrArg (A.truncation 0).augmentation (congrFun₂ (hM 0) i j)).trans
      (ArtinLocalAlg.mem_strictKernel_iff_apply.mp (a 0).property i j)
  refine ⟨b, fun m ↦ Subtype.ext <| Units.ext ?_⟩
  rw [coe_strictKernelTruncation, GeneralLinearGroup.val_map_apply, hb]
  exact hM m

end CompleteLocalAlg

namespace ArtinLocalAlg

variable {A : ArtinLocalAlg Λ k}

/-- Passing from an Artinian coefficient algebra to its complete-coefficient object does not
change its strict kernel. -/
def strictKernelEquivComplete (A : ArtinLocalAlg Λ k) :
    A.strictKernel n ≃* ((toCompleteLocalAlg Λ k).obj A).strictKernel n where
  toFun a := ⟨(a : GL n A.obj.left), by
    -- The inclusion preserves the coefficient carrier.
    erw [CompleteLocalAlg.mem_strictKernel_iff, augmentation_toCompleteLocalAlg_obj]
    exact (ArtinLocalAlg.mem_strictKernel_iff.mp a.property)⟩
  invFun a := ⟨(a : GL n ((toCompleteLocalAlg Λ k).obj A).obj.left), by
    -- The inclusion preserves the coefficient carrier.
    erw [ArtinLocalAlg.mem_strictKernel_iff, ← augmentation_toCompleteLocalAlg_obj]
    exact (CompleteLocalAlg.mem_strictKernel_iff.mp a.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_strictKernelEquivComplete (a : A.strictKernel n) :
    (strictKernelEquivComplete A a : GL n ((toCompleteLocalAlg Λ k).obj A).obj.left) =
      (a : GL n A.obj.left) := (rfl)

@[simp]
theorem coe_strictKernelEquivComplete_symm
    (a : ((toCompleteLocalAlg Λ k).obj A).strictKernel n) :
    ((strictKernelEquivComplete A).symm a : GL n A.obj.left) =
      (a : GL n ((toCompleteLocalAlg Λ k).obj A).obj.left) := (rfl)

end ArtinLocalAlg

/-- Pushing a strict matrix to a truncation agrees with reducing it and then viewing
the Artinian coefficient algebra as complete. -/
@[simp]
theorem CompleteLocalAlg.strictKernelMap_toTruncation {A : CompleteLocalAlg Λ k}
    (a : A.strictKernel n) (m : ℕ) :
    CompleteLocalAlg.strictKernelMap n (A.toTruncation m) a =
      ArtinLocalAlg.strictKernelEquivComplete _ (CompleteLocalAlg.strictKernelTruncation a m) := by
  refine Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ ?_
  -- The inclusion of the Artinian quotient into complete algebras preserves its carrier.
  simp only [CompleteLocalAlg.coe_strictKernelMap_apply,
    ArtinLocalAlg.coe_strictKernelEquivComplete, CompleteLocalAlg.coe_strictKernelTruncation,
    GeneralLinearGroup.map_apply, RingHom.coe_coe]
  exact A.toTruncation_hom_left_hom_apply m _

variable {G : Type w} [Monoid G] [TopologicalSpace G]
  {H : Type w'} [Monoid H] [TopologicalSpace H]
  {ρbar : G →* GL n k} {A B C : CompleteLocalAlg Λ k}

namespace ContinuousLift

/-- Strict conjugation of a continuous lift, continuous at every Artinian truncation. -/
instance : SMul (A.strictKernel n) (ContinuousLift ρbar A) where
  smul a ρ := ρ.conj a fun g ↦ by simp [CompleteLocalAlg.mem_strictKernel_iff.mp a.property]

@[simp]
theorem smul_apply (a : A.strictKernel n) (ρ : ContinuousLift ρbar A) (g : G) :
    (a • ρ) g = a * ρ g * (a : GL n A.obj.left)⁻¹ :=
  ρ.conj_apply _ _ g

instance : MulAction (A.strictKernel n) (ContinuousLift ρbar A) where
  one_smul ρ := ext fun g ↦ by simp
  mul_smul a b ρ := ext fun g ↦ by simp [mul_assoc]

open MulAction CompleteLocalAlg

/-- A scalar strict conjugator fixes every continuous lift. -/
theorem scalar_mem_stabilizer (ρ : ContinuousLift ρbar A) {a : A.strictKernel n}
    {u : A.obj.leftˣ} (hu : GeneralLinearGroup.scalar n u = a) :
    a ∈ stabilizer (A.strictKernel n) ρ := by
  rw [mem_stabilizer_iff]
  refine ContinuousLift.ext fun g ↦ ?_
  rw [smul_apply, mul_inv_eq_iff_eq_mul, ← hu, GeneralLinearGroup.scalar_commute]

/-- A strict conjugator fixes a lift of a Schur representation exactly when it is the scalar
matrix of a principal unit. This also holds in rank zero, where one can take the unit `1`. -/
theorem mem_stabilizer_iff_of_isSchur (ρ : ContinuousLift ρbar A) (hρ : ρbar.IsSchur)
    {a : A.strictKernel n} :
    a ∈ stabilizer (A.strictKernel n) ρ ↔
      ∃ u : (IsLocalRing.maximalIdeal A.obj.left).principalUnitGroup,
        GeneralLinearGroup.scalar n u.val = a := by
  rw [mem_stabilizer_iff]
  constructor
  · intro ha
    rcases isEmpty_or_nonempty n with h | h
    · exact ⟨1, Subsingleton.elim _ _⟩
    let : IsLocalHom (A.augmentation : A.obj.left →+* k) :=
      .of_surjective _ A.augmentation_surjective
    have hs : ρ.toMonoidHom.IsSchur := MonoidHom.IsSchur.of_map
      (A.augmentation : A.obj.left →+* k) (by rw [ρ.map_augmentation_comp']; exact hρ)
    have hc (g : G) : Commute (a : GL n A.obj.left) (ρ g) := by
      have he := DFunLike.congr_fun ha g
      rw [smul_apply, mul_inv_eq_iff_eq_mul] at he
      exact he
    obtain ⟨u, hu⟩ := hs.mem_range_scalar_of_commute hc
    refine ⟨⟨u, ?_⟩, hu⟩
    rw [← A.ker_augmentation, Ideal.principalUnitGroup_ker, MonoidHom.mem_ker]
    apply GeneralLinearGroup.scalar_injective (n := n)
    have he := mem_strictKernel_iff.mp a.property
    rw [← hu, GeneralLinearGroup.map_scalar] at he
    rw [map_one]
    exact he
  · rintro ⟨u, hu⟩
    exact mem_stabilizer_iff.mp (ρ.scalar_mem_stabilizer hu)

open _root_.IsLocalRing

/-- Intertwiners modulo the indicated power of the maximal ideal. -/
private def intertwinerMod (ρ σ : ContinuousLift ρbar A) (m : ℕ) :
    Submodule A.obj.left (Matrix n n A.obj.left) :=
  ⨅ g, (maximalIdeal A.obj.left ^ (m + 1) •
      (⊤ : Submodule A.obj.left (Matrix n n A.obj.left))).comap
    (LinearMap.mulRight A.obj.left (ρ g).val - LinearMap.mulLeft A.obj.left (σ g).val)

private theorem mem_intertwinerMod_iff {ρ σ : ContinuousLift ρbar A} {m : ℕ}
    {M : Matrix n n A.obj.left} :
    M ∈ intertwinerMod ρ σ m ↔ ∀ g,
      (M * (ρ g).val).map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1))) =
        ((σ g).val * M).map (Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1))) := by
  simp only [intertwinerMod, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply, ← Ideal.Quotient.ker_mapMatrix_mkₐ,
    LinearMap.sub_mem_ker_iff, AlgHom.toLinearMap_apply, AlgHom.mapMatrix_apply,
    Ideal.Quotient.mkₐ_eq_mk]

-- The carrier of A.truncation m is definitionally A.obj.left ⧸ 𝔪 ^ (m + 1), so both the
-- conjugacy equation and the augmentation apply directly to the entries reduced by q.
/-- Lifting a strict conjugator entrywise gives an approximate intertwiner. -/
private theorem exists_mem_intertwinerMod {ρ σ : ContinuousLift ρbar A} (m : ℕ)
    (a : (A.truncation m).strictKernel n) (ha : a • ρ.truncation m = σ.truncation m) :
    ∃ M ∈ intertwinerMod ρ σ m, ∀ i j, A.augmentation (M i j) = (1 : Matrix n n k) i j := by
  let q := Ideal.Quotient.mk (maximalIdeal A.obj.left ^ (m + 1))
  obtain ⟨M, hM⟩ := Matrix.map_surjective (f := q) Ideal.Quotient.mk_surjective a.val.val
  dsimp only at hM
  refine ⟨M, mem_intertwinerMod_iff.mpr fun g ↦ ?_, fun i j ↦ ?_⟩
  · have he := DFunLike.congr_fun ha g
    rw [Lift.smul_apply, mul_inv_eq_iff_eq_mul, truncation_apply_eq_map,
      truncation_apply_eq_map] at he
    -- Regard entrywise quotient reduction as a ring map on matrices to use multiplicativity.
    change q.mapMatrix (M * (ρ g).val) = q.mapMatrix ((σ g).val * M)
    rw [map_mul, map_mul, RingHom.mapMatrix_apply, hM]
    exact congrArg Units.val he
  · rw [← A.augmentation_truncation_mk m]
    exact (congrArg (A.truncation m).augmentation (congrFun₂ hM i j)).trans
      (ArtinLocalAlg.mem_strictKernel_iff_apply.mp a.property i j)

/-- Strict conjugacy at every truncation implies strict conjugacy over the complete ring.
The conjugators at different levels need not be compatible. -/
theorem exists_smul_eq_of_forall_truncation {ρ σ : ContinuousLift ρbar A}
    (h : ∀ m, ∃ a : (A.truncation m).strictKernel n, a • ρ.truncation m = σ.truncation m) :
    ∃ a : A.strictKernel n, a • ρ = σ := by
  have hd : Directed (· ≥ ·) (intertwinerMod ρ σ) :=
    Antitone.directed_ge fun _ _ h ↦ iInf_mono fun _ ↦
      Submodule.comap_mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.succ_le_succ h)))
  have : IsPrecomplete (maximalIdeal A.obj.left) (Matrix n n A.obj.left) := .of_finite _ _
  obtain ⟨m, hm⟩ := hd.exists_le_iInf_sup_pow_smul_top 1
  obtain ⟨a, ha⟩ := h m
  obtain ⟨M, hM, hres⟩ := exists_mem_intertwinerMod m a ha
  rw [pow_one] at hm
  obtain ⟨N, hN, E, hE, rfl⟩ := Submodule.mem_sup.mp (hm hM)
  obtain ⟨b, hb⟩ := exists_strictKernel_of_augmentation_eq_one (A := A) N fun i j ↦ by
    have hz : A.augmentation (E i j) = 0 :=
      augmentation_eq_zero_iff.mpr ((Matrix.mem_ideal_smul_top_iff _).mp hE i j)
    simpa only [Matrix.add_apply, map_add, hz, add_zero] using hres i j
  refine ⟨b, ext fun g ↦ ?_⟩
  rw [smul_apply, mul_inv_eq_iff_eq_mul]
  rw [← Units.val_inj, Units.val_mul, Units.val_mul, hb]
  exact matrix_eq_of_forall_map_mk_eq fun l ↦
    mem_intertwinerMod_iff.mp ((Submodule.mem_iInf _).mp hN l) g

/-- Pushforward intertwines strict conjugation with the induced map of strict kernels. -/
theorem map_smul (f : A ⟶ B) (a : A.strictKernel n) (ρ : ContinuousLift ρbar A) :
    map f (a • ρ) = CompleteLocalAlg.strictKernelMap n f a • map f ρ :=
  ext fun g ↦ by simp

/-- Strict conjugation commutes with reduction to an Artinian truncation. -/
@[simp]
theorem truncation_smul (a : A.strictKernel n) (ρ : ContinuousLift ρbar A) (m : ℕ) :
    (a • ρ).truncation m = CompleteLocalAlg.strictKernelTruncation a m • ρ.truncation m := by
  apply Lift.ext
  intro g
  -- `erw` identifies the truncation carrier with its defining quotient ring.
  erw [truncation_apply_eq_map, smul_apply, Lift.smul_apply,
    CompleteLocalAlg.coe_strictKernelTruncation, truncation_apply_eq_map]
  simp only [map_mul, map_inv]
  rfl

@[simp]
theorem restrict_smul (ι : H →ₜ* G) (a : A.strictKernel n) (ρ : ContinuousLift ρbar A) :
    (a • ρ).restrict ι = a • ρ.restrict ι :=
  ext fun _ ↦ by rw [restrict_apply, smul_apply, smul_apply, restrict_apply]

end ContinuousLift

open ArtinLocalAlg in
/-- The Artinian comparison intertwines strict conjugation of lifts. -/
theorem Lift.equivContinuousLift_smul {A : ArtinLocalAlg Λ k} (a : A.strictKernel n)
    (ρ : Lift ρbar A) :
    equivContinuousLift (a • ρ) = strictKernelEquivComplete A a • equivContinuousLift ρ := by
  apply ContinuousLift.ext
  intro g
  have he (σ : Lift ρbar A) : equivContinuousLift σ g = σ g :=
    GeneralLinearGroup.ext fun i j ↦ equivContinuousLift_apply σ g i j
  -- The Artinian inclusion preserves the carrier, hence also GL multiplication and inversion.
  rw [he, ContinuousLift.smul_apply, coe_strictKernelEquivComplete, he]
  exact smul_apply a ρ g

/-- Strict classes of continuous lifts over a complete coefficient algebra. -/
-- Exposed so downstream quotient constructions can use the orbit relation.
@[expose] def ContinuousStrictClass (ρbar : G →* GL n k) (A : CompleteLocalAlg Λ k) :=
  MulAction.orbitRel.Quotient (A.strictKernel n) (ContinuousLift ρbar A)

namespace ContinuousStrictClass

/-- The strict class of a continuous lift. -/
def mk (ρ : ContinuousLift ρbar A) : ContinuousStrictClass ρbar A := Quotient.mk'' ρ

/-- The named strict-class constructor agrees with the orbit-quotient constructor. -/
theorem mk_eq_quotient_mk (ρ : ContinuousLift ρbar A) : mk ρ = Quotient.mk'' ρ := (rfl)

theorem mk_surjective :
    Function.Surjective (mk : ContinuousLift ρbar A → ContinuousStrictClass ρbar A) :=
  Quotient.mk''_surjective

/-- Equality of classes is strict conjugacy over the complete ring itself. -/
theorem mk_eq_mk_iff {ρ ρ' : ContinuousLift ρbar A} :
    mk ρ = mk ρ' ↔ ∃ a : A.strictKernel n, a • ρ = ρ' := by
  refine Quotient.eq''.trans ?_
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]

@[simp]
theorem mk_smul (a : A.strictKernel n) (ρ : ContinuousLift ρbar A) : mk (a • ρ) = mk ρ :=
  (mk_eq_mk_iff.mpr ⟨a, rfl⟩).symm

/-- Descent of a strictly conjugation-invariant function on continuous lifts. -/
def lift {β : Sort*} (f : ContinuousLift ρbar A → β)
    (hf : ∀ (a : A.strictKernel n) ρ, f (a • ρ) = f ρ) : ContinuousStrictClass ρbar A → β :=
  Quotient.lift f fun _ _ h ↦ by
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact hf a _

@[simp]
theorem lift_mk {β : Sort*} (f : ContinuousLift ρbar A → β)
    (hf : ∀ (a : A.strictKernel n) ρ, f (a • ρ) = f ρ) (ρ : ContinuousLift ρbar A) :
    lift f hf (mk ρ) = f ρ :=
  (rfl)

/-- The descent of an invariant function to continuous strict classes is unique. -/
theorem lift_unique {β : Sort*} (f : ContinuousLift ρbar A → β)
    (hf : ∀ (a : A.strictKernel n) ρ, f (a • ρ) = f ρ)
    (g : ContinuousStrictClass ρbar A → β) (hg : ∀ ρ, g (mk ρ) = f ρ) :
    g = lift f hf :=
  funext fun c ↦ by
    obtain ⟨ρ, rfl⟩ := mk_surjective c
    exact hg ρ

/-- Pushforward of strict classes along complete coefficient morphisms. -/
def map (f : A ⟶ B) : ContinuousStrictClass ρbar A → ContinuousStrictClass ρbar B :=
  lift (fun ρ ↦ mk (ρ.map f)) fun a ρ ↦ by rw [ContinuousLift.map_smul, mk_smul]

@[simp]
theorem map_mk (f : A ⟶ B) (ρ : ContinuousLift ρbar A) : map f (mk ρ) = mk (ρ.map f) :=
  (rfl)

@[simp]
theorem map_id (c : ContinuousStrictClass ρbar A) : map (𝟙 A) c = c := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  simp

theorem map_comp (f : A ⟶ B) (f' : B ⟶ C) (c : ContinuousStrictClass ρbar A) :
    map (f ≫ f') c = map f' (map f c) := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  simp [ContinuousLift.map_comp]

/-- Restrict a continuous deformation along a continuous homomorphism. -/
def restrict (ι : H →ₜ* G) :
    ContinuousStrictClass ρbar A → ContinuousStrictClass (ρbar.comp (ι : H →* G)) A :=
  lift (fun ρ ↦ mk (ρ.restrict ι)) fun a ρ ↦ by rw [ContinuousLift.restrict_smul, mk_smul]

@[simp]
theorem restrict_mk (ι : H →ₜ* G) (ρ : ContinuousLift ρbar A) :
    (mk ρ).restrict ι = mk (ρ.restrict ι) := (rfl)

@[simp]
theorem restrict_id (c : ContinuousStrictClass ρbar A) :
    c.restrict (ContinuousMonoidHom.id G) = c := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  simp

@[simp]
theorem restrict_restrict {H' : Type*} [Monoid H'] [TopologicalSpace H']
    (ι : H →ₜ* G) (ι' : H' →ₜ* H) (c : ContinuousStrictClass ρbar A) :
    (c.restrict ι).restrict ι' = c.restrict (ι.comp ι') := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  simp

theorem restrict_map (ι : H →ₜ* G) (f : A ⟶ B) (c : ContinuousStrictClass ρbar A) :
    (c.map f).restrict ι = (c.restrict ι).map f := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  simp [ContinuousLift.restrict_map]

end ContinuousStrictClass

/-- The deformation functor on complete coefficient algebras, using continuous lifts. -/
-- Exposed so its object types are continuous strict classes in downstream statements.
@[expose] def continuousStrictClassFunctor (Λ : Type u) [CommRing Λ] [Algebra Λ k]
    (ρbar : G →* GL n k) : CompleteLocalAlg Λ k ⥤ Type (max w v x) where
  obj A := ContinuousStrictClass ρbar A
  map f := TypeCat.ofHom (ContinuousStrictClass.map f)
  map_id _ := by ext c : 3; exact ContinuousStrictClass.map_id c
  map_comp _ _ := by ext c : 3; exact ContinuousStrictClass.map_comp _ _ c

@[simp]
theorem continuousStrictClassFunctor_obj (Λ : Type u) [CommRing Λ] [Algebra Λ k]
    (ρbar : G →* GL n k) (A : CompleteLocalAlg Λ k) :
    (continuousStrictClassFunctor Λ ρbar).obj A = ContinuousStrictClass ρbar A := (rfl)

@[simp]
theorem continuousStrictClassFunctor_map_apply (Λ : Type u) [CommRing Λ] [Algebra Λ k]
    (ρbar : G →* GL n k) {A B : CompleteLocalAlg Λ k} (f : A ⟶ B)
    (c : ContinuousStrictClass ρbar A) :
    (continuousStrictClassFunctor Λ ρbar).map f c = ContinuousStrictClass.map f c := (rfl)

/-- The natural quotient from continuous lifts to their strict classes. -/
def toContinuousStrictClass (Λ : Type u) [CommRing Λ] [Algebra Λ k] (ρbar : G →* GL n k) :
    continuousLiftFunctor Λ ρbar ⟶ continuousStrictClassFunctor Λ ρbar where
  app A := TypeCat.ofHom ContinuousStrictClass.mk

@[simp]
theorem toContinuousStrictClass_app_apply (Λ : Type u) [CommRing Λ] [Algebra Λ k]
    (ρbar : G →* GL n k) (A : CompleteLocalAlg Λ k) (ρ : ContinuousLift ρbar A) :
    (toContinuousStrictClass Λ ρbar).app A ρ = ContinuousStrictClass.mk ρ := (rfl)

namespace DeformationProblem

variable (D : DeformationProblem Λ ρbar)

/-- Satisfaction of a deformation problem is invariant under strict conjugation over a complete
coefficient ring. -/
theorem smul_mem_continuousLiftSubfunctor_obj_iff (a : A.strictKernel n)
    {ρ : ContinuousLift ρbar A} :
    a • ρ ∈ D.continuousLiftSubfunctor.obj A ↔ ρ ∈ D.continuousLiftSubfunctor.obj A := by
  simp only [mem_continuousLiftSubfunctor_obj_iff, ContinuousLift.truncation_smul,
    D.smul_mem_iff]

/-- A determinant condition on every Artinian truncation is the determinant condition over
the complete ring. -/
theorem mem_fixedDet_continuousLiftSubfunctor_obj_iff (χ : G →* Λˣ)
    (hχ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g))
    {ρ : ContinuousLift ρbar A} :
    ρ ∈ (fixedDet χ hχ).continuousLiftSubfunctor.obj A ↔
      ∀ g, GeneralLinearGroup.det (ρ g) = Units.map (algebraMap Λ A.obj.left) (χ g) := by
  simp only [mem_continuousLiftSubfunctor_obj_iff, mem_fixedDet_obj_iff, mem_fixedDetLifts_iff]
  constructor
  · intro h g
    apply Units.ext
    apply CompleteLocalAlg.eq_of_forall_toTruncation_eq
    intro m
    have hm := congrArg Units.val (h m g)
    -- The truncation carrier and the quotient ring coincide.
    erw [ContinuousLift.truncation_apply_eq_map, GeneralLinearGroup.map_det] at hm
    exact ((A.toTruncation_hom_left_hom_apply m _).trans hm).trans
      ((A.toTruncation m).hom.left.hom.commutes (χ g : Λ)).symm
  · intro h m g
    -- The truncation carrier and the quotient ring coincide.
    erw [ContinuousLift.truncation_apply_eq_map, GeneralLinearGroup.map_det, h g]
    apply Units.ext
    exact (Ideal.Quotient.mkₐ Λ _).commutes (χ g : Λ)

/-- Strict classes satisfying `D` over complete coefficient algebras. -/
def continuousStrictClassSubfunctor : Subfunctor (continuousStrictClassFunctor Λ ρbar) :=
  D.continuousLiftSubfunctor.image (toContinuousStrictClass Λ ρbar)

/-- Inclusion of deformation problems induces inclusion on their continuous strict classes. -/
theorem continuousStrictClassSubfunctor_mono {E : DeformationProblem Λ ρbar} (h : D ≤ E) :
    D.continuousStrictClassSubfunctor ≤ E.continuousStrictClassSubfunctor :=
  (Subfunctor.gc_image_preimage (toContinuousStrictClass Λ ρbar)).monotone_l
    (continuousLiftSubfunctor_le_iff.mpr h)

/-- If `ρ` represents the universal strict class, its base change along `f`
represents the strict class classified by `f`. -/
theorem mk_map_eq_homEquiv {R : CompleteLocalAlg Λ k}
    (e : D.continuousStrictClassSubfunctor.toFunctor.CorepresentableBy R)
    (ρ : ContinuousLift ρbar R) (hρ : ContinuousStrictClass.mk ρ = (e.homEquiv (𝟙 R)).val)
    (f : R ⟶ A) :
    ContinuousStrictClass.mk (ρ.map f) = (e.homEquiv f).val := by
  rw [e.homEquiv_eq f, ← ContinuousStrictClass.map_mk, hρ]
  exact (continuousStrictClassFunctor_map_apply Λ ρbar f _).symm

/-- Every representative of a strict class satisfies the same deformation problems. -/
@[simp]
theorem mk_mem_continuousStrictClassSubfunctor_obj_iff {ρ : ContinuousLift ρbar A} :
    ContinuousStrictClass.mk ρ ∈ D.continuousStrictClassSubfunctor.obj A ↔
      ρ ∈ D.continuousLiftSubfunctor.obj A := by
  rw [continuousStrictClassSubfunctor, Subfunctor.image_obj]
  refine ⟨?_, fun h ↦ ⟨ρ, h, rfl⟩⟩
  rintro ⟨ρ', hρ', h⟩
  obtain ⟨a, rfl⟩ := ContinuousStrictClass.mk_eq_mk_iff.mp h
  exact (D.smul_mem_continuousLiftSubfunctor_obj_iff a).mpr hρ'

/-- A continuous strict class satisfies a pulled-back problem exactly when its restriction
satisfies the original problem. -/
@[simp]
theorem mem_comap_continuousStrictClassSubfunctor_obj_iff (ι : H →ₜ* G)
    (D' : DeformationProblem Λ (ρbar.comp (ι : H →* G))) {c : ContinuousStrictClass ρbar A} :
    c ∈ (D'.comap ι).continuousStrictClassSubfunctor.obj A ↔
      c.restrict ι ∈ D'.continuousStrictClassSubfunctor.obj A := by
  obtain ⟨ρ, rfl⟩ := ContinuousStrictClass.mk_surjective c
  rw [ContinuousStrictClass.restrict_mk, mk_mem_continuousStrictClassSubfunctor_obj_iff,
    mk_mem_continuousStrictClassSubfunctor_obj_iff, mem_comap_continuousLiftSubfunctor_obj_iff]

end DeformationProblem

end TauCeti.Deformation
