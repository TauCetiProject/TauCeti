/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Flat
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import TauCeti.RingTheory.Flat.CompletelyFlat.Pi
import TauCeti.RingTheory.Flat.FaithfullyFlat.Reduction

/-!
# Jointly faithfully flat families of maps of prisms

A family of maps of prisms `f i : (A, I) → (B i, J i)` is *jointly faithfully flat* when every
`B i` is `(p, I)`-completely flat over `A` and the product of the reductions `A/(p, I) ⊗ B i` is
faithfully flat over `A/(p, I)`. For a finite family this says that the `A`-module `∏ B i` is
`(p, I)`-completely faithfully flat. These are the covering families of the site of bounded prisms
(Bhatt and Scholze, Corollary 3.12).

Since `(p, I)` lies in the Jacobson radical of `A`, a finite family of flat maps is jointly
faithfully flat exactly when every maximal ideal of `A` generates a proper ideal in some `B i`. In
particular the empty family is jointly faithfully flat exactly over the zero prism, and a family
with a single member exactly when that member is faithfully flat.

## Main definitions

* `TauCeti.Prism.Hom.JointlyFaithfullyFlat`: jointly faithfully flat families of maps of prisms.

## Main results

* `TauCeti.Prism.Hom.jointlyFaithfullyFlat_iff_forall_isMaximal`: the criterion by maximal ideals.
* `TauCeti.Prism.Hom.jointlyFaithfullyFlat_iff_pi`: the criterion by the product module.
* `TauCeti.Prism.Hom.jointlyFaithfullyFlat_iff_of_isEmpty`,
  `TauCeti.Prism.Hom.jointlyFaithfullyFlat_iff_of_unique`: the empty family and families with one
  member.
* `TauCeti.Prism.Hom.jointlyFaithfullyFlat_comp_iff_of_surjective`: independence of the indexing.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2 and Corollary 3.12.
-/

public section

universe u

open scoped TensorProduct

namespace TauCeti.Prism

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] {P : Prism p A}

namespace Hom

open DerivedDeRham

section Map

variable {B : Type u} [CommRing B] [DeltaRing p B] {Q : Prism p B}

/-- For a map of prisms `f : (A, I) → (B, J)` and an ideal `𝔪` of `A`, one has `𝔪 B = B` as
`A`-modules exactly when `𝔪` generates the unit ideal of `B`. -/
theorem smul_top_module_eq_top_iff (f : Hom P Q) (𝔪 : Ideal A) :
    𝔪 • (⊤ : Submodule A f.module) = ⊤ ↔ 𝔪.map f.toRingHom = ⊤ := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  -- The module structure of `f.module` is the one of the algebra structure given by `f`.
  change 𝔪 • (⊤ : Submodule A B) = ⊤ ↔ 𝔪.map (algebraMap A B) = ⊤
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff]

end Map

variable {ι : Type*} {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, DeltaRing p (B i)]
  {Q : ∀ i, Prism p (B i)}

/-- A family of maps of prisms `f i : (A, I) → (B i, J i)` is **jointly faithfully flat** when every
`f i` is flat and the product of the reductions `A/(p, I) ⊗ B i` is faithfully flat over
`A/(p, I)`. -/
def JointlyFaithfullyFlat (f : ∀ i, Hom P (Q i)) : Prop :=
  (∀ i, (f i).IsFlat) ∧ Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A)} ⊔ P.ideal)
    (∀ i, (A ⧸ Ideal.span {(p : A)} ⊔ P.ideal) ⊗[A] (f i).module)

variable {f : ∀ i, Hom P (Q i)}

theorem jointlyFaithfullyFlat_iff : JointlyFaithfullyFlat f ↔
    (∀ i, (f i).IsFlat) ∧ Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A)} ⊔ P.ideal)
      (∀ i, (A ⧸ Ideal.span {(p : A)} ⊔ P.ideal) ⊗[A] (f i).module) :=
  Iff.rfl

/-- The members of a jointly faithfully flat family are flat. -/
theorem JointlyFaithfullyFlat.isFlat (hf : JointlyFaithfullyFlat f) (i : ι) : (f i).IsFlat :=
  hf.1 i

/-- **Criterion by maximal ideals.** A finite family of maps of prisms `(A, I) → (B i, J i)` is
jointly faithfully flat exactly when its members are flat and every maximal ideal of `A` generates a
proper ideal of some `B i`. -/
theorem jointlyFaithfullyFlat_iff_forall_isMaximal [Finite ι] : JointlyFaithfullyFlat f ↔
    (∀ i, (f i).IsFlat) ∧ ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → ∃ i, 𝔪.map (f i).toRingHom ≠ ⊤ := by
  refine and_congr_right fun hflat ↦ ?_
  rw [Module.faithfullyFlat_pi_quotient_tensorProduct_iff P.isDerivedComplete.le_jacobson,
    and_iff_right fun i ↦ (isCompletelyFlatModule_iff.1 ((f i).isFlat_iff.1 (hflat i))).2]
  simp only [ne_eq, smul_top_module_eq_top_iff]

/-- A finite family of maps of prisms `(A, I) → (B i, J i)` is jointly faithfully flat exactly when
the `A`-module `∏ B i` is `(p, I)`-completely faithfully flat. -/
theorem jointlyFaithfullyFlat_iff_pi {ι : Type} [Finite ι] {B : ι → Type u} [∀ i, CommRing (B i)]
    [∀ i, DeltaRing p (B i)] {Q : ∀ i, Prism p (B i)} {f : ∀ i, Hom P (Q i)} :
    JointlyFaithfullyFlat f ↔ IsCompletelyFaithfullyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal)
      (ModuleCat.of A (∀ i, (f i).module)) := by
  simp only [isCompletelyFaithfullyFlatModule_pi_iff, jointlyFaithfullyFlat_iff, isFlat_iff]

/-- Joint faithful flatness of a finite family does not change when the family is reindexed,
possibly with repetitions, along a surjection. -/
theorem jointlyFaithfullyFlat_comp_iff_of_surjective {κ : Type*} [Finite κ] {e : κ → ι}
    (he : Function.Surjective e) :
    JointlyFaithfullyFlat (fun k ↦ f (e k)) ↔ JointlyFaithfullyFlat f := by
  have := Finite.of_surjective e he
  simp only [jointlyFaithfullyFlat_iff_forall_isMaximal, he.forall, he.exists]

/-- A finite family of flat maps of prisms is jointly faithfully flat as soon as a subfamily is. -/
theorem JointlyFaithfullyFlat.of_comp [Finite ι] {κ : Type*} [Finite κ] {e : κ → ι}
    (h : JointlyFaithfullyFlat fun k ↦ f (e k)) (hf : ∀ i, (f i).IsFlat) :
    JointlyFaithfullyFlat f :=
  jointlyFaithfullyFlat_iff_forall_isMaximal.2 ⟨hf, fun 𝔪 h𝔪 ↦
    ((jointlyFaithfullyFlat_iff_forall_isMaximal.1 h).2 𝔪 h𝔪).elim fun k hk ↦ ⟨e k, hk⟩⟩

/-- **The empty family** of maps out of a prism `(A, I)` is jointly faithfully flat exactly when `A`
is the zero ring. -/
theorem jointlyFaithfullyFlat_iff_of_isEmpty [IsEmpty ι] :
    JointlyFaithfullyFlat f ↔ Subsingleton A := by
  rw [jointlyFaithfullyFlat_iff_forall_isMaximal, and_iff_right fun i ↦ isEmptyElim i]
  simp only [IsEmpty.exists_iff]
  refine ⟨fun h ↦ ?_, fun _ 𝔪 h𝔪 ↦ h𝔪.ne_top (Subsingleton.elim _ _)⟩
  by_contra hA
  have := not_subsingleton_iff_nontrivial.1 hA
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal A
  exact h 𝔪 h𝔪

/-- A map of prisms `(A, I) → (B, J)` is faithfully flat exactly when it is flat and every maximal
ideal of `A` generates a proper ideal of `B`. -/
theorem isFaithfullyFlat_iff_forall_isMaximal {B : Type u} [CommRing B] [DeltaRing p B]
    {Q : Prism p B} {f : Hom P Q} : f.IsFaithfullyFlat ↔
      f.IsFlat ∧ ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → 𝔪.map f.toRingHom ≠ ⊤ := by
  rw [isFaithfullyFlat_iff, isCompletelyFaithfullyFlatModule_iff, ← isFlat_iff]
  refine and_congr_right fun hflat ↦ ?_
  let e := LinearEquiv.funUnique Unit (A ⧸ Ideal.span {(p : A)} ⊔ P.ideal)
    ((A ⧸ Ideal.span {(p : A)} ⊔ P.ideal) ⊗[A] f.module)
  have h := Module.faithfullyFlat_pi_quotient_tensorProduct_iff (ι := Unit) (M := fun _ ↦ f.module)
    P.isDerivedComplete.le_jacobson
  rw [and_iff_right fun _ ↦ (isCompletelyFlatModule_iff.1 (f.isFlat_iff.1 hflat)).2] at h
  simp only [ne_eq, smul_top_module_eq_top_iff, exists_const] at h
  refine ⟨fun hff ↦ h.1 (.of_linearEquiv _ _ e), fun hmax ↦ ?_⟩
  have : Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A)} ⊔ P.ideal)
      (Unit → (A ⧸ Ideal.span {(p : A)} ⊔ P.ideal) ⊗[A] f.module) := h.2 hmax
  exact .of_linearEquiv _ _ e.symm

/-- A family with one member is jointly faithfully flat exactly when that member is faithfully
flat. -/
theorem jointlyFaithfullyFlat_iff_of_unique [Unique ι] :
    JointlyFaithfullyFlat f ↔ (f default).IsFaithfullyFlat := by
  rw [jointlyFaithfullyFlat_iff_forall_isMaximal, isFaithfullyFlat_iff_forall_isMaximal]
  simp only [Unique.forall_iff, Unique.exists_iff]

/-- A finite family of flat maps of prisms with a faithfully flat member is jointly faithfully
flat. -/
theorem IsFaithfullyFlat.jointlyFaithfullyFlat [Finite ι] {i : ι} (hi : (f i).IsFaithfullyFlat)
    (hf : ∀ i, (f i).IsFlat) : JointlyFaithfullyFlat f :=
  jointlyFaithfullyFlat_iff_forall_isMaximal.2 ⟨hf, fun 𝔪 h𝔪 ↦
    ⟨i, (isFaithfullyFlat_iff_forall_isMaximal.1 hi).2 𝔪 h𝔪⟩⟩

end Hom

end TauCeti.Prism
