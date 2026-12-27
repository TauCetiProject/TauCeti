/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete
public import TauCeti.RingTheory.AdicCompletion.Flat.Reduction
public import TauCeti.RingTheory.Prismatic.Flat.Basic
public import TauCeti.RingTheory.Prismatic.Orientation
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.CompletelyFlat
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.AdicCompletion.Regular.Flat
import TauCeti.RingTheory.Flat.CompletelyFlat.Quotient
import TauCeti.RingTheory.Prismatic.Bounded

/-!
# Flat maps out of bounded prisms

Let `(A, I)` be a bounded prism. A `(p, I)`-completely flat and derived `(p, I)`-complete object `M`
of `D(A)` is an `A`-module in degree zero. This module is classically `(p, I)`-adically complete,
has no `I ^ n`-torsion, and `M ⧸ I ^ n M` has bounded `p`-power torsion for every `n`
(Bhatt and Scholze, Lemma 3.7 (2)).

Consequently `(p, I)`-completely (faithfully) flat and derived `(p, I)`-complete `δ`-algebras `B`
over `A` are the same as (faithfully) flat maps of prisms `(A, I) → (B, J)`: the ideal is `J = I B`,
the prism `(B, I B)` is bounded, and maps of `δ`-algebras are maps of prisms
(`TauCeti.Prism.Hom.ofComp`); see Bhatt and Scholze, Lemma 3.7 (3). The printed statements omit the
hypothesis that `M` and `B` are derived `(p, I)`-complete, which their proofs use and without which
they are false.

## Main results

* `TauCeti.Prism.IsBounded.nonempty_iso_singleFunctor_homology`: completely flat complexes are
  modules.
* `TauCeti.Prism.IsBounded.isCompletelyFlatModule_homology`: these modules are completely flat.
* `TauCeti.Prism.IsBounded.isAdicComplete_of_isCompletelyFlatModule`,
  `TauCeti.Prism.IsBounded.eq_zero_of_forall_mem_pow_smul_eq_zero`,
  `TauCeti.Prism.IsBounded.exists_forall_pow_smul_mem_pow_smul_top`: the properties of these
  modules.
* `TauCeti.Prism.Hom.IsFlat.isBounded`: the target of a flat map out of a bounded prism is bounded.
* `TauCeti.Prism.IsBounded.exists_hom_isFlat_iff`,
  `TauCeti.Prism.IsBounded.exists_hom_isFaithfullyFlat_iff`: which `δ`-maps `A → B` underlie
  (faithfully) flat maps of prisms.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 3.7.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w w' u

namespace TauCeti.Prism

open DerivedDeRham DeltaRing

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] {P : Prism p A}

namespace IsBounded

/-! ### Completely flat complexes and modules -/

/-- **Completely flat complexes over a bounded prism are discrete** (Bhatt and Scholze,
Lemma 3.7 (2)). A derived `(p, I)`-complete and `(p, I)`-completely flat object of `D(A)` over a
bounded prism `(A, I)` has cohomology only in degree zero. -/
theorem isZero_homology [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ (Ideal.span {(p : A)} ⊔ P.ideal)))]
    (hP : P.IsBounded) {M : DerivedCategory (ModuleCat.{u} A)}
    (h : IsCompletelyFlat.{w, w'} (Ideal.span {(p : A)} ⊔ P.ideal) M)
    (hM : derivedComplete (Ideal.span {(p : A)} ⊔ P.ideal) M) {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((homologyFunctor (ModuleCat.{u} A) n).obj M) :=
  have ⟨_, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.1 hP
  h.isZero_homology hM hk hn

/-- **Completely flat complexes over a bounded prism are modules** (Bhatt and Scholze,
Lemma 3.7 (2)). A derived `(p, I)`-complete and `(p, I)`-completely flat object `M` of `D(A)` is the
module `H⁰(M)` placed in degree zero. -/
theorem nonempty_iso_singleFunctor_homology [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ (Ideal.span {(p : A)} ⊔ P.ideal)))]
    (hP : P.IsBounded) {M : DerivedCategory (ModuleCat.{u} A)}
    (h : IsCompletelyFlat.{w, w'} (Ideal.span {(p : A)} ⊔ P.ideal) M)
    (hM : derivedComplete (Ideal.span {(p : A)} ⊔ P.ideal) M) :
    Nonempty (M ≅ (singleFunctor _ 0).obj ((homologyFunctor (ModuleCat.{u} A) 0).obj M)) :=
  have ⟨_, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.1 hP
  h.nonempty_iso_singleFunctor_homology hM hk

/-- The cohomology `H⁰(M)` of a derived `(p, I)`-complete and `(p, I)`-completely flat object `M` of
`D(A)` over a bounded prism `(A, I)` is a `(p, I)`-completely flat module. It is also derived
`(p, I)`-complete (`TauCeti.derivedComplete_iff_isDerivedComplete_homology`), so the results below
apply to it. -/
theorem isCompletelyFlatModule_homology [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ (Ideal.span {(p : A)} ⊔ P.ideal)))]
    (hP : P.IsBounded) {M : DerivedCategory (ModuleCat.{u} A)}
    (h : IsCompletelyFlat.{w, w'} (Ideal.span {(p : A)} ⊔ P.ideal) M)
    (hM : derivedComplete (Ideal.span {(p : A)} ⊔ P.ideal) M) :
    IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal)
      ((homologyFunctor (ModuleCat.{u} A) 0).obj M) :=
  have ⟨_, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.1 hP
  h.isCompletelyFlatModule_homology hM hk

variable (hP : P.IsBounded) {M : ModuleCat.{u} A}
  (h : IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) M)
  (hM : IsDerivedComplete (Ideal.span {(p : A)} ⊔ P.ideal) M)
include hP h hM

/-- A derived `(p, I)`-complete and `(p, I)`-completely flat module over a bounded prism `(A, I)` is
classically `(p, I)`-adically complete (Bhatt and Scholze, Lemma 3.7 (2)). -/
theorem isAdicComplete_of_isCompletelyFlatModule :
    IsAdicComplete (Ideal.span {(p : A)} ⊔ P.ideal) M :=
  have ⟨_, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.1 hP
  h.isAdicComplete hM hk

/-- A derived `(p, I)`-complete and `(p, I)`-completely flat module over a bounded prism `(A, I)`
has no `I ^ n`-torsion (Bhatt and Scholze, Lemma 3.7 (2)). -/
theorem eq_zero_of_forall_mem_pow_smul_eq_zero {n : ℕ} {x : M}
    (hx : ∀ a ∈ P.ideal ^ n, a • x = 0) : x = 0 :=
  have ⟨_, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.1 hP
  h.eq_zero_of_forall_mem_pow_smul_eq_zero hM hk hx

/-- Let `M` be a derived `(p, I)`-complete and `(p, I)`-completely flat module over a bounded prism
`(A, I)`. There is a `k` such that `p ^ (k * n)` kills the `p`-power torsion of `M ⧸ I ^ n M` for
every `n` (Bhatt and Scholze, Lemma 3.7 (2)). -/
theorem exists_forall_pow_smul_mem_pow_smul_top :
    ∃ k : ℕ, ∀ n m (x : M), (p : A) ^ m • x ∈ P.ideal ^ n • (⊤ : Submodule A M) →
      (p : A) ^ (k * n) • x ∈ P.ideal ^ n • (⊤ : Submodule A M) :=
  have ⟨k, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.1 hP
  ⟨k, fun _ _ _ hx ↦ h.pow_smul_mem_pow_smul_top hM hk hx⟩

end IsBounded

/-! ### Flat maps of prisms -/

variable {B : Type u} [CommRing B] [DeltaRing p B]

namespace Hom

variable {Q : Prism p B}

/-- The target of a flat map of prisms with bounded source `(A, I)` is classically
`(p, I)`-adically complete as an `A`-module. -/
theorem IsFlat.isAdicComplete_module {f : Hom P Q} (hf : f.IsFlat) (hP : P.IsBounded) :
    IsAdicComplete (Ideal.span {(p : A)} ⊔ P.ideal) f.module :=
  hP.isAdicComplete_of_isCompletelyFlatModule (f.isFlat_iff.1 hf) f.isDerivedComplete_module

/-- **Flat maps preserve boundedness** (Bhatt and Scholze, Lemma 3.7 (3)). The target of a flat map
of prisms with bounded source is bounded. -/
theorem IsFlat.isBounded {f : Hom P Q} (hf : f.IsFlat) (hP : P.IsBounded) : Q.IsBounded := by
  let := f.toRingHom.toAlgebra
  let e := f.moduleIso (RingHom.algebraMap_toAlgebra f.toRingHom).symm
  obtain ⟨k, hk⟩ := hP.exists_forall_pow_smul_mem_pow_smul_top ((f.isFlat_iff.1 hf).of_iso e)
    (f.isDerivedComplete_module.of_linearEquiv e.toLinearEquiv)
  refine Q.isBounded_iff_exists_forall_pow_mul_mem.2 ⟨k, fun m b hb ↦ ?_⟩
  have hmem (n : ℕ) : (p : A) ^ n • b ∈ P.ideal ^ 1 • (⊤ : Submodule A B) ↔
      (p : B) ^ n * b ∈ Q.ideal := by
    rw [pow_one, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.smul_def, map_pow,
      map_natCast, RingHom.algebraMap_toAlgebra, f.map_ideal_eq]
  simpa using (hmem (k * 1)).1 (hk 1 m b ((hmem m).2 hb))

end Hom

/-! ### Completely flat `δ`-algebras -/

section Algebra

variable [Algebra A B] (hf : IsDeltaMap p (algebraMap A B))

include hf in
/-- A `(p, I)`-completely flat and derived `(p, I)`-complete `δ`-algebra over a bounded prism
`(A, I)` is the target of a map of prisms. -/
private theorem IsBounded.exists_hom_toRingHom_eq (hP : P.IsBounded)
    (hB : IsDerivedComplete (Ideal.span {(p : A)} ⊔ P.ideal) B)
    (h : IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (.of A B)) :
    ∃ (Q : Prism p B) (f : Hom P Q), f.toRingHom = algebraMap A B :=
  ⟨_, P.toBaseChange hf ((isDerivedComplete_span_natCast_sup_map_iff p).2 hB) fun b hb ↦
    hP.eq_zero_of_forall_mem_pow_smul_eq_zero (n := 1) h hB (x := b) fun a ha ↦ by
      rw [pow_one] at ha
      exact (Algebra.smul_def a b).trans (hb a ha), toBaseChange_toRingHom ..⟩

include hf in
/-- **Completely flat `δ`-algebras are flat maps of prisms** (Bhatt and Scholze, Lemma 3.7 (3)). Let
`B` be a `δ`-algebra over a bounded prism `(A, I)`. Then `A → B` underlies a flat map of prisms
`(A, I) → (B, J)` exactly when `B` is derived `(p, I)`-complete and `(p, I)`-completely flat over
`A`. In that case `J = I B` is unique (`TauCeti.Prism.Hom.prism_eq_of_toRingHom_eq`) and `(B, J)` is
bounded (`TauCeti.Prism.Hom.IsFlat.isBounded`). -/
theorem IsBounded.exists_hom_isFlat_iff (hP : P.IsBounded) :
    (∃ (Q : Prism p B) (f : Hom P Q), f.toRingHom = algebraMap A B ∧ f.IsFlat) ↔
      IsDerivedComplete (Ideal.span {(p : A)} ⊔ P.ideal) B ∧
        IsCompletelyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (.of A B) := by
  refine ⟨fun ⟨Q, f, hfB, h⟩ ↦ ⟨f.isDerivedComplete_module.of_linearEquiv
    (f.moduleIso hfB).toLinearEquiv, (f.isFlat_iff_of_toRingHom_eq_algebraMap hfB).1 h⟩,
    fun ⟨hB, h⟩ ↦ ?_⟩
  obtain ⟨Q, f, hfB⟩ := hP.exists_hom_toRingHom_eq hf hB h
  exact ⟨Q, f, hfB, (f.isFlat_iff_of_toRingHom_eq_algebraMap hfB).2 h⟩

include hf in
/-- **Completely faithfully flat `δ`-algebras are faithfully flat maps of prisms** (Bhatt and
Scholze, Lemma 3.7 (3)). Let `B` be a `δ`-algebra over a bounded prism `(A, I)`. Then `A → B`
underlies a faithfully flat map of prisms `(A, I) → (B, J)` exactly when `B` is derived
`(p, I)`-complete and `(p, I)`-completely faithfully flat over `A`. -/
theorem IsBounded.exists_hom_isFaithfullyFlat_iff (hP : P.IsBounded) :
    (∃ (Q : Prism p B) (f : Hom P Q), f.toRingHom = algebraMap A B ∧ f.IsFaithfullyFlat) ↔
      IsDerivedComplete (Ideal.span {(p : A)} ⊔ P.ideal) B ∧
        IsCompletelyFaithfullyFlatModule A (Ideal.span {(p : A)} ⊔ P.ideal) (.of A B) := by
  refine ⟨fun ⟨Q, f, hfB, h⟩ ↦ ⟨f.isDerivedComplete_module.of_linearEquiv
    (f.moduleIso hfB).toLinearEquiv, (f.isFaithfullyFlat_iff_of_toRingHom_eq_algebraMap hfB).1 h⟩,
    fun ⟨hB, h⟩ ↦ ?_⟩
  obtain ⟨Q, f, hfB⟩ := hP.exists_hom_toRingHom_eq hf hB h.isCompletelyFlatModule
  exact ⟨Q, f, hfB, (f.isFaithfullyFlat_iff_of_toRingHom_eq_algebraMap hfB).2 h⟩

end Algebra

end TauCeti.Prism

namespace TauCeti.Prism

/-! ### Flatness at finite levels and completed tensor products -/

open scoped TensorProduct
open DerivedDeRham DeltaRing

variable {p : ℕ} [Fact p.Prime]

/-- A prism over a bounded prism `(A, I)` is bounded if it is flat modulo every
power of `(p, I)`. Only the underlying ring map and equality of the extended ideals
are needed. -/
theorem isBounded_of_flat_quotient {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
    (hp : P.IsBounded) (hI : P.ideal.map (algebraMap A B) = Q.ideal)
    (hflat : ∀ n : ℕ, Module.Flat (A ⧸ (Ideal.span {(p : A)} ⊔ P.ideal) ^ n)
      ((A ⧸ (Ideal.span {(p : A)} ⊔ P.ideal) ^ n) ⊗[A] B)) :
    Q.IsBounded := by
  obtain ⟨k, hk⟩ := P.isBounded_iff_exists_forall_pow_mul_mem.mp hp
  refine Q.isBounded_iff_exists_forall_pow_mul_mem.mpr ⟨k, ?_⟩
  have hc := Q.isDerivedComplete.quotient_of_fg Q.isDerivedComplete Q.fg_ideal
  have ht := Ideal.bounded_torsion_of_flat_quotient hk hflat (by
    rw [hI, map_natCast]
    exact hc.of_le le_sup_left)
  rw [hI, map_natCast] at ht
  exact ht

/-- Flatness at each finite level produces a bounded orientable prism on the completion. -/
theorem exists_bounded_prism {B T : Type*} [CommRing B] [CommRing T] [Algebra B T]
    [DeltaRing p B] {Q : Prism p B} (hb : Q.IsBounded) (ho : Q.IsOrientable)
    (hflat : ∀ n : ℕ, Module.Flat (B ⧸ Q.idealOfDefinition ^ n)
      ((B ⧸ Q.idealOfDefinition ^ n) ⊗[B] T))
    {K : Ideal T} (hK : (Ideal.span {(p : B)} ⊔ Q.ideal).map (algebraMap B T) = K)
    [DeltaRing p (AdicCompletion K T)]
    (hδ : IsDeltaMap p (algebraMap B (AdicCompletion K T))) :
    ∃ U : Prism p (AdicCompletion K T), U.IsBounded ∧ U.IsOrientable ∧
      U.ideal = Q.ideal.map (algebraMap B (AdicCompletion K T)) := by
  obtain ⟨d⟩ := ho.nonempty_orientation
  obtain ⟨k, hk⟩ := Q.isBounded_iff_exists_forall_pow_mul_mem.mp hb
  unfold idealOfDefinition at hflat
  rw [d.ideal_eq] at hk hflat hK
  simp only [Ideal.mem_span_singleton] at hk
  subst K
  let L := Ideal.span {(p : B)} ⊔ Ideal.span {d.gen}
  let D := AdicCompletion (L.map (algebraMap B T)) T
  have hfg : L.FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have hc := AdicCompletion.isAdicComplete_self _ (hfg.map (algebraMap B T))
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq B T D] at hc
  have he : L.map (algebraMap B D) = Ideal.span {(p : D)} ⊔
      Ideal.span {algebraMap B D d.gen} := by
    simp only [L, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [he] at hc
  have hr := d.isRegular.algebraMap_adicCompletion_of_flat_quotient hk hflat
  let U := ofIsDistinguished hr (d.isDistinguished.map hδ) .of_isAdicComplete
  have hI : U.ideal = Q.ideal.map (algebraMap B D) := by
    unfold U
    rw [ofIsDistinguished_ideal, d.ideal_eq, Ideal.map_span, Set.image_singleton]
  refine ⟨U, isBounded_of_flat_quotient hb hI.symm ?_,
    (Orientation.ofIsDistinguished _ _ _).isOrientable, hI⟩
  rw [d.ideal_eq]
  exact fun n ↦ Ideal.FG.flat_quotient_of_flat_quotient hfg (hflat n)

variable {A C : Type u} {B : Type*} [CommRing A] [CommRing B] [CommRing C] [DeltaRing p A]
  [DeltaRing p B] [DeltaRing p C] {P : Prism p A} {Q : Prism p B} {R : Prism p C}

namespace Hom

/-- Base change along a flat prism map gives flat tensor products at each finite level. -/
theorem flat_quotient_tensorProduct (f : Hom P Q) (g : Hom P R) (hg : g.IsFlat)
    (n : ℕ) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    let S := B ⧸ (Ideal.span {(p : B)} ⊔ Q.ideal) ^ n
    Module.Flat S (S ⊗[B] (B ⊗[A] C)) := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let I := P.idealOfDefinition ^ n
  have hI : (Ideal.span {(p : B)} ⊔ Q.ideal) ^ n = I.map (algebraMap A B) := by
    change Q.idealOfDefinition ^ n = _
    rw [Ideal.map_pow, RingHom.algebraMap_toAlgebra, f.map_idealOfDefinition]
  have : Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] C) :=
    (isCompletelyFlatModule_iff.1 ((g.isFlat_iff.1 hg).of_pow_le (le_refl I))).2
  dsimp only
  rw [hI]
  let S := B ⧸ I.map (algebraMap A B)
  exact Module.Flat.of_linearEquiv
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S C).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ I) S S C).symm)

end Hom

end TauCeti.Prism
