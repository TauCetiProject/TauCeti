/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RepresentationFinite
public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
public import TauCeti.RingTheory.Serial.Basic
public import TauCeti.RingTheory.Uniserial.Radical
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.CategoryTheory.Skeletal
import TauCeti.RingTheory.Serial.Existence
import TauCeti.RingTheory.Uniserial.Quotient

/-!
# Indecomposable modules over Nakayama rings

Let `D` index the simples of a semiprimary Nakayama ring by `i : I`, with projective
covers `D.P i` of composition lengths `c i`. The indecomposable finitely generated
modules with top `D.L i` are the quotients of `D.P i` by radical powers of exponents
`1, …, c i`. We use `Fin (c i)` to record the exponent minus one.

* `TauCeti.LabelledCovers.radicalQuotientEquivSkeletonFiniteIndecomposable` gives the
  classification and its inverse is characterized by the top and length.
* `TauCeti.LabelledCovers.card_skeleton_finite_indecomposable_eq_sum_length` counts
  these isomorphism classes.
* `TauCeti.IsNakayama.isRepresentationFinite` gives representation-finiteness without
  choosing labels in the statement.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v w

variable {R : Type u} [Ring R]

namespace LabelledCovers

variable {I : Type w} (D : LabelledCovers.{u, u} R I)

/-- The label of a simple and a positive length bounded by that of its projective cover.
The length at `x` is `x.2.val + 1`. -/
abbrev RadicalQuotientIndex := Σ i, Fin (Module.length R (D.P i)).toNat

/-- The quotient of the labelled projective by the radical power of the given exponent. -/
noncomputable abbrev radicalQuotient (x : D.RadicalQuotientIndex) : ModuleCat.{u} R :=
  ModuleCat.of R (D.P x.1 ⧸ radicalPower R (D.P x.1) (x.2.val + 1))

/-- The labelled projectives over a left serial ring are uniserial. -/
theorem submodule_le_total_P (hR : IsLeftSerial R) (i : I) :
    Std.Total (α := Submodule R (D.P i)) (· ≤ ·) :=
  hR.total (D.cover i).isIndecomposableModule

/-- A positive radical power lies in the proper radical of the projective cover.
Thus every indexed quotient is nonzero, independently of seriality. -/
theorem nontrivial_radicalQuotient (x : D.RadicalQuotientIndex) :
    Nontrivial (D.radicalQuotient x) := by
  have := (D.cover x.1).isIndecomposableModule.nontrivial
  have h := radicalPower_antitone R (D.P x.1) (Nat.succ_pos x.2.val)
  rw [radicalPower_one] at h
  exact Submodule.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top isSuperfluous_jacobson.ne_top h)

/-- The length of each indexed quotient equals its radical exponent. -/
theorem length_radicalQuotient (hR : IsLeftSerial R) (x : D.RadicalQuotientIndex) :
    Module.length R (D.radicalQuotient x) = ↑(x.2.val + 1) := by
  have := D.submodule_le_total_P hR x.1
  have hfin : Module.length R (D.P x.1) ≠ ⊤ := by
    intro h
    simpa [h] using x.2.isLt
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (Module.length_ne_top_iff.mp hfin)
  exact (length_quotient_radicalPower R (D.P x.1) (x.2.val + 1)).trans
    (min_eq_left ((ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt x.2.isLt)).trans
      (ENat.natCast_toNat_le_self _)))

/-- Each indexed quotient is uniserial, finitely generated and indecomposable, even
assuming seriality only on the left. -/
theorem radicalQuotient_spec (hR : IsLeftSerial R)
    (x : D.RadicalQuotientIndex) :
    Std.Total (α := Submodule R (D.radicalQuotient x)) (· ≤ ·) ∧
    Module.Finite R (D.radicalQuotient x) ∧ Indecomposable (D.radicalQuotient x) := by
  have := D.submodule_le_total_P hR x.1
  have := D.nontrivial_radicalQuotient x
  exact ⟨inferInstance, inferInstance, (indecomposable_iff_isIndecomposableModule _).mpr
    (isIndecomposableModule_of_total R (D.radicalQuotient x))⟩

/-- The top and length of a module isomorphic to an indexed quotient. The composite
from the projective onto the top detects the label. -/
theorem nonempty_iso_quotient_jacobson_and_length_eq_of_iso_radicalQuotient (hR : IsLeftSerial R)
    {M : ModuleCat.{u} R} {x : D.RadicalQuotientIndex} (e : M ≅ D.radicalQuotient x) :
    Nonempty (ModuleCat.of R (M ⧸ Module.jacobson R M) ≅ D.L x.1) ∧
      Module.length R M = ↑(x.2.val + 1) := by
  have := D.submodule_le_total_P hR x.1
  let U := radicalPower R (D.P x.1) (x.2.val + 1)
  let p : D.P x.1 →ₗ[R] M := e.inv.hom ∘ₗ U.mkQ
  have hp : Function.Surjective p := e.symm.toLinearEquiv.surjective.comp U.mkQ_surjective
  have := p.submodule_le_total_of_surjective hp
  have := Module.Finite.of_surjective p hp
  have := D.nontrivial_radicalQuotient x
  have : Nontrivial M := e.toLinearEquiv.toEquiv.nontrivial
  have := isSimpleModule_quotient_jacobson_of_total R M
  let J := Module.jacobson R M
  have := IsSimpleModule.nontrivial R (M ⧸ J)
  have hq : Function.Surjective (J.mkQ ∘ₗ p) := J.mkQ_surjective.comp hp
  obtain ⟨a⟩ := (D.nonempty_iso_simple_iff_exists_ne_zero x.1 (ModuleCat.of R (M ⧸ J))).mpr
    ⟨ModuleCat.ofHom (J.mkQ ∘ₗ p), fun h ↦
      LinearMap.ne_zero_of_surjective hq (congrArg ModuleCat.Hom.hom h)⟩
  exact ⟨⟨a.symm⟩, e.toLinearEquiv.length_eq.trans (D.length_radicalQuotient hR x)⟩

/-- Knowing the top and length recovers the index of a radical quotient. -/
private theorem index_eq_iff (hR : IsLeftSerial R) {M : ModuleCat.{u} R}
    {x : D.RadicalQuotientIndex} (e : M ≅ D.radicalQuotient x) (y : D.RadicalQuotientIndex) :
    x = y ↔ Nonempty (ModuleCat.of R (M ⧸ Module.jacobson R M) ≅ D.L y.1) ∧
      Module.length R M = ↑(y.2.val + 1) := by
  obtain ⟨⟨a⟩, hl⟩ := D.nonempty_iso_quotient_jacobson_and_length_eq_of_iso_radicalQuotient hR e
  refine ⟨by rintro rfl; exact ⟨⟨a⟩, hl⟩, ?_⟩
  rintro ⟨⟨b⟩, hb⟩
  have hi := D.distinct _ _ ⟨a.symm ≪≫ b⟩
  have hd := Nat.succ.inj (ENat.natCast_inj.mp (hl.symm.trans hb))
  exact Sigma.ext hi
    ((Fin.heq_ext_iff (congrArg (fun i ↦ (Module.length R (D.P i)).toNat) hi)).2 hd)

/-- No two distinct indices represent isomorphic radical quotients. -/
theorem nonempty_iso_radicalQuotient_iff (hR : IsLeftSerial R) (x y : D.RadicalQuotientIndex) :
    Nonempty (D.radicalQuotient x ≅ D.radicalQuotient y) ↔ x = y := by
  refine ⟨fun ⟨e⟩ ↦ ?_, by rintro rfl; exact ⟨Iso.refl _⟩⟩
  exact (D.index_eq_iff hR (Iso.refl (D.radicalQuotient x)) y).mpr
    ((D.index_eq_iff hR e y).mp rfl)

variable [IsSemiprimaryRing R]

/-- Every finitely generated indecomposable module over a semiprimary Nakayama ring
has a unique presentation up to isomorphism by a labelled radical quotient. -/
theorem existsUnique_iso_radicalQuotient_iff (hR : IsNakayama R) (M : ModuleCat.{u} R) :
    (∃! x : D.RadicalQuotientIndex, Nonempty (M ≅ D.radicalQuotient x)) ↔
      Module.Finite R M ∧ Indecomposable M := by
  constructor
  · rintro ⟨x, ⟨e⟩, -⟩
    exact e.symm.toLinearEquiv.finite_and_indecomposable
      (D.radicalQuotient_spec hR.isLeftSerial x).2
  rintro ⟨_, hM⟩
  obtain ⟨P, n, hf, hp, hi, hn, hle, ⟨e⟩⟩ := hR.exists_projective_radical_quotient M hM
  have hind := (indecomposable_iff_isIndecomposableModule P).mp hi
  obtain ⟨i, ⟨a⟩, -⟩ := (D.existsUnique_nonempty_iso_projective_iff P).mpr ⟨hf, hp, hind⟩
  have := hR.isLeftSerial.total hind
  have hfin := Module.length_ne_top_iff.mpr
    (isFiniteLength_of_isSemiprimaryRing_of_total R P)
  have hbound := ENat.toNat_le_toNat hle hfin
  rw [ENat.toNat_natCast, a.toLinearEquiv.length_eq] at hbound
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let x : D.RadicalQuotientIndex := ⟨i, d, hbound⟩
  let b := Submodule.Quotient.equiv _ _ a.toLinearEquiv
    (a.toLinearEquiv.toLinearMap.map_radicalPower_of_range_eq_top_of_total
      (LinearMap.range_eq_top.mpr a.toLinearEquiv.surjective) (d + 1))
  let f : M ≅ D.radicalQuotient x := e ≪≫ b.toModuleIso
  exact ⟨x, ⟨f⟩, fun y ⟨g⟩ ↦ (D.nonempty_iso_radicalQuotient_iff hR.isLeftSerial y x).mp
    ⟨g.symm ≪≫ f⟩⟩

private theorem bijective_toSkeleton_radicalQuotient (hR : IsNakayama R) :
    Function.Bijective fun x : D.RadicalQuotientIndex ↦
      toSkeleton (⟨D.radicalQuotient x, (D.radicalQuotient_spec hR.isLeftSerial x).2⟩ :
        ObjectProperty.FullSubcategory
          fun M : ModuleCat.{u} R ↦ Module.Finite R M ∧ Indecomposable M) := by
  refine ⟨fun x y h ↦ (D.nonempty_iso_radicalQuotient_iff hR.isLeftSerial x y).mp
    ((ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mp h), fun z ↦ ?_⟩
  let M := (fromSkeleton _).obj z
  obtain ⟨x, ⟨e⟩, -⟩ := (D.existsUnique_iso_radicalQuotient_iff hR M.obj).mpr M.property
  refine ⟨x, ?_⟩
  rw [← toSkeleton_fromSkeleton_obj z, ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso]
  exact ⟨e.symm⟩

/-- **Classification of finitely generated indecomposables** over a semiprimary Nakayama
ring by simple label and positive length up to that of the corresponding projective. -/
noncomputable def radicalQuotientEquivSkeletonFiniteIndecomposable (hR : IsNakayama R) :
    D.RadicalQuotientIndex ≃ Skeleton (ObjectProperty.FullSubcategory
      fun M : ModuleCat.{u} R ↦ Module.Finite R M ∧ Indecomposable M) :=
  Equiv.ofBijective _ (D.bijective_toSkeleton_radicalQuotient hR)

/-- The forward map takes the isomorphism class of the indicated radical quotient. -/
@[simp]
theorem radicalQuotientEquivSkeletonFiniteIndecomposable_apply (hR : IsNakayama R)
    (x : D.RadicalQuotientIndex) :
    D.radicalQuotientEquivSkeletonFiniteIndecomposable hR x =
      toSkeleton ⟨D.radicalQuotient x, (D.radicalQuotient_spec hR.isLeftSerial x).2⟩ := by
  rw [radicalQuotientEquivSkeletonFiniteIndecomposable, Equiv.ofBijective_apply]

/-- The inverse reads off the simple top and composition length. -/
@[simp]
theorem radicalQuotientEquivSkeletonFiniteIndecomposable_symm_apply_eq_iff
    (hR : IsNakayama R) (M : ObjectProperty.FullSubcategory
      fun M : ModuleCat.{u} R ↦ Module.Finite R M ∧ Indecomposable M)
    (x : D.RadicalQuotientIndex) :
    (D.radicalQuotientEquivSkeletonFiniteIndecomposable hR).symm (toSkeleton M) = x ↔
      Nonempty (ModuleCat.of R (M.obj ⧸ Module.jacobson R M.obj) ≅ D.L x.1) ∧
      Module.length R M.obj = ↑(x.2.val + 1) := by
  have h := ((D.radicalQuotientEquivSkeletonFiniteIndecomposable hR).apply_symm_apply
    (toSkeleton M)).symm
  rw [radicalQuotientEquivSkeletonFiniteIndecomposable_apply,
    ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso] at h
  exact D.index_eq_iff hR.isLeftSerial h.some x

/-- The exact number of finitely generated indecomposables up to isomorphism is the
sum of the composition lengths of the projective covers of the simples. -/
theorem card_skeleton_finite_indecomposable_eq_sum_length [Fintype I] [Small.{v} R]
    (hR : IsNakayama R) :
    Nat.card (Skeleton (ObjectProperty.FullSubcategory
      fun M : ModuleCat.{v} R ↦ Module.Finite R M ∧ Indecomposable M)) =
      ∑ i, (Module.length R (D.P i)).toNat := by
  rw [card_skeleton_finite_indecomposable_eq_card_skeleton_finite_indecomposable.{v, u, u} R,
    ← Nat.card_congr (D.radicalQuotientEquivSkeletonFiniteIndecomposable hR)]
  simp only [RadicalQuotientIndex, Nat.card_sigma, Nat.card_fin]

end LabelledCovers

/-- Every semiprimary Nakayama ring is representation-finite. This includes the zero
ring with its empty family of simples. -/
theorem IsNakayama.isRepresentationFinite [IsSemiprimaryRing R]
    (hR : IsNakayama R) : IsRepresentationFinite.{v} R := by
  obtain ⟨n, ⟨D⟩⟩ := LabelledCovers.exists_fin.{u, u} R
  apply IsRepresentationFinite.of_small.{u, v, u}
  rw [isRepresentationFinite_iff,
    ← (D.radicalQuotientEquivSkeletonFiniteIndecomposable hR).finite_iff]
  infer_instance

end TauCeti
