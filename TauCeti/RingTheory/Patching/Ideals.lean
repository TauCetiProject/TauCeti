/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.ExactSquare

import TauCeti.RingTheory.Idempotents.Primitive.Basic
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Idempotent ideals over an exact square

If the corner spectra of an exact square cover the maximal ideals of the base, a finitely
generated ideal is idempotent whenever both its extensions are idempotent. Their unique
idempotent generators agree on the overlap and descend to the base. This is the ideal-theoretic
step in descending finite projectivity by Fitting ideals.

Under the same covering condition an ideal of the base is the unit ideal when both its extensions
are (`TauCeti.ExactSquare.CoversMaximal.eq_top_of_map_eq_top`), and a finite module over the base is
zero when both its extensions are zero
(`TauCeti.ExactSquare.CoversMaximal.subsingleton_of_tensorProduct`).

The covering condition is symmetric in the two corner rings
(`TauCeti.ExactSquare.CoversMaximal.symm`), and it can be stated with the prime ideals of the
product `R₁ × R₂` (`TauCeti.ExactSquare.coversMaximal_iff_exists_prod`).

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  proof of Lemma 1.3.9(b).
-/

public section

namespace TauCeti
namespace ExactSquare

variable {R R₁ R₂ : Type*} [CommRing R] [CommRing R₁] [CommRing R₂]
  [Algebra R R₁] [Algebra R R₂]

variable (R R₁ R₂) in
/-- The images of the spectra of the two corner rings contain every maximal ideal of the base.
This is the covering hypothesis in Kedlaya–Liu, Lemma 1.3.9(b). -/
def CoversMaximal : Prop :=
  ∀ m : Ideal R, m.IsMaximal →
    (∃ p : Ideal R₁, p.IsPrime ∧ p.comap (algebraMap R R₁) = m) ∨
    (∃ p : Ideal R₂, p.IsPrime ∧ p.comap (algebraMap R R₂) = m)

/-- Unfold `CoversMaximal`, to verify maximal-ideal covering for specific corner maps. -/
theorem coversMaximal_iff : CoversMaximal R R₁ R₂ ↔
    ∀ m : Ideal R, m.IsMaximal →
      (∃ p : Ideal R₁, p.IsPrime ∧ p.comap (algebraMap R R₁) = m) ∨
      (∃ p : Ideal R₂, p.IsPrime ∧ p.comap (algebraMap R R₂) = m) :=
  .rfl

/-- The spectra of `R₁` and `R₂` cover the maximal ideals of `R` if and only if every maximal
ideal of `R` is the contraction of a prime ideal of `R₁ × R₂`. -/
theorem coversMaximal_iff_exists_prod : CoversMaximal R R₁ R₂ ↔
    ∀ m : Ideal R, m.IsMaximal → ∃ p : Ideal (R₁ × R₂), p.IsPrime ∧
      p.comap ((algebraMap R R₁).prod (algebraMap R R₂)) = m := by
  have hl (p : Ideal R₁) : (p.prod (⊤ : Ideal R₂)).comap
      ((algebraMap R R₁).prod (algebraMap R R₂)) = p.comap (algebraMap R R₁) := by
    ext; simp [Ideal.mem_prod]
  have hr (p : Ideal R₂) : ((⊤ : Ideal R₁).prod p).comap
      ((algebraMap R R₁).prod (algebraMap R R₂)) = p.comap (algebraMap R R₂) := by
    ext; simp [Ideal.mem_prod]
  refine forall₂_congr fun m _ ↦ ⟨?_, ?_⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨_, (Ideal.ideal_prod_prime _).mpr (.inl ⟨p, hp, rfl⟩), hl p⟩
    · exact ⟨_, (Ideal.ideal_prod_prime _).mpr (.inr ⟨p, hp, rfl⟩), hr p⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ := (Ideal.ideal_prod_prime q).mp hq
    · exact .inl ⟨p, hp, (hl p).symm⟩
    · exact .inr ⟨p, hp, (hr p).symm⟩

/-- The covering condition is symmetric in the two corner rings. -/
protected theorem CoversMaximal.symm (h : CoversMaximal R R₁ R₂) : CoversMaximal R R₂ R₁ :=
  fun m hm ↦ (h m hm).symm

/-- If every maximal ideal of `R` comes from a prime of `R₁` or of `R₂`, an ideal of `R` is the unit
ideal as soon as its extensions to `R₁` and to `R₂` are. -/
theorem CoversMaximal.eq_top_of_map_eq_top (hcover : CoversMaximal R R₁ R₂) {I : Ideal R}
    (h₁ : I.map (algebraMap R R₁) = ⊤) (h₂ : I.map (algebraMap R R₂) = ⊤) : I = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
  rcases coversMaximal_iff.mp hcover m hm with ⟨p, hp, hpm⟩ | ⟨p, hp, hpm⟩
  · exact hp.ne_top (top_le_iff.mp (h₁ ▸ Ideal.map_le_iff_le_comap.mpr (hpm ▸ hIm)))
  · exact hp.ne_top (top_le_iff.mp (h₂ ▸ Ideal.map_le_iff_le_comap.mpr (hpm ▸ hIm)))

open TensorProduct in
/-- If every maximal ideal of `R` comes from a prime of `R₁` or of `R₂`, a finite `R`-module is zero
as soon as its extensions to `R₁` and to `R₂` are zero. -/
theorem CoversMaximal.subsingleton_of_tensorProduct (hcover : CoversMaximal R R₁ R₂)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Subsingleton (R₁ ⊗[R] M)] [Subsingleton (R₂ ⊗[R] M)] : Subsingleton M :=
  fittingIdeal_zero_eq_top_iff.mp <| hcover.eq_top_of_map_eq_top
    ((fittingIdeal_zero_map_eq_top_iff R₁).mpr inferInstance)
    ((fittingIdeal_zero_map_eq_top_iff R₂).mpr inferInstance)

/-- An ideal whose two extensions are generated by the images of an idempotent is generated by
that idempotent, provided the corner maps are jointly injective and their spectra cover all
maximal ideals of the base. -/
theorem ideal_eq_span_of_map_eq_span
    (hinj : Function.Injective fun r : R ↦ (algebraMap R R₁ r, algebraMap R R₂ r))
    (hcover : CoversMaximal R R₁ R₂)
    (I : Ideal R) {e : R} (he : IsIdempotentElem e)
    (h₁ : I.map (algebraMap R R₁) = Ideal.span {algebraMap R R₁ e})
    (h₂ : I.map (algebraMap R R₂) = Ideal.span {algebraMap R R₂ e}) :
    I = Ideal.span {e} := by
  have hle : I ≤ Ideal.span {e} := by
    intro x hx
    apply (mem_span_singleton_iff_mul_eq_self he).mpr
    apply hinj
    ext <;> simp only [map_mul]
    · exact (mem_span_singleton_iff_mul_eq_self (he.map _)).mp
        (h₁ ▸ Ideal.mem_map_of_mem _ hx)
    · exact (mem_span_singleton_iff_mul_eq_self (he.map _)).mp
        (h₂ ▸ Ideal.mem_map_of_mem _ hx)
  let J := I ⊔ Ideal.span {1 - e}
  have htop : J = ⊤ := by
    apply hcover.eq_top_of_map_eq_top <;>
      simp only [J, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_sub, map_one]
    · rw [h₁]
      exact (he.map _).isCompl_span_singleton_one_sub.sup_eq_top
    · rw [h₂]
      exact (he.map _).isCompl_span_singleton_one_sub.sup_eq_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one J).mp htop)
  have hb' := (mem_span_singleton_iff_mul_eq_self he.one_sub).mp hb
  have hae : a * e = e := by
    linear_combination congrArg (· * e) hab + hb'
  exact le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).mpr
    (hae ▸ I.mul_mem_right e ha))

variable {L : Type*} [CommRing L] [Algebra R₁ L] [Algebra R₂ L]
  [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]

/-- Idempotence of a finitely generated ideal descends through an exact square whose corner
spectra cover every maximal ideal of the base. -/
theorem isIdempotentElem_ideal_of_map (h : ExactSquare R R₁ R₂ L)
    (hcover : CoversMaximal R R₁ R₂)
    (I : Ideal R) (hfg : I.FG)
    (h₁ : IsIdempotentElem (I.map (algebraMap R R₁)))
    (h₂ : IsIdempotentElem (I.map (algebraMap R R₂))) : IsIdempotentElem I := by
  obtain ⟨e₁, he₁, hI₁⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (hfg.map _)).mp h₁
  obtain ⟨e₂, he₂, hI₂⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (hfg.map _)).mp h₂
  have hspan : Ideal.span {algebraMap R₁ L e₁} = Ideal.span {algebraMap R₂ L e₂} := by
    have ht : (I.map (algebraMap R R₁)).map (algebraMap R₁ L) =
        (I.map (algebraMap R R₂)).map (algebraMap R₂ L) := by
      simp only [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    simpa only [hI₁, hI₂, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton] using ht
  have hcompat : algebraMap R₁ L e₁ = algebraMap R₂ L e₂ := by
    have hab := (mem_span_singleton_iff_mul_eq_self (he₂.map (algebraMap R₂ L))).mp
      (hspan ▸ Ideal.mem_span_singleton_self (algebraMap R₁ L e₁))
    have hba := (mem_span_singleton_iff_mul_eq_self (he₁.map (algebraMap R₁ L))).mp
      (hspan.symm ▸ Ideal.mem_span_singleton_self (algebraMap R₂ L e₂))
    exact hab.symm.trans ((mul_comm _ _).trans hba)
  obtain ⟨e, he₁', he₂'⟩ := (h.exists_algebraMap_eq_iff e₁ e₂).mpr hcompat
  have he : IsIdempotentElem e := by
    apply h.injective
    ext <;> simp only [map_mul, he₁', he₂', he₁.eq, he₂.eq]
  apply (Ideal.isIdempotentElem_iff_of_fg I hfg).mpr
  exact ⟨e, he, ideal_eq_span_of_map_eq_span h.injective hcover I he
    (by simpa only [he₁', Ideal.submodule_span_eq] using hI₁)
    (by simpa only [he₂', Ideal.submodule_span_eq] using hI₂)⟩

end ExactSquare
end TauCeti
