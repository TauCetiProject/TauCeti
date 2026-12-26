/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGradedBlocks

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Completeness of coefficients and graded pieces

A closed span of reduced basis vectors is the image of a linear projection.
Consequently, when the zeroth divided Frobenius image has this form, the quotient
by the first Nygaard ideal is complete for the `p`-adic topology. This concerns a
different topology from the Nygaard filtration on the source. The argument uses
a retraction of additive groups, allowing the coefficient action to be twisted.
-/

public noncomputable section

namespace TauCeti

open Ideal

namespace AdicBasis

variable {κ A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {I : Ideal A}
  [IsAdicComplete I B] {d : A} (c : AdicBasis κ I B)

local notation "J" => span {algebraMap A B d}
local notation "π" => Ideal.Quotient.mk (span {algebraMap A B d})

include c in
/-- Projection onto a subset of a reduced topological basis. -/
theorem exists_projection_reduced [IsHausdorff I (B ⧸ J)] (s : Set κ) :
    let T := adicSpan I ((fun i ↦ π (c.b i)) '' s)
    ∃ P : (B ⧸ J) →ₗ[A] (B ⧸ J), (∀ x, P x ∈ T) ∧ ∀ x ∈ T, P x = x := by
  classical
  intro T
  obtain ⟨P, hP⟩ := c.exists_reduced_lift d (fun i ↦ if i ∈ s then c.b i else 0)
  refine ⟨P, ?_, ?_⟩
  · intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    let L := P.comp (Ideal.Quotient.mkₐ A J).toLinearMap
    refine (Submodule.mem_iInf _).mpr fun k ↦ ?_
    let U := Submodule.span A ((fun i ↦ π (c.b i)) '' s)
    change b ∈ Submodule.comap L (U ⊔ I ^ k • ⊤)
    refine c.mem_of_coord ((Submodule.smul_top_le_comap_smul_top _ L).trans
      (Submodule.comap_mono le_sup_right)) fun i ↦ ?_
    rw [Submodule.mem_comap, map_smul]
    refine Submodule.mem_sup_left (U.smul_mem _ ?_)
    change P (π (c.b i)) ∈ U
    rw [hP]
    split
    · exact Submodule.subset_span ⟨i, by assumption, rfl⟩
    · rw [map_zero]
      exact zero_mem _
  intro x hx
  refine adicSpan.eqOn P LinearMap.id ?_ hx
  rintro _ ⟨i, hi, rfl⟩
  rw [hP, ite_eq_left hi, LinearMap.id_apply]

end AdicBasis

variable {S R A : Type*} [CommRing S] [CommRing R] [CommRing A] [Algebra A R] (p : ℕ)

/-- If the image of an injective ring map admits an additive retraction, completeness
at any natural number descends to the source. The map need not respect the base algebra. -/
theorem isAdicComplete_of_projection [IsAdicComplete (span {(p : R)}) R]
    (ρ : S →+* R) (hρ : Function.Injective ρ) (P : R →ₗ[A] R)
    (hr : ∀ x, P x ∈ Set.range ρ) (hi : ∀ x ∈ Set.range ρ, P x = x) :
    IsAdicComplete (span {(p : S)}) S := by
  have : IsAdicComplete (span {(p : ℤ)}) R :=
    (IsAdicComplete.span_natCast_iff (S := R) p).mpr inferInstance
  rw [← IsAdicComplete.span_natCast_iff (R := ℤ)]
  choose g hg using fun x ↦ show ∃ y, ρ y = P x from hr x
  let h : R →+ S :=
    { toFun := g
      map_zero' := hρ (by rw [hg, map_zero, map_zero])
      map_add' := fun x y ↦ hρ (by rw [hg, map_add, map_add, hg, hg]) }
  have hs : Function.Surjective h := fun a ↦
    ⟨ρ a, hρ ((hg _).trans (hi _ (Set.mem_range_self a)))⟩
  exact
    { toIsHausdorff := IsHausdorff.of_injective _ ρ.toIntAlgHom.toLinearMap hρ
      toIsPrecomplete := IsPrecomplete.of_surjective _ h.toIntLinearMap hs }

namespace Prismatic.Nygaard

variable {κ B : Type*} [CommRing B] [Algebra A B] (φ : B →+* B) {d : A}
  [IsAdicComplete (span {(p : A), d}) B]
  [IsHausdorff (span {(p : A), d}) (B ⧸ span {algebraMap A B d})]
  (hd : IsRegular (algebraMap A B d)) (c : AdicBasis κ (span {(p : A), d}) B)

local notation "I" => span {(p : A), d}
local notation "D" => algebraMap A B d
local notation "π" => Ideal.Quotient.mk (span {D})
local notation "S₀" => B ⧸ fil φ (span {D}) 1
local notation "T" => B ⧸ span {D}

/-- Completeness of the coefficient ring from the zeroth divided image alone. -/
theorem isAdicComplete_quotientFilOne_of_closedSpan (s : Set κ)
    (hγ : Set.range (grDividedFrobenius φ hd 0) =
      ↑(adicSpan I ((fun i ↦ π (c.b i)) '' s))) :
    IsAdicComplete (span {(p : S₀)}) S₀ := by
  have hA : IsAdicComplete I T :=
    { toIsHausdorff := inferInstance
      toIsPrecomplete := IsPrecomplete.of_surjective I (Ideal.Quotient.mkₐ A _).toLinearMap
        (Ideal.Quotient.mkₐ_surjective A _) }
  have hD : algebraMap A T d = 0 := by
    rw [IsScalarTower.algebraMap_apply A B T, Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
  rw [← IsAdicComplete.map_algebraMap_iff (S := T), Ideal.map_span, Set.image_pair, map_natCast,
    hD, Set.pair_comm, Ideal.span_insert_zero] at hA
  obtain ⟨P, hr, hi⟩ := c.exists_projection_reduced (d := d) s
  apply isAdicComplete_of_projection p _ (residueFrobenius_injective φ D) P
  · rw [range_residueFrobenius φ hd, hγ]
    exact hr
  · rw [range_residueFrobenius φ hd, hγ]
    exact hi

open AdicBlock

variable {ι : Type*} (e : (ℕ × ι) ≃ κ) (z : ℕ → B)
  (hγ : ∀ m, Set.range (grDividedFrobenius φ hd m) =
    ↑(step (span {(p : A), d})
      (fun k j ↦ Ideal.Quotient.mk (span {algebraMap A B d}) (c.b (e (k, j)))) m))
  (hmul : ∀ m j, ∃ u : Aˣ, c.b (e (0, j)) * z m = (u : A) • c.b (e (m, j)))

include hd hγ in
/-- Degree zero in a block presentation gives a `p`-adically complete coefficient ring. -/
theorem isAdicComplete_quotientFilOne_of_blocks :
    IsAdicComplete (span {(p : S₀)}) S₀ := by
  apply isAdicComplete_quotientFilOne_of_closedSpan p φ hd c (Set.range fun j ↦ e (0, j))
  rw [hγ, step]
  congr 2
  ext x
  constructor
  · rintro ⟨m, hm, j, rfl⟩
    obtain rfl := Nat.eq_zero_of_le_zero hm
    exact ⟨e (0, j), ⟨j, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨0, le_rfl, j, rfl⟩

include hd hγ hmul in
/-- All the graded pieces with the block basis are themselves `p`-adically complete
over the first quotient, with no Noetherian hypothesis on that ring. -/
theorem isAdicComplete_gr_of_blocks (n : ℕ) :
    IsAdicComplete (span {(p : S₀)}) (gr φ (span {D}) n) := by
  have := isAdicComplete_quotientFilOne_of_blocks p φ hd c e hγ
  obtain ⟨hf, hg, -⟩ := finite_free_faithfullyFlat_gr_of_blocks φ hd c e z hγ hmul n
  exact IsAdicComplete.of_finite_projective _ _

end Prismatic.Nygaard

end TauCeti
