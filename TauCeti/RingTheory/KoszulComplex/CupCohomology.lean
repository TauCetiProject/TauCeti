/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CupDifferential
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Products on Koszul cohomology

The twisted cup product of cocycles is a cocycle. A boundary in either
argument gives a boundary, so the product descends to the same subquotients
as the Koszul cohomology computations.
-/

public section

noncomputable section

open Function Submodule

namespace TauCeti

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [LinearOrder ι]
  (γ : ι → A ≃ₐ[R] A) (hγ : Pairwise (Commute on γ)) [Fintype ι]

local notation "D" => koszulDifference γ
local notation "Z" => koszulCocycles D
local notation "B" => koszulCoboundaries D

variable {p q : ℕ} {a b : Finset ι → A}

lemma koszulCup_cocycle (ha : a ∈ Z p) (hb : b ∈ Z q) :
    koszulCup γ hγ a b ∈ Z (p + q) := by
  obtain ⟨ha, hda⟩ := (mem_koszulCocycles D).mp ha
  obtain ⟨hb, hdb⟩ := (mem_koszulCocycles D).mp hb
  rw [mem_koszulCocycles, koszulCup_leibniz γ hγ ha hb, hda, hdb]
  exact ⟨koszulCup_mem γ hγ ha hb, by simp⟩

lemma koszulCup_boundary_left (ha : a ∈ B p) (hb : b ∈ Z q) :
    koszulCup γ hγ a b ∈ B (p + q) := by
  obtain ⟨hb, hdb⟩ := (mem_koszulCocycles D).mp hb
  cases p with
  | zero => simp at ha; simp [ha]
  | succ p =>
    obtain ⟨u, hu, rfl⟩ := (mem_koszulCoboundaries_succ D).mp ha
    rw [Nat.succ_add, mem_koszulCoboundaries_succ]
    exact ⟨_, koszulCup_mem γ hγ hu hb, by rw [koszulCup_leibniz γ hγ hu hb, hdb]; simp⟩

lemma koszulCup_boundary_right (ha : a ∈ Z p) (hb : b ∈ B q) :
    koszulCup γ hγ a b ∈ B (p + q) := by
  obtain ⟨ha, hda⟩ := (mem_koszulCocycles D).mp ha
  cases q with
  | zero => simp at hb; simp [hb]
  | succ q =>
    obtain ⟨v, hv, rfl⟩ := (mem_koszulCoboundaries_succ D).mp hb
    let s := (-1 : ℤˣ) ^ p
    have h : s • koszulCup γ hγ a (koszulCochainDifferential D v) ∈ B (p + q.succ) := by
      rw [Nat.add_succ, mem_koszulCoboundaries_succ]
      exact ⟨_, koszulCup_mem γ hγ ha hv, by rw [koszulCup_leibniz γ hγ ha hv, hda]; simp [s]⟩
    rcases Int.units_eq_one_or s with hs | hs <;> simpa [hs, Units.neg_smul] using h

variable (p q)

/-- The Koszul cohomology group for the differences `γ i - 1`. -/
abbrev KoszulActionCohomology := Z p ⧸ (B p).comap (Z p).subtype

/-- Twisted multiplication restricted to the spaces of cocycles. -/
def koszulCupCycles : Z p →ₗ[R] Z q →ₗ[R] Z (p + q) :=
  LinearMap.mk₂ R (fun a b ↦ ⟨koszulCup γ hγ a.val b.val,
      koszulCup_cocycle γ hγ a.property b.property⟩)
    (fun a b c ↦ Subtype.ext (by simp))
    (fun r a b ↦ Subtype.ext (by simp))
    (fun a b c ↦ Subtype.ext (by simp))
    (fun r a b ↦ Subtype.ext (by simp))

/-- The bilinear product induced by twisted Koszul multiplication. -/
def koszulCohomologyCup :
    KoszulActionCohomology γ p →ₗ[R] KoszulActionCohomology γ q →ₗ[R]
      KoszulActionCohomology γ (p + q) := by
  let π := ((B (p + q)).comap (Z (p + q)).subtype).mkQ
  refine LinearMap.liftQ₂ _ _ ((koszulCupCycles γ hγ p q).compr₂ π) ?_ ?_
  · intro a ha
    refine LinearMap.ext fun b ↦ (Submodule.Quotient.mk_eq_zero _).mpr ?_
    exact koszulCup_boundary_left γ hγ (p := p) ha b.property
  · intro b hb
    refine LinearMap.ext fun a ↦ (Submodule.Quotient.mk_eq_zero _).mpr ?_
    exact koszulCup_boundary_right γ hγ (q := q) a.property hb

theorem koszulCohomologyCup_mk (a : Z p) (b : Z q) :
    koszulCohomologyCup γ hγ p q (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (koszulCupCycles γ hγ p q a b) :=
  (rfl)

end TauCeti
