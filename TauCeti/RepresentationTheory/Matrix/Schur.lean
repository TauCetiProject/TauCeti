/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.SimpleModule.LocalRing

/-!
# Schur matrix representations

A representation `ρbar : G →* GL n k` is *Schur* if its only endomorphisms are the scalars:
every matrix over `k` commuting with all `ρbar g` is a scalar matrix. Over a local ring it
suffices to check this after reduction to the residue field or any extension of it.

## Main definitions

* `MonoidHom.IsSchur ρbar`: every matrix commuting with the image of `ρbar` is scalar.

## Main results

* `MonoidHom.IsSchur.mem_range_scalar_of_commute`: an invertible matrix centralising a Schur
  representation is a scalar unit.
* `MonoidHom.IsSchur.of_span_eq_top`: a representation whose image spans the full matrix algebra
  (for instance an absolutely irreducible one) is Schur.
* `MonoidHom.isSchur_one_iff`: the trivial representation is Schur exactly in rank at most one.
* `MonoidHom.IsSchur.of_map`: Schur lifts along local maps into fields.
* `MonoidHom.IsSchur.exists_mem_ker_map_conj_eq`: over a coefficient ring whose units surject onto
  those of `k`, two lifts of a Schur representation that are conjugate are strictly conjugate.

## References

* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3.1, Definition 3.4 and
  the remark following it.
* B. Mazur, *Deforming Galois representations*, in *Galois groups over `ℚ`*, MSRI Publ. 16
  (1989), 385–437, §§1.1–1.2.
-/

public section

open Matrix

universe u v w x

namespace MonoidHom

variable {G : Type w} [Monoid G] {k : Type v} [CommRing k] {n : Type x} [Fintype n] [DecidableEq n]

/-- A representation `ρbar : G →* GL n k` is *Schur* if its only endomorphisms are the scalars:
every matrix over `k` commuting with all `ρbar g` is a scalar matrix. -/
def IsSchur (ρbar : G →* GL n k) : Prop :=
  ∀ M : Matrix n n k, (∀ g, Commute M (ρbar g : Matrix n n k)) → M ∈ Set.range (scalar n)

/-- Unfolding `MonoidHom.IsSchur`. -/
theorem isSchur_iff {ρbar : G →* GL n k} :
    ρbar.IsSchur ↔
      ∀ M : Matrix n n k, (∀ g, Commute M (ρbar g : Matrix n n k)) → M ∈ Set.range (scalar n) :=
  Iff.rfl

namespace IsSchur

variable {ρbar : G →* GL n k}

/-- A matrix commuting with the image of a Schur representation is scalar. -/
theorem mem_range_scalar (hρbar : ρbar.IsSchur) {M : Matrix n n k}
    (hM : ∀ g, Commute M (ρbar g : Matrix n n k)) : M ∈ Set.range (scalar n) :=
  hρbar M hM

/-- An invertible matrix commuting with the image of a Schur representation is a scalar unit. -/
theorem mem_range_scalar_of_commute (hρbar : ρbar.IsSchur) {c : GL n k}
    (hc : ∀ g, Commute c (ρbar g)) : c ∈ (GeneralLinearGroup.scalar n).range := by
  rw [← GeneralLinearGroup.center_eq_range_scalar]
  exact GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
    (hρbar.mem_range_scalar fun g ↦ (hc g).units_val)

/-- A representation whose image spans the full matrix algebra is Schur. Over a field this is the
case for an absolutely irreducible representation, by Burnside's theorem. -/
theorem of_span_eq_top
    (h : Submodule.span k (Set.range fun g ↦ (ρbar g : Matrix n n k)) = ⊤) : ρbar.IsSchur := by
  intro M hM
  rw [← center_eq_range, Semigroup.mem_center_iff]
  intro N
  have hN := Algebra.adjoin_le_centralizer_centralizer k _
    (Algebra.span_le_adjoin k _ (h ▸ Submodule.mem_top : N ∈ _))
  exact (hN M fun _ ⟨g, hg⟩ ↦ hg ▸ (hM g).symm.eq).symm

end IsSchur

/-- Every representation of rank at most one is Schur. -/
theorem isSchur_of_subsingleton [Subsingleton n] (ρbar : G →* GL n k) : ρbar.IsSchur :=
  fun _ _ ↦ mem_range_scalar_of_commute_single fun i j hij ↦ (hij (Subsingleton.elim i j)).elim

variable (G) in
/-- The trivial representation is Schur exactly in rank at most one: in rank at least two every
matrix commutes with it, including non-scalar ones. -/
theorem isSchur_one_iff [Nontrivial k] : (1 : G →* GL n k).IsSchur ↔ Subsingleton n := by
  refine ⟨fun h ↦ ⟨fun i j ↦ by_contra fun hij ↦ ?_⟩, fun _ ↦ isSchur_of_subsingleton _⟩
  obtain ⟨c, hc⟩ := h (single i j 1) fun _ ↦ by simp
  have h := congr_fun₂ hc i j
  rw [single_apply_same, scalar_apply, diagonal_apply_ne _ hij] at h
  exact one_ne_zero h.symm

namespace IsSchur

variable {ρbar : G →* GL n k} {A : Type u} [CommRing A]

/-- Let `π : A →+* k` be a ring map whose induced map on units is surjective, for instance the
residue map of a local ring (`IsLocalRing.surjective_units_map_of_local_ringHom`). If two
homomorphisms `ρ ρ' : G →* GL n A` both reduce to a Schur representation `ρbar` along `π` and are
conjugate by some `a : GL n A`, then they are conjugate by an element of the kernel of the
reduction `GL n A →* GL n k`. -/
theorem exists_mem_ker_map_conj_eq (hρbar : ρbar.IsSchur) (π : A →+* k)
    (hπ : Function.Surjective (Units.map (π : A →* k))) {ρ ρ' : G →* GL n A}
    (hρ : ∀ g, GeneralLinearGroup.map π (ρ g) = ρbar g)
    (hρ' : ∀ g, GeneralLinearGroup.map π (ρ' g) = ρbar g) {a : GL n A}
    (ha : ∀ g, a * ρ g * a⁻¹ = ρ' g) :
    ∃ b ∈ (GeneralLinearGroup.map (n := n) π).ker, ∀ g, b * ρ g * b⁻¹ = ρ' g := by
  -- The reduction of `a` centralises `ρbar`, hence is a scalar unit `u`.
  have hc : ∀ g, Commute (GeneralLinearGroup.map π a) (ρbar g) := fun g ↦ by
    have := congrArg (GeneralLinearGroup.map π) (ha g)
    rw [map_mul, map_mul, map_inv, hρ, hρ', mul_inv_eq_iff_eq_mul] at this
    exact this
  obtain ⟨u, hu⟩ := hρbar.mem_range_scalar_of_commute hc
  -- Dividing `a` by a unit `v` lifting `u` gives a strict conjugator.
  obtain ⟨v, rfl⟩ := hπ u
  refine ⟨GeneralLinearGroup.scalar n v⁻¹ * a, ?_, fun g ↦ ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, ← hu, GeneralLinearGroup.map_scalar, ← map_mul, map_inv,
      inv_mul_cancel, map_one]
  · -- Conjugation by the scalar `v⁻¹` is trivial.
    calc _ = GeneralLinearGroup.scalar n v⁻¹ * (a * ρ g * a⁻¹) *
          GeneralLinearGroup.scalar n v := by rw [map_inv]; group
      _ = ρ' g := by
          rw [GeneralLinearGroup.scalar_commute, mul_assoc, ← map_mul, inv_mul_cancel, map_one,
            mul_one, ha]

open IsLocalRing

variable {K : Type v} [Field K] {ρ : G →* GL n A}

-- A nonzero ideal of entries would give a nonzero residual endomorphism with a zero diagonal
-- entry, contradicting the Schur hypothesis.
private theorem eq_zero_of_commute_of_apply_eq_zero (π : A →+* K) [IsLocalHom π]
    (hρ : ((GeneralLinearGroup.map π).comp ρ).IsSchur) {X : Matrix n n A}
    (hX : ∀ g, Commute X (ρ g : Matrix n n A)) (i₀ : n) (h₀ : X i₀ i₀ = 0) : X = 0 := by
  have : IsLocalRing A := π.domain_isLocalRing
  have : IsSimpleModule A (ResidueField A) :=
    (isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective (S := ResidueField A)
      residue_surjective).mpr inferInstance
  let φ := ResidueField.lift π
  let I := Submodule.span A (Set.range (Function.uncurry X))
  have hmem (p : n × n) : Function.uncurry X p ∈ I := Submodule.subset_span ⟨p, rfl⟩
  let x (i j : n) : I := ⟨X i j, hmem (i, j)⟩
  suffices Subsingleton I from Matrix.ext fun i j ↦
    congrArg Subtype.val (Subsingleton.elim (x i j) 0)
  by_contra! hI
  have : Module.Finite A I := Module.Finite.span_of_finite A (Set.finite_range _)
  obtain ⟨f, hf⟩ := TauCeti.IsLocalRing.exists_linearMap_ne_zero_of_isSimpleModule
    (R := A) (M := I) (N := ResidueField A)
  -- Apply `f` to the commutation equations inside the ideal, not to the reductions of its entries.
  let Y : Matrix n n K := Matrix.of fun i j ↦ φ (f (x i j))
  have hY (g : G) : Commute Y (((GeneralLinearGroup.map π).comp ρ) g : Matrix n n K) := by
    refine Matrix.ext fun i j ↦ ?_
    have he : ∑ l, (ρ g l j) • x i l = ∑ l, (ρ g i l) • x l j := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_mul, x]
      simpa only [Matrix.mul_apply, mul_comm (X i _)] using congr_fun₂ (hX g).eq i j
    have he' := congrArg (fun z ↦ φ (f z)) he
    simp only [map_sum, map_smul, Algebra.smul_def, ResidueField.algebraMap_eq, map_mul,
      φ, ResidueField.lift_residue_apply] at he'
    simpa only [Matrix.mul_apply, MonoidHom.comp_apply, GeneralLinearGroup.map_apply, Y,
      Matrix.of_apply, mul_comm (φ (f (x i _)))] using he'
  obtain ⟨c, hc⟩ := hρ.mem_range_scalar hY
  have hx₀ : x i₀ i₀ = 0 := Subtype.ext h₀
  have hc₀ : c = 0 := by simpa [Y, hx₀] using congr_fun₂ hc i₀ i₀
  rw [hc₀, map_zero] at hc
  have hx (i j : n) : f (x i j) = 0 := by
    apply φ.injective
    rw [map_zero]
    simpa only [Y, Matrix.of_apply, Matrix.zero_apply] using (congr_fun₂ hc i j).symm
  apply hf
  apply LinearMap.ext_on_range ((Submodule.span_range_subtype_eq_top_iff I hmem).mpr rfl)
  intro p
  rw [LinearMap.zero_apply]
  exact hx p.1 p.2

/-- A representation over a commutative local ring is Schur if its image under a local map
into a field is Schur. The field may be a proper extension of the residue field. -/
theorem of_map (π : A →+* K) [IsLocalHom π]
    (hρ : ((GeneralLinearGroup.map π).comp ρ).IsSchur) : ρ.IsSchur := by
  rcases isEmpty_or_nonempty n with h | h
  · exact isSchur_of_subsingleton ρ
  obtain ⟨i⟩ := h
  rw [isSchur_iff]
  intro M hM
  refine ⟨M i i, (sub_eq_zero.mp ?_).symm⟩
  exact eq_zero_of_commute_of_apply_eq_zero π hρ
    (fun g ↦ (hM g).sub_left (scalar_commute _ (Commute.all _) _)) i (by simp)

end IsSchur

end MonoidHom
