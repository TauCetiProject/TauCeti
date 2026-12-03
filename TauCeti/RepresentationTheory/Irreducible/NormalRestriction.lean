/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.RepresentationTheory.Irreducible
import Mathlib.Algebra.Polynomial.Roots

/-!
# Finite image from a finite irreducible restriction to a normal subgroup

Let `ρ` be a representation of a group `G` over an algebraically closed field, and `N` a normal
subgroup on which `ρ` restricts irreducibly with finite image. Then `ρ` has finite image exactly
when its determinant does. Neither `G` nor `G ⧸ N` need be finite.

Conjugation by `ρ g` permutes the finite set `ρ(N)`, so up to finitely many choices `ρ g` is
determined by `ρ g'` for a `g'` inducing the same permutation; then `ρ (g'⁻¹ * g)` commutes with the
irreducible `ρ(N)`, so it is a scalar by Schur's lemma, and a scalar `c` of determinant
`c ^ dim V` lies in a finite set once the determinant takes finitely many values.

Without the determinant condition the statement fails: for `G = N × ℤ` and `ρ (n, m) = 2 ^ m • σ n`
with `σ` irreducible of finite image, the image of `ρ` is infinite. Normality cannot be dropped
either: the quaternion group in `SL₂(ℤ[i])` acts irreducibly on `ℂ²` with finite image, while
`SL₂(ℤ[i])` itself is infinite.

This is the finiteness half of the normal restriction lemma of Landesman and Litt, which passes
finiteness of the monodromy of a family of curves restricted to a fibre to the whole family.

## Main results

* `Representation.finite_range_iff_finite_range_det`: if `ρ` restricts irreducibly to a normal
  subgroup with finite image, then `ρ` has finite image exactly when `det ∘ ρ` does.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Lemma 2.4.1.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Finitely many scalars have their `d`-th power in a finite set, for `0 < d`. -/
private theorem finite_setOf_pow_mem {D : Set k} (hD : D.Finite) {d : ℕ} (hd : 0 < d) :
    {c : k | c ^ d ∈ D}.Finite :=
  hD.preimage' fun a _ ↦ (Polynomial.nthRootsFinset d a).finite_toSet.subset fun _ hc ↦
    (Polynomial.mem_nthRootsFinset hd a).2 hc

/-- If `g` and `g'` induce the same conjugation on the image of `N`, then `ρ (g'⁻¹ * g)` commutes
with the image of `N`. -/
private theorem apply_comm_of_conj_eq {ρ : Representation k G V} {N : Subgroup G}
    {g g' : G} (h : ∀ n ∈ N, ρ (g' * n * g'⁻¹) = ρ (g * n * g⁻¹)) (n : N) (v : V) :
    ρ (g'⁻¹ * g) (ρ n v) = ρ n (ρ (g'⁻¹ * g) v) := by
  have key : ρ (g'⁻¹ * g) * ρ n = ρ n * ρ (g'⁻¹ * g) := by
    calc ρ (g'⁻¹ * g) * ρ n = ρ g'⁻¹ * ρ (g * n * g⁻¹) * ρ g := by
          simp only [← map_mul]; congr 1; group
      _ = ρ g'⁻¹ * ρ (g' * n * g'⁻¹) * ρ g := by rw [h n n.property]
      _ = ρ n * ρ (g'⁻¹ * g) := by simp only [← map_mul]; congr 1; group
  exact LinearMap.congr_fun key v

/-- **Finite image from a finite irreducible restriction to a normal subgroup.** Over an
algebraically closed field, let `ρ` restrict irreducibly to a normal subgroup `N` with finite
image. Then `ρ` has finite image exactly when its determinant takes finitely many values. No
finiteness of `G` or of `G ⧸ N` is assumed, and `V` is not assumed finite-dimensional: an
irreducible representation with finite image is. -/
theorem finite_range_iff_finite_range_det [IsAlgClosed k] {ρ : Representation k G V}
    {N : Subgroup G} [N.Normal] (hN : IsIrreducible (ρ.comp N.subtype))
    (hNfin : (Set.range (ρ.comp N.subtype)).Finite) :
    (Set.range ρ).Finite ↔ (Set.range fun g ↦ LinearMap.det (ρ g)).Finite := by
  refine ⟨fun h ↦ (h.image LinearMap.det).subset
    (Set.range_subset_iff.2 fun g ↦ Set.mem_image_of_mem _ ⟨g, rfl⟩), fun hdet ↦ ?_⟩
  have := hN.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have : FiniteDimensional k V := hN.finiteDimensional_of_isGFinite
    ((isGFinite_iff _ _).2 <| FiniteDimensional.span_of_finite k <|
      (hNfin.image fun f ↦ f v).subset <| Set.range_subset_iff.2 fun n ↦
        Set.mem_image_of_mem (fun f : V →ₗ[k] V ↦ f v) (Set.mem_range_self n)) hv
  -- Conjugation by `ρ g` permutes the finite image `S` of `N`.
  set S := Set.range (ρ.comp N.subtype)
  have hconj (g : G) (s : S) : ρ g * s * ρ g⁻¹ ∈ S := by
    obtain ⟨_, n, rfl⟩ := s
    exact ⟨⟨g * n * g⁻¹, ‹N.Normal›.conj_mem n n.property g⟩, by simp [map_mul]⟩
  let c : G → S → S := fun g s ↦ ⟨ρ g * s * ρ g⁻¹, hconj g s⟩
  -- A chosen element inducing each permutation that occurs.
  let rep : Set.range c → G := fun φ ↦ φ.property.choose
  have hrep (φ : Set.range c) : c (rep φ) = φ := φ.property.choose_spec
  -- The scalars whose determinant is a value of `det ∘ ρ`.
  set Λ := {μ : k | μ ^ finrank k V ∈ Set.range fun g ↦ LinearMap.det (ρ g)}
  have : Finite S := hNfin.to_subtype
  have : Finite Λ := (finite_setOf_pow_mem hdet Module.finrank_pos).to_subtype
  -- Each `ρ g` is a scalar in `Λ` times `ρ g'` for the chosen `g'` inducing the same permutation.
  refine (Set.finite_range fun p : Λ × Set.range c ↦ (p.1 : k) • ρ (rep p.2)).subset ?_
  rintro _ ⟨g, rfl⟩
  let φ : Set.range c := ⟨c g, g, rfl⟩
  suffices ∃ μ ∈ Λ, ρ g = μ • ρ (rep φ) by
    obtain ⟨μ, hμΛ, h⟩ := this
    exact ⟨(⟨μ, hμΛ⟩, φ), h.symm⟩
  have hg' : c (rep φ) = c g := hrep φ
  generalize rep φ = g' at hg' ⊢
  have hconj_eq (n : G) (hn : n ∈ N) : ρ (g' * n * g'⁻¹) = ρ (g * n * g⁻¹) := by
    simpa [c, map_mul] using congrArg Subtype.val (congrFun hg' ⟨ρ n, ⟨n, hn⟩, rfl⟩)
  obtain ⟨μ, hμ⟩ := IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ.comp N.subtype)
    (ρ (g'⁻¹ * g)) fun n v ↦ apply_comm_of_conj_eq hconj_eq n v
  have hscalar : ρ (g'⁻¹ * g) = μ • 1 := LinearMap.ext hμ
  have hg : ρ g = ρ g' * ρ (g'⁻¹ * g) := by rw [← map_mul, mul_inv_cancel_left]
  exact ⟨μ, ⟨g'⁻¹ * g, by simp [hscalar, LinearMap.det_smul]⟩,
    LinearMap.ext fun w ↦ by simp [hg, hscalar]⟩

end Representation
