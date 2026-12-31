/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.GeneralPosition
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ConfigurationComplex.System

/-!
# The complex of points of a projective space in general position

Let a group `G` act linearly on a vector space `V` over a division ring `K`. The injective words
of points of `ℙ K V` in general position, in the sense of `Projectivization.IsGeneralPosition`,
form a system of configurations `TauCeti.projectivizationGeneralPosition G K V`. Its Hochschild
complex is the complex `GP_*` of tuples of points in general position. For the projective plane,
these are the tuples of pairwise distinct points no three of which are collinear
(`TauCeti.mem_projectivizationGeneralPosition_carrier_iff_of_rank_eq_three`), and the main case
is that of `GL₃(K)` acting on them.

If `K` is infinite and `V` has dimension at least two, then finitely many tuples in general position
can be extended by a common point. So `GP_*`, like the complex of all the ordered configurations of
points of `ℙ K V`, is a resolution of the trivial representation, and so is the norm cone of
`GP_*`. These are the instances of `TauCeti.ConfigurationSystem.quasiIso_εToSingle₀`,
`TauCeti.ConfigurationSystem.quasiIso_toConfigurationComplex` and
`TauCeti.ConfigurationSystem.quasiIso_normConeε` for the system
`TauCeti.projectivizationGeneralPosition G K V`, whose hypothesis is provided by
`TauCeti.hasCommonExtensions_projectivizationGeneralPosition`.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Example VI.5.9.1.
-/

public section

noncomputable section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace TauCeti

universe v w

variable (G : Type v) [Group G] (K : Type*) [DivisionRing K] (V : Type w) [AddCommGroup V]
  [Module K V] [DistribMulAction G V] [SMulCommClass G K V]

/-- The system of configurations of points of `ℙ K V` in general position. -/
def projectivizationGeneralPosition : ConfigurationSystem G (ℙ K V) where
  carrier _ :=
    { carrier := {x | IsGeneralPosition x}
      smul_mem' g _ hx := (isGeneralPosition_smul_iff g).2 hx }
  trans_mem e _ hx := IsGeneralPosition.comp hx e.injective

variable {G K V} {n : ℕ}

@[simp]
theorem mem_projectivizationGeneralPosition_carrier_iff {x : Fin n ↪ ℙ K V} :
    x ∈ (projectivizationGeneralPosition G K V).carrier n ↔ IsGeneralPosition x :=
  Iff.rfl

/-- On the projective line, every injective word is in general position. -/
theorem projectivizationGeneralPosition_eq_top_of_rank_eq_two (h : Module.rank K V = 2) :
    projectivizationGeneralPosition G K V = ⊤ := by
  ext n x
  simp only [mem_projectivizationGeneralPosition_carrier_iff, ConfigurationSystem.top_carrier]
  exact iff_of_true ((isGeneralPosition_iff_injective_of_rank_eq_two h).2 x.injective) trivial

/-- In the projective plane, an injective word is in general position when no three of its points
are collinear. -/
theorem mem_projectivizationGeneralPosition_carrier_iff_of_rank_eq_three (h : Module.rank K V = 3)
    {x : Fin n ↪ ℙ K V} : x ∈ (projectivizationGeneralPosition G K V).carrier n ↔
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ IsCollinear {x i, x j, x k} := by
  rw [mem_projectivizationGeneralPosition_carrier_iff, isGeneralPosition_iff_of_rank_eq_three h]
  exact and_iff_right x.injective

variable (G) in
/-- **Tuples in general position have common extensions.** If `K` is infinite and `V` has
dimension at least two, then finitely many tuples of points of `ℙ K V` in general position can be
extended by one common point. -/
theorem hasCommonExtensions_projectivizationGeneralPosition [Infinite K] (h : 1 < Module.rank K V) :
    (projectivizationGeneralPosition G K V).HasCommonExtensions where
  nonempty_carrier_zero := ⟨⟨default, isGeneralPosition_of_isEmpty _⟩⟩
  exists_forall_cons_mem {n} s := by
    have : Nontrivial V := rank_pos_iff_nontrivial.1 (zero_lt_one.trans h)
    obtain ⟨p, hp⟩ := exists_forall_isGeneralPosition_cons (K := K)
      (S := (fun x : (projectivizationGeneralPosition G K V).carrier n ↦ ⇑(x : Fin n ↪ ℙ K V)) '' s)
      (s.finite_toSet.image _) (by rintro _ ⟨x, -, rfl⟩; exact x.property)
    refine ⟨p, fun x hx ↦ ?_⟩
    have hpx := hp _ (Set.mem_image_of_mem _ hx)
    exact ⟨(Fin.cons_injective_iff.1 (hpx.injective h)).1, by simpa using hpx⟩

/-- Over an infinite field, tuples in general position of points of the projective space of
`Kⁿ⁺²` have common extensions. -/
instance [Infinite K] [DistribMulAction G (Fin (n + 2) → K)] [SMulCommClass G K (Fin (n + 2) → K)] :
    (projectivizationGeneralPosition G K (Fin (n + 2) → K)).HasCommonExtensions :=
  hasCommonExtensions_projectivizationGeneralPosition G <| by
    rw [rank_fin_fun]
    exact_mod_cast (by omega : 1 < n + 2)

end TauCeti
