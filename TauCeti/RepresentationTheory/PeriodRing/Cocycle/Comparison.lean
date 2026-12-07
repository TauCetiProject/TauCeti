/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Cocycle.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import TauCeti.Algebra.Module.Filtration.Finrank
import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing

/-!
# Change of period ring, cohomology comparison, and rank for period-trivialized cocycles

Properties of `Representation.periodCocycles B ρ` for a representation `ρ` of `G` on an
`F`-module `V` and a commutative `F`-algebra `B` with a `G`-action by `F`-algebra endomorphisms:

* **Change of period ring**: `G`-equivariant `F`-algebra maps transfer `periodCocycles`, so two
  period rings with maps in both directions—or an injective `ι : B₀ →ₐ[F] B` whose range contains
  a `G`-equivariant endomorphism `φ : B →ₐ[F] B`—yield the same submodule of trivialized cocycles.
* **Commuting actions**: any `DistribSMul R V` commuting with `F` and `G` preserves
  `ρ.periodCocycles B`.
* **Group cohomology and dimension**: `c ∈ ρ.periodCocycles B` iff `1 ⊗ c` lies in
  `groupCohomology.coboundaries₁ (Rep.of (ρ.periodRepresentation B))`, `ρ.periodCocycles B`
  lies in `cocycles₁` for nontrivial `B` over a field,
  `dim_F (ρ.periodCocycles B) + dim_F ρ.invariants = dim_F V + dim_F (Z_B / B¹)`, and when a
  multiset `J` records the graded-piece dimensions of an exhaustive decreasing filtration `Fil` on
  a finite-dimensional `K`-space `D`, the cocycle rank formula
  `dim_F (ρ.periodCocycles B) = dim_F V + [K : F] · #{u ∈ J : u < m}` is equivalent to the
  Bloch–Kato dimension formula
  `dim_F (Z_B / B¹) = [K : F] · dim_K (D / Fil m) + dim_F ρ.invariants`.

## Provenance

Original formalization with no external formal source; written directly in Tau Ceti's
`Representation.periodCocycles` and `groupCohomology` framework.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. **86** (1990), 333–400.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

section CommRing

variable {F G B V : Type*} [CommRing F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V] [Module F V]

/-- A `G`-equivariant `F`-algebra homomorphism `φ : B →ₐ[F] B'` maps `B`-trivialized cocycles
into `B'`-trivialized cocycles. -/
theorem periodCocycles_le_of_algHom {B' : Type*} [CommRing B'] [Algebra F B']
    [MulSemiringAction G B'] [SMulCommClass G F B'] (ρ : Representation F G V) (φ : B →ₐ[F] B')
    (hφ : ∀ (g : G) (b : B), φ (g • b) = g • φ b) :
    ρ.periodCocycles B ≤ ρ.periodCocycles B' := by
  intro c hc
  obtain ⟨y, hy⟩ := mem_periodCocycles_iff.mp hc
  refine mem_periodCocycles_iff.mpr ⟨φ.toLinearMap.rTensor V y, fun g ↦ ?_⟩
  have h := congrArg (φ.toLinearMap.rTensor V) (hy g)
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, map_sub] at h
  rw [h, periodAction_apply, periodAction_apply, rTensor_map_toAlgHom_comm ρ φ hφ g y]

/-- Two period rings linked by `G`-equivariant `F`-algebra homomorphisms in both directions
have the same submodule of trivialized cocycles. -/
theorem periodCocycles_eq_of_algHom {B' : Type*} [CommRing B'] [Algebra F B']
    [MulSemiringAction G B'] [SMulCommClass G F B'] (ρ : Representation F G V)
    (φ : B →ₐ[F] B') (hφ : ∀ (g : G) (b : B), φ (g • b) = g • φ b)
    (ψ : B' →ₐ[F] B) (hψ : ∀ (g : G) (b' : B'), ψ (g • b') = g • ψ b') :
    ρ.periodCocycles B = ρ.periodCocycles B' :=
  le_antisymm (periodCocycles_le_of_algHom ρ φ hφ) (periodCocycles_le_of_algHom ρ ψ hψ)

/-- If `ι : B₀ →ₐ[F] B` is an injective `G`-equivariant `F`-algebra homomorphism and
`φ : B →ₐ[F] B` is a `G`-equivariant `F`-algebra endomorphism with `Set.range φ ⊆ Set.range ι`
(for example, Frobenius on `B_max` factoring through `B_cris ↪ B_max`), then
`ρ.periodCocycles B₀ = ρ.periodCocycles B`. -/
theorem periodCocycles_eq_of_range_subset {B₀ : Type*} [CommRing B₀] [Algebra F B₀]
    [MulSemiringAction G B₀] [SMulCommClass G F B₀] (ρ : Representation F G V)
    (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
    (hι : ∀ (g : G) (b₀ : B₀), ι (g • b₀) = g • ι b₀)
    (φ : B →ₐ[F] B) (hφ : ∀ (g : G) (b : B), φ (g • b) = g • φ b)
    (hrange : Set.range φ ⊆ Set.range ι) :
    ρ.periodCocycles B₀ = ρ.periodCocycles B := by
  let ψ : B →ₐ[F] B₀ :=
    ((AlgEquiv.ofInjective ι hι_inj).symm : ι.range →ₐ[F] B₀).comp
      (φ.codRestrict ι.range fun b ↦ hrange ⟨b, rfl⟩)
  have hιψ (b : B) : ι (ψ b) = φ b := by
    have h := congrArg Subtype.val <| (AlgEquiv.ofInjective ι hι_inj).apply_symm_apply
      (φ.codRestrict ι.range (fun b ↦ hrange ⟨b, rfl⟩) b)
    exact (AlgEquiv.ofInjective_apply (f := ι) hι_inj _).symm.trans h
  have hψ (g : G) (b : B) : ψ (g • b) = g • ψ b :=
    hι_inj (by rw [hι, hιψ, hιψ, hφ])
  exact periodCocycles_eq_of_algHom ρ ι hι ψ hψ

/-- Any scalar action on `V` commuting with `F` and `G` preserves `ρ.periodCocycles B`. -/
theorem smul_mem_periodCocycles {R : Type*} [DistribSMul R V] [SMulCommClass F R V]
    (ρ : Representation F G V) {c : G → V} (hc : c ∈ ρ.periodCocycles B) (r : R)
    (hr : ∀ (g : G) (v : V), ρ g (r • v) = r • ρ g v) :
    r • c ∈ ρ.periodCocycles B :=
  comp_mem_periodCocycles hc
    { toFun := (r • ·), map_add' := smul_add r, map_smul' := fun _ _ ↦ by simp [smul_comm] }
    fun g v ↦ (hr g v).symm

end CommRing

section Finrank

variable {F G : Type*} (B : Type*) {V : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- Dimension identity for `0 → B¹(G, V) → periodCocycles B ρ → periodCocycles B ρ / B¹ → 0`
together with `0 → ker coboundary → V → B¹(G, V) → 0`. -/
theorem finrank_periodCocycles_add_finrank_ker_coboundary [Monoid G] [MulSemiringAction G B]
    [SMulCommClass G F B] (ρ : Representation F G V) [Module.Finite F (ρ.periodCocycles B)] :
    Module.finrank F (ρ.periodCocycles B) + Module.finrank F (LinearMap.ker ρ.coboundary) =
      Module.finrank F V +
        Module.finrank F (ρ.periodCocycles B ⧸
          (LinearMap.range ρ.coboundary).comap (ρ.periodCocycles B).subtype) := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range ρ.coboundary).comap (ρ.periodCocycles B).subtype)
  have h2 := (Submodule.comapSubtypeEquivOfLe (range_coboundary_le_periodCocycles B ρ)).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker ρ.coboundary
  omega

/-- Group-representation version of `finrank_periodCocycles_add_finrank_ker_coboundary`,
relating `finrank F (ρ.periodCocycles B)` to `V`, `ρ.invariants`, and the quotient by
coboundaries. -/
theorem finrank_periodCocycles_add_finrank_invariants [Group G] [MulSemiringAction G B]
    [SMulCommClass G F B] (ρ : Representation F G V) [Module.Finite F (ρ.periodCocycles B)] :
    Module.finrank F (ρ.periodCocycles B) + Module.finrank F ρ.invariants =
      Module.finrank F V +
        Module.finrank F (ρ.periodCocycles B ⧸
          (LinearMap.range ρ.coboundary).comap (ρ.periodCocycles B).subtype) := by
  rw [← ker_coboundary]; exact finrank_periodCocycles_add_finrank_ker_coboundary B ρ

/-- Equivalence between a rank formula for `ρ.periodCocycles B` and the corresponding dimension
formula for its quotient by coboundaries. -/
theorem finrank_periodCocycles_eq_add_iff [Group G] [MulSemiringAction G B]
    [SMulCommClass G F B] (ρ : Representation F G V) [Module.Finite F (ρ.periodCocycles B)]
    (d : ℕ) :
    Module.finrank F (ρ.periodCocycles B) = Module.finrank F V + d ↔
      Module.finrank F (ρ.periodCocycles B ⧸
        (LinearMap.range ρ.coboundary).comap (ρ.periodCocycles B).subtype) =
        d + Module.finrank F ρ.invariants := by
  have h := finrank_periodCocycles_add_finrank_invariants B ρ
  omega

/-- Given a field extension `K / F`, an exhaustive decreasing filtration `Fil` on a
finite-dimensional `K`-space `D`, and a multiset `J : Multiset ℤ` whose multiplicities equal the
graded-piece dimensions `finrank K (Fil u ⧸ Fil (u + 1))`, the cocycle rank formula
`finrank F (ρ.periodCocycles B) = finrank F V + [K : F] · #{u ∈ J : u < m}` is equivalent to the
Bloch–Kato dimension formula
`finrank F (Z_B / B¹) = [K : F] · finrank K (D ⧸ Fil m) + finrank F ρ.invariants`. -/
theorem finrank_periodCocycles_eq_add_mul_card_filter_lt_iff [Group G] [MulSemiringAction G B]
    [SMulCommClass G F B] (ρ : Representation F G V) [Module.Finite F (ρ.periodCocycles B)]
    {K D : Type*} [Field K] [Algebra F K] [AddCommGroup D] [Module K D] [Module.Finite K D]
    {Fil : ℤ → Submodule K D} (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤)
    {J : Multiset ℤ}
    (hJ : ∀ u : ℤ, J.count u = Module.finrank K (Fil u ⧸ (Fil (u + 1)).comap (Fil u).subtype))
    (m : ℤ) :
    Module.finrank F (ρ.periodCocycles B) =
        Module.finrank F V + Module.finrank F K * (J.filter (· < m)).card ↔
      Module.finrank F (ρ.periodCocycles B ⧸
        (LinearMap.range ρ.coboundary).comap (ρ.periodCocycles B).subtype) =
        Module.finrank F K * Module.finrank K (D ⧸ Fil m) + Module.finrank F ρ.invariants := by
  rw [TauCeti.card_filter_lt_eq_finrank_quotient_of_antitone hFil htop hJ m]
  exact finrank_periodCocycles_eq_add_iff B ρ _

end Finrank

/-- A map `c : G → V` lies in `ρ.periodCocycles B` if and only if `g ↦ 1 ⊗ c g` is a
`1`-coboundary for `ρ.periodRepresentation B`. -/
theorem mem_periodCocycles_iff_mem_coboundaries₁.{u} {F G B V : Type u} [CommRing F] [Group G]
    [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V) (c : G → V) :
    c ∈ ρ.periodCocycles B ↔
      (fun g ↦ (1 : B) ⊗ₜ[F] c g) ∈
        groupCohomology.coboundaries₁ (Rep.of (ρ.periodRepresentation B)) := by
  rw [mem_periodCocycles_iff, groupCohomology.coboundaries₁, ← coboundary_eq_d₀₁_hom,
    LinearMap.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, funext fun g ↦ ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, fun g ↦ ?_⟩⟩
  · simpa [coboundary_apply, periodRepresentation_apply] using (hy g).symm
  · simpa [coboundary_apply, periodRepresentation_apply] using (congrFun hy g).symm

/-- When `B` is nontrivial over a field `F`, every `B`-trivialized cocycle is a `1`-cocycle in
`groupCohomology.cocycles₁ (Rep.of ρ)`. -/
theorem periodCocycles_le_cocycles₁.{u} {F G B V : Type u} [Field F] [Group G]
    [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B] [Nontrivial B]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V) :
    ρ.periodCocycles B ≤ groupCohomology.cocycles₁ (Rep.of ρ) := fun _ hc ↦
  (groupCohomology.mem_cocycles₁_iff _).mpr fun g h ↦ by
    simpa [Rep.of_ρ, add_comm] using map_mul_of_mem_periodCocycles hc g h

end Representation
