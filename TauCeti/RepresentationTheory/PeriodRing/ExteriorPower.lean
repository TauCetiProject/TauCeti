/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Alternating.BaseChange
public import TauCeti.LinearAlgebra.Alternating.RestrictScalars
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import TauCeti.LinearAlgebra.Multilinear.Span
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Exterior powers of period-admissible representations

Let `ρ` be a representation of a monoid `G` on an `F`-module `V`, and let `G` act on a commutative
`F`-algebra `B` by `F`-algebra endomorphisms. The extension of scalars `Φ.baseChange B` of a
`G`-equivariant alternating map `Φ : V [⋀^Fin n]→ₗ[F] W` commutes with the diagonal actions on
`B ⊗[F] V` and `B ⊗[F] W`, so it sends families of period invariants to period invariants, along
any filter `l` on `G`. When the values of `Φ` span `W`, admissibility along `l` therefore passes
from `V` to `W`. Applied to the canonical alternating map `V [⋀^Fin n]→ₗ[F] ⋀[F]^n V`, this shows
that exterior powers of admissible representations are admissible.

The same map induces an `E`-linear comparison
`Representation.periodInvariantsExteriorPower : ⋀[E]^n D_B(V) →ₗ[E] D_B(⋀[F]^n V)`, sending
`x₁ ∧ ⋯ ∧ xₙ` to the wedge `x₁ ∧ ⋯ ∧ xₙ` computed in `⋀[B]^n (B ⊗[F] V) ≃ B ⊗[F] ⋀[F]^n V`.
After extension of scalars to `B`, the comparison map of `⋀[F]^n V` composed with it is the
`n`-th exterior power of the comparison map of `V`
(`Representation.periodComparison_comp_baseChange_periodInvariantsExteriorPower`). For a regular
period ring `B` with field of invariants `E` this gives Fontaine's statement that `D_B` commutes
with exterior powers: the comparison is always injective, and it is an isomorphism when `V` is
`B`-admissible. Taking `n = dim V`, the functor `D_B` sends the determinant of an admissible
representation to the determinant of `D_B(V)`.

## Main definitions

* `Representation.periodInvariantsExteriorPower`: the comparison
  `⋀[E]^n D_B(V) →ₗ[E] D_B(⋀[F]^n V)`.

## Main results

* `Representation.periodAction_alternatingMap_baseChange`: equivariance of the extension of
  scalars of an equivariant alternating map.
* `Representation.periodComparisonFilter_surjective_of_alternatingMap`,
  `Representation.periodComparisonFilter_surjective_exteriorPower`,
  `Representation.periodComparison_surjective_exteriorPower`: admissibility along a filter passes
  along equivariant alternating maps with spanning values, in particular to exterior powers.
* `Representation.periodComparison_comp_baseChange_periodInvariantsExteriorPower`: the comparison
  map of `⋀[F]^n V` is the `n`-th exterior power of the comparison map of `V`.
* `Representation.periodInvariantsExteriorPower_injective`,
  `Representation.periodInvariantsExteriorPower_bijective`,
  `Representation.periodComparison_bijective_exteriorPower`: for a regular period ring, `D_B`
  commutes with exterior powers of admissible representations, and these are admissible.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009),
  Theorem 5.2.1.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, Theorem 2.13.
-/

public section

open Filter Module TensorProduct
open scoped TensorProduct

namespace Representation

section CommRing

variable {F G : Type*} (B : Type*) {V W : Type*} [CommRing F] [Monoid G] [CommRing B]
  [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {ρ : Representation F G V} {σ : Representation F G W}

/-- The extension of scalars of a `G`-equivariant alternating map commutes with the diagonal
period actions on `B ⊗[F] V` and `B ⊗[F] W`. -/
theorem periodAction_alternatingMap_baseChange {n : ℕ} (Φ : V [⋀^Fin n]→ₗ[F] W)
    (hΦ : ∀ g v, Φ (ρ g ∘ v) = σ g (Φ v)) (g : G) (x : Fin n → B ⊗[F] V) :
    Φ.baseChange B (fun i ↦ ρ.periodAction B g (x i)) =
      σ.periodAction B g (Φ.baseChange B x) := by
  simpa only [periodAction_apply] using
    Φ.baseChange_tensorMap Φ (MulSemiringAction.toAlgHom F B g) (ρ g) (σ g) (hΦ g) x

variable (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

variable {B E} in
/-- The extension of scalars of a `G`-equivariant alternating map sends families of periods fixed
along `l` to a period fixed along `l`. -/
theorem alternatingMap_baseChange_mem_periodInvariantsFilter (l : Filter G) {n : ℕ}
    (Φ : V [⋀^Fin n]→ₗ[F] W) (hΦ : ∀ g v, Φ (ρ g ∘ v) = σ g (Φ v)) {x : Fin n → B ⊗[F] V}
    (hx : ∀ i, x i ∈ ρ.periodInvariantsFilter B E l) :
    Φ.baseChange B x ∈ σ.periodInvariantsFilter B E l := by
  rw [mem_periodInvariantsFilter_iff]
  filter_upwards [eventually_all.2 fun i ↦ (ρ.mem_periodInvariantsFilter_iff l).1 (hx i)] with g hg
  rw [← periodAction_alternatingMap_baseChange B Φ hΦ]
  exact congrArg (Φ.baseChange B) (funext hg)

/-- If `ρ` is admissible along `l` and the values of a `G`-equivariant alternating map
`Φ : V [⋀^Fin n]→ₗ[F] W` span `W`, then `σ` is admissible along `l`. -/
theorem periodComparisonFilter_surjective_of_alternatingMap (l : Filter G) {n : ℕ}
    (Φ : V [⋀^Fin n]→ₗ[F] W) (hΦ : ∀ g v, Φ (ρ g ∘ v) = σ g (Φ v))
    (hspan : Submodule.span F (Set.range Φ) = ⊤)
    (h : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    Function.Surjective (σ.periodComparisonFilter B E l) := by
  rw [periodComparisonFilter_surjective_iff_span_eq_top] at h
  -- The vectors `w` with `1 ⊗ w` in the range of the comparison map form an `F`-submodule.
  let S : Submodule F W :=
    ((LinearMap.range (σ.periodComparisonFilter B E l)).restrictScalars F).comap
      (TensorProduct.mk F B W 1)
  have hS : ⊤ ≤ S := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have hmem := (Φ.baseChange B).toMultilinearMap.map_mem_span_image_pi
      (fun _ ↦ (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V)))
      (m := fun i ↦ (1 : B) ⊗ₜ v i) fun i ↦ h ▸ Submodule.mem_top
    have hle : Submodule.span B ((Φ.baseChange B).toMultilinearMap ''
        Set.univ.pi fun _ ↦ (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V))) ≤
        LinearMap.range (σ.periodComparisonFilter B E l) := by
      rw [range_periodComparisonFilter, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.subset_span (alternatingMap_baseChange_mem_periodInvariantsFilter l Φ hΦ
        fun i ↦ hx i (Set.mem_univ i))
    simpa [S] using hle hmem
  exact LinearMap.surjective_of_one_tmul_mem_range (σ.periodComparisonFilter B E l)
    fun w ↦ hS Submodule.mem_top

/-- Exterior powers of a representation admissible along `l` are admissible along `l`. -/
theorem periodComparisonFilter_surjective_exteriorPower (l : Filter G) (n : ℕ)
    (h : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    Function.Surjective ((ρ.exteriorPower n).periodComparisonFilter B E l) :=
  periodComparisonFilter_surjective_of_alternatingMap B E l (exteriorPower.ιMulti F n)
    (fun g v ↦ (ρ.exteriorPower_apply_ιMulti n g v).symm) (exteriorPower.ιMulti_span F n V) h

/-- Exterior powers of a representation with surjective comparison map have surjective comparison
map. -/
theorem periodComparison_surjective_exteriorPower (n : ℕ)
    (h : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective ((ρ.exteriorPower n).periodComparison B E) := by
  rw [← periodComparisonFilter_surjective_top_iff] at h ⊢
  exact periodComparisonFilter_surjective_exteriorPower B E ⊤ n h

end CommRing

section Comparison

variable {F G : Type*} (B : Type*) {V : Type*} [CommRing F] [Monoid G] [CommRing B]
  [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B] [AddCommGroup V] [Module F V]
  (E : Type*) [CommRing E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  (ρ : Representation F G V)

/-- The comparison `⋀[E]^n D_B(V) →ₗ[E] D_B(⋀[F]^n V)` sending `x₁ ∧ ⋯ ∧ xₙ` to the wedge of the
`xᵢ` in `⋀[B]^n (B ⊗[F] V)`, read in `B ⊗[F] ⋀[F]^n V` through `exteriorPower.baseChangeEquiv`. -/
noncomputable def periodInvariantsExteriorPower (n : ℕ) :
    ⋀[E]^n (ρ.periodInvariants B E) →ₗ[E] (ρ.exteriorPower n).periodInvariants B E :=
  exteriorPower.alternatingMapLinearEquiv (R := E) (n := n) (M := ρ.periodInvariants B E)
    (N := (ρ.exteriorPower n).periodInvariants B E)
    (((((exteriorPower.ιMulti F n).baseChange B).restrictScalars E).compLinearMap
      (ρ.periodInvariants B E).subtype).codRestrict ((ρ.exteriorPower n).periodInvariants B E)
      fun x ↦ by
        have hx := alternatingMap_baseChange_mem_periodInvariantsFilter (B := B) (E := E) ⊤
          (exteriorPower.ιMulti F n) (fun g v ↦ (ρ.exteriorPower_apply_ιMulti n g v).symm)
          (x := fun i ↦ (x i : B ⊗[F] V)) fun i ↦ by
            rw [periodInvariantsFilter_top]
            exact (x i).prop
        rw [periodInvariantsFilter_top] at hx
        simpa using hx)

variable {B E ρ} in
/-- The comparison `periodInvariantsExteriorPower` on a wedge of period invariants. -/
@[simp]
theorem coe_periodInvariantsExteriorPower_ιMulti {n : ℕ}
    (x : Fin n → ρ.periodInvariants B E) :
    (ρ.periodInvariantsExteriorPower B E n (exteriorPower.ιMulti E n x) : B ⊗[F] ⋀[F]^n V) =
      (exteriorPower.baseChangeEquiv F V B n).symm
        (exteriorPower.ιMulti B n fun i ↦ (x i : B ⊗[F] V)) := by
  simp [periodInvariantsExteriorPower, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.baseChange_ιMulti]

/-- After extension of scalars to `B`, the comparison map of `⋀[F]^n V` composed with
`periodInvariantsExteriorPower` is the `n`-th exterior power of the comparison map of `V`, read
through the identifications `exteriorPower.baseChangeEquiv`. -/
theorem periodComparison_comp_baseChange_periodInvariantsExteriorPower (n : ℕ) :
    (ρ.exteriorPower n).periodComparison B E ∘ₗ
        (ρ.periodInvariantsExteriorPower B E n).baseChange B =
      (exteriorPower.baseChangeEquiv F V B n).symm.toLinearMap ∘ₗ
        exteriorPower.map n (ρ.periodComparison B E) ∘ₗ
          (exteriorPower.baseChangeEquiv E (ρ.periodInvariants B E) B n).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun b y ↦ ?_
  rw [← mul_one b, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
  congr 1
  have hy : y ∈ Submodule.span E (Set.range (exteriorPower.ιMulti E n)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    simp [Function.comp_def]
  | zero => simp
  | add y z _ _ hy hz => simp only [tmul_add, map_add, hy, hz]
  | smul c y _ hy =>
    simp only [tmul_smul, LinearMap.map_smul_of_tower, hy]

end Comparison

section Regular

variable {F G : Type*} {B : Type*} {V : Type*} [Field F] [Monoid G] [CommRing B]
  [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B] [AddCommGroup V] [Module F V]
  {E : Type*} [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  (ρ : Representation F G V)

/-- For a regular period ring `B` with field of invariants `E`, the comparison
`⋀[E]^n D_B(V) →ₗ[E] D_B(⋀[F]^n V)` is injective. -/
theorem periodInvariantsExteriorPower_injective (h : TauCeti.IsRegularPeriodRing F E G B)
    (n : ℕ) : Function.Injective (ρ.periodInvariantsExteriorPower B E n) := by
  have := h.isDomain
  have : Module.Free E (ρ.periodInvariants B E) := .of_divisionRing E (ρ.periodInvariants B E)
  refine (LinearMap.baseChange_injective_iff (R := E) (A := B)
    (M := ⋀[E]^n (ρ.periodInvariants B E)) (N := (ρ.exteriorPower n).periodInvariants B E)
    (f := ρ.periodInvariantsExteriorPower B E n)).1 ?_
  refine Function.Injective.of_comp (f := (ρ.exteriorPower n).periodComparison B E) ?_
  rw [← LinearMap.coe_comp, periodComparison_comp_baseChange_periodInvariantsExteriorPower]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.comp_injective,
    EquivLike.injective_comp]
  exact TauCeti.exteriorPower.map_injective_of_isDomain (ρ.periodComparison_injective h) n

/-- For a regular period ring `B` with field of invariants `E` and a `B`-admissible
representation `V`, the comparison `⋀[E]^n D_B(V) →ₗ[E] D_B(⋀[F]^n V)` is an isomorphism. In
particular, for `n = dim_F V = dim_E D_B(V)` it identifies the determinant of `D_B(V)` with the
period invariants of the determinant of `V`. -/
theorem periodInvariantsExteriorPower_bijective (h : TauCeti.IsRegularPeriodRing F E G B)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) (n : ℕ) :
    Function.Bijective (ρ.periodInvariantsExteriorPower B E n) := by
  have := h.isDomain
  refine ⟨ρ.periodInvariantsExteriorPower_injective h n, ?_⟩
  refine (LinearMap.baseChange_surjective_iff (R := E) (A := B)
    (M := ⋀[E]^n (ρ.periodInvariants B E)) (N := (ρ.exteriorPower n).periodInvariants B E)
    (f := ρ.periodInvariantsExteriorPower B E n)).1 ?_
  -- The composite with the injective comparison map of `⋀[F]^n V` is bijective.
  have hcomp : Function.Bijective ((ρ.exteriorPower n).periodComparison B E ∘
      (ρ.periodInvariantsExteriorPower B E n).baseChange B) := by
    rw [← LinearMap.coe_comp, periodComparison_comp_baseChange_periodInvariantsExteriorPower]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.comp_bijective,
      EquivLike.bijective_comp]
    exact (LinearEquiv.ofBijective _ ⟨ρ.periodComparison_injective h, hsurj⟩).exteriorPower n
      |>.bijective
  intro y
  obtain ⟨z, hz⟩ := hcomp.2 ((ρ.exteriorPower n).periodComparison B E y)
  exact ⟨z, (ρ.exteriorPower n).periodComparison_injective h hz⟩

/-- For a regular period ring `B` with field of invariants `E`, exterior powers of a
`B`-admissible representation are `B`-admissible. -/
theorem periodComparison_bijective_exteriorPower (h : TauCeti.IsRegularPeriodRing F E G B)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) (n : ℕ) :
    Function.Bijective ((ρ.exteriorPower n).periodComparison B E) :=
  ⟨(ρ.exteriorPower n).periodComparison_injective h,
    periodComparison_surjective_exteriorPower B E n hsurj⟩

end Regular

end Representation
