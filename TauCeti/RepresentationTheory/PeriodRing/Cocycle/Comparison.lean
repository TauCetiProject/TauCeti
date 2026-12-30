/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.RepresentationTheory.PeriodRing.Cocycle.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Topology.Algebra.Algebra
import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing

/-!
# Comparison, continuity, and rank for period-trivialized cocycles

Properties of `Representation.periodCocycles B ρ` for a representation `ρ` of `G` on an
`F`-module `V` and a commutative `F`-algebra `B` with a `G`-action by `F`-algebra endomorphisms:

* **Change of period ring**: `G`-equivariant `F`-algebra maps transfer `periodCocycles`, so two
  period rings with maps in both directions—or an injective `ι : B₀ →ₐ[F] B` whose range contains
  a `G`-equivariant endomorphism `φ : B →ₐ[F] B`—yield the same submodule of trivialized cocycles.
* **Commuting actions**: any `DistribSMul R V` commuting with `F` and `G` preserves
  `ρ.periodCocycles B`.
* **Saturation**: if `algebraMap F B a` is a unit (for instance `a ≠ 0` in `ℤ_p` and `B` a
  `ℚ_p`-algebra), then `a • c ∈ ρ.periodCocycles B` iff `c ∈ ρ.periodCocycles B`
  (`smul_mem_periodCocycles_iff_of_isUnit`, `smul_mem_periodCocycles_iff_of_ne_zero`); in
  particular every map whose `a`-multiple is a coboundary is `B`-trivialized
  (`mem_periodCocycles_of_smul_eq_coboundary`).
* **Continuity**: `Representation.continuous_of_mem_periodCocycles_of_isInducing` gives continuity
  when the basis coordinates and the orbit maps of the representation and comparison algebra are
  continuous, the coefficient topology is induced by scalar-extended coordinates, the comparison
  map is equivariant, and addition and base-ring scalar multiplication are continuous
  in the comparison algebra.
  `Representation.continuous_of_mem_periodCocycles_of_compactSpace` applies the criterion to a
  compact coefficient module, with an injective scalar map and a Hausdorff comparison algebra.
* **Group cohomology and dimension**: `c ∈ ρ.periodCocycles B` iff `1 ⊗ c` lies in
  `groupCohomology.coboundaries₁ (Rep.of (ρ.periodRepresentation B))`, `ρ.periodCocycles B`
  lies in `cocycles₁` for nontrivial `B` over a field, and
  `dim_F (ρ.periodCocycles B) + dim_F ρ.invariants = dim_F V + dim_F (Z_B / B¹)`.

## Provenance

Original formalization written directly in Tau Ceti's `Representation.periodCocycles` and
`groupCohomology` framework, except for the saturation lemmas, which are adapted from
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file `src/Lib/PadicHodge/BlochKato.lean`
(`New.Period.crysCocycles.mem_of_smul_mem`), generalized from `ℤ_p`-scalars and `B_max` to any
scalar that becomes a unit in the period ring.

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

/-- A period-trivialized cocycle is continuous if the basis coordinates and the orbit maps of the
representation and comparison algebra are continuous, and the scalar-extended coordinates induce
the coefficient topology. The comparison algebra receives an equivariant map from the period ring
and has continuous addition and scalar multiplication by the base ring. -/
theorem continuous_of_mem_periodCocycles_of_isInducing
    {C ι : Type*} [CommRing C] [Algebra F C] [MulSemiringAction G C]
    [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace V] [TopologicalSpace C]
    [ContinuousAdd C] [ContinuousSMul F C] {ρ : Representation F G V} {c : G → V}
    (hc : c ∈ ρ.periodCocycles B) (φ : B →ₐ[F] C)
    (hφ : ∀ (g : G) (b : B), φ (g • b) = g • φ b) (e : Basis ι F V)
    (hinducing : Topology.IsInducing fun (v : V) i ↦ algebraMap F C (e.repr v i))
    (hcoord : ∀ i, Continuous fun v ↦ e.repr v i)
    (hρ : ∀ v, Continuous fun g ↦ ρ g v) (hC : ∀ b : C, Continuous fun g : G ↦ g • b) :
    Continuous c := by
  have : SMulCommClass G F C := ⟨fun g a x ↦ by
    have hfix : g • algebraMap F C a = algebraMap F C a := by
      calc
        g • algebraMap F C a = φ (g • algebraMap F B a) := by rw [hφ, φ.commutes]
        _ = algebraMap F C a := by rw [smul_algebraMap, φ.commutes]
    simp only [Algebra.smul_def, smul_mul', hfix]⟩
  obtain ⟨y, hy⟩ := mem_periodCocycles_iff.mp (periodCocycles_le_of_algHom ρ φ hφ hc)
  have hOrbit (z : C ⊗[F] V) (i : ι) :
      Continuous fun g ↦ (e.baseChange C).repr (ρ.periodAction C g z) i := by
    induction z using TensorProduct.inductionOn with
    | tmul b v =>
      simp only [periodAction_tmul, Basis.baseChange_repr_tmul]
      exact ((hcoord i).comp (hρ v)).fun_smul (hC b)
    | add z w hz hw =>
      simpa only [map_add, add_apply] using hz.fun_add hw
  refine hinducing.continuous_iff.mpr (continuous_pi ?_)
  intro i
  have hformula : (fun g ↦ algebraMap F C (e.repr (c g) i)) =
      fun g ↦ (e.baseChange C).repr (ρ.periodAction C g y) i - (e.baseChange C).repr y i := by
    funext g
    have h := congrArg (fun z : C ⊗[F] V ↦ (e.baseChange C).repr z i) (hy g)
    simpa only [Basis.baseChange_repr_tmul, ← Algebra.algebraMap_eq_smul_one,
      map_sub, sub_apply] using h
  simpa only [Function.comp_apply, ← sub_eq_add_neg, ← hformula] using
    (hOrbit y i).fun_add (continuous_const (y := -((e.baseChange C).repr y i)))

/-- A period-trivialized cocycle in a compact coefficient module is continuous if the basis
coordinates and the orbit maps of the representation and comparison algebra are continuous. The
comparison algebra receives an equivariant map from the period ring, is Hausdorff with injective
scalar map, and has continuous addition and scalar multiplication by the base ring. -/
theorem continuous_of_mem_periodCocycles_of_compactSpace
    {C ι : Type*} [CommRing C] [Algebra F C] [MulSemiringAction G C]
    [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace V] [CompactSpace V]
    [TopologicalSpace C] [T2Space C] [ContinuousAdd C] [ContinuousSMul F C]
    {ρ : Representation F G V} {c : G → V}
    (hc : c ∈ ρ.periodCocycles B) (φ : B →ₐ[F] C)
    (hφ : ∀ (g : G) (b : B), φ (g • b) = g • φ b)
    (e : Basis ι F V) (hscalar : Function.Injective (algebraMap F C))
    (hcoord : ∀ i, Continuous fun v ↦ e.repr v i)
    (hρ : ∀ v, Continuous fun g ↦ ρ g v) (hC : ∀ b : C, Continuous fun g : G ↦ g • b) :
    Continuous c := by
  have hinj : Function.Injective (fun (v : V) i ↦ algebraMap F C (e.repr v i)) := by
    intro v w h
    apply e.repr.injective
    exact Finsupp.ext fun i ↦ hscalar (congrFun h i)
  have he_cont : Continuous (fun (v : V) i ↦ algebraMap F C (e.repr v i)) :=
    continuous_pi fun i ↦ (continuous_algebraMap F C).comp (hcoord i)
  exact continuous_of_mem_periodCocycles_of_isInducing hc φ hφ e
    (he_cont.isClosedEmbedding hinj).isEmbedding.isInducing hcoord hρ hC

/-- Any scalar action on `V` commuting with `F` and `G` preserves `ρ.periodCocycles B`. -/
theorem smul_mem_periodCocycles {R : Type*} [DistribSMul R V] [SMulCommClass F R V]
    (ρ : Representation F G V) {c : G → V} (hc : c ∈ ρ.periodCocycles B) (r : R)
    (hr : ∀ (g : G) (v : V), ρ g (r • v) = r • ρ g v) :
    r • c ∈ ρ.periodCocycles B :=
  comp_mem_periodCocycles hc
    { toFun := (r • ·), map_add' := smul_add r, map_smul' := fun _ _ ↦ by simp [smul_comm] }
    fun g v ↦ (hr g v).symm

/-- `ρ.periodCocycles B` is saturated along scalars that become units in `B`: if
`algebraMap F B a` is a unit, then `a • c` is `B`-trivialized exactly when `c` is. -/
theorem smul_mem_periodCocycles_iff_of_isUnit (ρ : Representation F G V) {a : F}
    (ha : IsUnit (algebraMap F B a)) {c : G → V} :
    a • c ∈ ρ.periodCocycles B ↔ c ∈ ρ.periodCocycles B := by
  refine ⟨fun hac ↦ ?_, fun hc ↦ Submodule.smul_mem _ a hc⟩
  obtain ⟨y, hy⟩ := mem_periodCocycles_iff.mp hac
  refine mem_periodCocycles_iff.mpr ⟨(ha.unit⁻¹ : Bˣ) • y, fun g ↦ ?_⟩
  -- Multiplying by the unit `algebraMap F B a`, which `g` fixes, turns the claim into `hy g`.
  rw [← ha.smul_left_cancel, smul_sub,
    ← periodAction_smul_of_smul_eq ρ (smul_algebraMap g a)]
  simp [Units.smul_def, smul_smul, ha.mul_val_inv, ← hy g, ← tmul_smul]

/-- `ρ.periodCocycles B` is saturated along scalars that are nonzero in a field `K` over which `B`
is an algebra: if `algebraMap F K a ≠ 0`, then `a • c` is `B`-trivialized exactly when `c` is. For
`F = ℤ_p`, `K = ℚ_p` this applies to every nonzero `a`. -/
theorem smul_mem_periodCocycles_iff_of_ne_zero {K : Type*} [Field K] [Algebra F K] [Algebra K B]
    [IsScalarTower F K B] (ρ : Representation F G V) {a : F} (ha : algebraMap F K a ≠ 0)
    {c : G → V} : a • c ∈ ρ.periodCocycles B ↔ c ∈ ρ.periodCocycles B :=
  smul_mem_periodCocycles_iff_of_isUnit ρ <| by
    rw [IsScalarTower.algebraMap_apply F K B]
    exact ha.isUnit.map (algebraMap K B)

/-- A map whose multiple by a scalar `a` is a coboundary is `B`-trivialized when
`algebraMap F B a` is a unit; on classes, `B`-trivialized classes contain every class killed by
such an `a`. -/
theorem mem_periodCocycles_of_smul_eq_coboundary (ρ : Representation F G V) {a : F}
    (ha : IsUnit (algebraMap F B a)) {c : G → V} {v : V} (h : a • c = ρ.coboundary v) :
    c ∈ ρ.periodCocycles B :=
  (smul_mem_periodCocycles_iff_of_isUnit ρ ha).mp (by
    rw [h]
    exact coboundary_mem_periodCocycles ρ v)

end CommRing

section Finrank

variable {F G : Type*} (B : Type*) {V : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- Dimension identity for `0 → B¹(G, V) → periodCocycles B ρ → periodCocycles B ρ / B¹ → 0`
together with `0 → ker coboundary → V → B¹(G, V) → 0`. -/
theorem finrank_periodCocycles_add_finrank_ker_coboundary [Monoid G] [MulSemiringAction G B]
    [SMulCommClass G F B] (ρ : Representation F G V) [Module.Finite F (ρ.periodCocycles B)] :
    Module.finrank F (ρ.periodCocycles B) + Module.finrank F (LinearMap.ker ρ.coboundary) =
      Module.finrank F V + Module.finrank F (ρ.periodCocyclesQuot B) := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range ρ.coboundary).comap (ρ.periodCocycles B).subtype)
  have h2 := (Submodule.comapSubtypeEquivOfLe (range_coboundary_le_periodCocycles B ρ)).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker ρ.coboundary
  dsimp only [periodCocyclesQuot]
  omega

/-- Group-representation version of `finrank_periodCocycles_add_finrank_ker_coboundary`,
relating `finrank F (ρ.periodCocycles B)` to `V`, `ρ.invariants`, and the quotient by
coboundaries. -/
theorem finrank_periodCocycles_add_finrank_invariants [Group G] [MulSemiringAction G B]
    [SMulCommClass G F B] (ρ : Representation F G V) [Module.Finite F (ρ.periodCocycles B)] :
    Module.finrank F (ρ.periodCocycles B) + Module.finrank F ρ.invariants =
      Module.finrank F V + Module.finrank F (ρ.periodCocyclesQuot B) := by
  rw [← ker_coboundary]; exact finrank_periodCocycles_add_finrank_ker_coboundary B ρ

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
