/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.DirectSum
public import TauCeti.RepresentationTheory.Intertwining.Span
import TauCeti.LinearAlgebra.LinearMap.Ker
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Eigenquotients of families of representations

Let `K` and `L` be semirings with `L` a `K`-module (from the scalar extension on, `L` is an algebra
over a commutative semiring `K`), `Γ` a monoid and `ρ i` representations of `Γ` on `K`-modules
`V i`, indexed by `i : ι`, each with a family of `K`-linear operators `T i s` (`s : S`), and let
`θ : S → L`. A family of `K`-linear maps `G i : V i → W` into an `L`-representation `σ` of `Γ`, on
a module `W` whose `K`- and `L`-actions form a scalar tower, is an *eigenfamily*
(`TauCeti.IsEigenFamily`) if every `G i` is `Γ`-equivariant and `G i ∘ T i s = θ s • G i`. An
*eigenquotient* (`TauCeti.IsEigenQuotient`) is an eigenfamily `F i : V i → Q` into a
representation `r` on an `L`-module `Q` whose images span `Q` over `L` and through which every
eigenfamily into an `L`-representation (with a scalar tower, on a module in the universe of
`L ⊗[K] ⨁ i, V i`) factors uniquely by an `L`-linear map. An `L`-linear map that is equivariant
on a spanning family intertwines (`TauCeti.isIntertwiningMap_of_span_eq_top`); in particular the
factor map does (`TauCeti.IsEigenQuotient.isIntertwiningMap`). The map `L ⊗[K] ⨁ i, V i → Q`
induced by a family `F` is surjective exactly when the images of the `F i` span
(`TauCeti.liftBaseChange_toModule_surjective_iff`); for an eigenquotient it is surjective and
equivariant (`TauCeti.IsEigenQuotient.liftBaseChange_surjective`,
`TauCeti.IsEigenQuotient.isIntertwiningMap_liftBaseChange`).

For a commutative ring `L` such a quotient always exists
(`TauCeti.isEigenQuotient_eigenQuotientMap`): it is the quotient `TauCeti.EigenQuotient` of
`L ⊗[K] ⨁ i, V i`, with the scalar extension `Representation.baseChange` of
`Representation.directSum ρ`, by the `L`-span
`TauCeti.eigenRelations` of the `Γ`-translates of the elements `1 ⊗ T i s x - θ s • (1 ⊗ x)`,
that is, the largest `Γ`-stable quotient in which `1 ⊗ T i s x` and `θ s • (1 ⊗ x)` have the same
image. Every eigenfamily, into a module in any universe, kills the eigenrelations
(`TauCeti.IsEigenFamily.eigenRelations_le_ker`) and factors uniquely through the construction
(`TauCeti.existsUnique_comp_eigenQuotientMap`). No compatibility between the operators `T i s`
and the action of `Γ` is needed; when the `T i s` commute with `Γ`, the span of the untranslated
elements is already `Γ`-stable (`TauCeti.eigenRelations_eq_span_of_commute`). The kernel of the
map `L ⊗[K] ⨁ i, V i → Q` induced by any eigenquotient is `TauCeti.eigenRelations`
(`TauCeti.IsEigenQuotient.ker_liftBaseChange`). When `L` is a field, `ι` is finite and every `V i`
is a finite `K`-module, reading the quotient in a basis gives an eigenquotient on `L^N`
(`TauCeti.exists_isEigenQuotient`; `N` may be `0`). When the `T i s` commute with `Γ`, the kernel
is spanned by the elements `1 ⊗ T i s x - θ s • (1 ⊗ x)` themselves, so every family of maps
`G i` with `G i ∘ T i s = θ s • G i` factors through an eigenquotient, equivariant or not, also as
a semilinear map along a ring map out of `L`
(`TauCeti.IsEigenQuotient.existsUnique_comp_of_commute`,
`TauCeti.IsEigenQuotient.existsUnique_semilinear_comp_of_commute`).

## Main definitions

* `TauCeti.IsEigenFamily`: equivariant maps on which the operators act by the given eigenvalues.
* `TauCeti.IsEigenQuotient`: the universal eigenfamily into a representation.
* `TauCeti.eigenRelations`, `TauCeti.EigenQuotient`, `TauCeti.eigenQuotientRep`,
  `TauCeti.eigenQuotientMap`: the construction of an eigenquotient.

## Main results

* `TauCeti.IsEigenQuotient.linearMap_ext`: (semi)linear maps out of an eigenquotient agreeing
  after every `F i` are equal.
* `TauCeti.IsEigenQuotient.isIntertwiningMap`: the factor map of an eigenfamily is equivariant.
* `TauCeti.IsEigenQuotient.span_range_smul_eq_top`: the images of the maps `x ↦ l • F i x` span
  over `K`.
* `TauCeti.IsEigenQuotient.liftBaseChange_surjective`,
  `TauCeti.IsEigenQuotient.isIntertwiningMap_liftBaseChange`: the induced map out of the scalar
  extension is surjective and equivariant.
* `TauCeti.IsEigenQuotient.conj`: an eigenquotient transported along a linear equivalence.
* `TauCeti.existsUnique_comp_eigenQuotientMap`, `TauCeti.isEigenQuotient_eigenQuotientMap`: the
  construction is an eigenquotient, with factorization into targets in any universe.
* `TauCeti.exists_isEigenQuotient`: existence of an eigenquotient on `L^N`.
* `TauCeti.IsEigenQuotient.ker_liftBaseChange`: the kernel of the induced map from the scalar
  extension is the span of the eigenrelations.
* `TauCeti.IsEigenQuotient.existsUnique_comp_of_commute`,
  `TauCeti.IsEigenQuotient.existsUnique_semilinear_comp_of_commute`: when the operators commute
  with `Γ`, unique factorization of families that need not be equivariant.

## References

* Compare the definitions `New.Variety.IsEigenQuotient` and
  `New.Variety.exists_isEigenQuotient` in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
  `TauCeti.IsEigenQuotient.existsUnique_comp_of_commute` adapts the factorization field
  `exists_factor` of `New.Variety.IsEigenQuotient`, which asks no equivariance of the family,
  and its proof in `New.Variety.exists_isEigenQuotient`, in `src/Lib/Shimura/Eigenspace.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open TensorProduct DirectSum

namespace TauCeti

universe u v w

variable {K : Type*} {L : Type u} {Γ S : Type*} {ι : Type v} {V : ι → Type w}

section Definitions

variable [Semiring K] [Semiring L] [Module K L] [Monoid Γ]
  [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]

/-- A family of `K`-linear maps `G i : V i → W` into an `L`-linear representation `σ` of `Γ`, on a
module `W` whose `K`- and `L`-actions form a scalar tower, is an *eigenfamily* for the
representations `ρ i`, the operators `T i s` and the eigenvalues `θ s` if every `G i` is
`Γ`-equivariant and `G i ∘ T i s = θ s • G i`. -/
@[mk_iff]
structure IsEigenFamily (ρ : ∀ i, Representation K Γ (V i)) (T : ∀ i, S → Module.End K (V i))
    (θ : S → L) {W : Type*} [AddCommMonoid W] [Module L W] [Module K W] [IsScalarTower K L W]
    (σ : Representation L Γ W) (G : ∀ i, V i →ₗ[K] W) : Prop where
  /-- Every map of the family is `Γ`-equivariant. -/
  map_apply (i : ι) (g : Γ) (x : V i) : G i (ρ i g x) = σ g (G i x)
  /-- The operator `T i s` acts through `G i` by the scalar `θ s`. -/
  map_eigen (i : ι) (s : S) (x : V i) : G i (T i s x) = θ s • G i x

/-- An *eigenquotient* of the representations `ρ i` for the operators `T i s` and the eigenvalues
`θ s` is an eigenfamily `F i : V i → Q` into a representation `r` of `Γ` on an `L`-module `Q`
whose images span `Q` over `L`, and through which every eigenfamily `G` factors uniquely: for
every `L`-linear representation on a module `W` in the universe of `L ⊗[K] ⨁ i, V i` whose `K`-
and `L`-actions form a scalar tower, there is exactly one `L`-linear `φ : Q → W` with
`φ ∘ F i = G i` for every `i`. -/
@[mk_iff]
structure IsEigenQuotient (ρ : ∀ i, Representation K Γ (V i))
    (T : ∀ i, S → Module.End K (V i)) (θ : S → L) {Q : Type*} [AddCommMonoid Q] [Module L Q]
    [Module K Q] [IsScalarTower K L Q] (r : Representation L Γ Q) (F : ∀ i, V i →ₗ[K] Q) : Prop
    extends IsEigenFamily ρ T θ r F where
  /-- The images of the maps `F i` span `Q` over `L`. -/
  span_eq_top : Submodule.span L (⋃ i, Set.range (F i)) = ⊤
  /-- Every eigenfamily into an `L`-linear representation on a module in the universe of
  `L ⊗[K] ⨁ i, V i`, whose `K`- and `L`-actions form a scalar tower, factors uniquely through the
  `F i`. -/
  existsUnique_comp (W : Type max u v w) [AddCommMonoid W] [Module L W] [Module K W]
    [IsScalarTower K L W] (σ : Representation L Γ W) (G : ∀ i, V i →ₗ[K] W) :
    IsEigenFamily ρ T θ σ G → ∃! φ : Q →ₗ[L] W, ∀ i, φ.restrictScalars K ∘ₗ F i = G i

variable {ρ : ∀ i, Representation K Γ (V i)} {T : ∀ i, S → Module.End K (V i)} {θ : S → L}
  {Q : Type*} [AddCommMonoid Q] [Module L Q] [Module K Q] [IsScalarTower K L Q]
  {r : Representation L Γ Q} {F : ∀ i, V i →ₗ[K] Q}

/-- The images of the `F i` of an eigenquotient, indexed by `Σ i, V i`, span. -/
theorem IsEigenQuotient.span_range_sigma_eq_top (h : IsEigenQuotient ρ T θ r F) :
    Submodule.span L (Set.range fun p : Σ i, V i => F p.1 p.2) = ⊤ := by
  rw [Set.range_sigma_eq_iUnion_range]
  exact h.span_eq_top

/-- Two `σ`-semilinear maps out of an eigenquotient are equal if they agree after every `F i`. -/
theorem IsEigenQuotient.linearMap_ext {L' W : Type*} [Semiring L'] {σ : L →+* L'} [AddCommMonoid W]
    [Module L' W] (h : IsEigenQuotient ρ T θ r F) {φ ψ : Q →ₛₗ[σ] W}
    (hφψ : ∀ i x, φ (F i x) = ψ (F i x)) : φ = ψ :=
  LinearMap.ext_on_range h.span_range_sigma_eq_top fun p => hφψ p.1 p.2

/-- An `L`-linear map `φ` with `φ ∘ F i = G i` for a `Γ`-equivariant family `G` intertwines the
two representations. -/
theorem IsEigenQuotient.isIntertwiningMap {W : Type*} [AddCommMonoid W] [Module L W] [Module K W]
    [IsScalarTower K L W] {σ : Representation L Γ W} {G : ∀ i, V i →ₗ[K] W}
    (h : IsEigenQuotient ρ T θ r F) (hG : ∀ i g x, G i (ρ i g x) = σ g (G i x))
    {φ : Q →ₗ[L] W} (hφ : ∀ i, φ.restrictScalars K ∘ₗ F i = G i) : r.IsIntertwiningMap σ φ :=
  isIntertwiningMap_of_span_eq_top h.span_range_sigma_eq_top fun ⟨i, x⟩ g => by
    have hx (z : V i) : φ (F i z) = G i z := LinearMap.congr_fun (hφ i) z
    rw [← h.map_apply, hx, hx, hG]

/-- An eigenquotient transported along an `L`-linear equivalence `e : Q ≃ Q'` is an
eigenquotient. -/
theorem IsEigenQuotient.conj {Q' : Type*} [AddCommMonoid Q'] [Module L Q'] [Module K Q']
    [IsScalarTower K L Q'] (h : IsEigenQuotient ρ T θ r F) (e : Q ≃ₗ[L] Q') :
    IsEigenQuotient ρ T θ (e.conjRingEquiv.toMonoidHom.comp r)
      (fun i => e.toLinearMap.restrictScalars K ∘ₗ F i) := by
  refine ⟨⟨fun i g x => by simp [h.map_apply], fun i s x => by simp [h.map_eigen]⟩, ?_, ?_⟩
  · have himage : (⋃ i, Set.range (e.toLinearMap.restrictScalars K ∘ₗ F i)) =
        e '' ⋃ i, Set.range (F i) := by
      simp only [Set.image_iUnion, ← Set.range_comp, LinearMap.coe_comp,
        LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap]
    rw [himage, ← LinearEquiv.coe_toLinearMap, Submodule.span_image, h.span_eq_top,
      Submodule.map_top, LinearEquiv.range]
  · intro W _ _ _ _ σ G hG
    -- Precomposition with `e.symm` matches the factorizations through `F` and through `e ∘ F`.
    refine (LinearEquiv.congrLeft W ℕ e).toEquiv.existsUnique_congr_right.mp
      ((existsUnique_congr fun φ => ?_).mp (h.existsUnique_comp W σ G hG))
    simp [LinearMap.ext_iff]

end Definitions

section LiftBaseChange

variable [CommSemiring K] [CommSemiring L] [Algebra K L] [Monoid Γ]
  [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
  {ρ : ∀ i, Representation K Γ (V i)} {T : ∀ i, S → Module.End K (V i)} {θ : S → L}
  {Q : Type*} [AddCommMonoid Q] [Module L Q] [Module K Q] [IsScalarTower K L Q]
  {r : Representation L Γ Q} {F : ∀ i, V i →ₗ[K] Q}

/-- The images of the `K`-linear maps `x ↦ l • F i x`, for `l : L`, of an eigenquotient span its
module over `K`. -/
theorem IsEigenQuotient.span_range_smul_eq_top (h : IsEigenQuotient ρ T θ r F) :
    Submodule.span K
      (⋃ p : L × ι, Set.range ((LinearMap.lsmul L Q p.1).restrictScalars K ∘ₗ F p.2)) = ⊤ := by
  have htop := Submodule.span_smul_of_span_eq_top (R := K) (Submodule.span_univ (R := K) (M := L))
    (⋃ i, Set.range (F i))
  rw [h.span_eq_top, Submodule.restrictScalars_top] at htop
  refine eq_top_iff.2 (htop ▸ Submodule.span_mono ?_)
  rintro _ ⟨l, -, _, hx, rfl⟩
  obtain ⟨i, v, rfl⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨(l, i), v, rfl⟩

variable [DecidableEq ι]

/-- The `L`-linear map `L ⊗[K] ⨁ i, V i → Q` induced by an eigenquotient is surjective. -/
theorem IsEigenQuotient.liftBaseChange_surjective (h : IsEigenQuotient ρ T θ r F) :
    Function.Surjective ((toModule K ι Q F).liftBaseChange L) :=
  (liftBaseChange_toModule_surjective_iff F).mpr h.span_eq_top

/-- The `L`-linear map `L ⊗[K] ⨁ i, V i → Q` induced by an eigenquotient intertwines the scalar
extension of the direct sum of the `ρ i` with `r`. -/
theorem IsEigenQuotient.isIntertwiningMap_liftBaseChange (h : IsEigenQuotient ρ T θ r F) :
    ((Representation.directSum ρ).baseChange L).IsIntertwiningMap r
      ((toModule K ι Q F).liftBaseChange L) :=
  isIntertwiningMap_liftBaseChange_toModule h.map_apply

end LiftBaseChange

section Construction

variable [CommSemiring K] [CommRing L] [Algebra K L] [Monoid Γ]
  [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)] [DecidableEq ι]
  (ρ : ∀ i, Representation K Γ (V i)) (T : ∀ i, S → Module.End K (V i)) (θ : S → L)

/-- The *eigenrelations*: the `L`-span of the `Γ`-translates of the elements
`1 ⊗ T i s x - θ s • (1 ⊗ x)` of the scalar extension `L ⊗[K] ⨁ i, V i`. -/
noncomputable def eigenRelations : Submodule L (L ⊗[K] ⨁ i, V i) :=
  Submodule.span L {m | ∃ (g : Γ) (i : ι) (s : S) (x : V i),
    m = (Representation.directSum ρ).baseChange L g
      ((1 : L) ⊗ₜ lof K ι V i (T i s x) - θ s • (1 : L) ⊗ₜ lof K ι V i x)}

/-- The definition of `eigenRelations`, as an equation. -/
theorem eigenRelations_eq_span : eigenRelations ρ T θ = Submodule.span L {m | ∃ (g : Γ) (i : ι)
    (s : S) (x : V i), m = (Representation.directSum ρ).baseChange L g
      ((1 : L) ⊗ₜ lof K ι V i (T i s x) - θ s • (1 : L) ⊗ₜ lof K ι V i x)} :=
  (rfl)

/-- The `Γ`-translates of the elements `1 ⊗ T i s x - θ s • (1 ⊗ x)` are eigenrelations. -/
theorem baseChange_tmul_sub_smul_tmul_mem_eigenRelations (g : Γ) (i : ι) (s : S) (x : V i) :
    (Representation.directSum ρ).baseChange L g
      ((1 : L) ⊗ₜ lof K ι V i (T i s x) - θ s • (1 : L) ⊗ₜ lof K ι V i x) ∈
        eigenRelations ρ T θ :=
  Submodule.subset_span ⟨g, i, s, x, rfl⟩

/-- The elements `1 ⊗ T i s x - θ s • (1 ⊗ x)` are eigenrelations. -/
theorem tmul_sub_smul_tmul_mem_eigenRelations (i : ι) (s : S) (x : V i) :
    (1 : L) ⊗ₜ lof K ι V i (T i s x) - θ s • (1 : L) ⊗ₜ lof K ι V i x ∈ eigenRelations ρ T θ := by
  simpa only [map_one, one_apply_eq_self] using
    baseChange_tmul_sub_smul_tmul_mem_eigenRelations ρ T θ 1 i s x

/-- The eigenrelations are stable under `Γ`. -/
theorem eigenRelations_le_comap (g : Γ) :
    eigenRelations ρ T θ ≤
      (eigenRelations ρ T θ).comap ((Representation.directSum ρ).baseChange L g) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨h, i, s, x, rfl⟩
  refine Submodule.subset_span ⟨g * h, i, s, x, ?_⟩
  -- `(f * g) m = f (g m)` holds by definition in `Module.End`.
  rw [map_mul]
  rfl

/-- When the operators `T i s` commute with `Γ`, the eigenrelations are the `L`-span of the
elements `1 ⊗ T i s x - θ s • (1 ⊗ x)` themselves. -/
theorem eigenRelations_eq_span_of_commute
    (hT : ∀ i s (g : Γ) (x : V i), T i s (ρ i g x) = ρ i g (T i s x)) :
    eigenRelations ρ T θ = Submodule.span L {m | ∃ (i : ι) (s : S) (x : V i),
      m = (1 : L) ⊗ₜ lof K ι V i (T i s x) - θ s • (1 : L) ⊗ₜ lof K ι V i x} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨g, i, s, x, rfl⟩
    refine Submodule.subset_span ⟨i, s, ρ i g x, ?_⟩
    simp [hT]
  · rintro _ ⟨i, s, x, rfl⟩
    exact tmul_sub_smul_tmul_mem_eigenRelations ρ T θ i s x

variable {ρ T θ}

/-- An eigenfamily `G` induces an `L`-linear map `L ⊗[K] ⨁ i, V i → W` killing the
eigenrelations. -/
theorem IsEigenFamily.eigenRelations_le_ker {W : Type*} [AddCommMonoid W] [Module L W]
    [Module K W] [IsScalarTower K L W] {σ : Representation L Γ W} {G : ∀ i, V i →ₗ[K] W}
    (hG : IsEigenFamily ρ T θ σ G) :
    eigenRelations ρ T θ ≤ LinearMap.ker ((toModule K ι W G).liftBaseChange L) := by
  let := Module.addCommMonoidToAddCommGroup L (M := W)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, i, s, x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker,
    (isIntertwiningMap_liftBaseChange_toModule hG.map_apply).isIntertwining]
  simp [hG.map_eigen]

variable (ρ T θ)

/-- The eigenquotient: the quotient of `L ⊗[K] ⨁ i, V i` by the eigenrelations. -/
abbrev EigenQuotient := (L ⊗[K] ⨁ i, V i) ⧸ eigenRelations ρ T θ

/-- The representation of `Γ` on `EigenQuotient`, induced by the scalar extension of the direct
sum of the `ρ i`. -/
noncomputable def eigenQuotientRep : Representation L Γ (EigenQuotient ρ T θ) :=
  ((Representation.directSum ρ).baseChange L).quotient _ (eigenRelations_le_comap ρ T θ)

/-- The maps `x ↦ 1 ⊗ x` from the `V i` into `EigenQuotient`. -/
noncomputable def eigenQuotientMap (i : ι) : V i →ₗ[K] EigenQuotient ρ T θ :=
  (eigenRelations ρ T θ).mkQ.restrictScalars K ∘ₗ TensorProduct.mk K L (⨁ i, V i) 1 ∘ₗ
    lof K ι V i

@[simp]
theorem eigenQuotientRep_mk (g : Γ) (m : L ⊗[K] ⨁ i, V i) :
    eigenQuotientRep ρ T θ g (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ((Representation.directSum ρ).baseChange L g m) :=
  (rfl)

@[simp]
theorem eigenQuotientMap_apply (i : ι) (x : V i) :
    eigenQuotientMap ρ T θ i x = Submodule.Quotient.mk ((1 : L) ⊗ₜ lof K ι V i x) :=
  (rfl)

/-- In `EigenQuotient`, the class of `1 ⊗ T i s x` is `θ s` times the class of `1 ⊗ x`. -/
@[simp]
theorem mk_one_tmul_lof_eq_smul (i : ι) (s : S) (x : V i) :
    (Submodule.Quotient.mk ((1 : L) ⊗ₜ lof K ι V i (T i s x)) : EigenQuotient ρ T θ) =
      θ s • Submodule.Quotient.mk ((1 : L) ⊗ₜ lof K ι V i x) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact tmul_sub_smul_tmul_mem_eigenRelations ρ T θ i s x

/-- **Factorization through the construction.** Every eigenfamily `G` into an `L`-linear
representation, on a module `W` in any universe whose `K`- and `L`-actions form a scalar tower,
factors uniquely through `eigenQuotientMap` by an `L`-linear map. -/
theorem existsUnique_comp_eigenQuotientMap {W : Type*} [AddCommMonoid W] [Module L W]
    [Module K W] [IsScalarTower K L W] {σ : Representation L Γ W} {G : ∀ i, V i →ₗ[K] W}
    (hG : IsEigenFamily ρ T θ σ G) :
    ∃! φ : EigenQuotient ρ T θ →ₗ[L] W,
      ∀ i, φ.restrictScalars K ∘ₗ eigenQuotientMap ρ T θ i = G i := by
  -- `Submodule.liftQ` needs an additive group; an `L`-module over a ring is one.
  let := Module.addCommMonoidToAddCommGroup L (M := W)
  refine ⟨(eigenRelations ρ T θ).liftQ _ hG.eigenRelations_le_ker, fun i => ?_, fun ψ hψ => ?_⟩
  · ext x
    simp
  · ext i x
    simpa using LinearMap.congr_fun ((hψ i).trans (LinearMap.ext fun x => by simp)) x

/-- **The construction is an eigenquotient.** Over a commutative ring `L`, `EigenQuotient` with
`eigenQuotientRep` and `eigenQuotientMap` is an eigenquotient, with no finiteness assumption. -/
theorem isEigenQuotient_eigenQuotientMap :
    IsEigenQuotient ρ T θ (eigenQuotientRep ρ T θ) (eigenQuotientMap ρ T θ) := by
  have hmk : (toModule K ι _ (eigenQuotientMap ρ T θ)).liftBaseChange L =
      (eigenRelations ρ T θ).mkQ := by
    ext i x
    simp
  refine ⟨⟨fun i g x => by simp, fun i s x => by simp⟩,
    (liftBaseChange_toModule_surjective_iff _).mp (hmk ▸ Submodule.mkQ_surjective _),
    fun W _ _ _ _ σ G hG => existsUnique_comp_eigenQuotientMap ρ T θ hG⟩

end Construction

/-- **Existence of eigenquotients on `L^N`.** For a field `L` that is an algebra over the
commutative semiring `K`, finitely many representations `ρ i` of a monoid `Γ` on finite
`K`-modules `V i`, any operators `T i s` and any eigenvalues `θ s ∈ L`, an eigenquotient on
`Fin N → L` exists. Its dimension `N` may be `0`. -/
theorem exists_isEigenQuotient [CommSemiring K] [Field L] [Algebra K L] [Monoid Γ] [Finite ι]
    [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (ρ : ∀ i, Representation K Γ (V i)) (T : ∀ i, S → Module.End K (V i)) (θ : S → L) :
    ∃ (N : ℕ) (r : Representation L Γ (Fin N → L)) (F : ∀ i, V i →ₗ[K] (Fin N → L)),
      IsEigenQuotient ρ T θ r F := by
  classical
  exact ⟨_, _, _, (isEigenQuotient_eigenQuotientMap ρ T θ).conj
    (Module.finBasis L (EigenQuotient ρ T θ)).equivFun⟩

/-- **The kernel of an eigenquotient.** The `L`-linear map `L ⊗[K] ⨁ i, V i → Q` induced by an
eigenquotient `F` has kernel `eigenRelations ρ T θ`. -/
theorem IsEigenQuotient.ker_liftBaseChange [CommSemiring K] [CommRing L] [Algebra K L] [Monoid Γ]
    [DecidableEq ι] [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
    {ρ : ∀ i, Representation K Γ (V i)} {T : ∀ i, S → Module.End K (V i)} {θ : S → L}
    {Q : Type*} [AddCommMonoid Q] [Module L Q] [Module K Q] [IsScalarTower K L Q]
    {r : Representation L Γ Q} {F : ∀ i, V i →ₗ[K] Q} (h : IsEigenQuotient ρ T θ r F) :
    LinearMap.ker ((toModule K ι Q F).liftBaseChange L) = eigenRelations ρ T θ := by
  refine le_antisymm (fun m hm => ?_) h.toIsEigenFamily.eigenRelations_le_ker
  -- Compare with the construction, which lies in the universe of the test targets.
  obtain ⟨ψ, hψ, -⟩ := h.existsUnique_comp _ _ _
    (isEigenQuotient_eigenQuotientMap ρ T θ).toIsEigenFamily
  have key : ψ ∘ₗ (toModule K ι Q F).liftBaseChange L =
      LinearMap.id ∘ₗ (eigenRelations ρ T θ).mkQ := by
    ext i x
    simpa using LinearMap.congr_fun (hψ i) x
  simpa using LinearMap.map_mem_ker_of_comp_eq (eigenRelations ρ T θ).mkQ key hm

/-- **Factorization when the operators commute with `Γ`.** If the operators `T i s` commute with
`Γ`, every family of `K`-linear maps `G i : V i → M` into an `L`-module with
`G i ∘ T i s = θ s • G i` factors uniquely through an eigenquotient, with no equivariance asked of
the `G i`: the kernel of `L ⊗[K] ⨁ i, V i → Q` is then spanned by the elements
`1 ⊗ T i s x - θ s • (1 ⊗ x)` themselves. -/
theorem IsEigenQuotient.existsUnique_comp_of_commute {K L Γ S ι : Type*} {V : ι → Type*}
    [CommSemiring K] [CommRing L] [Algebra K L] [Monoid Γ] [∀ i, AddCommMonoid (V i)]
    [∀ i, Module K (V i)] {ρ : ∀ i, Representation K Γ (V i)} {T : ∀ i, S → Module.End K (V i)}
    {θ : S → L} {Q : Type*} [AddCommMonoid Q] [Module L Q] [Module K Q] [IsScalarTower K L Q]
    {r : Representation L Γ Q} {F : ∀ i, V i →ₗ[K] Q} (h : IsEigenQuotient ρ T θ r F)
    (hT : ∀ i s (g : Γ) (x : V i), T i s (ρ i g x) = ρ i g (T i s x)) {M : Type*}
    [AddCommMonoid M] [Module L M] [Module K M] [IsScalarTower K L M] (G : ∀ i, V i →ₗ[K] M)
    (hG : ∀ i s x, G i (T i s x) = θ s • G i x) :
    ∃! φ : Q →ₗ[L] M, ∀ i, φ.restrictScalars K ∘ₗ F i = G i := by
  classical
  let := Module.addCommMonoidToAddCommGroup L (M := M)
  let := Module.addCommMonoidToAddCommGroup L (M := Q)
  let Ψ := (toModule K ι Q F).liftBaseChange L
  let Φ := (toModule K ι M G).liftBaseChange L
  have hle : LinearMap.ker Ψ ≤ LinearMap.ker Φ := by
    rw [h.ker_liftBaseChange, eigenRelations_eq_span_of_commute ρ T θ hT, Submodule.span_le]
    rintro _ ⟨i, s, x, rfl⟩
    simp [Φ, hG]
  let φ : Q →ₗ[L] M := Ψ.liftOfSurjective h.liftBaseChange_surjective ⟨Φ, hle⟩
  have hφ (i : ι) (x : V i) : φ (F i x) = G i x := by
    have hΨ : Ψ (1 ⊗ₜ lof K ι V i x) = F i x := by simp [Ψ]
    rw [← hΨ, LinearMap.equivOfSurjective_apply]
    simp [Φ]
  refine ⟨φ, fun i ↦ LinearMap.ext (hφ i), fun ψ hψ ↦ h.linearMap_ext fun i x ↦ ?_⟩
  exact (LinearMap.congr_fun (hψ i) x).trans (hφ i x).symm

/-- **Semilinear factorization when the operators commute with `Γ`.** If the operators `T i s`
commute with `Γ`, then for a ring map `σ : L → L'` every family of `σ`-semilinear maps
`G i : V i → M` into an `L'`-module with `G i ∘ T i s = σ (θ s) • G i` factors uniquely through an
eigenquotient as a `σ`-semilinear map. -/
theorem IsEigenQuotient.existsUnique_semilinear_comp_of_commute {K L Γ S ι : Type*}
    {V : ι → Type*} [CommSemiring K] [CommRing L] [Algebra K L] [Monoid Γ]
    [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)] {ρ : ∀ i, Representation K Γ (V i)}
    {T : ∀ i, S → Module.End K (V i)}
    {θ : S → L} {Q : Type*} [AddCommMonoid Q] [Module L Q] [Module K Q] [IsScalarTower K L Q]
    {r : Representation L Γ Q} {F : ∀ i, V i →ₗ[K] Q} (h : IsEigenQuotient ρ T θ r F)
    (hT : ∀ i s (g : Γ) (x : V i), T i s (ρ i g x) = ρ i g (T i s x)) {L' M : Type*}
    [Semiring L'] {σ : L →+* L'} [AddCommMonoid M] [Module L' M]
    (G : ∀ i, V i →ₛₗ[σ.comp (algebraMap K L)] M) (hG : ∀ i s x, G i (T i s x) = σ (θ s) • G i x) :
    ∃! φ : Q →ₛₗ[σ] M, ∀ i x, φ (F i x) = G i x := by
  -- Let `L` and `K` act on `M` through `σ`; the `G i` become `K`-linear.
  let : Module L M := Module.compHom M σ
  let : Module K M := Module.compHom M (σ.comp (algebraMap K L))
  have : IsScalarTower K L M := ⟨fun c l z ↦ by
    -- The actions of `Module.compHom` have no rewriting lemma (`MulAction.compHom_smul_def` is
    -- about `MulAction.compHom`); by definition they act through `σ`.
    change σ (c • l) • z = σ (algebraMap K L c) • σ l • z
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  obtain ⟨φ, hφ, -⟩ := h.existsUnique_comp_of_commute hT
    (fun i ↦ { toFun := G i, map_add' := (G i).map_add, map_smul' := (G i).map_smulₛₗ }) hG
  refine ⟨{ toFun := φ, map_add' := φ.map_add, map_smul' := φ.map_smul },
    fun i x ↦ LinearMap.congr_fun (hφ i) x, fun ψ hψ ↦ h.linearMap_ext fun i x ↦ ?_⟩
  exact (hψ i x).trans (LinearMap.congr_fun (hφ i) x).symm

end TauCeti
