/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.AugmentedIwasawaAlgebra.Completed
import TauCeti.Algebra.Algebra.Tower

/-!
# The augmented Iwasawa algebra of a topological group

The augmented Iwasawa algebra `A⟨G⟩` of a topological group `G` over a commutative ring `A`
receives a canonical homomorphism from the group algebra `A[G]`, contains the completed group
algebras `A[[U]]` of the compact open subgroups `U` of `G`, and acts on every smooth representation
of `G` over `A`. The definition and the action only need `A` to be a commutative semiring.

The map from `A[G]` need not be injective: elements of `G` that lie in the same left cosets of all
open subgroups have the same image. The algebra is usually defined, for a choice of `U`, as
`A[G] ⊗_{A[U]} A[[U]]`, with a product built from double coset representatives. Here it is defined
without a choice, as the subalgebra of compactly supported elements of the completion
`lim_V A[G ⧸ V]` over all open subgroups `V` (`TauCeti.cosetCompletion`). The description as a
tensor product, for every `U`, is `TauCeti.augmentedIwasawaAlgebra.tensorAlgEquiv`, and the double
coset formula is `TauCeti.augmentedIwasawaAlgebra.tmul_mul_tmul_eq_sum_mackeySubgroup`.

The action on a smooth representation is the unique extension of the action of `G` for which
`A[[U]]` acts on each vector through a finite level, and conversely an `A⟨G⟩`-module with this
property is a smooth representation of `G`.

## Main definitions

* `TauCeti.augmentedIwasawaAlgebra A G`: the augmented Iwasawa algebra.
* `TauCeti.augmentedIwasawaAlgebra.of A G`: the canonical map from `G`.
* `TauCeti.augmentedIwasawaAlgebra.ofCompleted φ hφ`: the algebra homomorphism from `A[[Γ]]`
  induced by a continuous homomorphism `φ : Γ → G` from a compact group.
* `TauCeti.augmentedIwasawaAlgebra.completedGroupAlgebraEquiv`: for `G` compact, `A⟨G⟩` is `A[[G]]`.
* `Representation.asAugmentedIwasawaAlgebraHom ρ`, `Representation.augmentedIwasawaAlgebraModule ρ`:
  the action on a smooth representation, as a homomorphism and as a module structure.

## Main results

* `TauCeti.augmentedIwasawaAlgebra.exists_eq_sum`: every element is a finite sum of products `s * a`
  with `a` in the completed group algebra of a given compact open subgroup.
* `TauCeti.augmentedIwasawaAlgebra.ofCompleted_map_mul_of`,
  `TauCeti.augmentedIwasawaAlgebra.ofCompleted_mul_of`: moving an element of a completed group
  algebra past a group element conjugates the homomorphism.
* `TauCeti.augmentedIwasawaAlgebra.algHom_ext`: a homomorphism out of `A⟨G⟩` is determined on `G`
  and on the completed group algebra of one compact open subgroup.
* `Representation.IntertwiningMap.map_asAugmentedIwasawaAlgebraHom`: equivariant maps are linear
  over `A⟨G⟩`.
* `Representation.exists_asAugmentedIwasawaAlgebraHom_ofCompleted_eq_zero`: on a smooth
  representation, `A[[U]]` acts on each vector through a finite level.
* `Representation.isSmooth_of_augmentedIwasawaAlgebra`,
  `Representation.eq_asAugmentedIwasawaAlgebraHom`: the modules on which `A[[U]]` acts on each
  vector through a finite level are the smooth representations, and the extension is unique.

## References

* J. Shotton, *The category of finitely presented smooth mod `p` representations of `GL₂(F)`*,
  Doc. Math. 25 (2020), 143–157, Proposition 3.2 and Lemma 3.5.
* P. Colmez, G. Dospinescu, W. Nizioł, *Factorisation de la cohomologie étale p-adique de la tour
  de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.1.
-/

public section

open Representation Topology

universe u v

namespace TauCeti

/-- **The augmented Iwasawa algebra** `A⟨G⟩` of a topological group `G` over a commutative semiring
`A`: the subalgebra of compactly supported elements of the completion `lim_U A[G ⧸ U]` of `A[G]`
over the open subgroups `U` of `G`. -/
noncomputable def augmentedIwasawaAlgebra (A : Type u) [CommSemiring A] (G : Type v) [Group G]
    [TopologicalSpace G] [ContinuousMul G] : Subalgebra A (cosetCompletion A G) where
  carrier := {x | ∃ C : Set G, IsCompact C ∧ x.IsSupportedOn C}
  mul_mem' := by
    rintro x y ⟨C, hC, hx⟩ ⟨D, hD, hy⟩
    exact ⟨_, hC.mul hD, hx.mul hy⟩
  add_mem' := by
    rintro x y ⟨C, hC, hx⟩ ⟨D, hD, hy⟩
    exact ⟨_, hC.union hD, (hx.mono Set.subset_union_left).add (hy.mono Set.subset_union_right)⟩
  algebraMap_mem' a := by
    refine ⟨{1}, isCompact_singleton, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, ← map_one (cosetCompletion.of A G)]
    exact (cosetCompletion.isSupportedOn_of rfl).smul a

namespace augmentedIwasawaAlgebra

section Of

variable {A : Type u} [CommSemiring A] {G : Type v} [Group G] [TopologicalSpace G]
  [ContinuousMul G]

/-- The augmented Iwasawa algebra consists of the elements supported on a compact set. -/
theorem mem_iff {x : cosetCompletion A G} :
    x ∈ augmentedIwasawaAlgebra A G ↔ ∃ C : Set G, IsCompact C ∧ x.IsSupportedOn C :=
  Iff.rfl

variable (A G) in
/-- The canonical map from `G` to the augmented Iwasawa algebra. Its linear extension
`MonoidAlgebra.lift A _ G (of A G)` is the canonical map from the group algebra `A[G]`. -/
noncomputable def of : G →* augmentedIwasawaAlgebra A G :=
  (cosetCompletion.of A G).codRestrict (augmentedIwasawaAlgebra A G) fun _ ↦
    mem_iff.2 ⟨_, isCompact_singleton, cosetCompletion.isSupportedOn_of rfl⟩

@[simp]
theorem coe_of (g : G) : (of A G g : cosetCompletion A G) = cosetCompletion.of A G g :=
  (rfl)

end Of

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G] [ContinuousMul G]

section Completed

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  (φ : Γ →* G) (hφ : Continuous φ)

/-- The map from the completed group algebra of a compact group `Γ` to the augmented Iwasawa
algebra of `G` induced by a continuous homomorphism `φ : Γ → G`, for instance the inclusion of a
compact subgroup. -/
noncomputable def ofCompleted : completedGroupAlgebra A Γ →ₐ[A] augmentedIwasawaAlgebra A G :=
  (cosetCompletion.ofCompleted φ hφ).codRestrict (augmentedIwasawaAlgebra A G) fun x ↦
    mem_iff.2
      ⟨_, by simpa using isCompact_range hφ, cosetCompletion.isSupportedOn_ofCompleted φ hφ x⟩

@[simp]
theorem coe_ofCompleted (x : completedGroupAlgebra A Γ) :
    (ofCompleted φ hφ x : cosetCompletion A G) = cosetCompletion.ofCompleted φ hφ x :=
  (rfl)

/-- The maps to `A⟨G⟩` from the group `G` and from `A[[Γ]]` agree on `Γ`. -/
@[simp]
theorem ofCompleted_of (γ : Γ) :
    ofCompleted φ hφ (completedGroupAlgebra.of A Γ γ) = of A G (φ γ) :=
  Subtype.ext (by simp)

/-- **Group elements intertwine the maps from completed group algebras.** Let `φ : Γ → G` and
`ψ : Δ → G` be continuous homomorphisms from compact groups, and let `α : Ξ → Γ` and `β : Ξ → Δ` be
continuous homomorphisms with `φ(α(ξ)) g = g ψ(β(ξ))` for all `ξ`. Then
`φ_*(α_*(x)) g = g ψ_*(β_*(x))` for all `x ∈ A[[Ξ]]`. The group `Ξ` need not be compact. -/
theorem ofCompleted_map_mul_of {Δ Ξ : Type*} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    (ψ : Δ →* G) (hψ : Continuous ψ) [Group Ξ] [TopologicalSpace Ξ] (α : Ξ →* Γ)
    (hα : Continuous α) (β : Ξ →* Δ) (hβ : Continuous β) {g : G}
    (h : ∀ ξ, φ (α ξ) * g = g * ψ (β ξ)) (x : completedGroupAlgebra A Ξ) :
    ofCompleted φ hφ (completedGroupAlgebra.map A α hα x) * of A G g =
      of A G g * ofCompleted ψ hψ (completedGroupAlgebra.map A β hβ x) :=
  Subtype.ext (by simpa using cosetCompletion.ofCompleted_map_mul_of φ hφ ψ hψ α hα β hβ h x)

/-- If `φ` and `ψ` are continuous homomorphisms from a compact group to `G` with `φ(γ) g = g ψ(γ)`
for all `γ`, then `φ_*(x) g = g ψ_*(x)` for all `x ∈ A[[Γ]]`. -/
theorem ofCompleted_mul_of (ψ : Γ →* G) (hψ : Continuous ψ) {g : G}
    (h : ∀ γ, φ γ * g = g * ψ γ) (x : completedGroupAlgebra A Γ) :
    ofCompleted φ hφ x * of A G g = of A G g * ofCompleted ψ hψ x :=
  Subtype.ext (by simpa using cosetCompletion.ofCompleted_mul_of φ hφ ψ hψ h x)

/-- The two maps from the group algebra `A[Γ]` to `A⟨G⟩`, through `A[G]` and through `A[[Γ]]`,
agree. -/
theorem lift_of_mapDomain (a : MonoidAlgebra A Γ) :
    MonoidAlgebra.lift A _ G (of A G) (MonoidAlgebra.mapDomain φ a) =
      ofCompleted φ hφ (MonoidAlgebra.lift A _ Γ (completedGroupAlgebra.of A Γ) a) := by
  rw [MonoidAlgebra.lift_mapDomain, ← AlgHom.comp_apply]
  congr 1
  ext γ
  simp

/-- **Functoriality in the compact group**: the map from `A[[Δ]]` to `A⟨G⟩` induced by a composite
`Δ → Γ → G` factors through `A[[Γ]]`. For nested compact open subgroups, this says that the maps
from their completed group algebras to `A⟨G⟩` are compatible. -/
@[simp]
theorem ofCompleted_map {Δ : Type*} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    (ψ : Δ →* Γ) (hψ : Continuous ψ) (x : completedGroupAlgebra A Δ) :
    ofCompleted φ hφ (completedGroupAlgebra.map A ψ hψ x) =
      ofCompleted (φ.comp ψ) (hφ.comp hψ) x :=
  Subtype.ext (by simp)

end Completed

section OpenEmbedding

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  {φ : Γ →* G} (hφ : IsOpenEmbedding φ)

include hφ

/-- The completed group algebra of a compact open subgroup embeds in the augmented Iwasawa
algebra. -/
theorem ofCompleted_injective : Function.Injective (ofCompleted (A := A) φ hφ.continuous) := by
  rw [ofCompleted, AlgHom.injective_codRestrict]
  exact cosetCompletion.ofCompleted_injective hφ

/-- **The augmented Iwasawa algebra is generated by `G` and the completed group algebra of one
compact open subgroup**: every element is a finite sum of products `s * a` with `s` in a given set
of representatives of the left cosets of the subgroup and `a` in its completed group algebra. -/
theorem exists_eq_sum {S : Set G} (hS : Subgroup.IsComplement S (φ.range : Set G))
    (x : augmentedIwasawaAlgebra A G) :
    ∃ (F : Finset S) (a : S → completedGroupAlgebra A Γ),
      x = ∑ s ∈ F, of A G s * ofCompleted φ hφ.continuous (a s) := by
  obtain ⟨C, hC, hx⟩ := mem_iff.1 x.property
  obtain ⟨F, hF⟩ := hx.exists_eq_sum hφ hS hC
  exact ⟨F, fun s ↦ cosetCompletion.restrict hφ.isOpenMap hφ.injective
    (cosetCompletion.of A G (s : G)⁻¹ * x), Subtype.ext (by simpa using hF)⟩

/-- **Extensionality for algebra homomorphisms**: a homomorphism out of the augmented Iwasawa
algebra is determined by its values on `G` and on the completed group algebra of one
compact open subgroup. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra A B]
    {f g : augmentedIwasawaAlgebra A G →ₐ[A] B} (hof : ∀ h : G, f (of A G h) = g (of A G h))
    (hcomp : ∀ x, f (ofCompleted φ hφ.continuous x) = g (ofCompleted φ hφ.continuous x)) :
    f = g := by
  obtain ⟨S, hS, -⟩ := φ.range.exists_isComplement_left 1
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨F, a, rfl⟩ := exists_eq_sum hφ hS x
  simp only [map_sum, map_mul, hof, hcomp]

end OpenEmbedding

/-- **The augmented Iwasawa algebra of a compact group is its completed group algebra.** -/
noncomputable def completedGroupAlgebraEquiv [CompactSpace G] :
    completedGroupAlgebra A G ≃ₐ[A] augmentedIwasawaAlgebra A G :=
  AlgEquiv.ofBijective (ofCompleted (.id G) continuous_id)
    ⟨ofCompleted_injective (φ := .id G) IsOpenEmbedding.id, fun x ↦
      ⟨cosetCompletion.restrict (φ := .id G) IsOpenMap.id Function.injective_id x, Subtype.ext <|
        cosetCompletion.IsSupportedOn.ofCompleted_restrict (φ := .id G) IsOpenEmbedding.id <| by
          obtain ⟨C, -, hx⟩ := mem_iff.1 x.property
          exact hx.mono fun g _ ↦ ⟨g, rfl⟩⟩⟩

@[simp]
theorem completedGroupAlgebraEquiv_apply [CompactSpace G] (x : completedGroupAlgebra A G) :
    completedGroupAlgebraEquiv x = ofCompleted (.id G) continuous_id x :=
  (rfl)

/-- The inverse of `completedGroupAlgebraEquiv` is the restriction along the identity of `G`. -/
@[simp low]
theorem completedGroupAlgebraEquiv_symm_apply [CompactSpace G] (x : augmentedIwasawaAlgebra A G) :
    completedGroupAlgebraEquiv.symm x =
      cosetCompletion.restrict (φ := .id G) IsOpenMap.id Function.injective_id x := by
  obtain ⟨y, rfl⟩ := completedGroupAlgebraEquiv.surjective x
  rw [AlgEquiv.symm_apply_apply, completedGroupAlgebraEquiv_apply, coe_ofCompleted,
    cosetCompletion.restrict_ofCompleted]

/-- The inverse of `completedGroupAlgebraEquiv` sends a group element to itself. -/
@[simp]
theorem completedGroupAlgebraEquiv_symm_of [CompactSpace G] (g : G) :
    completedGroupAlgebraEquiv.symm (of A G g) = completedGroupAlgebra.of A G g :=
  completedGroupAlgebraEquiv.symm_apply_eq.2 <| by simp

end augmentedIwasawaAlgebra

end TauCeti

namespace Representation

open TauCeti TauCeti.augmentedIwasawaAlgebra

variable {G : Type v} [Group G] [TopologicalSpace G] [ContinuousMul G]

section Action

variable {A : Type u} [CommSemiring A] {V : Type*} [AddCommMonoid V] [Module A V]

/-- **The action of the augmented Iwasawa algebra on a smooth representation** `ρ` of `G`, as an
algebra homomorphism to the endomorphisms. It extends `ρ`
(`Representation.asAugmentedIwasawaAlgebraHom_of`). -/
noncomputable def asAugmentedIwasawaAlgebraHom (ρ : Representation A G V) [IsSmooth ρ] :
    augmentedIwasawaAlgebra A G →ₐ[A] Module.End A V :=
  ρ.cosetCompletionHom.comp (augmentedIwasawaAlgebra A G).val

/-- The action of an element of `A⟨G⟩` is that of the underlying element of the completion of
`A[G]`. -/
theorem asAugmentedIwasawaAlgebraHom_apply (ρ : Representation A G V) [IsSmooth ρ]
    (x : augmentedIwasawaAlgebra A G) : ρ.asAugmentedIwasawaAlgebraHom x = ρ.cosetCompletionHom x :=
  (rfl)

/-- The action of `A⟨G⟩` extends the action of `G`. -/
@[simp]
theorem asAugmentedIwasawaAlgebraHom_of (ρ : Representation A G V) [IsSmooth ρ] (g : G) :
    ρ.asAugmentedIwasawaAlgebraHom (of A G g) = ρ g := by
  rw [asAugmentedIwasawaAlgebraHom_apply, coe_of, cosetCompletionHom_of]

/-- An equivariant map of smooth representations is linear over `A⟨G⟩`. -/
theorem IntertwiningMap.map_asAugmentedIwasawaAlgebraHom {W : Type*} [AddCommMonoid W] [Module A W]
    {ρ : Representation A G V} {σ : Representation A G W} [IsSmooth ρ] [IsSmooth σ]
    (f : ρ.IntertwiningMap σ) (x : augmentedIwasawaAlgebra A G) (v : V) :
    f (ρ.asAugmentedIwasawaAlgebraHom x v) = σ.asAugmentedIwasawaAlgebraHom x (f v) :=
  f.map_cosetCompletionHom x v

/-- The `A⟨G⟩`-module structure on a smooth representation of `G`. It depends on `ρ` and is not an
instance; consumers introduce it with `letI := ρ.augmentedIwasawaAlgebraModule`. -/
@[instance_reducible]
noncomputable def augmentedIwasawaAlgebraModule (ρ : Representation A G V) [IsSmooth ρ] :
    Module (augmentedIwasawaAlgebra A G) V :=
  Module.compHom V ρ.asAugmentedIwasawaAlgebraHom.toRingHom

/-- The scalar action of `augmentedIwasawaAlgebraModule` is `asAugmentedIwasawaAlgebraHom`. -/
@[simp]
theorem augmentedIwasawaAlgebraModule_smul (ρ : Representation A G V) [IsSmooth ρ]
    (x : augmentedIwasawaAlgebra A G) (v : V) :
    letI := ρ.augmentedIwasawaAlgebraModule
    x • v = ρ.asAugmentedIwasawaAlgebraHom x v :=
  (rfl)

/-- The `A⟨G⟩`-module structure is compatible with the `A`-module structure. -/
theorem isScalarTower_augmentedIwasawaAlgebraModule (ρ : Representation A G V) [IsSmooth ρ] :
    letI := ρ.augmentedIwasawaAlgebraModule
    IsScalarTower A (augmentedIwasawaAlgebra A G) V :=
  ρ.asAugmentedIwasawaAlgebraHom.isScalarTower_compHom (M := V)

end Action

section Completed

variable {A : Type u} [CommRing A] {V : Type*} [AddCommGroup V] [Module A V]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]

/-- The action of `A⟨G⟩` extends the action of the completed group algebra of a compact group `Γ`
mapping to `G`. -/
@[simp]
theorem asAugmentedIwasawaAlgebraHom_ofCompleted (φ : Γ →* G) (hφ : Continuous φ)
    (ρ : Representation A G V) [IsSmooth ρ] (x : completedGroupAlgebra A Γ) (v : V) :
    haveI := IsSmooth.hasOpenNormalInvariants_comp (ρ := ρ) hφ
    ρ.asAugmentedIwasawaAlgebraHom (ofCompleted φ hφ x) v = completedSMul (ρ.comp φ) x v := by
  rw [asAugmentedIwasawaAlgebraHom_apply, coe_ofCompleted,
    cosetCompletionHom_ofCompleted]

/-- **The completed group algebra acts on each vector through a finite level**: for a continuous
homomorphism `φ : Γ → G` from a compact group and a vector `v` of a smooth representation of `G`,
there is an open normal subgroup `N` of `Γ` such that every element of `A[[Γ]]` that vanishes in
`A[Γ ⧸ N]` kills `v`. When `φ` is an open embedding, this property characterizes the action among
the extensions of `ρ` to `A⟨G⟩` (`Representation.eq_asAugmentedIwasawaAlgebraHom`). -/
theorem exists_asAugmentedIwasawaAlgebraHom_ofCompleted_eq_zero {φ : Γ →* G} (hφ : Continuous φ)
    (ρ : Representation A G V) [IsSmooth ρ] (v : V) :
    ∃ N : OpenNormalSubgroup Γ, ∀ x, completedGroupAlgebra.proj A Γ N x = 0 →
      ρ.asAugmentedIwasawaAlgebraHom (ofCompleted φ hφ x) v = 0 := by
  have := IsSmooth.hasOpenNormalInvariants_comp (ρ := ρ) hφ
  obtain ⟨N, hN⟩ := HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ.comp φ) v
  refine ⟨N, fun x hx ↦ ?_⟩
  rw [asAugmentedIwasawaAlgebraHom_ofCompleted]
  exact completedSMul_eq_zero_of_proj_eq_zero _ hx hN

/-- **Modules over `A⟨G⟩` give smooth representations.** Let `φ : Γ → G` be a continuous open
homomorphism from a compact group, for instance the inclusion of a compact open subgroup. If
`A[[Γ]]` acts on each vector of an `A⟨G⟩`-module through a finite level, then the underlying
representation of `G` is smooth. -/
theorem isSmooth_of_augmentedIwasawaAlgebra {φ : Γ →* G} (hφ : Continuous φ) (ho : IsOpenMap φ)
    (s : augmentedIwasawaAlgebra A G →ₐ[A] Module.End A V)
    (hs : ∀ v, ∃ N : OpenNormalSubgroup Γ, ∀ x, completedGroupAlgebra.proj A Γ N x = 0 →
      s (ofCompleted φ hφ x) v = 0) :
    IsSmooth ((s : augmentedIwasawaAlgebra A G →* Module.End A V).comp (of A G)) := by
  refine ⟨fun v ↦ ?_⟩
  obtain ⟨N, hN⟩ := hs v
  refine Subgroup.isOpen_mono (H₁ := N.toSubgroup.map φ) ?_ (ho _ N.isOpen)
  rintro _ ⟨n, hn, rfl⟩
  have h := hN (completedGroupAlgebra.of A Γ n - 1) <| by
    rw [map_sub, completedGroupAlgebra.proj_of, map_one, MonoidAlgebra.one_def,
      (QuotientGroup.eq_one_iff n).2 hn, sub_self]
  exact mem_stabilizer.2 <| by simpa [sub_eq_zero] using h

/-- **The action of `A⟨G⟩` is the unique extension** of a smooth representation of `G` for which
the completed group algebra of one compact open subgroup acts on each vector through a finite
level. -/
theorem eq_asAugmentedIwasawaAlgebraHom {φ : Γ →* G} (hφ : IsOpenEmbedding φ)
    (ρ : Representation A G V) [IsSmooth ρ]
    (s : augmentedIwasawaAlgebra A G →ₐ[A] Module.End A V) (hof : ∀ g, s (of A G g) = ρ g)
    (hs : ∀ v, ∃ N : OpenNormalSubgroup Γ, ∀ x, completedGroupAlgebra.proj A Γ N x = 0 →
      s (ofCompleted φ hφ.continuous x) v = 0) :
    s = ρ.asAugmentedIwasawaAlgebraHom := by
  have := IsSmooth.hasOpenNormalInvariants_comp (ρ := ρ) hφ.continuous
  refine algHom_ext hφ (fun g ↦ by rw [hof, asAugmentedIwasawaAlgebraHom_of]) fun x ↦
    LinearMap.ext fun v ↦ ?_
  rw [asAugmentedIwasawaAlgebraHom_ofCompleted]
  refine (completedSMul_unique (ρ.comp φ) (fun x v ↦ s (ofCompleted φ hφ.continuous x) v)
    ?_ ?_ ?_ hs x v)
  · simp
  · simp
  · simp [hof]

end Completed

end Representation
