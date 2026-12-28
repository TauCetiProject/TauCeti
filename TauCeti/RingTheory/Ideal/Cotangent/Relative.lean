/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.LocalRing
import TauCeti.RingTheory.AdicCompletion.Surjective
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Relative cotangent spaces of local algebras

For a local algebra `B` over a local ring `A`, with maximal ideals `𝔪_A` and `𝔪_B` and residue
field `k = B ⧸ 𝔪_B`, the *relative cotangent space* is the `k`-vector space
`𝔪_B ⧸ (𝔪_B ^ 2 + 𝔪_A B)`. It is the quotient of the cotangent space `𝔪_B ⧸ 𝔪_B ^ 2` by the
subspace spanned by the classes of the elements of `𝔪_A B`, so it is finite-dimensional when `B` is
Noetherian. It measures how far `A → B` is from being surjective: if `A` is precomplete for `𝔪_A`,
`B` is Noetherian and `A` maps onto `k`, it vanishes exactly when `A → B` is surjective.

A commutative square of local homomorphisms induces a semilinear map of relative cotangent
spaces, functorially. For a surjection `B → B'` of local `A`-algebras the induced map is
surjective with kernel spanned by the classes of the kernel: the relative cotangent space of
`B ⧸ J` is that of `B` modulo the image of `J`.

If `A` maps onto `k`, restriction to `𝔪_B` identifies the `A`-linear derivations `B → k` with the
`k`-linear dual of the relative cotangent space,
`Der_A(B, k) ≃ Hom_k(𝔪_B ⧸ (𝔪_B ^ 2 + 𝔪_A B), k)`. This is the dictionary between the tangent
space of a deformation functor pro-represented by `B`, which is `Der_A(B, k)`, and the cotangent
space of `B`.

## Main definitions

* `IsLocalRing.relativeCotangentSubmodule A B`: the subspace of `CotangentSpace B` spanned by the
  classes of the elements of `𝔪_A B`.
* `IsLocalRing.RelativeCotangentSpace A B`: the relative cotangent space
  `𝔪_B ⧸ (𝔪_B ^ 2 + 𝔪_A B)`, a vector space over `ResidueField B`.
* `IsLocalRing.toRelativeCotangentSpace A B`: the quotient map from `𝔪_B`.
* `IsLocalRing.relativeCotangentSpaceMap f g hfg`: the semilinear map induced by a commutative
  square of local homomorphisms.
* `Derivation.toCotangentSpaceDual`: a derivation `B → k` as a `k`-linear functional on the
  cotangent space `𝔪_B ⧸ 𝔪_B ^ 2`.
* `IsLocalRing.RelativeCotangentSpace.derivationEquivDual`: the identification
  `Der_A(B, k) ≃ₗ[k] Hom_k(𝔪_B ⧸ (𝔪_B ^ 2 + 𝔪_A B), k)`.

## Main results

* `IsLocalRing.toRelativeCotangentSpace_eq_zero_iff`: the class of `x ∈ 𝔪_B` vanishes exactly when
  `x ∈ 𝔪_B ^ 2 + 𝔪_A B`.
* `IsLocalRing.subsingleton_relativeCotangentSpace_iff_surjective`: for `A` precomplete for `𝔪_A`
  and `B` Noetherian, with `A` onto the residue field of `B`, the relative cotangent space vanishes
  exactly when `A → B` is surjective.
* `IsLocalRing.span_range_toRelativeCotangentSpace_eq_top_iff`: the classes of elements `b_i` of
  `𝔪_B` span the relative cotangent space exactly when `𝔪_B ⊆ 𝔪_B ^ 2 + 𝔪_A B + (b_i)ᵢ`.
* `IsLocalRing.relativeCotangentSpaceMap_id` and `IsLocalRing.relativeCotangentSpaceMap_comp`:
  functoriality.
* `IsLocalRing.ker_relativeCotangentSpaceMap_of_surjective`: the quotient formula.
* `IsLocalRing.relativeCotangentSpaceMap_injective_iff`: a surjection `g : B → B'` of local
  `A`-algebras induces an isomorphism of relative cotangent spaces exactly when
  `ker g ⊆ 𝔪_B ^ 2 + 𝔪_A B`.

## References

* [Stacks Project, Tag 06GY](https://stacks.math.columbia.edu/tag/06GY), the relative cotangent
  space of a map of local rings, and [Tag 06GZ](https://stacks.math.columbia.edu/tag/06GZ), its
  relation with surjectivity.
* [Stacks Project, Tag 06SS](https://stacks.math.columbia.edu/tag/06SS), the tangent space of a
  pro-representable functor as the dual of a relative cotangent space.
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222,
  Section 2, the identification of the tangent space of a pro-representable functor.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. 178
  (2009), Section 2.1.
-/

public section

namespace IsLocalRing

open Module

section Defs

variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]

/-- The subspace of the cotangent space `𝔪_B ⧸ 𝔪_B ^ 2` spanned by the classes of the elements of
`𝔪_B` that lie in the extended ideal `𝔪_A B`. -/
noncomputable def relativeCotangentSubmodule : Submodule (ResidueField B) (CotangentSpace B) :=
  Submodule.span (ResidueField B)
    ((maximalIdeal B).toCotangent '' {x | (x : B) ∈ (maximalIdeal A).map (algebraMap A B)})

/-- The **relative cotangent space** `𝔪_B ⧸ (𝔪_B ^ 2 + 𝔪_A B)` of a local algebra `B` over a
local ring `A`, as a vector space over the residue field of `B`. -/
abbrev RelativeCotangentSpace : Type _ :=
  CotangentSpace B ⧸ relativeCotangentSubmodule A B

/-- As a `B`-submodule, the subspace `relativeCotangentSubmodule A B` is the image in the
cotangent space of the elements of `𝔪_B` lying in `𝔪_A B`. -/
theorem restrictScalars_relativeCotangentSubmodule :
    (relativeCotangentSubmodule A B).restrictScalars B =
      (Submodule.comap (maximalIdeal B).subtype ((maximalIdeal A).map (algebraMap A B))).map
        (maximalIdeal B).toCotangent := by
  rw [relativeCotangentSubmodule,
    Submodule.restrictScalars_span B (ResidueField B) Ideal.Quotient.mk_surjective,
    ← Submodule.map_span]
  congr 1
  exact Submodule.span_eq (Submodule.comap (maximalIdeal B).subtype _)

/-- The class of `x ∈ 𝔪_B` in the cotangent space lies in `relativeCotangentSubmodule A B`
exactly when `x ∈ 𝔪_B ^ 2 + 𝔪_A B`. -/
theorem toCotangent_mem_relativeCotangentSubmodule_iff (x : maximalIdeal B) :
    (maximalIdeal B).toCotangent x ∈ relativeCotangentSubmodule A B ↔
      (x : B) ∈ maximalIdeal B ^ 2 ⊔ (maximalIdeal A).map (algebraMap A B) := by
  rw [← Submodule.restrictScalars_mem B, restrictScalars_relativeCotangentSubmodule]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [Ideal.toCotangent_eq] at hyx
    have : (x : B) = (x - y : B) + y := by ring
    rw [this]
    exact Submodule.add_mem_sup (by rw [← neg_sub]; exact neg_mem hyx) hy
  · intro hx
    obtain ⟨s, hs, i, hi, hsi⟩ := Submodule.mem_sup.mp hx
    have hi' : i ∈ maximalIdeal B := by
      have : i = (x : B) - s := by rw [← hsi]; ring
      rw [this]
      exact sub_mem x.property (Ideal.pow_le_self two_ne_zero hs)
    refine ⟨⟨i, hi'⟩, hi, ?_⟩
    rw [Ideal.toCotangent_eq]
    have : (i - x : B) = -s := by rw [← hsi]; ring
    simpa [this] using hs

/-- The quotient map from the maximal ideal `𝔪_B` onto the relative cotangent space. -/
noncomputable def toRelativeCotangentSpace : maximalIdeal B →ₗ[B] RelativeCotangentSpace A B :=
  (relativeCotangentSubmodule A B).mkQ.restrictScalars B ∘ₗ (maximalIdeal B).toCotangent

/-- The class of `x ∈ 𝔪_B` in the relative cotangent space is the image of its class in the
cotangent space. -/
theorem toRelativeCotangentSpace_apply (x : maximalIdeal B) :
    toRelativeCotangentSpace A B x =
      Submodule.Quotient.mk ((maximalIdeal B).toCotangent x) := (rfl)

/-- Every vector of the relative cotangent space is the class of an element of `𝔪_B`. -/
theorem toRelativeCotangentSpace_surjective :
    Function.Surjective (toRelativeCotangentSpace A B) :=
  (Submodule.mkQ_surjective _).comp (maximalIdeal B).toCotangent_surjective

/-- The class of `x ∈ 𝔪_B` in the relative cotangent space vanishes exactly when
`x ∈ 𝔪_B ^ 2 + 𝔪_A B`. -/
theorem toRelativeCotangentSpace_eq_zero_iff (x : maximalIdeal B) :
    toRelativeCotangentSpace A B x = 0 ↔
      (x : B) ∈ maximalIdeal B ^ 2 ⊔ (maximalIdeal A).map (algebraMap A B) := by
  rw [toRelativeCotangentSpace_apply, Submodule.Quotient.mk_eq_zero,
    toCotangent_mem_relativeCotangentSubmodule_iff]

/-- Two elements of `𝔪_B` have the same class in the relative cotangent space exactly when they
agree modulo `𝔪_B ^ 2 + 𝔪_A B`. -/
theorem toRelativeCotangentSpace_eq_iff {x y : maximalIdeal B} :
    toRelativeCotangentSpace A B x = toRelativeCotangentSpace A B y ↔
      (x - y : B) ∈ maximalIdeal B ^ 2 ⊔ (maximalIdeal A).map (algebraMap A B) := by
  rw [← sub_eq_zero, ← map_sub, toRelativeCotangentSpace_eq_zero_iff, Submodule.coe_sub]

/-- The kernel of the quotient map from `𝔪_B` consists of the elements of `𝔪_B ^ 2 + 𝔪_A B`. -/
theorem ker_toRelativeCotangentSpace :
    LinearMap.ker (toRelativeCotangentSpace A B) =
      Submodule.comap (maximalIdeal B).subtype
        (maximalIdeal B ^ 2 ⊔ (maximalIdeal A).map (algebraMap A B)) := by
  ext x
  exact toRelativeCotangentSpace_eq_zero_iff A B x

/-- The relative cotangent space vanishes exactly when `𝔪_B ⊆ 𝔪_B ^ 2 + 𝔪_A B`. -/
theorem subsingleton_relativeCotangentSpace_iff :
    Subsingleton (RelativeCotangentSpace A B) ↔
      maximalIdeal B ≤ maximalIdeal B ^ 2 ⊔ (maximalIdeal A).map (algebraMap A B) := by
  rw [subsingleton_iff_forall_eq (0 : RelativeCotangentSpace A B),
    (toRelativeCotangentSpace_surjective A B).forall]
  exact ⟨fun h x hx ↦ (toRelativeCotangentSpace_eq_zero_iff A B ⟨x, hx⟩).mp (h _),
    fun h x ↦ (toRelativeCotangentSpace_eq_zero_iff A B x).mpr (h x.property)⟩

/-- **Generators of the relative cotangent space.** The classes of a family `b` of elements of
`𝔪_B` span the relative cotangent space exactly when `𝔪_B ⊆ 𝔪_B ^ 2 + 𝔪_A B + (b i)ᵢ`. -/
theorem span_range_toRelativeCotangentSpace_eq_top_iff {ι : Type*} (b : ι → maximalIdeal B) :
    Submodule.span (ResidueField B) (Set.range fun i ↦ toRelativeCotangentSpace A B (b i)) = ⊤ ↔
      maximalIdeal B ≤ maximalIdeal B ^ 2 ⊔ (maximalIdeal A).map (algebraMap A B) ⊔
        Ideal.span (Set.range fun i ↦ (b i : B)) := by
  set N : Submodule B (maximalIdeal B) := Submodule.span B (Set.range b)
  have hN : N.map (maximalIdeal B).subtype = Ideal.span (Set.range fun i ↦ (b i : B)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hW : (Submodule.span (ResidueField B)
      (Set.range fun i ↦ toRelativeCotangentSpace A B (b i))).restrictScalars B =
        N.map (toRelativeCotangentSpace A B) := by
    rw [Submodule.restrictScalars_span B (ResidueField B) Ideal.Quotient.mk_surjective,
      Submodule.map_span, ← Set.range_comp]
    rfl
  constructor
  · intro h x hx
    have hmem : toRelativeCotangentSpace A B ⟨x, hx⟩ ∈ N.map (toRelativeCotangentSpace A B) := by
      rw [← hW, Submodule.restrictScalars_mem, h]
      exact Submodule.mem_top
    obtain ⟨y, hy, hyx⟩ := hmem
    have hxy := (toRelativeCotangentSpace_eq_iff A B).mp hyx.symm
    have hy' : (y : B) ∈ Ideal.span (Set.range fun i ↦ (b i : B)) :=
      hN ▸ Submodule.mem_map_of_mem hy
    rw [← sub_add_cancel x (y : B)]
    exact Submodule.add_mem_sup hxy hy'
  · intro h
    refine eq_top_iff.mpr fun v _ ↦ ?_
    obtain ⟨x, rfl⟩ := toRelativeCotangentSpace_surjective A B v
    obtain ⟨k, hk, t, ht, hkt⟩ := Submodule.mem_sup.mp (h x.property)
    rw [← hN] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    have hxy : toRelativeCotangentSpace A B x = toRelativeCotangentSpace A B y := by
      rw [toRelativeCotangentSpace_eq_iff, ← hkt]
      simpa using hk
    rw [hxy, ← Submodule.restrictScalars_mem B, hW]
    exact Submodule.mem_map_of_mem hy

/-- If `A → B` is surjective, the relative cotangent space vanishes. -/
theorem subsingleton_relativeCotangentSpace_of_surjective
    (h : Function.Surjective (algebraMap A B)) : Subsingleton (RelativeCotangentSpace A B) := by
  have : IsLocalHom (algebraMap A B) := .of_surjective _ h
  rw [subsingleton_relativeCotangentSpace_iff, map_maximalIdeal_of_surjective _ h]
  exact le_sup_right

/-- **Surjectivity is the vanishing of the relative cotangent space.** Let `A` be a local ring
that is precomplete for its maximal ideal and `B` a Noetherian local `A`-algebra such that every
element of `B` is congruent modulo `𝔪_B` to an element of the image of `A`. Then `A → B` is
surjective exactly when the relative cotangent space vanishes. -/
theorem subsingleton_relativeCotangentSpace_iff_surjective [IsPrecomplete (maximalIdeal A) A]
    [IsNoetherianRing B] (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B) :
    Subsingleton (RelativeCotangentSpace A B) ↔ Function.Surjective (algebraMap A B) := by
  rw [subsingleton_relativeCotangentSpace_iff, surjective_iff_maximalIdeal_le_sup_map hres]

end Defs

section Functoriality

variable {A B A' B' A'' B'' : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [Algebra A B] [CommRing A'] [CommRing B'] [IsLocalRing A'] [IsLocalRing B'] [Algebra A' B']
  [CommRing A''] [CommRing B''] [IsLocalRing A''] [IsLocalRing B''] [Algebra A'' B'']

/-- A commutative square of local homomorphisms maps the subspace spanned by `𝔪_A B` into the
corresponding subspace for `A' → B'`. -/
theorem relativeCotangentSubmodule_le_comap (f : A →+* A') [IsLocalHom f] (g : B →+* B')
    [IsLocalHom g] (hfg : ∀ a, g (algebraMap A B a) = algebraMap A' B' (f a)) :
    relativeCotangentSubmodule A B ≤
      (relativeCotangentSubmodule A' B').comap (cotangentSpaceMap g) := by
  have hle : ((maximalIdeal A).map (algebraMap A B)).map g ≤
      (maximalIdeal A').map (algebraMap A' B') := by
    rw [Ideal.map_map, show g.comp (algebraMap A B) = (algebraMap A' B').comp f from
      RingHom.ext hfg, ← Ideal.map_map]
    exact Ideal.map_mono (map_maximalIdeal_le f)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, cotangentSpaceMap_toCotangent,
    toCotangent_mem_relativeCotangentSubmodule_iff]
  exact Ideal.mem_sup_right (hle (Ideal.mem_map_of_mem g hx))

/-- The semilinear map of relative cotangent spaces induced by a commutative square of local
homomorphisms `f : A → A'` and `g : B → B'`. -/
noncomputable def relativeCotangentSpaceMap (f : A →+* A') [IsLocalHom f] (g : B →+* B')
    [IsLocalHom g] (hfg : ∀ a, g (algebraMap A B a) = algebraMap A' B' (f a)) :
    RelativeCotangentSpace A B →ₛₗ[ResidueField.map g] RelativeCotangentSpace A' B' :=
  (relativeCotangentSubmodule A B).mapQ (relativeCotangentSubmodule A' B') (cotangentSpaceMap g)
    (relativeCotangentSubmodule_le_comap f g hfg)

/-- On the class of `x ∈ 𝔪_B`, the induced map is the class of `g x`. -/
@[simp]
theorem relativeCotangentSpaceMap_toRelativeCotangentSpace (f : A →+* A') [IsLocalHom f]
    (g : B →+* B') [IsLocalHom g] (hfg : ∀ a, g (algebraMap A B a) = algebraMap A' B' (f a))
    (x : maximalIdeal B) :
    relativeCotangentSpaceMap f g hfg (toRelativeCotangentSpace A B x) =
      toRelativeCotangentSpace A' B' ⟨g x, map_nonunit g x x.property⟩ := by
  rw [toRelativeCotangentSpace_apply, relativeCotangentSpaceMap, Submodule.mapQ_apply,
    cotangentSpaceMap_toCotangent, toRelativeCotangentSpace_apply]

/-- The identity square induces the identity of the relative cotangent space. -/
theorem relativeCotangentSpaceMap_id
    (h : ∀ a, RingHom.id B (algebraMap A B a) = algebraMap A B (RingHom.id A a)) :
    relativeCotangentSpaceMap (RingHom.id A) (RingHom.id B) h =
      (LinearMap.id' : RelativeCotangentSpace A B →ₛₗ[ResidueField.map (RingHom.id B)]
        RelativeCotangentSpace A B) := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨x, rfl⟩ := toRelativeCotangentSpace_surjective A B v
  simp

/-- Pointwise, the identity square induces the identity of the relative cotangent space. -/
@[simp]
theorem relativeCotangentSpaceMap_id_apply
    (h : ∀ a, RingHom.id B (algebraMap A B a) = algebraMap A B (RingHom.id A a))
    (v : RelativeCotangentSpace A B) :
    relativeCotangentSpaceMap (RingHom.id A) (RingHom.id B) h v = v :=
  DFunLike.congr_fun (relativeCotangentSpaceMap_id h) v

/-- The induced maps of relative cotangent spaces compose. -/
theorem relativeCotangentSpaceMap_comp (f : A →+* A') [IsLocalHom f] (g : B →+* B')
    [IsLocalHom g] (f' : A' →+* A'') [IsLocalHom f'] (g' : B' →+* B'') [IsLocalHom g']
    (hfg : ∀ a, g (algebraMap A B a) = algebraMap A' B' (f a))
    (hfg' : ∀ a, g' (algebraMap A' B' a) = algebraMap A'' B'' (f' a))
    (h : ∀ a, (g'.comp g) (algebraMap A B a) = algebraMap A'' B'' ((f'.comp f) a)) :
    relativeCotangentSpaceMap (f'.comp f) (g'.comp g) h =
      (relativeCotangentSpaceMap f' g' hfg').comp (relativeCotangentSpaceMap f g hfg) := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨x, rfl⟩ := toRelativeCotangentSpace_surjective A B v
  simp

/-- Pointwise, the induced maps of relative cotangent spaces compose. -/
theorem relativeCotangentSpaceMap_comp_apply (f : A →+* A') [IsLocalHom f] (g : B →+* B')
    [IsLocalHom g] (f' : A' →+* A'') [IsLocalHom f'] (g' : B' →+* B'') [IsLocalHom g']
    (hfg : ∀ a, g (algebraMap A B a) = algebraMap A' B' (f a))
    (hfg' : ∀ a, g' (algebraMap A' B' a) = algebraMap A'' B'' (f' a))
    (h : ∀ a, (g'.comp g) (algebraMap A B a) = algebraMap A'' B'' ((f'.comp f) a))
    (v : RelativeCotangentSpace A B) :
    relativeCotangentSpaceMap (f'.comp f) (g'.comp g) h v =
      relativeCotangentSpaceMap f' g' hfg' (relativeCotangentSpaceMap f g hfg v) :=
  DFunLike.congr_fun (relativeCotangentSpaceMap_comp f g f' g' hfg hfg' h) v

/-- A surjective `g` induces a surjective map of relative cotangent spaces. -/
theorem relativeCotangentSpaceMap_surjective (f : A →+* A') [IsLocalHom f] {g : B →+* B'}
    [IsLocalHom g] (hfg : ∀ a, g (algebraMap A B a) = algebraMap A' B' (f a))
    (hg : Function.Surjective g) :
    Function.Surjective (relativeCotangentSpaceMap f g hfg) := by
  intro v
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  obtain ⟨u, rfl⟩ := cotangentSpaceMap_surjective hg w
  refine ⟨Submodule.Quotient.mk u, ?_⟩
  rw [relativeCotangentSpaceMap, Submodule.mapQ_apply, Submodule.mkQ_apply]

/-- **The quotient formula.** Let `g : B → B'` be a surjective homomorphism of local `A`-algebras.
The class of `x ∈ 𝔪_B` is killed by the induced map of relative cotangent spaces exactly when
`x ∈ 𝔪_B ^ 2 + 𝔪_A B + ker g`. -/
theorem relativeCotangentSpaceMap_toRelativeCotangentSpace_eq_zero_iff [Algebra A B']
    {g : B →+* B'} [IsLocalHom g] (hg : Function.Surjective g)
    (hfg : ∀ a, g (algebraMap A B a) = algebraMap A B' a) (x : maximalIdeal B) :
    relativeCotangentSpaceMap (RingHom.id A) g hfg (toRelativeCotangentSpace A B x) = 0 ↔
      (x : B) ∈ maximalIdeal B ^ 2 ⊔ (maximalIdeal A).map (algebraMap A B) ⊔ RingHom.ker g := by
  have hmap : ((maximalIdeal A).map (algebraMap A B)).map g =
      (maximalIdeal A).map (algebraMap A B') := by
    rw [Ideal.map_map]
    congr 1
    exact RingHom.ext hfg
  rw [relativeCotangentSpaceMap_toRelativeCotangentSpace, toRelativeCotangentSpace_eq_zero_iff]
  dsimp only
  rw [← map_maximalIdeal_of_surjective g hg, ← hmap, ← Ideal.map_pow, ← Ideal.map_sup,
    ← Ideal.mem_comap, Ideal.comap_map_of_surjective g hg, ← RingHom.ker_eq_comap_bot]

/-- **The quotient formula.** For a surjective homomorphism `g : B → B'` of local `A`-algebras, the
kernel of the induced map of relative cotangent spaces is spanned by the classes of the elements
of `𝔪_B` killed by `g`. Together with `relativeCotangentSpaceMap_surjective`, the relative
cotangent space of `B'` is that of `B` modulo the image of `ker g`. -/
theorem ker_relativeCotangentSpaceMap_of_surjective [Algebra A B'] {g : B →+* B'} [IsLocalHom g]
    (hg : Function.Surjective g)
    (hfg : ∀ a, g (algebraMap A B a) = algebraMap A B' a) :
    LinearMap.ker (relativeCotangentSpaceMap (RingHom.id A) g hfg) =
      Submodule.span (ResidueField B)
        (toRelativeCotangentSpace A B '' {x | (x : B) ∈ RingHom.ker g}) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨x, rfl⟩ := toRelativeCotangentSpace_surjective A B v
    rw [LinearMap.mem_ker, relativeCotangentSpaceMap_toRelativeCotangentSpace_eq_zero_iff hg] at hv
    obtain ⟨s, hs, j, hj, hsj⟩ := Submodule.mem_sup.mp hv
    -- The kernel of `g` lies in `𝔪_B`, as `B'` is nonzero.
    have hj' : j ∈ maximalIdeal B := le_maximalIdeal (RingHom.ker_ne_top g) hj
    have hxj : toRelativeCotangentSpace A B x = toRelativeCotangentSpace A B ⟨j, hj'⟩ := by
      rw [toRelativeCotangentSpace_eq_iff]
      convert hs using 1
      rw [← hsj]
      ring
    rw [hxj]
    exact Submodule.subset_span ⟨⟨j, hj'⟩, hj, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker,
      relativeCotangentSpaceMap_toRelativeCotangentSpace_eq_zero_iff hg]
    exact Ideal.mem_sup_right hx

/-- **Minimality of a surjection.** For a surjective homomorphism `g : B → B'` of local
`A`-algebras, the induced map of relative cotangent spaces is injective exactly when
`ker g ⊆ 𝔪_B ^ 2 + 𝔪_A B`. Since it is always surjective, this is the condition for it to be an
isomorphism. -/
theorem relativeCotangentSpaceMap_injective_iff [Algebra A B'] {g : B →+* B'} [IsLocalHom g]
    (hg : Function.Surjective g) (hfg : ∀ a, g (algebraMap A B a) = algebraMap A B' a) :
    Function.Injective (relativeCotangentSpaceMap (RingHom.id A) g hfg) ↔
      RingHom.ker g ≤ maximalIdeal B ^ 2 ⊔ (maximalIdeal A).map (algebraMap A B) := by
  rw [← LinearMap.ker_eq_bot, ker_relativeCotangentSpaceMap_of_surjective hg,
    Submodule.span_eq_bot]
  constructor
  · intro h x hx
    -- The kernel of `g` lies in `𝔪_B`, as `B'` is nonzero.
    have hx' : x ∈ maximalIdeal B := le_maximalIdeal (RingHom.ker_ne_top g) hx
    exact (toRelativeCotangentSpace_eq_zero_iff A B ⟨x, hx'⟩).mp (h _ ⟨⟨x, hx'⟩, hx, rfl⟩)
  · rintro h _ ⟨x, hx, rfl⟩
    exact (toRelativeCotangentSpace_eq_zero_iff A B x).mpr (h hx)

end Functoriality

section Derivation

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]

/-- An `A`-linear derivation of a local `A`-algebra `B` into its residue field vanishes on the
extended ideal `𝔪_A B`, when `A → B` is local. -/
theorem _root_.Derivation.map_eq_zero_of_mem_map_maximalIdeal [IsLocalHom (algebraMap A B)]
    (D : Derivation A B (ResidueField B)) {x : B}
    (hx : x ∈ (maximalIdeal A).map (algebraMap A B)) : D x = 0 := by
  refine Submodule.span_induction (fun y hy ↦ ?_) D.map_zero (fun y z _ _ hy hz ↦ ?_)
    (fun b y hy ihy ↦ ?_) hx
  · obtain ⟨a, -, rfl⟩ := hy
    exact D.map_algebraMap a
  · rw [D.map_add, hy, hz, add_zero]
  · rw [smul_eq_mul, D.leibniz, ihy, smul_zero, zero_add,
      ResidueField.smul_eq_zero_of_mem_maximalIdeal (map_maximalIdeal_le (algebraMap A B) hy)]

/-- The restriction of a derivation `D : B → k` to `𝔪_B` is `B`-linear. -/
private noncomputable def restrictMaximalIdeal (D : Derivation A B (ResidueField B)) :
    maximalIdeal B →ₗ[B] ResidueField B where
  toFun x := D x
  map_add' x y := D.map_add x y
  map_smul' b x := by
    rw [Submodule.coe_smul, smul_eq_mul, D.leibniz,
      ResidueField.smul_eq_zero_of_mem_maximalIdeal x.property, add_zero, RingHom.id_apply]

omit [IsLocalRing A] in
private theorem restrictMaximalIdeal_apply (D : Derivation A B (ResidueField B))
    (x : maximalIdeal B) : restrictMaximalIdeal D x = D x := (rfl)

omit [IsLocalRing A] in
/-- A derivation `D : B → k` vanishes on products of two elements of `𝔪_B`. -/
private theorem restrictMaximalIdeal_mul (D : Derivation A B (ResidueField B))
    (x y : maximalIdeal B) : restrictMaximalIdeal D (x * y) = 0 := by
  rw [restrictMaximalIdeal_apply, MulMemClass.coe_mul, D.leibniz,
    ResidueField.smul_eq_zero_of_mem_maximalIdeal x.property,
    ResidueField.smul_eq_zero_of_mem_maximalIdeal y.property, add_zero]

/-- A derivation `D : B → k` into the residue field, as a `k`-linear functional on the cotangent
space `𝔪_B ⧸ 𝔪_B ^ 2`: the class of `x ∈ 𝔪_B` goes to `D x`. -/
noncomputable def _root_.Derivation.toCotangentSpaceDual (D : Derivation A B (ResidueField B)) :
    Module.Dual (ResidueField B) (CotangentSpace B) :=
  (Ideal.Cotangent.lift (restrictMaximalIdeal D)
    (restrictMaximalIdeal_mul D)).extendScalarsOfSurjective
      (by rw [ResidueField.algebraMap_eq]; exact residue_surjective)

omit [IsLocalRing A] in
/-- The functional attached to a derivation `D : B → k` takes the class of `x ∈ 𝔪_B` to `D x`. -/
@[simp]
theorem _root_.Derivation.toCotangentSpaceDual_toCotangent (D : Derivation A B (ResidueField B))
    (x : maximalIdeal B) : D.toCotangentSpaceDual ((maximalIdeal B).toCotangent x) = D x := by
  rw [Derivation.toCotangentSpaceDual, LinearMap.extendScalarsOfSurjective_apply,
    Ideal.Cotangent.lift_toCotangent, restrictMaximalIdeal_apply]

/-- The functional on the relative cotangent space induced by a derivation `D : B → k`. -/
private noncomputable def dualOfDerivation [IsLocalHom (algebraMap A B)]
    (D : Derivation A B (ResidueField B)) :
    Module.Dual (ResidueField B) (RelativeCotangentSpace A B) :=
  (relativeCotangentSubmodule A B).liftQ D.toCotangentSpaceDual <| by
    rw [relativeCotangentSubmodule, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Derivation.toCotangentSpaceDual_toCotangent]
    exact D.map_eq_zero_of_mem_map_maximalIdeal hx

private theorem dualOfDerivation_toRelativeCotangentSpace [IsLocalHom (algebraMap A B)]
    (D : Derivation A B (ResidueField B)) (x : maximalIdeal B) :
    dualOfDerivation D (toRelativeCotangentSpace A B x) = D x := by
  rw [toRelativeCotangentSpace_apply, dualOfDerivation, Submodule.liftQ_apply,
    Derivation.toCotangentSpaceDual_toCotangent]

/-- A `k`-linear functional on the relative cotangent space is `B`-linear on classes. -/
private theorem dual_toRelativeCotangentSpace_smul
    (φ : Module.Dual (ResidueField B) (RelativeCotangentSpace A B)) (c : B)
    (x : maximalIdeal B) :
    φ (toRelativeCotangentSpace A B (c • x)) =
      residue B c * φ (toRelativeCotangentSpace A B x) := by
  rw [map_smul, ← algebraMap_smul (ResidueField B) c, map_smul, smul_eq_mul,
    ResidueField.algebraMap_eq]

variable (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B)
include hres

/-- The value at `b` of the derivation induced by a functional `φ`: `φ` applied to the class of
`b - a`, for a chosen `a ∈ A` with the same residue as `b`. -/
private noncomputable def derivationAux
    (φ : Module.Dual (ResidueField B) (RelativeCotangentSpace A B)) (b : B) : ResidueField B :=
  φ (toRelativeCotangentSpace A B ⟨b - algebraMap A B (hres b).choose, (hres b).choose_spec⟩)

/-- The value of `derivationAux` does not depend on the chosen residue lift. -/
private theorem derivationAux_eq
    (φ : Module.Dual (ResidueField B) (RelativeCotangentSpace A B)) {b : B} {a : A}
    (h : b - algebraMap A B a ∈ maximalIdeal B) :
    derivationAux hres φ b = φ (toRelativeCotangentSpace A B ⟨b - algebraMap A B a, h⟩) := by
  have : IsLocalHom (algebraMap A B) := .of_forall_exists_sub_mem_maximalIdeal hres
  -- Two lifts of the residue of `b` differ by an element of `𝔪_A`, as `A → B` is local.
  have hmem : a - (hres b).choose ∈ maximalIdeal A := by
    rw [← maximalIdeal_comap (algebraMap A B), Ideal.mem_comap, map_sub]
    convert sub_mem (hres b).choose_spec h using 1
    ring
  rw [derivationAux]
  congr 1
  rw [toRelativeCotangentSpace_eq_iff]
  refine Ideal.mem_sup_right ?_
  convert Ideal.mem_map_of_mem (algebraMap A B) hmem using 1
  rw [map_sub]
  ring

private theorem derivationAux_add
    (φ : Module.Dual (ResidueField B) (RelativeCotangentSpace A B)) (b c : B) :
    derivationAux hres φ (b + c) = derivationAux hres φ b + derivationAux hres φ c := by
  obtain ⟨a, ha⟩ := hres b
  obtain ⟨a', ha'⟩ := hres c
  have haa' : b + c - algebraMap A B (a + a') ∈ maximalIdeal B := by
    convert add_mem ha ha' using 1
    rw [map_add]
    ring
  rw [derivationAux_eq hres φ ha, derivationAux_eq hres φ ha', derivationAux_eq hres φ haa',
    ← map_add, ← map_add]
  congr 2
  ext
  simp only [map_add, Submodule.coe_add]
  ring

private theorem derivationAux_mul
    (φ : Module.Dual (ResidueField B) (RelativeCotangentSpace A B)) (b c : B) :
    derivationAux hres φ (b * c) =
      residue B b * derivationAux hres φ c + residue B c * derivationAux hres φ b := by
  obtain ⟨a, ha⟩ := hres b
  obtain ⟨a', ha'⟩ := hres c
  have haa' : b * c - algebraMap A B (a * a') ∈ maximalIdeal B := by
    convert add_mem (Ideal.mul_mem_left _ c ha) (Ideal.mul_mem_left _ (algebraMap A B a) ha')
      using 1
    rw [map_mul]
    ring
  have hb : residue B b = residue B (algebraMap A B a) := TauCeti.residue_eq_residue_iff.mpr ha
  rw [derivationAux_eq hres φ ha, derivationAux_eq hres φ ha', derivationAux_eq hres φ haa', hb,
    ← dual_toRelativeCotangentSpace_smul, ← dual_toRelativeCotangentSpace_smul, ← map_add,
    ← map_add]
  congr 2
  ext
  simp only [map_mul, Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
  ring

private theorem derivationAux_algebraMap
    (φ : Module.Dual (ResidueField B) (RelativeCotangentSpace A B)) (a : A) :
    derivationAux hres φ (algebraMap A B a) = 0 := by
  rw [derivationAux_eq hres φ (a := a) (by rw [sub_self]; exact zero_mem _),
    (Submodule.mk_eq_zero (p := maximalIdeal B) _).mpr (sub_self _), map_zero, map_zero]

/-- The derivation `B → k` induced by a functional on the relative cotangent space. -/
private noncomputable def derivationOfDual
    (φ : Module.Dual (ResidueField B) (RelativeCotangentSpace A B)) :
    Derivation A B (ResidueField B) :=
  Derivation.mk'
    { toFun := derivationAux hres φ
      map_add' := derivationAux_add hres φ
      map_smul' r b := by
        simp [Algebra.smul_def, derivationAux_mul, derivationAux_algebraMap,
          IsScalarTower.algebraMap_apply A B (ResidueField B)] }
    fun b c ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, ResidueField.algebraMap_eq]
      exact derivationAux_mul hres φ b c

private theorem derivationOfDual_apply
    (φ : Module.Dual (ResidueField B) (RelativeCotangentSpace A B)) (b : B) :
    derivationOfDual hres φ b = derivationAux hres φ b := (rfl)

private theorem derivationOfDual_apply_coe
    (φ : Module.Dual (ResidueField B) (RelativeCotangentSpace A B)) (x : maximalIdeal B) :
    derivationOfDual hres φ x = φ (toRelativeCotangentSpace A B x) := by
  rw [derivationOfDual_apply,
    derivationAux_eq hres φ (a := 0) (by rw [map_zero, sub_zero]; exact x.property)]
  congr 2
  ext
  simp

/-- **Derivations and the relative cotangent space.** Let `B` be a local algebra over a local ring
`A` such that every element of `B` is congruent modulo `𝔪_B` to an element of the image of `A`,
that is, `A` maps onto the residue field `k` of `B`. Restriction to `𝔪_B` identifies the
`A`-linear derivations `B → k` with the `k`-linear dual of the relative cotangent space
`𝔪_B ⧸ (𝔪_B ^ 2 + 𝔪_A B)`. -/
noncomputable def RelativeCotangentSpace.derivationEquivDual :
    Derivation A B (ResidueField B) ≃ₗ[ResidueField B]
      Module.Dual (ResidueField B) (RelativeCotangentSpace A B) :=
  haveI : IsLocalHom (algebraMap A B) := .of_forall_exists_sub_mem_maximalIdeal hres
  { toFun := dualOfDerivation
    map_add' D₁ D₂ := LinearMap.ext fun v ↦ by
      obtain ⟨x, rfl⟩ := toRelativeCotangentSpace_surjective A B v
      simp [dualOfDerivation_toRelativeCotangentSpace]
    map_smul' c D := LinearMap.ext fun v ↦ by
      obtain ⟨x, rfl⟩ := toRelativeCotangentSpace_surjective A B v
      simp [dualOfDerivation_toRelativeCotangentSpace]
    invFun := derivationOfDual hres
    left_inv D := by
      ext b
      obtain ⟨a, ha⟩ := hres b
      rw [derivationOfDual_apply, derivationAux_eq hres _ ha,
        dualOfDerivation_toRelativeCotangentSpace, D.map_sub, D.map_algebraMap, sub_zero]
    right_inv φ := LinearMap.ext fun v ↦ by
      obtain ⟨x, rfl⟩ := toRelativeCotangentSpace_surjective A B v
      rw [dualOfDerivation_toRelativeCotangentSpace, derivationOfDual_apply_coe] }

/-- The functional attached to a derivation `D` takes the class of `x ∈ 𝔪_B` to `D x`. -/
@[simp]
theorem RelativeCotangentSpace.derivationEquivDual_apply_toRelativeCotangentSpace
    (D : Derivation A B (ResidueField B)) (x : maximalIdeal B) :
    derivationEquivDual hres D (toRelativeCotangentSpace A B x) = D x :=
  haveI : IsLocalHom (algebraMap A B) := .of_forall_exists_sub_mem_maximalIdeal hres
  dualOfDerivation_toRelativeCotangentSpace D x

/-- The derivation attached to a functional `φ` takes `x ∈ 𝔪_B` to `φ` of the class of `x`. As it
also vanishes on the image of `A`, this determines it. -/
@[simp]
theorem RelativeCotangentSpace.derivationEquivDual_symm_apply_coe
    (φ : Module.Dual (ResidueField B) (RelativeCotangentSpace A B)) (x : maximalIdeal B) :
    (derivationEquivDual hres).symm φ x = φ (toRelativeCotangentSpace A B x) :=
  derivationOfDual_apply_coe hres φ x

end Derivation

end IsLocalRing
