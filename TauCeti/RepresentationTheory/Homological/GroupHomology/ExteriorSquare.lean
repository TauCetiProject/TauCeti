/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.HomologicalCommutator
public import TauCeti.RepresentationTheory.Homological.GroupHomology.InfiniteCyclic
import TauCeti.GroupTheory.LocallyFinite
import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectedUnion

/-!
# The exterior square and the Schur multiplier of a commutative group

For a commutative group `A`, any two elements commute, so the homological commutator
`⟨a, b⟩ ∈ H₂(A, ℤ)`, the class of the cycle `[a | b] - [b | a]`, is defined for every pair. It is
additive in each variable and vanishes on the diagonal, so it is an alternating `ℤ`-bilinear map
on the additive group of `A`, and it induces a `ℤ`-linear map

`⋀²(A) → H₂(A, ℤ)`, `a ∧ b ↦ ⟨a, b⟩`,

from the exterior square of `A`, viewed as a `ℤ`-module, to its Schur multiplier. This map is
in fact bijective for every commutative group (Brown, *Cohomology of Groups*, §V.6), which this
file does not prove in general. This file constructs the map, proves that it is natural
in `A`, and proves the two parts of the argument for bijectivity that need no computation of
`H₂` for a product:

* bijectivity passes from a directed family of subgroups covering `A` to `A` itself, so it
  suffices to prove it for finitely generated commutative groups;
* the map is bijective for a cyclic group, finite or infinite, where both sides vanish.

The remaining case, a finitely generated commutative group, follows from the cyclic case by the
degree-two Künneth formula `H₂(A × B) ≅ H₂(A) ⊕ H₂(B) ⊕ (A ⊗ B)`.

## Main definitions

* `TauCeti.groupHomology.exteriorSquareToH2`: the map `⋀²(A) → H₂(A, ℤ)`, `a ∧ b ↦ ⟨a, b⟩`.

## Main results

* `TauCeti.groupHomology.exteriorSquareToH2_ιMulti`,
  `TauCeti.groupHomology.exteriorSquareToH2_ιMulti_eq_H2π`: the value on `a ∧ b` is `⟨a, b⟩`, the
  class of the cycle `[a | b] - [b | a]`.
* `TauCeti.groupHomology.map_exteriorSquareToH2`: naturality in the group.
* `TauCeti.groupHomology.bijective_exteriorSquareToH2_of_directed` and
  `TauCeti.groupHomology.bijective_exteriorSquareToH2_of_forall_fg`: bijectivity for a directed
  family of subgroups covering `A`, or for all finitely generated subgroups, gives bijectivity
  for `A`.
* `TauCeti.groupHomology.bijective_exteriorSquareToH2_of_isCyclic`: the map is bijective for a
  cyclic group, using `groupHomology.subsingleton_trivial_int_of_isCyclic_of_even`.

## References

* M. M. Wood, *An algebraic lifting invariant of Ellenberg, Venkatesh, and Westerland*, Res.
  Math. Sci. 8 (2021), §2.1, for the oriented cycle `[x | y] - [y | x]`.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter V, Section 6 (`H₂(A, ℤ) ≅ ⋀²A` for an abelian group `A`).
* C. Löh, *Group Cohomology*, Corollary 3.2.23 (the Künneth theorem for group homology).
-/

public section

open CategoryTheory exteriorPower

namespace TauCeti.groupHomology

open _root_.groupHomology

variable (A : Type) [CommGroup A]

/-- **The exterior-square comparison** `⋀²(A) → H₂(A, ℤ)` of a commutative group `A`: the
`ℤ`-linear map sending `a ∧ b` to the homological commutator `⟨a, b⟩`, the class of the cycle
`[a | b] - [b | a]`. -/
noncomputable def exteriorSquareToH2 : ⋀[ℤ]^2 (Additive A) →ₗ[ℤ] H2 (Rep.trivial ℤ A ℤ) :=
  alternatingMapLinearEquiv
    { toFun v := homologicalCommutator ℤ (Commute.all (v 0).toMul (v 1).toMul)
      map_update_add' v i x y := by
        fin_cases i
        · simpa using homologicalCommutator_mul_left (k := ℤ) (Commute.all x.toMul (v 1).toMul)
            (Commute.all y.toMul (v 1).toMul)
        · simpa using homologicalCommutator_mul_right (k := ℤ) (Commute.all (v 0).toMul x.toMul)
            (Commute.all (v 0).toMul y.toMul)
      map_update_smul' v i n x := by
        -- the power laws are stated with `zsmul`, the module structure uses `ℤ`-scalars
        fin_cases i
        · have h := homologicalCommutator_zpow_left (k := ℤ) (Commute.all x.toMul (v 1).toMul) n
          rw [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] at h
          simpa using h
        · have h := homologicalCommutator_zpow_right (k := ℤ) (Commute.all (v 0).toMul x.toMul) n
          rw [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] at h
          simpa using h
      map_eq_zero_of_eq' v i j hv hij := by
        have h01 : v 0 = v 1 := by
          fin_cases i <;> fin_cases j <;> simp_all
        simp [h01] }

variable {A}

/-- The exterior-square comparison sends `a ∧ b` to the homological commutator `⟨a, b⟩`. -/
@[simp]
theorem exteriorSquareToH2_ιMulti (v : Fin 2 → Additive A) :
    exteriorSquareToH2 A (ιMulti ℤ 2 v) =
      homologicalCommutator ℤ (Commute.all (v 0).toMul (v 1).toMul) :=
  alternatingMapLinearEquiv_apply_ιMulti _ v

/-- The exterior-square comparison sends `a ∧ b` to the class of every `2`-cycle equal to
`[a | b] - [b | a]`. -/
theorem exteriorSquareToH2_ιMulti_eq_H2π (a b : A) (z : cycles₂ (Rep.trivial ℤ A ℤ))
    (hz : (z : A × A →₀ ℤ) = Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1) :
    exteriorSquareToH2 A (ιMulti ℤ 2 ![Additive.ofMul a, Additive.ofMul b]) = H2π _ z := by
  rw [exteriorSquareToH2_ιMulti, H2π_eq_homologicalCommutator (Commute.all a b) z hz]
  rfl

/-- **Naturality** of the exterior-square comparison: for a homomorphism `f : A →* A'` and a map
`φ` of trivial integral coefficients fixing `1` (such as the identity of `ℤ`), the induced map
`f_*` on `H₂` intertwines the comparisons, `f_* ∘ ψ_A = ψ_A' ∘ ⋀²(f)`. -/
theorem map_exteriorSquareToH2 {A' : Type} [CommGroup A'] (f : A →* A')
    (φ : Rep.trivial ℤ A ℤ ⟶ Rep.res f (Rep.trivial ℤ A' ℤ)) (hφ : φ.hom (1 : ℤ) = (1 : ℤ))
    (ω : ⋀[ℤ]^2 (Additive A)) :
    map f φ 2 (exteriorSquareToH2 A ω) =
      exteriorSquareToH2 A' (exteriorPower.map 2 f.toAdditive.toIntLinearMap ω) := by
  have hω : ω ∈ Submodule.span ℤ (Set.range (ιMulti ℤ 2)) := by
    rw [ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [exteriorSquareToH2_ιMulti, map_homologicalCommutator, hφ, map_apply_ιMulti,
      exteriorSquareToH2_ιMulti]
    -- the scalar `φ(1) = 1` acts through the module structure of `H₂`; instance search would
    -- find the `zsmul` action instead, so the action is named explicitly
    exact @one_smul _ _ _ (H2 (Rep.trivial ℤ A' ℤ)).isModule.toMulAction _
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul n x _ hx => simp only [map_zsmul, hx]

/-- Along the inclusion of a subgroup, with the identity of trivial coefficients, the exterior-
square comparison commutes with the induced maps. -/
private theorem map_subtype_exteriorSquareToH2 (S : Subgroup A) (ω : ⋀[ℤ]^2 (Additive S)) :
    map S.subtype (𝟙 (Rep.res S.subtype (Rep.trivial ℤ A ℤ))) 2 (exteriorSquareToH2 S ω) =
      exteriorSquareToH2 A (exteriorPower.map 2 S.subtype.toAdditive.toIntLinearMap ω) :=
  map_exteriorSquareToH2 S.subtype _ rfl ω

/-- Along the inclusion of a subgroup `S ≤ T`, with the identity of trivial coefficients, the
exterior-square comparison commutes with the induced maps. -/
private theorem map_inclusion_exteriorSquareToH2 {S T : Subgroup A} (h : S ≤ T)
    (ω : ⋀[ℤ]^2 (Additive S)) :
    map (Subgroup.inclusion h) (Rep.resInclusionHom (Rep.trivial ℤ A ℤ) h) 2
        (exteriorSquareToH2 S ω) =
      exteriorSquareToH2 T
        (exteriorPower.map 2 (Subgroup.inclusion h).toAdditive.toIntLinearMap ω) :=
  map_exteriorSquareToH2 (Subgroup.inclusion h) _ (Rep.resInclusionHom_hom_apply _ h _) ω

/-- On exterior squares, the inclusion of `S` into `A` factors through `T` when `S ≤ T`. -/
private theorem exteriorPowerMap_subtype_inclusion {S T : Subgroup A} (h : S ≤ T)
    (ω : ⋀[ℤ]^2 (Additive S)) :
    exteriorPower.map 2 T.subtype.toAdditive.toIntLinearMap
        (exteriorPower.map 2 (Subgroup.inclusion h).toAdditive.toIntLinearMap ω) =
      exteriorPower.map 2 S.subtype.toAdditive.toIntLinearMap ω := by
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
  exact congrArg (exteriorPower.map 2 · ω) (LinearMap.ext fun _ ↦ rfl)

/-- If `S` is a directed family of subgroups whose union is `A`, every element of `⋀²(A)` comes
from `⋀²(S i)` for some `i`. -/
private theorem exists_exteriorPowerMap_subtype_eq {ι : Type*} [Nonempty ι]
    {S : ι → Subgroup A} (hS : Directed (· ≤ ·) S) (hA : ⨆ i, S i = ⊤)
    (ω : ⋀[ℤ]^2 (Additive A)) :
    ∃ i ω', exteriorPower.map 2 (S i).subtype.toAdditive.toIntLinearMap ω' = ω := by
  have hmono {i j : ι} (hij : S i ≤ S j) :
      LinearMap.range (exteriorPower.map 2 (S i).subtype.toAdditive.toIntLinearMap) ≤
        LinearMap.range (exteriorPower.map 2 (S j).subtype.toAdditive.toIntLinearMap) := by
    intro x hx
    obtain ⟨ω', rfl⟩ := LinearMap.mem_range.1 hx
    exact LinearMap.mem_range.2 ⟨_, exteriorPowerMap_subtype_inclusion hij ω'⟩
  have hR : Directed (· ≤ ·) fun i ↦
      LinearMap.range (exteriorPower.map 2 (S i).subtype.toAdditive.toIntLinearMap) :=
    fun i j ↦ (hS i j).imp fun _ hk ↦ ⟨hmono hk.1, hmono hk.2⟩
  have hmem (a : A) : ∃ i, a ∈ S i := by
    have ha : a ∈ ⨆ i, S i := by
      rw [hA]
      exact Subgroup.mem_top a
    exact (Subgroup.mem_iSup_of_directed hS).1 ha
  have htop : ⨆ i, LinearMap.range
      (exteriorPower.map 2 (S i).subtype.toAdditive.toIntLinearMap) = ⊤ := by
    rw [eq_top_iff, ← ιMulti_span, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    obtain ⟨i₀, h₀⟩ := hmem (v 0).toMul
    obtain ⟨i₁, h₁⟩ := hmem (v 1).toMul
    obtain ⟨i, hi₀, hi₁⟩ := hS i₀ i₁
    refine Submodule.mem_iSup_of_mem i ⟨ιMulti ℤ 2
      ![Additive.ofMul ⟨(v 0).toMul, hi₀ h₀⟩, Additive.ofMul ⟨(v 1).toMul, hi₁ h₁⟩], ?_⟩
    rw [map_apply_ιMulti]
    refine congrArg (ιMulti ℤ 2) (funext fun j ↦ ?_)
    fin_cases j <;> rfl
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ hR).1 (htop ▸ Submodule.mem_top (x := ω))
  exact ⟨i, LinearMap.mem_range.1 hi⟩

variable {ι : Type*} [Nonempty ι] {S : ι → Subgroup A}

/-- **Surjectivity of the exterior-square comparison on a directed union.** If `S` is a directed
family of subgroups whose union is `A`, and the comparison is onto for every `S i`, then it is
onto for `A`. -/
theorem surjective_exteriorSquareToH2_of_directed (hS : Directed (· ≤ ·) S)
    (hA : ⨆ i, S i = ⊤) (h : ∀ i, Function.Surjective (exteriorSquareToH2 (S i))) :
    Function.Surjective (exteriorSquareToH2 A) := by
  intro x
  -- every class comes from some `S i`, where it lies in the image of `⋀²(S i)`
  obtain ⟨i, y, rfl⟩ := exists_map_subtype_eq hS hA x
  obtain ⟨ω, hω⟩ := h i y
  exact ⟨_, (map_subtype_exteriorSquareToH2 (S i) ω).symm.trans (by rw [hω])⟩

/-- **Injectivity of the exterior-square comparison on a directed union.** If `S` is a directed
family of subgroups whose union is `A`, and the comparison is injective for every `S i`, then it
is injective for `A`. -/
theorem injective_exteriorSquareToH2_of_directed (hS : Directed (· ≤ ·) S)
    (hA : ⨆ i, S i = ⊤) (h : ∀ i, Function.Injective (exteriorSquareToH2 (S i))) :
    Function.Injective (exteriorSquareToH2 A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  -- `ω` comes from some `⋀²(S i)`; its image in `H₂(S i)` dies in `H₂(A)`, hence in some
  -- `H₂(S j)` with `S i ≤ S j`, and injectivity for `S j` kills its image in `⋀²(S j)`
  obtain ⟨i, ω, rfl⟩ := exists_exteriorPowerMap_subtype_eq hS hA ω
  rw [← map_subtype_exteriorSquareToH2] at hω
  obtain ⟨j, hij, hj⟩ := exists_map_inclusion_eq_zero hS hA _ hω
  have hj' : exteriorSquareToH2 (S j)
      (exteriorPower.map 2 (Subgroup.inclusion hij).toAdditive.toIntLinearMap ω) = 0 :=
    (map_inclusion_exteriorSquareToH2 hij ω).symm.trans hj
  rw [← exteriorPowerMap_subtype_inclusion hij, h j (hj'.trans (map_zero _).symm), map_zero]

/-- **Bijectivity of the exterior-square comparison on a directed union.** If `S` is a directed
family of subgroups whose union is `A`, and the comparison is bijective for every `S i`, then it
is bijective for `A`. -/
theorem bijective_exteriorSquareToH2_of_directed (hS : Directed (· ≤ ·) S)
    (hA : ⨆ i, S i = ⊤) (h : ∀ i, Function.Bijective (exteriorSquareToH2 (S i))) :
    Function.Bijective (exteriorSquareToH2 A) :=
  ⟨injective_exteriorSquareToH2_of_directed hS hA fun i ↦ (h i).1,
    surjective_exteriorSquareToH2_of_directed hS hA fun i ↦ (h i).2⟩

omit [Nonempty ι] in
/-- **Reduction to finitely generated groups.** If the exterior-square comparison is bijective for
every finitely generated subgroup of `A`, then it is bijective for `A`. -/
theorem bijective_exteriorSquareToH2_of_forall_fg
    (h : ∀ S : Subgroup A, S.FG → Function.Bijective (exteriorSquareToH2 S)) :
    Function.Bijective (exteriorSquareToH2 A) :=
  bijective_exteriorSquareToH2_of_directed (TauCeti.Group.directed_closure_finset A)
    (TauCeti.Group.iSup_closure_finset A) fun s ↦
    h _ ((Subgroup.fg_iff _).2 ⟨s, rfl, s.finite_toSet⟩)

/-- **The cyclic case.** For a cyclic group `A`, finite or infinite, both `⋀²(A)` and
`H₂(A, ℤ)` vanish, so the exterior-square comparison is bijective. -/
theorem bijective_exteriorSquareToH2_of_isCyclic [IsCyclic A] :
    Function.Bijective (exteriorSquareToH2 A) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
  have hspan : Submodule.span ℤ (Set.range fun _ : Unit ↦ Additive.ofMul g) = ⊤ := by
    refine eq_top_iff.2 fun a _ ↦ ?_
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg a.toMul)
    rw [← ofMul_toMul a, ← hn, ofMul_zpow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  have := subsingleton_of_span_eq_top_of_card_lt _ hspan 2 (by simp)
  have := groupHomology.subsingleton_trivial_int_of_isCyclic_of_even (G := A) 2 even_two
  exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩

end TauCeti.groupHomology
