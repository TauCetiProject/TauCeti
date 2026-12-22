/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.HomologicalCommutator
import Mathlib.Algebra.Module.CharacterModule
import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.Algebra.Module.LinearMap.Defs
import TauCeti.GroupTheory.GroupExtension.ClassMap
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import TauCeti.GroupTheory.LocallyFinite
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.BilinearLift
import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectedUnion

/-!
# The exterior square and the Schur multiplier of a commutative group

For a commutative group `A`, any two elements commute, so the homological commutator
`⟨a, b⟩ ∈ H₂(A, ℤ)`, the class of the cycle `[a | b] - [b | a]`, is defined for every pair. It is
additive in each variable and vanishes on the diagonal, so it is an alternating `ℤ`-bilinear map
on the additive group of `A`, and it induces a `ℤ`-linear map

`⋀²(A) → H₂(A, ℤ)`, `a ∧ b ↦ ⟨a, b⟩`,

from the exterior square of `A`, viewed as a `ℤ`-module, to its Schur multiplier. This file
constructs the map, proves that it is natural in `A`, and proves that it is bijective for every
commutative group `A`, finite or infinite (Brown, *Cohomology of Groups*, §V.6). So the classes of
commuting pairs generate the Schur multiplier of `A`, and they satisfy no relations besides
bilinearity and `⟨a, a⟩ = 0`.

Neither half uses a Künneth formula.

* *Injectivity.* For a bilinear map `β : A × A → M` into a commutative group, the central
  extension of `A` by `M` with factor set `β` has class map `H₂(A, ℤ) → M` sending `⟨a, b⟩` to
  `β(a, b) - β(b, a)`, the commutator of lifts of `a` and `b`. When `A` is finitely generated, a
  bilinear `β : A × A → ⋀²A` with `β(a, b) - β(b, a) = a ∧ b` exists
  (`TauCeti.exteriorPower.exists_bilinMap_sub_flip_eq_ιMulti_two`), and this class map is a left
  inverse of the comparison. Injectivity passes to directed unions of subgroups, and every
  commutative group is the directed union of its finitely generated subgroups.
* *Surjectivity.* A character `χ : H₂(A, ℤ) → ℚ/ℤ` killing every `⟨a, b⟩` extends, because `ℚ/ℤ`
  is divisible, to a symmetric `2`-cocycle on `A`. The central extension of `A` by `ℚ/ℤ` that it
  defines is commutative, hence split, again because `ℚ/ℤ` is divisible; so the cocycle is a
  coboundary and `χ` vanishes. Since characters separate points, the cokernel of the comparison
  is zero.

## Main definitions

* `TauCeti.groupHomology.exteriorSquareToH2`: the map `⋀²(A) → H₂(A, ℤ)`, `a ∧ b ↦ ⟨a, b⟩`.
* `TauCeti.groupHomology.exteriorSquareEquivH2`: the same map as a linear equivalence
  `⋀²(A) ≃ H₂(A, ℤ)`.

## Main results

* `TauCeti.groupHomology.exteriorSquareToH2_ιMulti`,
  `TauCeti.groupHomology.exteriorSquareToH2_ιMulti_eq_H2π`: the value on `a ∧ b` is `⟨a, b⟩`, the
  class of the cycle `[a | b] - [b | a]`.
* `TauCeti.groupHomology.map_exteriorSquareToH2`: naturality in the group.
* `TauCeti.groupHomology.exteriorSquareToH2_injective`,
  `TauCeti.groupHomology.exteriorSquareToH2_surjective` and
  `TauCeti.groupHomology.exteriorSquareToH2_bijective`: the comparison is bijective for every
  commutative group.

## References

* M. M. Wood, *An algebraic lifting invariant of Ellenberg, Venkatesh, and Westerland*, Res.
  Math. Sci. 8 (2021), §2.1, for the oriented cycle `[x | y] - [y | x]`.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter IV, Section 3 (central extensions and their factor sets, and the commutator pairing of
  an extension of an abelian group), and Chapter V, Section 6 (`H₂(A, ℤ) ≅ ⋀²A` for an abelian
  group `A`).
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
  simp [H2π_eq_homologicalCommutator (Commute.all a b) z hz]

/-- **Naturality** of the exterior-square comparison: for a homomorphism `f : A →* A'` and a map
`φ` of trivial integral coefficients fixing `1` (such as the identity of `ℤ`), the induced map
`f_*` on `H₂` intertwines the comparisons, `f_* ∘ ψ_A = ψ_A' ∘ ⋀²(f)`. -/
theorem map_exteriorSquareToH2 {A' : Type} [CommGroup A'] (f : A →* A')
    (φ : Rep.trivial ℤ A ℤ ⟶ Rep.res f (Rep.trivial ℤ A' ℤ)) (hφ : φ.hom (1 : ℤ) = (1 : ℤ))
    (ω : ⋀[ℤ]^2 (Additive A)) :
    map f φ 2 (exteriorSquareToH2 A ω) =
      exteriorSquareToH2 A' (exteriorPower.map 2 f.toAdditive.toIntLinearMap ω) := by
  induction mem_span_ιMulti ω using Submodule.span_induction with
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

variable {ι : Type*} [Nonempty ι] {S : ι → Subgroup A}

/-- **Injectivity of the exterior-square comparison on a directed union.** If `S` is a directed
family of subgroups whose union is `A`, and the comparison is injective for every `S i`, then it
is injective for `A`. -/
private theorem exteriorSquareToH2_injective_of_directed (hS : Directed (· ≤ ·) S)
    (hA : ⨆ i, S i = ⊤) (h : ∀ i, Function.Injective (exteriorSquareToH2 (S i))) :
    Function.Injective (exteriorSquareToH2 A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  -- `ω` comes from some `⋀²(S i)`; its image in `H₂(S i)` dies in `H₂(A)`, hence in some
  -- `H₂(S j)` with `S i ≤ S j`, and injectivity for `S j` kills its image in `⋀²(S j)`
  obtain ⟨i, ω, rfl⟩ := exteriorPower.exists_map_subtype_eq_of_directed hS hA ω
  rw [← map_subtype_exteriorSquareToH2] at hω
  obtain ⟨j, hij, hj⟩ := exists_map_inclusion_eq_zero hS hA _ hω
  have hj' : exteriorSquareToH2 (S j)
      (exteriorPower.map 2 (Subgroup.inclusion hij).toAdditive.toIntLinearMap ω) = 0 :=
    (map_inclusion_exteriorSquareToH2 hij ω).symm.trans hj
  rw [← Subgroup.toIntLinearMap_subtype_comp_inclusion _ _ hij, exteriorPower.map_comp,
    LinearMap.comp_apply, h j (hj'.trans (map_zero _).symm), map_zero]

/-! ### Injectivity -/

section Injective

open TauCeti.FactorSet

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- A bilinear map on the additive group of `A`, read multiplicatively as a bimultiplicative map
into `Multiplicative W`, the input of `TauCeti.FactorSet.ofBimultiplicative`. -/
private def bimultiplicativeOfBilinMap {W : Type*} [AddCommGroup W]
    (β : LinearMap.BilinMap ℤ (Additive A) W) : A →* A →* Multiplicative W where
  toFun a :=
    { toFun b := Multiplicative.ofAdd (β (Additive.ofMul a) (Additive.ofMul b))
      map_one' := by simp
      map_mul' x y := by simp [← ofAdd_add] }
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [← ofAdd_add]

private theorem bimultiplicativeOfBilinMap_apply {W : Type*} [AddCommGroup W]
    (β : LinearMap.BilinMap ℤ (Additive A) W) (a b : A) :
    bimultiplicativeOfBilinMap β a b =
      Multiplicative.ofAdd (β (Additive.ofMul a) (Additive.ofMul b)) :=
  (rfl)

/-- **A bilinear lift of the wedge product splits the exterior-square comparison.** If `β` is a
bilinear map with `β x y - β y x = x ∧ y`, the class map of the central extension of `A` by `⋀²A`
with factor set `β` sends the homological commutator `⟨x, y⟩` to `x ∧ y`, so it is a left inverse
of the comparison `⋀²A → H₂(A, ℤ)`. -/
private theorem exteriorSquareToH2_injective_of_bilinMap
    (β : LinearMap.BilinMap ℤ (Additive A) (⋀[ℤ]^2 (Additive A)))
    (hβ : ∀ x y, β x y - β y x = ιMulti ℤ 2 ![x, y]) :
    Function.Injective (exteriorSquareToH2 A) := by
  let α := ofBimultiplicative (bimultiplicativeOfBilinMap β) TauCeti.trivialMulDistribMulAction_smul
  have hS : α.groupExtension.inl.range ≤ Subgroup.center α.Extension := by
    simpa only [groupExtension_inl] using
      (range_inl_le_center_iff α).2 TauCeti.trivialMulDistribMulAction_smul
  let e : Additive (Multiplicative (⋀[ℤ]^2 (Additive A))) →ₗ[ℤ] ⋀[ℤ]^2 (Additive A) :=
    (AddEquiv.additiveMultiplicative _).toAddMonoidHom.toIntLinearMap
  have he (x) : e x = (Additive.toMul x).toAdd := (rfl)
  have key : (e ∘ₗ α.groupExtension.classMap ℤ hS) ∘ₗ exteriorSquareToH2 A = LinearMap.id := by
    refine exteriorPower.linearMap_ext_ιMulti_two fun u v ↦ ?_
    -- the class map sends `⟨u, v⟩` to the commutator of the canonical lifts of `u` and `v`, which
    -- is `β u v - β v u = u ∧ v`
    have hc := GroupExtension.inl_liftCommutator α.groupExtension hS
      (Commute.all (![u, v] 0).toMul (![u, v] 1).toMul)
      (X := α.canonicalSection (![u, v] 0).toMul) (Y := α.canonicalSection (![u, v] 1).toMul)
      (by simp) (by simp)
    rw [groupExtension_inl,
      commutatorElement_eq_inl α TauCeti.trivialMulDistribMulAction_smul] at hc
    rw [LinearMap.comp_apply, LinearMap.comp_apply, exteriorSquareToH2_ιMulti, LinearMap.id_apply,
      GroupExtension.classMap_homologicalCommutator, inl_injective α hc, ← hβ, he]
    simp [α, bimultiplicativeOfBilinMap_apply]
  exact Function.LeftInverse.injective (g := e ∘ₗ α.groupExtension.classMap ℤ hS)
    (LinearMap.congr_fun key)

/-- **Injectivity of the exterior-square comparison.** For every commutative group `A`, the map
`⋀²A → H₂(A, ℤ)`, `a ∧ b ↦ ⟨a, b⟩`, is injective. For finitely generated `A` a bilinear lift of
the wedge product (`TauCeti.exteriorPower.exists_bilinMap_sub_flip_eq_ιMulti_two`) gives a left
inverse, and every commutative group is the directed union of its finitely generated subgroups. -/
theorem exteriorSquareToH2_injective : Function.Injective (exteriorSquareToH2 A) := by
  refine exteriorSquareToH2_injective_of_directed (TauCeti.Group.directed_closure_finset A)
    (TauCeti.Group.iSup_closure_finset A) fun s ↦ ?_
  have : IsMulFG (Subgroup.closure (s : Set A)) := Subgroup.isMulFG_iff.2 ⟨s, rfl⟩
  have : Module.Finite ℤ (Additive (Subgroup.closure (s : Set A))) :=
    Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨β, hβ⟩ := TauCeti.exteriorPower.exists_bilinMap_sub_flip_eq_ιMulti_two (R := ℤ)
    (M := Additive (Subgroup.closure (s : Set A)))
  exact exteriorSquareToH2_injective_of_bilinMap β hβ

end Injective

/-! ### Surjectivity -/

section Surjective

open TauCeti.FactorSet Finsupp

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- **A symmetric `ℚ/ℤ`-valued `2`-cocycle of a commutative group is a coboundary.** Let
`F : A × A → ℚ/ℤ` satisfy the `2`-cocycle identity for the trivial action and `F(a, b) = F(b, a)`.
The central extension of `A` by `ℚ/ℤ` with the normalized factor set `F - F(1, 1)` is commutative,
and as `ℚ/ℤ` is divisible the inclusion of `ℚ/ℤ` has a retraction `r`. Then `F` is the coboundary
of `G(a) = r(σ a) + F(1, 1)`, for the canonical section `σ`. -/
private theorem exists_eq_coboundary_of_symm (F : A × A → AddCircle (1 : ℚ))
    (hcoc : ∀ g h j, F (h, j) - F (g * h, j) + F (g, h * j) - F (g, h) = 0)
    (hsymm : ∀ a b, F (a, b) = F (b, a)) :
    ∃ G : A → AddCircle (1 : ℚ), ∀ a b, F (a, b) = G b - G (a * b) + G a := by
  let α : TauCeti.FactorSet A (Multiplicative (AddCircle (1 : ℚ))) :=
    { toFun p := Multiplicative.ofAdd (F p - F (1, 1))
      isMulCocycle₂' g h j := by
        simp only [TauCeti.trivialMulDistribMulAction_smul, ← ofAdd_add]
        congr 1
        rw [← sub_eq_zero, ← neg_eq_zero, ← hcoc g h j]
        abel
      map_one_one' := by simp }
  have hcomm (x y : α.Extension) : x * y = y * x := by
    rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_eq_inl α
      TauCeti.trivialMulDistribMulAction_smul]
    simp [α, hsymm x.right y.right]
  let _ : CommGroup α.Extension := { (inferInstance : Group α.Extension) with mul_comm := hcomm }
  -- as `ℚ/ℤ` is divisible, the inclusion of the kernel has a retraction `r`
  obtain ⟨r, hr⟩ := CharacterModule.dual_surjective_of_injective
    (inl α).toAdditive.toIntLinearMap (inl_injective α)
    (AddEquiv.additiveMultiplicative (AddCircle (1 : ℚ))).toAddMonoidHom
  have hri (m : Multiplicative (AddCircle (1 : ℚ))) : r (Additive.ofMul (inl α m)) = m.toAdd :=
    DFunLike.congr_fun hr (Additive.ofMul m)
  refine ⟨fun a ↦ r (Additive.ofMul (α.canonicalSection a)) + F (1, 1), fun a b ↦ ?_⟩
  -- apply `r` to `σ a * σ b = inl (α (a, b)) * σ (a * b)`
  have h := congrArg (fun x ↦ r (Additive.ofMul x)) (α.canonicalSection_mul a b)
  simp only [ofMul_mul, map_add, hri] at h
  have hα : (α (a, b)).toAdd = F (a, b) - F (1, 1) := (rfl)
  rw [hα, ← eq_sub_iff_add_eq] at h
  beta_reduce
  rw [h]
  abel

/-- **A character of `H₂(A, ℤ)` killing all homological commutators vanishes.** Extend the
character, read on `2`-cycles, to a `ℚ/ℤ`-valued function `F` on all `2`-chains, using that `ℚ/ℤ`
is divisible. It kills boundaries, so it is a `2`-cocycle, and it is symmetric because it kills
`[a | b] - [b | a]`. So it is a coboundary, and it vanishes on `2`-cycles. -/
private theorem eq_zero_of_map_homologicalCommutator_eq_zero
    (χ : CharacterModule (H2 (Rep.trivial ℤ A ℤ)))
    (hχ : ∀ a b : A, χ (homologicalCommutator ℤ (Commute.all a b)) = 0) : χ = 0 := by
  set Z := cycles₂ (Rep.trivial ℤ A ℤ)
  -- extend `χ`, read on `2`-cycles, to all `2`-chains
  obtain ⟨f, hf⟩ := CharacterModule.dual_surjective_of_injective Z.subtype
    Subtype.val_injective (χ.comp (H2π (Rep.trivial ℤ A ℤ)).hom.toAddMonoidHom)
  have hfZ (z : Z) : f z = χ (H2π _ z) := DFunLike.congr_fun hf z
  -- the values of `f` on `[a | b]` form a symmetric `2`-cocycle, hence a coboundary
  obtain ⟨G, hG⟩ := exists_eq_coboundary_of_symm (fun p ↦ f (single p 1))
    (fun g h j ↦ by
      have hd := hfZ ⟨_, boundaries₂_le_cycles₂ _ ⟨single (g, h, j) 1, rfl⟩⟩
      rw [(H2π_eq_zero_iff _).2 ⟨single (g, h, j) 1, rfl⟩, map_zero] at hd
      simpa [d₃₂_single (G := A), Representation.isTrivial_apply] using hd)
    (fun a b ↦ by
      have hd := hfZ ⟨_, single_sub_single_mem_cycles₂ (Commute.all a b) 1⟩
      rw [H2π_eq_homologicalCommutator (Commute.all a b) _ rfl, hχ, map_sub] at hd
      exact sub_eq_zero.1 hd)
  have hfd : AddMonoidHom.toIntLinearMap (f : (A × A →₀ ℤ) →+ AddCircle (1 : ℚ)) =
      linearCombination ℤ G ∘ₗ (d₂₁ (Rep.trivial ℤ A ℤ)).hom :=
    Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring <| by
      simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, d₂₁_single (G := A),
        Representation.isTrivial_apply, map_add, map_sub, linearCombination_single, one_smul]
      exact hG p.1 p.2
  -- a coboundary vanishes on `2`-cycles
  refine DFunLike.ext _ _ fun x ↦ H2_induction_on x fun z ↦ ?_
  have h0 : (d₂₁ (Rep.trivial ℤ A ℤ)).hom z = 0 := LinearMap.mem_ker.1 z.property
  have h := LinearMap.congr_fun hfd z
  rw [LinearMap.comp_apply, h0, map_zero] at h
  rw [← hfZ]
  exact h

/-- **Surjectivity of the exterior-square comparison.** For every commutative group `A`, the
classes `⟨a, b⟩` of commuting pairs generate `H₂(A, ℤ)`: the map `⋀²A → H₂(A, ℤ)` is onto. A
character of the cokernel gives a character of `H₂(A, ℤ)` killing every `⟨a, b⟩`, and such a
character vanishes. -/
theorem exteriorSquareToH2_surjective : Function.Surjective (exteriorSquareToH2 A) := by
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  refine subsingleton_of_forall_eq 0 fun q ↦ CharacterModule.eq_zero_of_character_apply fun c ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  have h := eq_zero_of_map_homologicalCommutator_eq_zero
    (c.comp (LinearMap.range (exteriorSquareToH2 A)).mkQ.toAddMonoidHom) fun a b ↦ by
      have hmem :
          homologicalCommutator ℤ (Commute.all a b) ∈ LinearMap.range (exteriorSquareToH2 A) :=
        ⟨ιMulti ℤ 2 ![Additive.ofMul a, Additive.ofMul b], by simp⟩
      exact (congrArg c ((Submodule.Quotient.mk_eq_zero _).2 hmem)).trans (map_zero c)
  exact DFunLike.congr_fun h x

end Surjective

/-- **The Schur multiplier of a commutative group is its exterior square.** For every commutative
group `A`, finite or not, the map `⋀²A → H₂(A, ℤ)`, `a ∧ b ↦ ⟨a, b⟩`, is bijective. -/
theorem exteriorSquareToH2_bijective : Function.Bijective (exteriorSquareToH2 A) :=
  ⟨exteriorSquareToH2_injective, exteriorSquareToH2_surjective⟩

variable (A) in
/-- **The exterior square of a commutative group `A` is its Schur multiplier**: the linear
equivalence `⋀²A ≃ H₂(A, ℤ)` sending `a ∧ b` to the homological commutator `⟨a, b⟩`, the class of
the cycle `[a | b] - [b | a]`. -/
noncomputable def exteriorSquareEquivH2 : ⋀[ℤ]^2 (Additive A) ≃ₗ[ℤ] H2 (Rep.trivial ℤ A ℤ) :=
  LinearEquiv.ofBijective (exteriorSquareToH2 A) exteriorSquareToH2_bijective

/-- As a function, `TauCeti.groupHomology.exteriorSquareEquivH2` is the exterior-square
comparison. -/
@[simp]
theorem coe_exteriorSquareEquivH2 : ⇑(exteriorSquareEquivH2 A) = exteriorSquareToH2 A :=
  (rfl)

/-- The inverse of `TauCeti.groupHomology.exteriorSquareEquivH2` sends the homological commutator
`⟨a, b⟩` to `a ∧ b`. -/
@[simp]
theorem exteriorSquareEquivH2_symm_homologicalCommutator (a b : A) :
    (exteriorSquareEquivH2 A).symm (homologicalCommutator ℤ (Commute.all a b)) =
      ιMulti ℤ 2 ![Additive.ofMul a, Additive.ofMul b] :=
  (LinearEquiv.symm_apply_eq _).2 (by simp)

end TauCeti.groupHomology
