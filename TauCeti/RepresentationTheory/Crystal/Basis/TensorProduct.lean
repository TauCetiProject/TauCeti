/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.RepresentationTheory.Crystal.Basis.Crystal
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Tensor.Basic
import TauCeti.Data.Int.WithBot
import TauCeti.LinearAlgebra.LinearIndependent.TensorQuotient
import TauCeti.LinearAlgebra.TensorProduct.Submodule.IsTensorProduct
import TauCeti.RingTheory.Ideal.Operations.Bilinear
import TauCeti.RingTheory.Ideal.Operations.LinearMap

/-!
# Tensor products of crystal bases

Let `(L₁, B₁)` and `(L₂, B₂)` be crystal bases of vector spaces `V` and `W` over a field `K`, for
operators `Fᵢ`, `Eᵢ`. Let every vector in one of the given subspaces `P_μ` of `V` or `W` be a sum of
members of strings for `Fᵢ` and `Eᵢ`. On `V ⊗ W` let there be subspaces `P_μ` with
`P_μ ⊗ P_ν ⊆ P_(μ + ν)`, and operators `Fᵢ`, `Eᵢ` that satisfy Kashiwara's tensor product rule on
the products `v b ⊗ u a` of the members of two such strings, modulo `𝔪 (L₁ ⊗ L₂)`. This file shows
that then `L₁ ⊗ L₂`, with the products `b₁ ⊗ b₂`, is a crystal basis of `V ⊗ W`.

Now let `i` run over the simple roots of a Cartan datum, let the `P_μ` be independent subspaces
indexed by its weights, let `Eᵢ` map `P_μ` to `P_(μ + αᵢ)`, and let the strings have the weights of
an `sl₂`-string. Then the crystal of `(L₁ ⊗ L₂, B₁ ⊗ B₂)` is the tensor product of the two crystals.

The condition on strings concerns one simple root at a time and is a computation for quantum `sl₂`.
For modules over a quantized enveloping algebra it is verified in
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.TensorProduct`.

The tensor product is any `T` with a bilinear map `β : V → W → T` that satisfies `IsTensorProduct`.
So the results apply to module structures on `V ⊗ W` that are carried by a type synonym.

## Main definitions

* `TauCeti.SatisfiesTensorRule`: Kashiwara's rule on the products of two strings.
* `TauCeti.IsCrystalBasis.tensorStrictIso`: the isomorphism from the tensor product of the crystals
  of `(L₁, B₁)` and `(L₂, B₂)` to the crystal of `(L₁ ⊗ L₂, B₁ ⊗ B₂)`.

## Main results

* `TauCeti.IsCrystalBasis.tensor`: `(L₁ ⊗ L₂, B₁ ⊗ B₂)` is a crystal basis.
* `TauCeti.IsCrystalBasis.exists_pow_E_mem_tensor`: some power of `Eᵢ` maps a given `b₁ ⊗ b₂` into
  `𝔪 (L₁ ⊗ L₂)`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.3, Theorem 4.1.
-/

public section

open Module IsLocalRing Submodule
open scoped TensorProduct

namespace TauCeti

variable {ι X K O V W T : Type*} [Field K] [CommRing O] [IsLocalRing O] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
  [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]
  [AddCommGroup T] [Module K T] [Module O T] [IsScalarTower O K T] {β : V →ₗ[K] W →ₗ[K] T}
  {F₁ E₁ : ι → End K V} {P₁ : X → Submodule K V} {L₁ : Submodule O V} {B₁ : Set V}
  {F₂ E₂ : ι → End K W} {P₂ : X → Submodule K W} {L₂ : Submodule O W} {B₂ : Set W}

local notation "Λ" => map₂ (LinearMap.restrictScalars₁₂ O O β) L₁ L₂

variable (β L₁ L₂) in
/-- **Kashiwara's tensor product rule on products of strings.** Let `β` be a bilinear map from
`V × W` to `T`, written `x ⊗ y`. For `i : ι` let `Fᵢ`, `Eᵢ` be operators on `V`, on `W` and on `T`,
and let `C₁ i` and `C₂ i` be classes of strings in `V` and `W`. Let `v` be a string in `C₁ i` of
length `m` with `v 0 ∈ L₁`, and `u` one in `C₂ i` of length `l` with `u 0 ∈ L₂`. The condition is
that modulo `𝔪 (L₁ ⊗ L₂)`, for `b ≤ m` and `a ≤ l`,
* `Fᵢ (v b ⊗ u a)` is `Fᵢ (v b) ⊗ u a` if `a < m - b`, and `v b ⊗ Fᵢ (u a)` otherwise;
* `Eᵢ (v b ⊗ u a)` is `Eᵢ (v b) ⊗ u a` if `a ≤ m - b`, and `v b ⊗ Eᵢ (u a)` otherwise.

Here `L₁ ⊗ L₂` is the `O`-span of the `x ⊗ y` with `x ∈ L₁` and `y ∈ L₂`. -/
structure SatisfiesTensorRule (C₁ : ι → (ℕ → V) → ℕ → Prop) (C₂ : ι → (ℕ → W) → ℕ → Prop)
    (F₁ E₁ : ι → End K V) (F₂ E₂ : ι → End K W) (F E : ι → End K T) : Prop where
  F_sub_mem (i : ι) (v : ℕ → V) (m : ℕ) (u : ℕ → W) (l : ℕ) : C₁ i v m → C₂ i u l →
    v 0 ∈ L₁ → u 0 ∈ L₂ → ∀ b ≤ m, ∀ a ≤ l,
      F i (β (v b) (u a)) -
        (if a + b < m then β (F₁ i (v b)) (u a) else β (v b) (F₂ i (u a))) ∈ maximalIdeal O • Λ
  E_sub_mem (i : ι) (v : ℕ → V) (m : ℕ) (u : ℕ → W) (l : ℕ) : C₁ i v m → C₂ i u l →
    v 0 ∈ L₁ → u 0 ∈ L₂ → ∀ b ≤ m, ∀ a ≤ l,
      E i (β (v b) (u a)) -
        (if a + b ≤ m then β (E₁ i (v b)) (u a) else β (v b) (E₂ i (u a))) ∈ maximalIdeal O • Λ

namespace IsCrystalBasis

section Lattice

variable (h₁ : IsCrystalBasis F₁ E₁ P₁ L₁ B₁) (h₂ : IsCrystalBasis F₂ E₂ P₂ L₂ B₂)

include h₁ h₂ in
/-- `L₁ ⊗ L₂` is the sum of its intersections with the `P_μ`. -/
private theorem map₂_le_iSup_inf [Add X] {P : X → Submodule K T}
    (hP₁₂ : ∀ μ ν, ∀ x ∈ P₁ μ, ∀ y ∈ P₂ ν, β x y ∈ P (μ + ν)) :
    Λ ≤ ⨆ μ, Λ ⊓ (P μ).restrictScalars O := by
  refine (map₂_le_map₂ h₁.le_iSup h₂.le_iSup).trans ?_
  rw [map₂_iSup_left]
  refine iSup_le fun μ => ?_
  rw [map₂_iSup_right]
  exact iSup_le fun ν => map₂_le.2 fun x hx y hy => mem_iSup_of_mem (μ + ν)
    ⟨apply_mem_map₂ _ hx.1 hy.1, hP₁₂ μ ν x hx.2 y hy.2⟩

variable (hβ : IsTensorProduct β)
include h₁ h₂ hβ

/-- The products `b₁ ⊗ b₂` are independent modulo `𝔪`. -/
private theorem mem_maximalIdeal_of_sum_tmul_mem (c : B₁ × B₂ →₀ O)
    (hc : (c.sum fun x a => a • (β x.1 x.2)) ∈ maximalIdeal O • Λ) (x : B₁ × B₂) :
    c x ∈ maximalIdeal O := by
  have := h₁.isFractionRing
  have := h₁.free
  refine mem_of_sum_smul_tmul_mem_smul (K := K) (nonZeroDivisors O)
    (fun b => h₁.subset b.property) h₁.mem_maximalIdeal_of_sum_mem h₂.mem_maximalIdeal_of_sum_mem c
    ?_ x
  rw [← hβ.map_equiv_map₂_mk, ← map_smul''] at hc
  obtain ⟨z, hz, hzc⟩ := hc
  have h : hβ.equiv (c.sum fun x a => a • ((x.1 : V) ⊗ₜ[K] (x.2 : W))) = hβ.equiv z := by
    refine Eq.trans ?_ hzc.symm
    simp [Finsupp.sum, LinearMap.map_smul_of_tower]
  rwa [hβ.equiv.injective h]

private theorem tmul_notMem_smul (x : B₁ × B₂) :
    β x.1 x.2 ∉ maximalIdeal O • Λ := fun hx => by
  have h := h₁.mem_maximalIdeal_of_sum_tmul_mem h₂ hβ (.single x 1) (by simpa using hx) x
  simp at h

private theorem eq_of_tmul_sub_tmul_mem_smul {x y : B₁ × B₂}
    (hxy : β x.1 x.2 - β y.1 y.2 ∈ maximalIdeal O • Λ) :
    x = y := by
  classical
  by_contra hne
  have h := h₁.mem_maximalIdeal_of_sum_tmul_mem h₂ hβ (.single x 1 - .single y 1) (by
    rw [Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _]
    simpa using hxy) x
  simp [Ne.symm hne] at h

/-- The bijection `(b₁, b₂) ↦ b₁ ⊗ b₂` from `B₁ × B₂` onto the set `B₁ ⊗ B₂`. -/
private noncomputable def tmulEquiv :
    B₁ × B₂ ≃ Set.image2 (fun v w => β v w) B₁ B₂ :=
  .ofBijective (fun x => ⟨β x.1 x.2, x.1, x.1.property, x.2, x.2.property, rfl⟩) <| by
    refine ⟨fun x y hxy => h₁.eq_of_tmul_sub_tmul_mem_smul h₂ hβ ?_, ?_⟩
    · have h := congrArg Subtype.val hxy
      dsimp only at h
      simp [h]
    · rintro ⟨_, v, hv, w, hw, rfl⟩
      exact ⟨(⟨v, hv⟩, ⟨w, hw⟩), rfl⟩

private theorem coe_tmulEquiv_apply (x : B₁ × B₂) :
    (h₁.tmulEquiv h₂ hβ x : T) = β x.1 x.2 := rfl

/-- The members of the set `B₁ ⊗ B₂` are independent modulo `𝔪`. -/
private theorem mem_maximalIdeal_of_sum_image2_mem
    (c : Set.image2 (fun v w => β v w) B₁ B₂ →₀ O)
    (hc : (c.sum fun b a => a • (b : T)) ∈ maximalIdeal O • Λ)
    (b : Set.image2 (fun v w => β v w) B₁ B₂) : c b ∈ maximalIdeal O := by
  obtain ⟨x, rfl⟩ := (h₁.tmulEquiv h₂ hβ).surjective b
  have h := h₁.mem_maximalIdeal_of_sum_tmul_mem h₂ hβ (c.equivMapDomain (h₁.tmulEquiv h₂ hβ).symm)
    (by
      rw [Finsupp.equivMapDomain_eq_mapDomain,
        Finsupp.sum_mapDomain_index_inj (h₁.tmulEquiv h₂ hβ).symm.injective]
      simpa only [← h₁.coe_tmulEquiv_apply h₂ hβ, Equiv.apply_symm_apply] using hc) x
  simpa using h

/-- If `z` is congruent to the product given by `o`, or to `0` if `o` is `none`, then `z ≡ y₁ ⊗ y₂`
exactly when `o` is `(y₁, y₂)`. -/
private theorem sub_tmul_mem_iff {z : T} {o : Option (B₁ × B₂)}
    (hz : z - o.elim 0 (fun y => β y.1 y.2) ∈ maximalIdeal O • Λ) (y : B₁ × B₂) :
    z - β y.1 y.2 ∈ maximalIdeal O • Λ ↔ o = some y := by
  refine ⟨fun h => ?_, fun h => by simpa [h] using hz⟩
  have h' := sub_mem h hz
  cases o with
  | none => exact absurd (by simpa using h') (h₁.tmul_notMem_smul h₂ hβ y)
  | some x => rw [h₁.eq_of_tmul_sub_tmul_mem_smul h₂ hβ (x := x) (y := y) (by simpa using h')]

end Lattice

/-! ### The tensor product rule on `B₁ ⊗ B₂` -/

section Rule

variable {C₁ : ι → (ℕ → V) → ℕ → Prop} {C₂ : ι → (ℕ → W) → ℕ → Prop} {F E : ι → End K T}
  (h₁ : IsCrystalBasis F₁ E₁ P₁ L₁ B₁)
  (hC₁ : ∀ i v m, C₁ i v m → IsOperatorString (F₁ i) (E₁ i) v m)
  (hS₁ : ∀ i μ, ∀ x ∈ P₁ μ, IsStringSum (C₁ i) x)
  (h₂ : IsCrystalBasis F₂ E₂ P₂ L₂ B₂)
  (hC₂ : ∀ i u l, C₂ i u l → IsOperatorString (F₂ i) (E₂ i) u l)
  (hS₂ : ∀ i μ, ∀ x ∈ P₂ μ, IsStringSum (C₂ i) x)
  (hs : SatisfiesTensorRule β L₁ L₂ C₁ C₂ F₁ E₁ F₂ E₂ F E)

/-- Let `G` act on `v ⊗ u` through `G₁` or `G₂`, and let `x₁ ≡ v` and `x₂ ≡ u`. Then `G` acts on
`x₁ ⊗ x₂` in the same way. -/
private theorem apply_tmul_sub_ite_mem {G : End K T} {G₁ : End K V} {G₂ : End K W} {p : Prop}
    [Decidable p] {x₁ v : V} {x₂ u : W} (hG : ∀ z ∈ Λ, G z ∈ Λ) (hG₁ : ∀ z ∈ L₁, G₁ z ∈ L₁)
    (hG₂ : ∀ z ∈ L₂, G₂ z ∈ L₂) (hx₁ : x₁ ∈ L₁) (hx₂ : x₂ ∈ L₂)
    (hv : x₁ - v ∈ maximalIdeal O • L₁) (hu : x₂ - u ∈ maximalIdeal O • L₂)
    (hr : G (β v u) - (if p then β (G₁ v) u else β v (G₂ u)) ∈ maximalIdeal O • Λ) :
    G (β x₁ x₂) - (if p then β (G₁ x₁) x₂ else β x₁ (G₂ x₂)) ∈ maximalIdeal O • Λ := by
  have hvL : v ∈ L₁ := (sub_mem_iff_right _ hx₁).1 (smul_le_right hv)
  have hcongr {x x' : V} {y y' : W} (hx : x - x' ∈ maximalIdeal O • L₁)
      (hy : y - y' ∈ maximalIdeal O • L₂) (hx' : x' ∈ L₁) (hyL : y ∈ L₂) :
      β x y - β x' y' ∈ maximalIdeal O • Λ :=
    apply_sub_apply_mem_smul_map₂ (LinearMap.restrictScalars₁₂ O O β) hx hy hx' hyL
  have h := add_mem (map_mem_smul hG (hcongr hv hu hvL hx₂)) hr
  rw [map_sub, sub_add_sub_cancel] at h
  split_ifs at h ⊢
  · have h' := sub_mem h (hcongr (map_sub G₁ _ _ ▸ map_mem_smul hG₁ hv) hu (hG₁ _ hvL) hx₂)
    rwa [sub_sub_sub_cancel_right] at h'
  · have h' := sub_mem h (hcongr hv (map_sub G₂ _ _ ▸ map_mem_smul hG₂ hu) hvL (hG₂ _ hx₂))
    rwa [sub_sub_sub_cancel_right] at h'

/-- If each of `G₁ x₁` and `G₂ x₂` is congruent to `0` or to a member of `B₁` or `B₂`, and `G` acts
on `x₁ ⊗ x₂` through `G₁` or `G₂`, then `G (x₁ ⊗ x₂)` is congruent to `0` or to some `b₁ ⊗ b₂`. -/
private theorem mem_or_exists_of_ite {G : End K T} {G₁ : End K V} {G₂ : End K W} {p : Prop}
    [Decidable p] {x₁ : V} {x₂ : W} (hB₁ : B₁ ⊆ L₁) (hB₂ : B₂ ⊆ L₂) (hx₁ : x₁ ∈ B₁) (hx₂ : x₂ ∈ B₂)
    (h : G (β x₁ x₂) - (if p then β (G₁ x₁) x₂ else β x₁ (G₂ x₂)) ∈ maximalIdeal O • Λ)
    (hG₁ : G₁ x₁ ∈ maximalIdeal O • L₁ ∨ ∃ b ∈ B₁, G₁ x₁ - b ∈ maximalIdeal O • L₁)
    (hG₂ : G₂ x₂ ∈ maximalIdeal O • L₂ ∨ ∃ b ∈ B₂, G₂ x₂ - b ∈ maximalIdeal O • L₂) :
    G (β x₁ x₂) ∈ maximalIdeal O • Λ ∨ ∃ b ∈ Set.image2 (fun v w => β v w) B₁ B₂,
      G (β x₁ x₂) - b ∈ maximalIdeal O • Λ := by
  have hl {x : V} (hx : x ∈ maximalIdeal O • L₁) : β x x₂ ∈ maximalIdeal O • Λ :=
    apply_mem_smul_map₂_left (LinearMap.restrictScalars₁₂ O O β) hx (hB₂ hx₂)
  have hr {y : W} (hy : y ∈ maximalIdeal O • L₂) : β x₁ y ∈ maximalIdeal O • Λ :=
    apply_mem_smul_map₂_right (LinearMap.restrictScalars₁₂ O O β) (hB₁ hx₁) hy
  split_ifs at h
  · refine hG₁.imp (fun h0 => (sub_mem_iff_left _ (hl h0)).1 h) fun ⟨b, hb, hc⟩ =>
      ⟨_, ⟨b, hb, x₂, hx₂, rfl⟩, ?_⟩
    simpa using add_mem h (hl hc)
  · refine hG₂.imp (fun h0 => (sub_mem_iff_left _ (hr h0)).1 h) fun ⟨b, hb, hc⟩ =>
      ⟨_, ⟨x₁, hx₁, b, hb, rfl⟩, ?_⟩
    simpa using add_mem h (hr hc)

include h₁ hC₁ hS₁ h₂ hC₂ hS₂ in
/-- An operator on `T` that satisfies one of the two rules on products of strings preserves
`L₁ ⊗ L₂`. -/
private theorem apply_mem_of_string_rule {i : ι} {G : End K T} {G₁ : End K V}
    {G₂ : End K W} {p : ℕ → ℕ → ℕ → Prop} [∀ a b m, Decidable (p a b m)]
    (hG₁ : ∀ x ∈ L₁, G₁ x ∈ L₁) (hG₂ : ∀ x ∈ L₂, G₂ x ∈ L₂)
    (hG : ∀ v m u l, C₁ i v m → C₂ i u l → v 0 ∈ L₁ → u 0 ∈ L₂ → ∀ b ≤ m, ∀ a ≤ l,
      G (β (v b) (u a)) - (if p a b m then β (G₁ (v b)) (u a) else β (v b) (G₂ (u a))) ∈
        maximalIdeal O • Λ) :
    ∀ x ∈ Λ, G x ∈ Λ := fun x hx => by
  have hle := map₂_le_map₂ (f := LinearMap.restrictScalars₁₂ O O β)
    (h₁.le_span_string (hC₁ i) fun μ x _ hx => hS₁ i μ x hx)
    (h₂.le_span_string (hC₂ i) fun μ x _ hx => hS₂ i μ x hx)
  rw [map₂_span_span] at hle
  refine (image_span_subset (G.restrictScalars O) _ _).2 ?_ (Set.mem_image_of_mem _ (hle hx))
  rintro _ ⟨_, ⟨v, m, b, hv, hv₀, hb, rfl⟩, _, ⟨u, l, a, hu, hu₀, ha, rfl⟩, rfl⟩
  have hvb := h₁.string_mem (hC₁ i v m hv) hv₀ b
  have hua := h₂.string_mem (hC₂ i u l hu) hu₀ a
  refine (sub_mem_iff_left _ ?_).1 (smul_le_right (hG v m u l hv hu hv₀ hu₀ b hb a ha))
  split_ifs
  · exact apply_mem_map₂ (LinearMap.restrictScalars₁₂ O O β) (hG₁ _ hvb) hua
  · exact apply_mem_map₂ (LinearMap.restrictScalars₁₂ O O β) hvb (hG₂ _ hua)

include h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs in
private theorem F_tensor_mem (i : ι) : ∀ x ∈ Λ, F i x ∈ Λ :=
  apply_mem_of_string_rule h₁ hC₁ hS₁ h₂ hC₂ hS₂ (p := fun a b m => a + b < m) (h₁.F_mem i)
    (h₂.F_mem i) (hs.F_sub_mem i)

include h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs in
private theorem E_tensor_mem (i : ι) : ∀ x ∈ Λ, E i x ∈ Λ :=
  apply_mem_of_string_rule h₁ hC₁ hS₁ h₂ hC₂ hS₂ (p := fun a b m => a + b ≤ m) (h₁.E_mem i)
    (h₂.E_mem i) (hs.E_sub_mem i)

include h₁ hC₁ hS₁ in
/-- A member of `B₁` lies on a string in `C₁ i` modulo `𝔪`. -/
private theorem exists_string_of_mem (i : ι) {x : V} (hx : x ∈ B₁) : ∃ (v : ℕ → V) (m b : ℕ),
    C₁ i v m ∧ b ≤ m ∧ v 0 ∈ L₁ ∧ v 0 ∉ maximalIdeal O • L₁ ∧ x - v b ∈ maximalIdeal O • L₁ :=
  h₁.exists_string (hC₁ i) (fun b hb => hS₁ i _ b (h₁.exists_mem b hb).choose_spec) hx

include h₁ hC₁ hS₁ h₂ hC₂ hS₂ in
/-- A product `b₁ ⊗ b₂` is congruent to a product `v b ⊗ u a` of members of two strings. -/
private theorem exists_string_tmul (i : ι) {z : T}
    (hz : z ∈ Set.image2 (fun v w => β v w) B₁ B₂) : ∃ v m b u l a, C₁ i v m ∧ C₂ i u l ∧
      v 0 ∈ L₁ ∧ u 0 ∈ L₂ ∧ b ≤ m ∧ a ≤ l ∧ z - β (v b) (u a) ∈ maximalIdeal O • Λ := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  obtain ⟨v, m, b, hv, hb, hv₀, -, hbv⟩ := h₁.exists_string_of_mem hC₁ hS₁ i hx
  obtain ⟨u, l, a, hu, ha, hu₀, -, hau⟩ := h₂.exists_string_of_mem hC₂ hS₂ i hy
  exact ⟨v, m, b, u, l, a, hv, hu, hv₀, hu₀, hb, ha, apply_sub_apply_mem_smul_map₂
    (LinearMap.restrictScalars₁₂ O O β) hbv hau (h₁.string_mem (hC₁ i v m hv) hv₀ b) (h₂.subset hy)⟩

include h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs in
/-- The rule for `Fᵢ` on the products `x₁ ⊗ x₂` of members of `B₁` and `B₂`. -/
private theorem exists_F_tmul_sub_ite_mem (i : ι) {x₁ : V} {x₂ : W} (hx₁ : x₁ ∈ B₁)
    (hx₂ : x₂ ∈ B₂) : ∃ a b m : ℕ, F i (β x₁ x₂) -
      (if a + b < m then β (F₁ i x₁) x₂ else β x₁ (F₂ i x₂)) ∈ maximalIdeal O • Λ := by
  obtain ⟨v, m, b, hv, hb, hv₀, -, hbv⟩ := h₁.exists_string_of_mem hC₁ hS₁ i hx₁
  obtain ⟨u, l, a, hu, ha, hu₀, -, hau⟩ := h₂.exists_string_of_mem hC₂ hS₂ i hx₂
  exact ⟨a, b, m, apply_tmul_sub_ite_mem (F_tensor_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs i) (h₁.F_mem i)
    (h₂.F_mem i) (h₁.subset hx₁) (h₂.subset hx₂) hbv hau (hs.F_sub_mem i v m u l hv hu hv₀ hu₀ b hb
      a ha)⟩

include h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs in
/-- The rule for `Eᵢ` on the products `x₁ ⊗ x₂` of members of `B₁` and `B₂`. Here `a` and `b` are
the largest exponents with `Eᵢᵃ x₂ ∉ 𝔪 L₂` and `Eᵢᵇ x₁ ∉ 𝔪 L₁`, and `m - b` is the one for `Fᵢ` and
`x₁`. -/
private theorem exists_E_tmul_sub_ite_mem (i : ι) {x₁ : V} {x₂ : W} (hx₁ : x₁ ∈ B₁)
    (hx₂ : x₂ ∈ B₂) : ∃ a b m : ℕ, b ≤ m ∧
      (∀ j, (F₁ i ^ j) x₁ ∈ maximalIdeal O • L₁ ↔ m - b < j) ∧
      (∀ j, (E₂ i ^ j) x₂ ∈ maximalIdeal O • L₂ ↔ a < j) ∧
      E i (β x₁ x₂) - (if a + b ≤ m then β (E₁ i x₁) x₂ else β x₁ (E₂ i x₂)) ∈
        maximalIdeal O • Λ := by
  obtain ⟨v, m, b, hv, hb, hv₀, hv₁, hbv⟩ := h₁.exists_string_of_mem hC₁ hS₁ i hx₁
  obtain ⟨u, l, a, hu, ha, hu₀, hu₁, hau⟩ := h₂.exists_string_of_mem hC₂ hS₂ i hx₂
  refine ⟨a, b, m, hb, fun j => ?_, h₂.pow_E_mem_iff_of_string (hC₂ i u l hu) hu₁ ha hau,
    apply_tmul_sub_ite_mem (E_tensor_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs i) (h₁.E_mem i) (h₂.E_mem i)
      (h₁.subset hx₁) (h₂.subset hx₂) hbv hau (hs.E_sub_mem i v m u l hv hu hv₀ hu₀ b hb a ha)⟩
  rw [h₁.pow_F_mem_iff_of_string (hC₁ i v m hv) hv₁ hbv]
  omega

/-! ### Passing from `Fᵢ` to `Eᵢ` and back -/

omit [IsLocalRing O] [Algebra O K] [IsScalarTower O K T] in
/-- Let `G x ≡ y`, `x ≡ w`, `G w ≡ p` and `H p ≡ w` modulo a submodule preserved by `G` and `H`.
Then `H y ≡ x`. -/
private theorem apply_sub_mem_of_apply_sub_mem {S : Submodule O T} {G H : End K T} {x y w p : T}
    (hG : ∀ z ∈ S, G z ∈ S) (hH : ∀ z ∈ S, H z ∈ S) (hxw : x - w ∈ S) (hw : G w - p ∈ S)
    (hp : H p - w ∈ S) (h : G x - y ∈ S) : H y - x ∈ S := by
  have hyp : y - p ∈ S := by
    have h' := sub_mem (add_mem (hG _ hxw) hw) h
    rwa [map_sub, sub_add_sub_cancel, sub_sub_sub_cancel_left] at h'
  have h' := sub_mem (add_mem (hH _ hyp) hp) hxw
  rwa [map_sub, sub_add_sub_cancel, sub_sub_sub_cancel_right] at h'

include h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs in
private theorem E_sub_mem_of_F_sub_mem (i : ι) {x y : T}
    (hx : x ∈ Set.image2 (fun v w => β v w) B₁ B₂) (hy : y ∉ maximalIdeal O • Λ)
    (h : F i x - y ∈ maximalIdeal O • Λ) : E i y - x ∈ maximalIdeal O • Λ := by
  have hF := F_tensor_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs i
  have hE := E_tensor_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs i
  obtain ⟨v, m, b, u, l, a, hv, hu, hv₀, hu₀, hb, ha, hxw⟩ :=
    exists_string_tmul h₁ hC₁ hS₁ h₂ hC₂ hS₂ i hx
  have hw := hs.F_sub_mem i v m u l hv hu hv₀ hu₀ b hb a ha
  rw [(hC₁ i v m hv).left_apply_eq, (hC₂ i u l hu).left_apply_eq] at hw
  refine apply_sub_mem_of_apply_sub_mem (fun _ => map_mem_smul hF) (fun _ => map_mem_smul hE) hxw hw
    ?_ h
  split_ifs at hw ⊢ with hab
  · have hp := hs.E_sub_mem i v m u l hv hu hv₀ hu₀ (b + 1) (by omega) a ha
    rwa [ite_eq_left (by omega), (hC₁ i v m hv).right_apply_succ b (by omega)] at hp
  · rcases ha.lt_or_eq with ha | rfl
    · have hp := hs.E_sub_mem i v m u l hv hu hv₀ hu₀ b hb (a + 1) ha
      rwa [ite_eq_right (by omega), (hC₂ i u l hu).right_apply_succ a ha] at hp
    · -- `u a` is the last vector of its string, so `Fᵢ x ≡ 0`.
      rw [(hC₂ i u a hu).eq_zero _ a.lt_succ_self, map_zero, sub_zero] at hw
      have hx' := add_mem (map_sub (F i) x _ ▸ map_mem_smul hF hxw) hw
      rw [sub_add_cancel] at hx'
      exact absurd ((sub_mem_iff_right _ hx').1 h) hy

include h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs in
private theorem F_sub_mem_of_E_sub_mem (i : ι) {x y : T}
    (hx : x ∈ Set.image2 (fun v w => β v w) B₁ B₂) (hy : y ∉ maximalIdeal O • Λ)
    (h : E i x - y ∈ maximalIdeal O • Λ) : F i y - x ∈ maximalIdeal O • Λ := by
  have hF := F_tensor_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs i
  have hE := E_tensor_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs i
  obtain ⟨v, m, b, u, l, a, hv, hu, hv₀, hu₀, hb, ha, hxw⟩ :=
    exists_string_tmul h₁ hC₁ hS₁ h₂ hC₂ hS₂ i hx
  have hw := hs.E_sub_mem i v m u l hv hu hv₀ hu₀ b hb a ha
  refine apply_sub_mem_of_apply_sub_mem (fun _ => map_mem_smul hE) (fun _ => map_mem_smul hF) hxw hw
    ?_ h
  split_ifs at hw ⊢ with hab
  · rcases b with _ | b
    · -- `v 0` is the first vector of its string, so `Eᵢ x ≡ 0`.
      rw [(hC₁ i v m hv).right_apply_zero, map_zero, LinearMap.zero_apply, sub_zero] at hw
      have hx' := add_mem (map_sub (E i) x _ ▸ map_mem_smul hE hxw) hw
      rw [sub_add_cancel] at hx'
      exact absurd ((sub_mem_iff_right _ hx').1 h) hy
    · rw [(hC₁ i v m hv).right_apply_succ b hb]
      have hp := hs.F_sub_mem i v m u l hv hu hv₀ hu₀ b (by omega) a ha
      rwa [ite_eq_left (by omega), (hC₁ i v m hv).left_apply_eq] at hp
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [(hC₂ i u l hu).right_apply_succ a ha]
    have hp := hs.F_sub_mem i v m u l hv hu hv₀ hu₀ b hb a (by omega)
    rwa [ite_eq_right (by omega), (hC₂ i u l hu).left_apply_eq] at hp

/-! ### The crystal basis of the tensor product -/

include h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs in
/-- **The tensor product of two crystal bases.** Let `(L₁, B₁)` and `(L₂, B₂)` be crystal bases of
`V` and `W`, such that every member of a `P_μ` is a sum of members of strings in the classes `C₁ i`
and `C₂ i`. Let `T = V ⊗ W` have operators that satisfy Kashiwara's rule on the products of such
strings, and subspaces `P_μ` with `P_μ ⊗ P_ν ⊆ P_(μ+ν)`. Then `L₁ ⊗ L₂` with the set of all
`b₁ ⊗ b₂` is a crystal basis of `T`. -/
protected theorem tensor (hβ : IsTensorProduct β) [Add X] {P : X → Submodule K T}
    (hP₁₂ : ∀ μ ν, ∀ x ∈ P₁ μ, ∀ y ∈ P₂ ν, β x y ∈ P (μ + ν)) :
    IsCrystalBasis F E P Λ (Set.image2 (fun v w => β v w) B₁ B₂) := by
  have hmem {z : T} (hz : z ∈ Set.image2 (fun v w => β v w) B₁ B₂) : z ∉ maximalIdeal O • Λ := by
    obtain ⟨v, hv, w, hw, rfl⟩ := hz
    exact h₁.tmul_notMem_smul h₂ hβ (⟨v, hv⟩, ⟨w, hw⟩)
  exact {
    isFractionRing := h₁.isFractionRing
    free := by
      have := h₁.isFractionRing
      have := h₁.isDomain
      have := h₁.free
      have := h₂.free
      exact hβ.free_map₂_of_isLocalization (nonZeroDivisors O) L₁ L₂
    span_eq_top := hβ.span_map₂_eq_top h₁.span_eq_top h₂.span_eq_top
    le_iSup := h₁.map₂_le_iSup_inf h₂ hP₁₂
    F_mem := F_tensor_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs
    E_mem := E_tensor_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs
    subset := by
      rintro _ ⟨v, hv, w, hw, rfl⟩
      exact apply_mem_map₂ (LinearMap.restrictScalars₁₂ O O β) (h₁.subset hv) (h₂.subset hw)
    exists_mem := by
      rintro _ ⟨v, hv, w, hw, rfl⟩
      obtain ⟨μ, hμ⟩ := h₁.exists_mem v hv
      obtain ⟨ν, hν⟩ := h₂.exists_mem w hw
      exact ⟨μ + ν, hP₁₂ μ ν v hμ w hν⟩
    le_span_sup := map₂_le_span_image2_sup_smul _ h₁.le_span_sup h₂.le_span_sup
    mem_maximalIdeal_of_sum_mem := h₁.mem_maximalIdeal_of_sum_image2_mem h₂ hβ
    F_mem_or_exists := by
      rintro i _ ⟨v, hv, w, hw, rfl⟩
      obtain ⟨a, b, m, h⟩ := exists_F_tmul_sub_ite_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs i hv hw
      exact mem_or_exists_of_ite h₁.subset h₂.subset hv hw h (h₁.F_mem_or_exists i v hv)
        (h₂.F_mem_or_exists i w hw)
    E_mem_or_exists := by
      rintro i _ ⟨v, hv, w, hw, rfl⟩
      obtain ⟨a, b, m, -, -, -, h⟩ := exists_E_tmul_sub_ite_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs i hv hw
      exact mem_or_exists_of_ite h₁.subset h₂.subset hv hw h (h₁.E_mem_or_exists i v hv)
        (h₂.E_mem_or_exists i w hw)
    F_sub_mem_iff := fun i x hx y hy =>
      ⟨E_sub_mem_of_F_sub_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs i hx (hmem hy),
        F_sub_mem_of_E_sub_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs i hy (hmem hx)⟩ }

include h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs in
/-- In the situation of `IsCrystalBasis.tensor`, the operators `Eᵢ` on `T` are nilpotent on the
products `b₁ ⊗ b₂` modulo `𝔪 (L₁ ⊗ L₂)`. -/
theorem exists_pow_E_mem_tensor (i : ι) (z : T)
    (hz : z ∈ Set.image2 (fun v w => β v w) B₁ B₂) :
    ∃ n : ℕ, (E i ^ n) z ∈ maximalIdeal O • Λ := by
  have hpow (n : ℕ) {x y : T} (hxy : x - y ∈ maximalIdeal O • Λ) :
      (E i ^ n) x ∈ maximalIdeal O • Λ ↔ (E i ^ n) y ∈ maximalIdeal O • Λ :=
    pow_apply_mem_iff_of_sub_mem
      (fun _ => map_mem_smul (E_tensor_mem h₁ hC₁ hS₁ h₂ hC₂ hS₂ hs i)) hxy n
  obtain ⟨v, m, b, u, l, a, hv, hu, hv₀, hu₀, hb, ha, hzw⟩ :=
    exists_string_tmul h₁ hC₁ hS₁ h₂ hC₂ hS₂ i hz
  -- `Eᵢ` lowers `a + b` by one, or maps `v b ⊗ u a` into `𝔪 (L₁ ⊗ L₂)`.
  have key (n : ℕ) : ∀ b ≤ m, ∀ a ≤ l, a + b < n →
      (E i ^ n) (β (v b) (u a)) ∈ maximalIdeal O • Λ := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro b hb a ha hn
      rw [pow_succ, mul_apply_eq_comp]
      refine (hpow n (hs.E_sub_mem i v m u l hv hu hv₀ hu₀ b hb a ha)).2 ?_
      split_ifs with hab
      · rcases b with _ | b
        · simp [(hC₁ i v m hv).right_apply_zero]
        · rw [(hC₁ i v m hv).right_apply_succ b hb]
          exact ih b (by omega) a ha (by omega)
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        rw [(hC₂ i u l hu).right_apply_succ a ha]
        exact ih b hb a (by omega) (by omega)
  exact ⟨a + b + 1, (hpow _ hzw).2 (key _ b hb a ha (Nat.lt_succ_self _))⟩

end Rule

/-! ### The crystal of the tensor product -/

section Crystal

variable [AddCommGroup X] {Y : Type*} [AddCommGroup Y] {D : CartanDatum ι X Y}
  {F E : ι → End K T} {P : X → Submodule K T}
  (h₁ : IsCrystalBasis F₁ E₁ P₁ L₁ B₁) (hP₁ : iSupIndep P₁)
  (hE₁ : ∀ i μ, ∀ x ∈ P₁ μ, E₁ i x ∈ P₁ (μ + D.root i))
  {C₁ : ι → (ℕ → V) → ℕ → Prop} (hC₁ : ∀ i v m, C₁ i v m → IsWeightString D F₁ E₁ P₁ i v m)
  (hS₁ : ∀ i μ, ∀ x ∈ P₁ μ, IsStringSum (C₁ i) x)
  (h₂ : IsCrystalBasis F₂ E₂ P₂ L₂ B₂) (hP₂ : iSupIndep P₂)
  (hE₂ : ∀ i μ, ∀ x ∈ P₂ μ, E₂ i x ∈ P₂ (μ + D.root i))
  {C₂ : ι → (ℕ → W) → ℕ → Prop} (hC₂ : ∀ i u l, C₂ i u l → IsWeightString D F₂ E₂ P₂ i u l)
  (hS₂ : ∀ i μ, ∀ x ∈ P₂ μ, IsStringSum (C₂ i) x)
  (hs : SatisfiesTensorRule β L₁ L₂ C₁ C₂ F₁ E₁ F₂ E₂ F E) (hβ : IsTensorProduct β)
  (hP : iSupIndep P) (hE : ∀ i μ, ∀ x ∈ P μ, E i x ∈ P (μ + D.root i))
  (hP₁₂ : ∀ μ ν, ∀ x ∈ P₁ μ, ∀ y ∈ P₂ ν, β x y ∈ P (μ + ν))

include h₁ hC₁ hS₁ in
private theorem isStringSum_isWeightString (i : ι) (b : V) (hb : b ∈ B₁) :
    IsStringSum (IsWeightString D F₁ E₁ P₁ i) b :=
  (hS₁ i _ b (h₁.exists_mem b hb).choose_spec).mono (hC₁ i)

local notation "c₁" => crystal h₁ hP₁ hE₁ fun i b hb => IsStringSum.exists_pow_E_mem
  (IsStringSum.mono (hC₁ i) (hS₁ i _ b (Exists.choose_spec (exists_mem h₁ b hb)))) _
local notation "c₂" => crystal h₂ hP₂ hE₂ fun i b hb => IsStringSum.exists_pow_E_mem
  (IsStringSum.mono (hC₂ i) (hS₂ i _ b (Exists.choose_spec (exists_mem h₂ b hb)))) _

include hs in
/-- `Eᵢ (b₁ ⊗ b₂) ≡ eᵢ (b₁, b₂)`, where `eᵢ` is the operator of the tensor product of the two
crystals, read as `0` if it is not defined. -/
private theorem E_tmul_sub_elim_mem (i : ι) (x : B₁ × B₂) :
    E i (β x.1 x.2) - (((c₁).tensor (c₂)).e i x).elim 0
      (fun y => β y.1 y.2) ∈ maximalIdeal O • Λ := by
  obtain ⟨a, b, m, hb, hφ, hε, h⟩ := exists_E_tmul_sub_ite_mem h₁
    (fun i v m hv => (hC₁ i v m hv).isOperatorString) hS₁ h₂
    (fun i u l hu => (hC₂ i u l hu).isOperatorString) hS₂ hs i x.1.property x.2.property
  have hφ' : (c₁).φ i x.1 = (m - b : ℕ) := WithBot.eq_natCast_of_forall_lt_natCast_iff fun j => by
    rw [h₁.crystal_φ_lt_iff hP₁ hE₁ (isStringSum_isWeightString h₁ hC₁ hS₁), hφ]
  have hε' : (c₂).ε i x.2 = a := WithBot.eq_natCast_of_forall_lt_natCast_iff fun j => by
    rw [h₂.crystal_ε_lt_iff, hε]
  have hle : (c₂).ε i x.2 ≤ (c₁).φ i x.1 ↔ a + b ≤ m := by
    rw [hφ', hε']
    norm_cast
    omega
  rw [KashiwaraCrystal.tensor_e]
  simp only [hle]
  split_ifs at h ⊢
  · have hl {v : V} (hv : E₁ i x.1 - v ∈ maximalIdeal O • L₁) := add_mem h
      (apply_mem_smul_map₂_left (LinearMap.restrictScalars₁₂ O O β) hv (h₂.subset x.2.property))
    cases he : (c₁).e i x.1 with
    | none => simpa using hl (v := 0) (by simpa using (h₁.crystal_e_eq_none_iff hP₁ hE₁ _).1 he)
    | some y => simpa using hl ((h₁.crystal_e_eq_some_iff hP₁ hE₁ _).1 he)
  · have hr {w : W} (hw : E₂ i x.2 - w ∈ maximalIdeal O • L₂) := add_mem h
      (apply_mem_smul_map₂_right (LinearMap.restrictScalars₁₂ O O β) (h₁.subset x.1.property) hw)
    cases he : (c₂).e i x.2 with
    | none => simpa using hr (w := 0) (by simpa using (h₂.crystal_e_eq_none_iff hP₂ hE₂ _).1 he)
    | some y => simpa using hr ((h₂.crystal_e_eq_some_iff hP₂ hE₂ _).1 he)

/-- **The crystal of the tensor product is the tensor product of the crystals.** In the situation of
`IsCrystalBasis.tensor`, let the index set of the operators be the simple roots of a Cartan datum,
let the strings have the weights of `sl₂`-strings, let the subspaces `P_μ` of `V`, of `W` and of `T`
be independent, and let `Eᵢ` map each `P_μ` to `P_(μ + αᵢ)`. Then `(b₁, b₂) ↦ b₁ ⊗ b₂` is a strict
isomorphism. So the operators `Fᵢ` and `Eᵢ` act on `B₁ ⊗ B₂` modulo `𝔪 (L₁ ⊗ L₂)` by Kashiwara's
rule (`KashiwaraCrystal.tensor_f`, `KashiwaraCrystal.tensor_e`). -/
noncomputable def tensorStrictIso :
    KashiwaraCrystal.StrictIso ((c₁).tensor (c₂))
      ((h₁.tensor (fun i v m hv => (hC₁ i v m hv).isOperatorString) hS₁ h₂
        (fun i u l hu => (hC₂ i u l hu).isOperatorString) hS₂ hs hβ hP₁₂).crystal hP hE
        (exists_pow_E_mem_tensor h₁ (fun i v m hv => (hC₁ i v m hv).isOperatorString) hS₁ h₂
          (fun i u l hu => (hC₂ i u l hu).isOperatorString) hS₂ hs)) :=
  KashiwaraCrystal.IsUpperSeminormal.strictIso
    ((h₁.isSeminormal_crystal hP₁ hE₁ (isStringSum_isWeightString h₁ hC₁ hS₁)).tensor
      (h₂.isSeminormal_crystal hP₂ hE₂ (isStringSum_isWeightString h₂ hC₂ hS₂))).isUpperSeminormal
    (isUpperSeminormal_crystal _ hP hE _)
    (h₁.tmulEquiv h₂ hβ)
    (fun x => by
      rw [KashiwaraCrystal.tensor_wt]
      exact crystal_wt_eq _ hP hE _ (hP₁₂ _ _ _ (h₁.mem_crystal_wt hP₁ hE₁ _ x.1) _
        (h₂.mem_crystal_wt hP₂ hE₂ _ x.2)))
    fun i x => Option.ext fun y => by
      obtain ⟨y, rfl⟩ := (h₁.tmulEquiv h₂ hβ).surjective y
      have hx := E_tmul_sub_elim_mem h₁ hP₁ hE₁ hC₁ hS₁ h₂ hP₂ hE₂ hC₂ hS₂ hs i x
      rw [crystal_e_eq_some_iff, coe_tmulEquiv_apply, coe_tmulEquiv_apply,
        sub_tmul_mem_iff h₁ h₂ hβ hx]
      simp

/-- The isomorphism `tensorStrictIso` maps `(b₁, b₂)` to `b₁ ⊗ b₂`. -/
@[simp]
theorem coe_tensorStrictIso_apply (x : B₁ × B₂) :
    (tensorStrictIso h₁ hP₁ hE₁ hC₁ hS₁ h₂ hP₂ hE₂ hC₂ hS₂ hs hβ hP hE hP₁₂ x : T) =
      β x.1 x.2 := by
  rw [tensorStrictIso, KashiwaraCrystal.IsUpperSeminormal.strictIso_apply,
    coe_tmulEquiv_apply]

end Crystal

end IsCrystalBasis

end TauCeti
