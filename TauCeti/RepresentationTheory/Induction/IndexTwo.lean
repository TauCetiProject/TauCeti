/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.Two
public import TauCeti.RepresentationTheory.Induction.LinearCharacter
public import TauCeti.RepresentationTheory.Induction.Restriction
import Mathlib.GroupTheory.IndexNormal
import TauCeti.RepresentationTheory.FDRep.Prod
import TauCeti.RepresentationTheory.FiniteIndex

/-!
# Inducing a linear character from an inverted subgroup of index two

Let `N` be a subgroup of index two in a group `G` -- so `N` is normal -- and suppose a
single element `s` outside `N` conjugates `N` by inversion, `s * x * s⁻¹ = x⁻¹`.  That hypothesis
already forces every element outside `N` to conjugate by inversion as well
(`TauCeti.conj_eq_inv_of_notMem_of_index_two`).  It is the shape of a dihedral group over its
rotations and of a dicyclic group over its cyclic subgroup, and it makes the character of the
representation induced from a linear character `ψ` of `N` completely explicit: it vanishes off `N`
(`TauCeti.character_indFDRep_eq_zero_of_notMem_of_index_two`, which needs neither the inversion
hypothesis nor linearity), and on `N` it is `ψ + ψ⁻¹`.

On `N` the division-free two-coset formula `TauCeti.character_indFDRep_eq_add_of_index_two` is the
one to use.  A linear character takes its values in the commutative group `kˣ`, and conjugating by
an element outside `N` inverts it, so the two coset terms are `ψ` and `ψ⁻¹`.

The same two cosets give the representation itself, not just its character: whenever
conjugation by some `s ∉ N` inverts a linear character `ψ` of `N` -- which is weaker than
conjugation by `s` inverting `N` itself -- evaluation at `1` and `s` identifies the restriction
to `N` of the representation induced from `ψ` with `ψ ⊞ ψ⁻¹`, over every field.

## Main statements

* `TauCeti.character_indFDRep_eq_add_of_index_two`: the division-free two-coset formula
  for an arbitrary representation induced from a subgroup of index two.
* `TauCeti.character_indFDRep_eq_zero_of_notMem_of_index_two`: **off a subgroup of index two, an
  induced character vanishes.**
* `TauCeti.character_indFDRep_ofLinearCharacter_eq_add_inv_of_mem_of_conj_eq_inv`: **on the
  subgroup, the character induced from a linear character is `ψ + ψ⁻¹`**.
* `TauCeti.nonempty_iso_resFDRep_indFDRep_ofLinearCharacter_of_index_two`: **if conjugation by an
  element outside `N` inverts `ψ`, the restriction to `N` of the representation induced from `ψ`
  is `ψ ⊞ ψ⁻¹`**.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, GTM 42 (1977), §5.3 and §7.2.
-/

public section

namespace TauCeti

universe u v

variable {k : Type u} {G : Type v} [Group G] {N : Subgroup G}

section Character

variable [Field k]

/-- For a subgroup of index two, the induced character has just two summands: those
at the identity representative and at any representative outside the subgroup.
No invertibility assumption on the subgroup order is needed. -/
theorem character_indFDRep_eq_add_of_index_two
    (hindex : N.index = 2) {s : G} (hs : s ∉ N) (A : FDRep k N) (g : G) :
    letI : N.FiniteIndex := ⟨by simp [hindex]⟩
    (indFDRep A).character g =
      Function.indTerm A.character g 1 + Function.indTerm A.character g s := by
  let : N.FiniteIndex := ⟨by simp [hindex]⟩
  classical
  let := Fintype.ofFinite (G ⧸ N)
  rw [character_indFDRep_sum_quotient]
  simp only [← Function.indTerm_apply]
  rw [sum_quotient_eq_add_of_index_two hindex hs]
  exact congrArg₂ (· + ·)
    (Function.indTerm_eq_of_mk_eq A.character (ClassFunction.mem_iff.mpr A.char_conj) g _ 1
      (Quotient.out_eq' _))
    (Function.indTerm_eq_of_mk_eq A.character (ClassFunction.mem_iff.mpr A.char_conj) g _ s
      (Quotient.out_eq' _))

/-- **Off a subgroup of index two, an induced character vanishes.**  A subgroup of index two is
normal, so this is `TauCeti.character_indFDRep_eq_zero_of_notMem` stated against the explicit
hypothesis `N.index = 2` that the formula on `N` below is stated against, rather than against a
`N.Normal` instance a user holding only that hypothesis cannot synthesize. -/
@[simp]
theorem character_indFDRep_eq_zero_of_notMem_of_index_two (hindex : N.index = 2) (A : FDRep k N)
    {g : G} (hg : g ∉ N) :
    letI : N.FiniteIndex := ⟨by simp [hindex]⟩
    (indFDRep (k := k) (G := G) A).character g = 0 := by
  let : N.FiniteIndex := ⟨by simp [hindex]⟩
  have := Subgroup.normal_of_index_eq_two hindex
  exact character_indFDRep_eq_zero_of_notMem A hg

/-- **On an inverted subgroup of index two, the character induced from a linear character `ψ` is
`ψ + ψ⁻¹`.**  Together with `TauCeti.character_indFDRep_eq_zero_of_notMem_of_index_two`, which
gives the value `0` off `N` from the same hypothesis `hindex`, this determines the induced
character on all of `G`.  This holds over any field `k`, with no assumption on the
order of `N`. -/
theorem character_indFDRep_ofLinearCharacter_eq_add_inv_of_mem_of_conj_eq_inv
    (hindex : N.index = 2) {s : G} (hs : s ∉ N) (hinv : ∀ x ∈ N, s * x * s⁻¹ = x⁻¹)
    (ψ : N →* kˣ) {g : G} (hg : g ∈ N) :
    letI : N.FiniteIndex := ⟨by simp [hindex]⟩
    (indFDRep (k := k) (G := G) (FDRep.ofLinearCharacter ψ)).character g =
      (ψ ⟨g, hg⟩ : k) + ((ψ ⟨g, hg⟩)⁻¹ : kˣ) := by
  let : N.FiniteIndex := ⟨by simp [hindex]⟩
  classical
  have hsinv : s⁻¹ ∉ N := fun h => hs (by simpa using N.inv_mem h)
  have hconj : s⁻¹ * g * s ∈ N := by
    have := Subgroup.normal_of_index_eq_two hindex
    simpa using (inferInstance : N.Normal).conj_mem g hg s⁻¹
  have hsplit : (⟨s⁻¹ * g * s, hconj⟩ : N) = (⟨g, hg⟩ : N)⁻¹ :=
    Subtype.ext (by simpa using conj_eq_inv_of_notMem_of_index_two hindex hs hinv hsinv hg)
  rw [character_indFDRep_eq_add_of_index_two hindex hs, Function.indTerm_apply,
    Function.indTerm_apply, dite_eq_left (by simpa using hg), dite_eq_left hconj,
    FDRep.char_ofLinearCharacter, FDRep.char_ofLinearCharacter, hsplit, map_inv]
  simp

end Character

section Coind

open CategoryTheory CategoryTheory.Limits

variable [CommSemiring k]

/-- An element outside a subgroup of index two lies in the coset of any other such element. -/
private theorem mul_inv_mem_of_notMem_of_index_two (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    {g : G} (hg : g ∉ N) : g * s⁻¹ ∈ N :=
  (Subgroup.mul_mem_iff_of_index_two hindex).mpr (iff_of_false hg (by simpa using hs))

-- The native quotient chart evaluates at arbitrary `q.out`. Here the representatives
-- `1` and `s` make the second constituent explicitly the inverse character.
private noncomputable def indexTwoCoindProdInvFun (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    (ψ : N →* kˣ) (x : k × k) : G → k := by
  classical
  exact fun g ↦ if hg : g ∈ N then (ψ ⟨g, hg⟩ : k) * x.1
    else (ψ ⟨g * s⁻¹, mul_inv_mem_of_notMem_of_index_two hindex hs hg⟩ : k) * x.2

private theorem indexTwoCoindProdInvFun_apply_of_mem (hindex : N.index = 2) {s : G}
    (hs : s ∉ N) (ψ : N →* kˣ) (x : k × k) {g : G} (hg : g ∈ N) :
    indexTwoCoindProdInvFun hindex hs ψ x g = (ψ ⟨g, hg⟩ : k) * x.1 := by
  classical
  simp [indexTwoCoindProdInvFun, hg]

private theorem indexTwoCoindProdInvFun_apply_of_notMem (hindex : N.index = 2) {s : G}
    (hs : s ∉ N) (ψ : N →* kˣ) (x : k × k) {g : G} (hg : g ∉ N) :
    indexTwoCoindProdInvFun hindex hs ψ x g =
      (ψ ⟨g * s⁻¹, mul_inv_mem_of_notMem_of_index_two hindex hs hg⟩ : k) * x.2 := by
  classical
  simp [indexTwoCoindProdInvFun, hg]

private noncomputable def indexTwoCoindProdInv (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    (ψ : N →* kˣ) (x : k × k) :
    Representation.coindV N.subtype (Representation.ofLinearCharacter ψ) :=
  ⟨indexTwoCoindProdInvFun hindex hs ψ x, fun n g ↦ by
    have hm : N.subtype n * g ∈ N ↔ g ∈ N := N.mul_mem_cancel_left n.property
    by_cases hg : g ∈ N
    · rw [indexTwoCoindProdInvFun_apply_of_mem hindex hs ψ x (hm.mpr hg),
        indexTwoCoindProdInvFun_apply_of_mem hindex hs ψ x hg]
      simp only [Representation.ofLinearCharacter_apply]
      have he : (⟨N.subtype n * g, hm.mpr hg⟩ : N) = n * ⟨g, hg⟩ := rfl
      rw [he, map_mul, Units.val_mul, mul_assoc]
    · have hmul : N.subtype n * g ∉ N := mt hm.mp hg
      rw [indexTwoCoindProdInvFun_apply_of_notMem hindex hs ψ x hmul,
        indexTwoCoindProdInvFun_apply_of_notMem hindex hs ψ x hg]
      simp only [Representation.ofLinearCharacter_apply]
      have he :
          (⟨N.subtype n * g * s⁻¹, mul_inv_mem_of_notMem_of_index_two hindex hs hmul⟩ : N) =
            n * ⟨g * s⁻¹, mul_inv_mem_of_notMem_of_index_two hindex hs hg⟩ :=
        Subtype.ext (mul_assoc _ _ _)
      rw [he, map_mul, Units.val_mul, mul_assoc]⟩

private theorem indexTwoCoindProdInv_val (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    (ψ : N →* kˣ) (x : k × k) :
    (indexTwoCoindProdInv hindex hs ψ x).val = indexTwoCoindProdInvFun hindex hs ψ x := (rfl)

/-- Evaluation at the representatives `1` and `s` of the two cosets. -/
private noncomputable def indexTwoCoindEquivProd (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    (ψ : N →* kˣ) :
    Representation.coindV N.subtype (Representation.ofLinearCharacter ψ) ≃ₗ[k] k × k where
  toFun f := (f 1, f s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := indexTwoCoindProdInv hindex hs ψ
  left_inv f := by
    apply Subtype.ext
    funext g
    simp only [indexTwoCoindProdInv_val]
    by_cases hg : g ∈ N
    · rw [indexTwoCoindProdInvFun_apply_of_mem hindex hs ψ _ hg]
      simpa [Representation.ofLinearCharacter_apply] using (f.property ⟨g, hg⟩ 1).symm
    · rw [indexTwoCoindProdInvFun_apply_of_notMem hindex hs ψ _ hg]
      simpa [Representation.ofLinearCharacter_apply, mul_assoc] using
        (f.property ⟨g * s⁻¹, mul_inv_mem_of_notMem_of_index_two hindex hs hg⟩ s).symm
  right_inv x := by
    simp only [indexTwoCoindProdInv_val]
    rw [indexTwoCoindProdInvFun_apply_of_mem hindex hs ψ x N.one_mem,
      indexTwoCoindProdInvFun_apply_of_notMem hindex hs ψ x hs]
    have h1 : (⟨1, N.one_mem⟩ : N) = 1 := rfl
    have hs1 : (⟨s * s⁻¹, mul_inv_mem_of_notMem_of_index_two hindex hs hs⟩ : N) = 1 :=
      Subtype.ext (mul_inv_cancel s)
    rw [h1, hs1, map_one, Units.val_one, one_mul, one_mul]

private theorem indexTwoCoindEquivProd_apply (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    (ψ : N →* kˣ) (f : Representation.coindV N.subtype (Representation.ofLinearCharacter ψ)) :
    indexTwoCoindEquivProd hindex hs ψ f = (f 1, f s) := (rfl)

/-- When conjugation by `s` inverts `ψ`, evaluation at `1` and `s` intertwines the restricted
coinduced representation with `ψ ⊕ ψ⁻¹`. -/
private theorem indexTwoCoindEquivProd_intertwines (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    {ψ : N →* kˣ} (hψ : ∀ x y : N, (y : G) = s * x * s⁻¹ → ψ y = (ψ x)⁻¹) (g : N)
    (f : Representation.coindV N.subtype (Representation.ofLinearCharacter ψ)) :
    indexTwoCoindEquivProd hindex hs ψ
        (Representation.coind N.subtype (Representation.ofLinearCharacter ψ) g f) =
      (Representation.ofLinearCharacter ψ).prod (Representation.ofLinearCharacter ψ⁻¹) g
        (indexTwoCoindEquivProd hindex hs ψ f) := by
  simp only [indexTwoCoindEquivProd_apply, Representation.prod_apply_apply]
  apply Prod.ext
  · simpa [Representation.coe_coind_apply, Representation.ofLinearCharacter_apply] using
      f.property g 1
  · -- Move the representative `s` to the right; its conjugation inverts the character.
    have hconj : s * (g : G) * s⁻¹ ∈ N :=
      (Subgroup.normal_of_index_eq_two hindex).conj_mem g g.property s
    have hmul : s * (g : G) = N.subtype ⟨s * g * s⁻¹, hconj⟩ * s := by
      simp [mul_assoc]
    simp only [Representation.coe_coind_apply, Representation.ofLinearCharacter_apply]
    rw [hmul]
    have h := f.property ⟨s * g * s⁻¹, hconj⟩ s
    rw [Representation.ofLinearCharacter_apply, hψ g _ rfl] at h
    exact h

end Coind

section Transport

open CategoryTheory CategoryTheory.Limits

variable [Field k]

private noncomputable def resIndEquivOfIndexTwo (hindex : N.index = 2) {s : G} (hs : s ∉ N)
    {ψ : N →* kˣ} (hψ : ∀ x y : N, (y : G) = s * x * s⁻¹ → ψ y = (ψ x)⁻¹) :
    letI : N.FiniteIndex := ⟨by simp [hindex]⟩
    Representation.Equiv
      (N.resFDRep (indFDRep (FDRep.of (Representation.ofLinearCharacter ψ)))).ρ
      (FDRep.ofShrink ((Representation.ofLinearCharacter ψ).prod
        (Representation.ofLinearCharacter ψ⁻¹))).ρ := by
  let : N.FiniteIndex := ⟨by simp [hindex]⟩
  classical
  let A := FDRep.of (Representation.ofLinearCharacter ψ)
  let σ := Representation.ofLinearCharacter ψ
  let τ := Representation.ofLinearCharacter ψ⁻¹
  let eA : Representation.Equiv ((forget₂ (FDRep k N) (Rep k N)).obj A).ρ σ :=
    .ofEq ((FDRep.forget₂_ρ A).trans (FDRep.of_ρ' σ))
  let e₀ := ((indFDRepForgetEquiv A).trans (eA.ind N.subtype)).res N.subtype
  let e₁ := (Representation.indCoindEquiv σ).res N.subtype
  let e₂ : Representation.Equiv ((Representation.coind N.subtype σ).comp N.subtype)
      (σ.prod τ) :=
    .mk (indexTwoCoindEquivProd hindex hs ψ)
      (fun g ↦ LinearMap.ext (indexTwoCoindEquivProd_intertwines hindex hs hψ g))
  -- Restriction of induction → coinduction → k × k → the native shrunk biproduct.
  -- Native reflexive equivalences align the carrier-preserving action equalities.
  let eX : Representation.Equiv (N.resFDRep (indFDRep A)).ρ
      ((((forget₂ (FDRep k G) (Rep k G)).obj (indFDRep A)).ρ).comp N.subtype) :=
    .ofEq ((N.resFDRep_ρ (indFDRep A)).trans
      (congrArg (fun ρ ↦ ρ.comp N.subtype) (FDRep.forget₂_ρ (indFDRep A)).symm))
  exact eX.trans ((e₀.trans (e₁.trans e₂)).trans (FDRep.ofShrinkEquiv (σ.prod τ)).symm)

/-- **If conjugation by an element outside a subgroup `N` of index two inverts a linear
character `ψ` of `N`, then restricting to `N` the representation induced from `ψ` gives
`ψ ⊞ ψ⁻¹`**, over every field.  The isomorphism evaluates at the coset representatives `1`
and `s`.  Unlike
`TauCeti.character_indFDRep_ofLinearCharacter_eq_add_inv_of_mem_of_conj_eq_inv`, only `ψ`, not
`N`, has to be inverted by conjugation. -/
theorem nonempty_iso_resFDRep_indFDRep_ofLinearCharacter_of_index_two (hindex : N.index = 2)
    {s : G} (hs : s ∉ N) {ψ : N →* kˣ}
    (hψ : ∀ x y : N, (y : G) = s * x * s⁻¹ → ψ y = (ψ x)⁻¹) :
    letI : N.FiniteIndex := ⟨by simp [hindex]⟩
    Nonempty (N.resFDRep (indFDRep (FDRep.ofLinearCharacter ψ)) ≅
      FDRep.ofLinearCharacter ψ ⊞ FDRep.ofLinearCharacter ψ⁻¹) := by
  let : N.FiniteIndex := ⟨by simp [hindex]⟩
  rw [FDRep.ofLinearCharacter_def, FDRep.ofLinearCharacter_def]
  let σ := Representation.ofLinearCharacter ψ
  let τ := Representation.ofLinearCharacter ψ⁻¹
  exact ⟨(resIndEquivOfIndexTwo hindex hs hψ).toFDRepIso ≪≫ FDRep.ofShrinkProdIso σ τ ≪≫
    biprod.mapIso (FDRep.ofShrinkEquiv σ).toFDRepIso (FDRep.ofShrinkEquiv τ).toFDRepIso⟩

end Transport

end TauCeti
