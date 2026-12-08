/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.Basic
public import TauCeti.RepresentationTheory.Induction.LiesOver
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Induction.IndexTwo
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.FDRep.Prod

/-!
# Restricting an induced alternating-group character

An odd permutation inverts every linear character of the alternating group. Consequently
the representation induced from a linear character `χ` has character `χ + χ⁻¹` on the
alternating group and vanishes on odd permutations. The character calculation uses the two
cosets directly, so it holds over every field, including fields of positive characteristic.

Evaluation at the two cosets gives an isomorphism from the restriction to `χ ⊕ χ⁻¹`
over every field. In characteristic zero, inducing either character gives the same
representation. For a nontrivial linear character of `A₄`, this identifies the two constituents
of the restriction
of the two-dimensional irreducible of `S₄`. Over an algebraically closed field of
characteristic zero, Frobenius reciprocity then shows that this is the unique irreducible
of `S₄` lying over either constituent.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 6.
* J.-P. Serre, *Linear Representations of Finite Groups*, §7.2.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace MonoidHom

open TauCeti

universe u v

variable {k : Type u} {α : Type v} [DecidableEq α] [Fintype α]

private theorem swap_notMem_alternatingGroup (i j : α) (hij : i ≠ j) :
    Equiv.swap i j ∉ alternatingGroup α := by
  simp [Equiv.Perm.mem_alternatingGroup, hij]

private theorem mul_swap_mem_alternatingGroup_of_notMem
    (i j : α) (hij : i ≠ j) (g : Equiv.Perm α) (hg : g ∉ alternatingGroup α) :
    g * Equiv.swap i j ∈ alternatingGroup α := by
  let : Nontrivial α := ⟨⟨i, j, hij⟩⟩
  exact (Subgroup.mul_mem_iff_of_index_two alternatingGroup.index_eq_two).mpr
    (iff_of_false hg (swap_notMem_alternatingGroup i j hij))

section Character

variable [Field k] [Nontrivial α]

/-- On the alternating subgroup, induction of a linear character has character `χ + χ⁻¹`.
This division-free formula holds over every field. -/
@[simp]
theorem character_indFDRep_ofLinearCharacter_alternatingGroup
    (χ : alternatingGroup α →* kˣ) (g : alternatingGroup α) :
    (indFDRep (FDRep.ofLinearCharacter χ)).character (g : Equiv.Perm α) =
      (χ g : k) + ((χ g)⁻¹ : kˣ) := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne α
  let s := Equiv.swap i j
  have hs : s ∉ alternatingGroup α := swap_notMem_alternatingGroup i j hij
  have hsinv : s⁻¹ ∉ alternatingGroup α := by simpa using hs
  have hnormal : (alternatingGroup α).Normal := inferInstance
  have hconj : s⁻¹ * (g : Equiv.Perm α) * s ∈ alternatingGroup α := by
    simpa using hnormal.conj_mem g.val g.prop s⁻¹
  have heq : (⟨s⁻¹ * (g : Equiv.Perm α) * s, hconj⟩ : alternatingGroup α) =
      MulAut.conjNormal s⁻¹ g := Subtype.ext (by simp)
  rw [character_indFDRep_eq_add_of_index_two alternatingGroup.index_eq_two hs,
    Function.indTerm_one, dite_eq_left g.prop]
  simp only [Function.indTerm_apply, dite_eq_left hconj, FDRep.char_ofLinearCharacter, heq,
    χ.map_conjNormal_alternatingGroup_eq_inv hsinv]

/-- Inducing inverse linear characters of the alternating group gives the same character
on the entire symmetric group. -/
@[simp]
theorem character_indFDRep_ofLinearCharacter_alternatingGroup_inv
    (χ : alternatingGroup α →* kˣ) :
    (indFDRep (FDRep.ofLinearCharacter χ⁻¹)).character =
      (indFDRep (FDRep.ofLinearCharacter χ)).character := by
  funext g
  by_cases hg : g ∈ alternatingGroup α
  · rw [character_indFDRep_ofLinearCharacter_alternatingGroup χ⁻¹ ⟨g, hg⟩,
      character_indFDRep_ofLinearCharacter_alternatingGroup χ ⟨g, hg⟩]
    simp [add_comm]
  · simp [character_indFDRep_eq_zero_of_notMem _ hg]

end Character

section Coind

variable [CommSemiring k]

-- The native quotient chart evaluates at arbitrary `q.out`. Here the representatives
-- `1` and `s` make the second constituent explicitly the inverse character.
private noncomputable def alternatingCoindProdInvFun
    (χ : alternatingGroup α →* kˣ) (i j : α) (hij : i ≠ j) (x : k × k) :
    Equiv.Perm α → k := by
  classical
  exact fun g ↦ if hg : g ∈ alternatingGroup α then (χ ⟨g, hg⟩ : k) * x.1
    else (χ ⟨g * Equiv.swap i j,
      mul_swap_mem_alternatingGroup_of_notMem i j hij g hg⟩ : k) * x.2

private theorem alternatingCoindProdInvFun_apply_of_mem
    (χ : alternatingGroup α →* kˣ) (i j : α) (hij : i ≠ j) (x : k × k)
    (g : Equiv.Perm α) (hg : g ∈ alternatingGroup α) :
    alternatingCoindProdInvFun χ i j hij x g = (χ ⟨g, hg⟩ : k) * x.1 := by
  classical
  simp [alternatingCoindProdInvFun, hg]

private theorem alternatingCoindProdInvFun_apply_of_notMem
    (χ : alternatingGroup α →* kˣ) (i j : α) (hij : i ≠ j) (x : k × k)
    (g : Equiv.Perm α) (hg : g ∉ alternatingGroup α) :
    alternatingCoindProdInvFun χ i j hij x g =
      (χ ⟨g * Equiv.swap i j,
        mul_swap_mem_alternatingGroup_of_notMem i j hij g hg⟩ : k) * x.2 := by
  classical
  simp [alternatingCoindProdInvFun, hg]

private noncomputable def alternatingCoindProdInv
    (χ : alternatingGroup α →* kˣ) (i j : α) (hij : i ≠ j) (x : k × k) :
    Representation.coindV (alternatingGroup α).subtype
      (Representation.ofLinearCharacter χ) := by
  classical
  let s := Equiv.swap i j
  exact
    ⟨alternatingCoindProdInvFun χ i j hij x,
      fun n g ↦ by
        have hm : (alternatingGroup α).subtype n * g ∈ alternatingGroup α ↔
            g ∈ alternatingGroup α := (alternatingGroup α).mul_mem_cancel_left n.property
        by_cases hg : g ∈ alternatingGroup α
        · have hmul : (alternatingGroup α).subtype n * g ∈ alternatingGroup α := hm.mpr hg
          rw [alternatingCoindProdInvFun_apply_of_mem χ i j hij x _ hmul,
            alternatingCoindProdInvFun_apply_of_mem χ i j hij x g hg]
          simp only [Representation.ofLinearCharacter_apply]
          have he : (⟨(alternatingGroup α).subtype n * g, hmul⟩ : alternatingGroup α) =
              n * ⟨g, hg⟩ := rfl
          rw [he, map_mul, Units.val_mul, mul_assoc]
        · have hmul : (alternatingGroup α).subtype n * g ∉ alternatingGroup α := mt hm.mp hg
          rw [alternatingCoindProdInvFun_apply_of_notMem χ i j hij x _ hmul,
            alternatingCoindProdInvFun_apply_of_notMem χ i j hij x g hg]
          simp only [Representation.ofLinearCharacter_apply]
          have hgs : g * s ∈ alternatingGroup α :=
            mul_swap_mem_alternatingGroup_of_notMem i j hij g hg
          have hngs : (alternatingGroup α).subtype n * g * s ∈ alternatingGroup α :=
            mul_swap_mem_alternatingGroup_of_notMem i j hij _ hmul
          have he : (⟨(alternatingGroup α).subtype n * g * s, hngs⟩ : alternatingGroup α) =
              n * ⟨g * s, hgs⟩ := Subtype.ext (mul_assoc _ _ _)
          rw [he, map_mul, Units.val_mul, mul_assoc]⟩

private theorem alternatingCoindProdInv_val
    (χ : alternatingGroup α →* kˣ) (i j : α) (hij : i ≠ j) (x : k × k) :
    (alternatingCoindProdInv χ i j hij x).val =
      alternatingCoindProdInvFun χ i j hij x := (rfl)

private noncomputable def alternatingCoindEquivProd
    (χ : alternatingGroup α →* kˣ) (i j : α) (hij : i ≠ j) :
    Representation.coindV (alternatingGroup α).subtype
      (Representation.ofLinearCharacter χ) ≃ₗ[k] k × k := by
  classical
  let s := Equiv.swap i j
  have hs : s ∉ alternatingGroup α := swap_notMem_alternatingGroup i j hij
  exact
    { toFun := fun f ↦ (f 1, f s)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := alternatingCoindProdInv χ i j hij
      left_inv := fun f ↦ by
        apply Subtype.ext
        funext g
        simp only [alternatingCoindProdInv_val]
        by_cases hg : g ∈ alternatingGroup α
        · rw [alternatingCoindProdInvFun_apply_of_mem χ i j hij _ g hg]
          simpa [Representation.ofLinearCharacter_apply] using
            (f.property ⟨g, hg⟩ 1).symm
        · rw [alternatingCoindProdInvFun_apply_of_notMem χ i j hij _ g hg]
          have hgs : g * s ∈ alternatingGroup α :=
            mul_swap_mem_alternatingGroup_of_notMem i j hij g hg
          simpa [Representation.ofLinearCharacter_apply, s, mul_assoc] using
            (f.property ⟨g * s, hgs⟩ s).symm
      right_inv := fun x ↦ by
        simp only [alternatingCoindProdInv_val]
        rw [alternatingCoindProdInvFun_apply_of_mem χ i j hij x 1 (alternatingGroup α).one_mem,
          alternatingCoindProdInvFun_apply_of_notMem χ i j hij x s hs]
        have hone (h : (1 : Equiv.Perm α) ∈ alternatingGroup α) :
            (χ ⟨1, h⟩ : k) = 1 := by
          have h1 : (⟨1, h⟩ : alternatingGroup α) = 1 := Subtype.ext rfl
          simp only [h1, map_one, Units.val_one]
        simp [s, hone] }

private theorem alternatingCoindEquivProd_apply
    (χ : alternatingGroup α →* kˣ) (i j : α) (hij : i ≠ j)
    (f : Representation.coindV (alternatingGroup α).subtype
      (Representation.ofLinearCharacter χ)) :
    alternatingCoindEquivProd χ i j hij f = (f 1, f (Equiv.swap i j)) := (rfl)

private theorem alternatingCoindEquivProd_intertwines
    (χ : alternatingGroup α →* kˣ) (i j : α) (hij : i ≠ j)
    (g : alternatingGroup α)
    (f : Representation.coindV (alternatingGroup α).subtype
      (Representation.ofLinearCharacter χ)) :
    alternatingCoindEquivProd χ i j hij
        (Representation.coind (alternatingGroup α).subtype
          (Representation.ofLinearCharacter χ) g f) =
      (Representation.ofLinearCharacter χ).prod (Representation.ofLinearCharacter χ⁻¹) g
        (alternatingCoindEquivProd χ i j hij f) := by
  classical
  let s := Equiv.swap i j
  have hs : s ∉ alternatingGroup α := swap_notMem_alternatingGroup i j hij
  have hss : s * s = 1 := by simp [s]
  simp only [alternatingCoindEquivProd_apply, Representation.prod_apply_apply]
  apply Prod.ext
  · simpa [Representation.coe_coind_apply, Representation.ofLinearCharacter_apply] using
      f.property g 1
  · have h := f.property (MulAut.conjNormal s g) s
    simpa [Representation.coe_coind_apply, Representation.ofLinearCharacter_apply,
      MulAut.conjNormal_apply, mul_assoc,
      hss, χ.map_conjNormal_alternatingGroup_eq_inv hs] using h

end Coind

section Transport

-- `Subgroup.resFDRep` is `Action.res` along the subgroup inclusion. It keeps the
-- FGModuleCat object and precomposes its action; evaluating removes the bundled
-- FDRep/Action endomorphism conversions on both sides.
private theorem resFDRep_ρ [CommRing k] {G : Type v} [Group G]
    (H : Subgroup G) (V : FDRep k G) :
    (H.resFDRep V).ρ = V.ρ.comp H.subtype := by
  ext g x
  rfl

-- Equality of actions on the same module transports the native reflexive equivalence.
private noncomputable def equivOfActionEq [Semiring k] {G : Type v} [Monoid G]
    {V : Type*} [AddCommMonoid V] [Module k V]
    {ρ σ : Representation k G V} (h : ρ = σ) : Representation.Equiv ρ σ := by
  cases h
  exact Representation.Equiv.refl ρ

-- This reads an intertwining equivalence once through the native pointwise FDRep constructor.
-- The target action equation changes only the equivariance proof, not the underlying map.
private noncomputable def fdRepIsoOfEquiv [CommRing k] {G : Type v} [Monoid G]
    {X Y : FDRep k G} {σ : Representation k G Y} (e : Representation.Equiv X.ρ σ)
    (hσ : Y.ρ = σ) : X ≅ Y :=
  e.toLinearEquiv.toFDRepIso fun g x ↦ by
    rw [hσ]
    simpa only [Representation.Equiv.toLinearEquiv_apply,
      Representation.Equiv.coe_toIntertwiningMap] using
      Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x

variable [Field k]

private noncomputable def alternatingResIndEquivOfPair
    (χ : alternatingGroup α →* kˣ) (i j : α) (hij : i ≠ j) :
    Representation.Equiv
      ((alternatingGroup α).resFDRep
        (indFDRep (FDRep.of (Representation.ofLinearCharacter χ)))).ρ
      (FDRep.ofShrink ((Representation.ofLinearCharacter χ).prod
        (Representation.ofLinearCharacter χ⁻¹))).ρ := by
  classical
  let A := FDRep.of (Representation.ofLinearCharacter χ)
  let X := (alternatingGroup α).resFDRep (indFDRep A)
  let σ := Representation.ofLinearCharacter χ
  let τ := Representation.ofLinearCharacter χ⁻¹
  let eA : Representation.Equiv
      ((forget₂ (FDRep k (alternatingGroup α)) (Rep k (alternatingGroup α))).obj A).ρ σ :=
    equivOfActionEq ((FDRep.forget₂_ρ A).trans (FDRep.of_ρ' σ))
  let e₀ := ((indFDRepForgetEquiv A).trans
    (eA.ind (alternatingGroup α).subtype)).res (alternatingGroup α).subtype
  let e₁ := (Representation.indCoindEquiv σ).res (alternatingGroup α).subtype
  let e₂ : Representation.Equiv ((Representation.coind (alternatingGroup α).subtype σ).comp
      (alternatingGroup α).subtype) (σ.prod (Representation.ofLinearCharacter χ⁻¹)) :=
    .mk (alternatingCoindEquivProd χ i j hij)
      (fun g ↦ LinearMap.ext (alternatingCoindEquivProd_intertwines χ i j hij g))
  -- Restriction of induction → coinduction → k × k → the native shrunk biproduct.
  -- Native reflexive equivalences align the carrier-preserving action equalities.
  have hX : X.ρ =
      (((forget₂ (FDRep k (Equiv.Perm α)) (Rep k (Equiv.Perm α))).obj
        (indFDRep A)).ρ).comp (alternatingGroup α).subtype := by
    exact (resFDRep_ρ (alternatingGroup α) (indFDRep A)).trans
      (congrArg (fun ρ ↦ ρ.comp (alternatingGroup α).subtype)
        (FDRep.forget₂_ρ (indFDRep A)).symm)
  let eX : Representation.Equiv X.ρ
      ((((forget₂ (FDRep k (Equiv.Perm α)) (Rep k (Equiv.Perm α))).obj
        (indFDRep A)).ρ).comp (alternatingGroup α).subtype) :=
    equivOfActionEq hX
  exact eX.trans ((e₀.trans (e₁.trans e₂)).trans (FDRep.ofShrinkEquiv (σ.prod τ)).symm)

end Transport

variable [Field k] [Nontrivial α]

/-- Restriction to the alternating group of the representation induced from `χ` is the
direct sum of `χ` and `χ⁻¹`, over every field. -/
theorem nonempty_iso_res_indFDRep_ofLinearCharacter_alternatingGroup
    (χ : alternatingGroup α →* kˣ) :
    Nonempty ((alternatingGroup α).resFDRep (indFDRep (FDRep.ofLinearCharacter χ)) ≅
      FDRep.ofLinearCharacter χ ⊞ FDRep.ofLinearCharacter χ⁻¹) := by
  classical
  rw [FDRep.ofLinearCharacter_def, FDRep.ofLinearCharacter_def]
  obtain ⟨i, j, hij⟩ := exists_pair_ne α
  let A := FDRep.of (Representation.ofLinearCharacter χ)
  let B := FDRep.of (Representation.ofLinearCharacter χ⁻¹)
  let X := (alternatingGroup α).resFDRep (indFDRep A)
  let σ := Representation.ofLinearCharacter χ
  let τ := Representation.ofLinearCharacter χ⁻¹
  let e := alternatingResIndEquivOfPair χ i j hij
  let iX : X ≅ FDRep.ofShrink (σ.prod τ) := fdRepIsoOfEquiv e rfl
  let iA : FDRep.ofShrink σ ≅ A := fdRepIsoOfEquiv (FDRep.ofShrinkEquiv σ) (FDRep.of_ρ' σ)
  let iB : FDRep.ofShrink τ ≅ B := fdRepIsoOfEquiv (FDRep.ofShrinkEquiv τ) (FDRep.of_ρ' τ)
  exact ⟨iX ≪≫ FDRep.ofShrinkProdIso σ τ ≪≫ biprod.mapIso iA iB⟩

variable [CharZero k]

/-- In characteristic zero, either of the inverse alternating-group linear characters
induces to the same symmetric-group representation. -/
theorem nonempty_iso_indFDRep_ofLinearCharacter_alternatingGroup_inv
    (χ : alternatingGroup α →* kˣ) :
    Nonempty (indFDRep (FDRep.ofLinearCharacter χ⁻¹) ≅
      indFDRep (FDRep.ofLinearCharacter χ)) :=
  FDRep.nonempty_iso_of_character_eq _ _
    (character_indFDRep_ofLinearCharacter_alternatingGroup_inv χ)

end MonoidHom

namespace FDRep

open TauCeti

universe u

variable {k α : Type u} [Field k] [DecidableEq α] [Fintype α] [Nontrivial α]
  [CharZero k] [IsAlgClosed k]

/-- The irreducible induced from a nontrivial alternating-group linear character is the
unique symmetric-group irreducible lying over that character. For `A₄ ◁ S₄`, this recovers
the two-dimensional irreducible from either of the two nontrivial linear constituents. -/
theorem liesOver_alternatingGroup_iff_nonempty_iso_indFDRep
    (W : FDRep k (Equiv.Perm α)) [Simple W]
    {χ : alternatingGroup α →* kˣ} (hχ : χ ≠ 1) :
    W.LiesOver (alternatingGroup α).subtype (ofLinearCharacter χ) ↔
      Nonempty (indFDRep (ofLinearCharacter χ) ≅ W) := by
  have : Simple (indFDRep (ofLinearCharacter χ)) :=
    simple_indFDRep_ofLinearCharacter_alternatingGroup hχ
  constructor
  · intro h
    -- `FDRep.finrank_hom_indFDRep` follows from `FDRep.indResFDRepHomEquiv`.
    have hpos : 0 < Module.finrank k (indFDRep (ofLinearCharacter χ) ⟶ W) := by
      rw [FDRep.finrank_hom_indFDRep]
      exact Module.finrank_pos_iff_exists_ne_zero.mpr (liesOver_iff.mp h)
    apply (finrank_hom_simple_simple_eq_one_iff k _ _).mp
    exact Nat.le_antisymm (finrank_hom_simple_simple_le_one k _ _) hpos
  · rintro ⟨e⟩
    obtain ⟨r⟩ := χ.nonempty_iso_res_indFDRep_ofLinearCharacter_alternatingGroup
    have h : (indFDRep (ofLinearCharacter χ)).LiesOver
        (alternatingGroup α).subtype (ofLinearCharacter χ) := by
      rw [liesOver_iff]
      refine ⟨biprod.inl ≫ r.inv, ?_⟩
      intro hzero
      have hid := congrArg (fun f => f ≫ r.hom ≫ biprod.fst) hzero
      exact CategoryTheory.id_ne_zero (ofLinearCharacter χ) (by simpa using hid)
    exact h.of_iso_left e

end FDRep
