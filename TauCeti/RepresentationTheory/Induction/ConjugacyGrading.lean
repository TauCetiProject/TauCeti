/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RepresentationTheory.Induced
import Mathlib.Tactic.Group
import TauCeti.RepresentationTheory.Induction.Basic

/-!
# The grading of an induced representation by a conjugacy class

Let `φ : G →* H` be a homomorphism of groups, `ρ` a representation of `G` over a commutative ring,
and `a : H`. The generators `⟦x ⊗ v⟧` of the representation of `H` induced from `ρ` along `φ` are
given the degree `x⁻¹ * a * x`. The action of `g` maps the part of degree `h` to the part of degree
`g * h * g⁻¹`. If `a` commutes with the image of `φ`, the induced representation is the direct sum
of these parts, which are zero outside the conjugacy class of `a`.

If moreover `φ` is the inclusion of the centralizer of `a`, the part of degree `x⁻¹ * a * x` is the
copy `⟦x ⊗ A⟧` of the original representation.

## Main definitions

* `Representation.indGrading`: the part of degree `h`.
* `Representation.indGradingDecomposition`: the decomposition into these parts.

## Main results

* `Representation.ind_mem_indGrading`: the action permutes the degrees by conjugation.
* `Representation.indGrading_eq_bot`: the parts outside the conjugacy class of `a` are zero.
* `Representation.indGrading_conj`: the part of degree `x⁻¹ * a * x`.
-/

public section

open scoped DirectSum

namespace Representation

variable {k G H A : Type*} [CommRing k] [Group G] [Group H] [AddCommGroup A] [Module k A]
  (φ : G →* H) (ρ : Representation k G A) (a : H)

/-- The part of degree `h` of an induced representation: the span of the generators `⟦x ⊗ v⟧` with
`x⁻¹ * a * x = h`. -/
noncomputable def indGrading (h : H) : Submodule k (IndV φ ρ) :=
  ⨆ x : {x : H // x⁻¹ * a * x = h}, LinearMap.range (IndV.mk φ ρ x)

/-- The generator `⟦x ⊗ v⟧` has degree `x⁻¹ * a * x`. -/
theorem indV_mk_mem_indGrading {x h : H} (hx : x⁻¹ * a * x = h) (v : A) :
    IndV.mk φ ρ x v ∈ indGrading φ ρ a h :=
  Submodule.mem_iSup_of_mem (⟨x, hx⟩ : {x : H // x⁻¹ * a * x = h}) ⟨v, rfl⟩

/-- A submodule contains the part of degree `h` if it contains its generators. -/
theorem indGrading_le_iff {h : H} {W : Submodule k (IndV φ ρ)} :
    indGrading φ ρ a h ≤ W ↔ ∀ x : H, x⁻¹ * a * x = h → ∀ v, IndV.mk φ ρ x v ∈ W := by
  simp only [indGrading, iSup_le_iff, Subtype.forall, LinearMap.range_le_iff_comap,
    Submodule.eq_top_iff', Submodule.mem_comap]

/-- The action of `g` maps the part of degree `h` to the part of degree `g * h * g⁻¹`. -/
theorem ind_mem_indGrading (g h : H) {z : IndV φ ρ} (hz : z ∈ indGrading φ ρ a h) :
    ind φ ρ g z ∈ indGrading φ ρ a (g * h * g⁻¹) := by
  refine (indGrading_le_iff φ ρ a (W := (indGrading φ ρ a _).comap (ind φ ρ g))).2
    (fun x hx v ↦ ?_) hz
  rw [Submodule.mem_comap, ind_mk]
  exact indV_mk_mem_indGrading φ ρ a (by rw [← hx]; group) v

omit [Module k A] in
private theorem conj_map_mul (ha : ∀ g, Commute (φ g) a) (g : G) (x : H) :
    (φ g * x)⁻¹ * a * (φ g * x) = x⁻¹ * a * x := by
  have h : (φ g)⁻¹ * a * φ g = a := by rw [mul_assoc, ← (ha g).eq, inv_mul_cancel_left]
  calc (φ g * x)⁻¹ * a * (φ g * x) = x⁻¹ * ((φ g)⁻¹ * a * φ g) * x := by group
    _ = x⁻¹ * a * x := by rw [h]

/-- If `a` commutes with the image of `φ`, the parts decompose the induced representation. -/
@[instance_reducible]
noncomputable def indGradingDecomposition [DecidableEq H] (ha : ∀ g, Commute (φ g) a) :
    DirectSum.Decomposition (indGrading φ ρ a) :=
  let D : IndV φ ρ →ₗ[k] ⨁ h, indGrading φ ρ a h := IndV.liftOfFamily φ
    (fun x ↦ DirectSum.lof k H (fun h ↦ indGrading φ ρ a h) (x⁻¹ * a * x) ∘ₗ
      (IndV.mk φ ρ x).codRestrict _ (indV_mk_mem_indGrading φ ρ a rfl))
    fun g x ↦ LinearMap.ext fun v ↦
      -- The two sides have equal degrees and equal vectors.
      DFinsupp.single_eq_of_sigma_eq <| Sigma.subtype_ext (conj_map_mul φ a ha g x) <|
        (IndV.mk_map_mul φ ρ g x (ρ g v)).trans (congrArg _ (ρ.inv_self_apply g v))
  have hD (x : H) (v : A) : D (IndV.mk φ ρ x v) =
      DirectSum.lof k H (fun h ↦ indGrading φ ρ a h) (x⁻¹ * a * x)
        ⟨IndV.mk φ ρ x v, indV_mk_mem_indGrading φ ρ a rfl v⟩ :=
    IndV.liftOfFamily_mk ..
  .ofLinearMap _ D
    (IndV.hom_ext φ ρ fun x ↦ LinearMap.ext fun v ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hD, DirectSum.coeLinearMap_lof]
      rfl)
    (DirectSum.linearMap_ext k fun h ↦ LinearMap.ext fun ⟨z, hz⟩ ↦ by
      obtain ⟨w, hw, rfl⟩ := (indGrading_le_iff φ ρ a (W := (LinearMap.eqLocus
        (D ∘ₗ (indGrading φ ρ a h).subtype)
        (DirectSum.lof k H (fun h ↦ indGrading φ ρ a h) h)).map (Submodule.subtype _))).2
        (fun x hx v ↦ by
          subst hx
          exact ⟨⟨_, indV_mk_mem_indGrading φ ρ a rfl v⟩, hD x v, rfl⟩) hz
      simpa using hw)

/-- If the image of `φ` contains the centralizer of `a`, the part of degree `x⁻¹ * a * x` consists
of the generators `⟦x ⊗ v⟧`. -/
theorem indGrading_conj (h : ∀ y : H, Commute y a → y ∈ φ.range) (x : H) :
    indGrading φ ρ a (x⁻¹ * a * x) = LinearMap.range (IndV.mk φ ρ x) := by
  refine le_antisymm ((indGrading_le_iff φ ρ a).2 fun y hy v ↦ ?_) ?_
  · obtain ⟨g, hg⟩ := h (y * x⁻¹) (by
      calc y * x⁻¹ * a = y * (x⁻¹ * a * x) * x⁻¹ := by group
        _ = y * (y⁻¹ * a * y) * x⁻¹ := by rw [hy]
        _ = a * (y * x⁻¹) := by group)
    obtain rfl : φ g * x = y := by rw [hg, inv_mul_cancel_right]
    exact ⟨ρ g⁻¹ v, (IndV.mk_map_mul φ ρ g x v).symm⟩
  · rintro _ ⟨v, rfl⟩
    exact indV_mk_mem_indGrading φ ρ a rfl v

/-- If the image of `φ` contains the centralizer of `a`, the part of degree `a` consists of the
generators `⟦1 ⊗ v⟧`. -/
theorem indGrading_self (h : ∀ y : H, Commute y a → y ∈ φ.range) :
    indGrading φ ρ a a = LinearMap.range (IndV.mk φ ρ 1) := by
  simpa using indGrading_conj φ ρ a h 1

/-- If `a` and `b` are not conjugate, the part of degree `b` is zero. -/
theorem indGrading_eq_bot {b : H} (hb : ¬IsConj a b) : indGrading φ ρ a b = ⊥ :=
  le_bot_iff.1 <| (indGrading_le_iff φ ρ a).2 fun x hx _ ↦
    (hb (isConj_iff.2 ⟨x⁻¹, by simpa using hx⟩)).elim

end Representation
