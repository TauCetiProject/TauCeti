/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.UnramifiedWeilParameter
public import TauCeti.Topology.Algebra.Group.Semidirect.SectionConjugacy

/-!
# Matching a cocycle with an unramified parameter

We require inertia to act trivially on the target and compare the restriction
of the cocycle with an unramified parameter on the entire Weil group. One may
test this on inertia and a single lift of geometric Frobenius. Conjugating a
localization acts on the comparison point through the same global element.
-/

public section

open TauCeti.ClassFieldTheory TauCeti.SemidirectProduct ValuativeRel

namespace TauCeti.Langlands

/-- Inertia acts trivially on the coefficient group, and a single conjugating element
identifies the restriction of the cocycle with the parameter attached to `t` on the whole
Weil group. The inverse in the lift condition specifies geometric Frobenius. -/
def IsUnramifiedAtPoint (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {H : Type*} [Group H]
    {μ : Field.absoluteGaloisGroup L →* MulAut H} (t : H) (c : CrossedCocycle μ) : Prop :=
  ∃ (hμ : inertiaSubgroup L ≤ μ.ker) (F : WeilGroup L)
    (hF : IsArithFrobeniusLift L (weilToAbsolute L F)⁻¹),
      IsUnramifiedWeilMatch hμ hF t c

section

open Field

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {H J : Type*} [Group H] [Group J]
  {μ : absoluteGaloisGroup L →* MulAut H} {ν : absoluteGaloisGroup L →* MulAut J}
  {t : H} {c : CrossedCocycle μ} {d : CrossedCocycle ν}

theorem isUnramifiedAtPoint_iff_exists_weilMatch :
    IsUnramifiedAtPoint L t c ↔
      ∃ (hμ : inertiaSubgroup L ≤ μ.ker) (F : WeilGroup L)
        (hF : IsArithFrobeniusLift L (weilToAbsolute L F)⁻¹),
        IsUnramifiedWeilMatch hμ hF t c :=
  Iff.rfl

/-- One prescribed lift of geometric Frobenius suffices. -/
theorem isUnramifiedAtPoint_iff_weilMatch {F : WeilGroup L}
    (hF : IsArithFrobeniusLift L (weilToAbsolute L F)⁻¹) :
    IsUnramifiedAtPoint L t c ↔
      ∃ hμ : inertiaSubgroup L ≤ μ.ker, IsUnramifiedWeilMatch hμ hF t c := by
  refine ⟨?_, fun ⟨hμ, h⟩ ↦ ⟨hμ, F, hF, h⟩⟩
  rintro ⟨hμ, F', hF', h⟩
  exact ⟨hμ, (isUnramifiedWeilMatch_congr_lift hμ hF' t c hF).mp h⟩

/-- The comparison tests both the action and the cocycle on inertia, then
compares the geometric Frobenius coordinate up to twisted conjugacy. -/
theorem isUnramifiedAtPoint_iff {F : WeilGroup L}
    (hF : IsArithFrobeniusLift L (weilToAbsolute L F)⁻¹) :
    IsUnramifiedAtPoint L t c ↔ inertiaSubgroup L ≤ μ.ker ∧
      (∀ σ ∈ inertiaSubgroup L, c σ = 1) ∧
      ∃ x : H, x * c (weilToAbsolute L F) * (μ (weilToAbsolute L F) x)⁻¹ = t := by
  rw [isUnramifiedAtPoint_iff_weilMatch hF]
  simp only [isUnramifiedWeilMatch_iff, exists_prop]

/-- Changing the comparison point by twisted conjugation preserves matching. -/
theorem isUnramifiedAtPoint_twist_iff {F : WeilGroup L}
    (hF : IsArithFrobeniusLift L (weilToAbsolute L F)⁻¹) (y : H) :
    IsUnramifiedAtPoint L (y * t * (μ (weilToAbsolute L F) y)⁻¹) c ↔
      IsUnramifiedAtPoint L t c := by
  rw [isUnramifiedAtPoint_iff_weilMatch hF, isUnramifiedAtPoint_iff_weilMatch hF]
  exact exists_congr fun hμ ↦ isUnramifiedWeilMatch_twist_iff hμ hF t c y

/-- Conjugating the Galois section by a point of the coefficient group preserves matching. -/
@[simp]
theorem isUnramifiedAtPoint_smul_iff (y : H) :
    IsUnramifiedAtPoint L t (y • c) ↔ IsUnramifiedAtPoint L t c := by
  simp only [IsUnramifiedAtPoint, isUnramifiedWeilMatch_smul_iff]

/-- Matching survives a surjective equivariant change of the coefficient group. -/
theorem IsUnramifiedAtPoint.map (h : IsUnramifiedAtPoint L t c)
    (u : H →* J) (hu : Function.Surjective u)
    (ha : ∀ σ x, u (μ σ x) = ν σ (u x)) (hc : ∀ σ, d σ = u (c σ)) :
    IsUnramifiedAtPoint L (u t) d := by
  obtain ⟨hμ, F, hF, hm⟩ := h
  have hν : inertiaSubgroup L ≤ ν.ker := by
    intro γ hγ
    rw [MonoidHom.mem_ker]
    ext y
    obtain ⟨x, rfl⟩ := hu y
    rw [← ha, MonoidHom.mem_ker.mp (hμ hγ), MulAut.one_apply, MulAut.one_apply]
  obtain ⟨hi, y, hy⟩ := (isUnramifiedWeilMatch_iff hμ hF t c).mp hm
  refine ⟨hν, F, hF, (isUnramifiedWeilMatch_iff hν hF _ _).mpr ⟨?_, u y, ?_⟩⟩
  · intro γ hγ
    rw [hc, hi γ hγ, map_one]
  · rw [hc, ← ha, ← map_inv, ← map_mul, ← map_mul, hy]

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace H]
  {α : Γ →* MulAut H}
  {f g : absoluteGaloisGroup L →ₜ* Γ} {s : ContinuousSection α}

/-- For a conjugate localization, act on the matching point by the same element.
If `f τ = σ⁻¹ * g τ * σ`, the cocycle restricted along `g` matches `α σ t` whenever the
restriction along `f` matches `t`. The two restrictions come from the same global section. -/
theorem IsUnramifiedAtPoint.of_conj (σ : Γ) (he : ∀ τ, f τ = σ⁻¹ * g τ * σ)
    (h : IsUnramifiedAtPoint L t (ContinuousLift.cocycle (ContinuousSection.restrict f s))) :
    IsUnramifiedAtPoint L (α σ t)
      (ContinuousLift.cocycle (ContinuousSection.restrict g s)) := by
  let b : CrossedCocycle α := ContinuousLift.cocycle s
  have square (τ : absoluteGaloisGroup L) : σ * f τ = g τ * σ := by
    rw [he, ← mul_assoc, mul_inv_cancel_left]
  apply (isUnramifiedAtPoint_smul_iff (b σ)⁻¹).mp
  refine h.map (α σ).toMonoidHom (α σ).surjective ?_ ?_
  · intro τ x
    exact congrArg (fun z : MulAut H ↦ z x)
      (by rw [← map_mul, ← map_mul, square] : α σ * α (f τ) = α (g τ) * α σ)
  · intro τ
    have hb (u : Γ) : b u = (s.val u).left := ContinuousLift.cocycle_apply s u
    rw [CrossedCocycle.smul_apply, ContinuousLift.cocycle_apply,
      ContinuousLift.cocycle_apply, ContinuousSection.restrict_left,
      ContinuousSection.restrict_left, map_inv, inv_inv, ← hb (f τ), ← hb (g τ)]
    rw [he]
    exact (b.action_apply_inv_mul_mul σ (g τ)).symm

end

/-- The comparison depends only on the conjugacy class of a local section. -/
theorem isUnramifiedAtPoint_iff_of_classOf_eq {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {H : Type*} [Group H]
    [TopologicalSpace H] {μ : Field.absoluteGaloisGroup L →* MulAut H} (t : H)
    {s s' : ContinuousSection μ} (h : ContinuousLift.classOf s = ContinuousLift.classOf s') :
    IsUnramifiedAtPoint L t (ContinuousLift.cocycle s) ↔
      IsUnramifiedAtPoint L t (ContinuousLift.cocycle s') := by
  obtain ⟨x, hx⟩ := (ContinuousLift.classOf_eq_iff_exists_smul s s').mp h
  rw [← hx]
  exact (isUnramifiedAtPoint_smul_iff x).symm

/-- Conjugate global sections give the same test after restriction. -/
theorem isUnramifiedAtPoint_restrict_iff {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {H Γ : Type*} [Group H] [Group Γ]
    [TopologicalSpace H] [TopologicalSpace Γ] {μ : Γ →* MulAut H}
    (f : Field.absoluteGaloisGroup L →ₜ* Γ) (t : H)
    {s s' : ContinuousSection μ} (h : ContinuousLift.classOf s = ContinuousLift.classOf s') :
    IsUnramifiedAtPoint L t (ContinuousLift.cocycle (ContinuousSection.restrict f s)) ↔
      IsUnramifiedAtPoint L t (ContinuousLift.cocycle (ContinuousSection.restrict f s')) := by
  apply isUnramifiedAtPoint_iff_of_classOf_eq
  rw [ContinuousSection.classOf_restrict, ContinuousSection.classOf_restrict, h]

end TauCeti.Langlands
