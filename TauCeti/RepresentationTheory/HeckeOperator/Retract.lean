/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.HeckeOperator
import TauCeti.GroupTheory.Coset.Basic

/-!
# Hecke operators along a group retraction

Let `a : H →* G` and `r : G →* H` be group homomorphisms with `Function.LeftInverse r a`, let
`L₀ : Subgroup H`, and let `N : Subgroup G` contain the image of `a`. Set `L := L₀.comap r ⊓ N`.

For any representation `ρ` of `G` over a commutative semiring `A`:
* `Representation.weightSpace_comp_comap_inf_eq_inf`: the `L`-invariants split as the intersection
  of the `L₀`-invariants of `ρ.comp a` and the `(r.ker ⊓ N)`-invariants of `ρ`.
* `Representation.heckeOperator_comp_apply_mem_weightSpace_comap_inf`: if `f : H → A` is
  `L₀`-bi-invariant with finite coset support and `ρ (a h)` commutes with `ρ k` for all `h` in the
  support of `f` and `k ∈ r.ker ⊓ N`, then `heckeOperator (ρ.comp a) L₀ f` preserves `L`-invariants.
* `Representation.heckeOperator_indicator_comp_apply`: on `L`-invariant vectors, the retracted
  Hecke operator `heckeOperator (ρ.comp a) L₀ f` agrees with the ambient Hecke operator
  `ρ.heckeOperator L` of `Set.indicator (N : Set G) (f ∘ r)`.
* `Representation.heckeOperator_comp_funLeft_indicator`: in the left-translation representation on
  `G → A`, `heckeOperator ((funLeft (trivial A G A) G).comp a) L₀ f` carries the indicator of `L`
  to `Set.indicator (N : Set G) (f ∘ r)`.

## Attribution

Adapted and generalized from `New.levelSpace_eq_inf_of_isLocalRetraction`,
`New.isCommutingHeckeFamily_of_isLocalRetraction`, and
`New.isOperatorOf_heckeFun_of_isLocalRetraction` in
`src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

open Function Set

namespace Representation

section RepresentationAction

variable {A G H W : Type*} [CommSemiring A] [Group G] [Group H] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W} {a : H →* G} {r : G →* H} {L₀ : Subgroup H} {N : Subgroup G}

/-- For a retraction `r ∘ a = id` with `a(H) ⊆ N`, the `(L₀.comap r ⊓ N)`-invariants of `ρ` are
the intersection of the `L₀`-invariants of `ρ.comp a` and the `(r.ker ⊓ N)`-invariants of `ρ`. -/
theorem weightSpace_comp_comap_inf_eq_inf (hr : LeftInverse r a) (hN : ∀ h : H, a h ∈ N) :
    weightSpace (ρ.comp (L₀.comap r ⊓ N).subtype) 1 =
      weightSpace ((ρ.comp a).comp L₀.subtype) 1 ⊓
        weightSpace (ρ.comp (r.ker ⊓ N).subtype) 1 := by
  ext v
  simp only [Submodule.mem_inf, mem_weightSpace_comp_subgroup_subtype_one_iff,
    MonoidHom.comp_apply, Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.mem_ker]
  refine ⟨fun hv ↦ ⟨fun h hh ↦ hv (a h) ⟨by rwa [hr h], hN h⟩,
    fun k hk ↦ hv k ⟨by rw [hk.left]; exact L₀.one_mem, hk.right⟩⟩, fun ⟨hH, hK⟩ k ⟨hkL, hkN⟩ ↦ ?_⟩
  have hker : k * (a (r k))⁻¹ ∈ r.ker := by simp [MonoidHom.mem_ker, hr (r k)]
  have hmemN : k * (a (r k))⁻¹ ∈ N := N.mul_mem hkN (N.inv_mem (hN (r k)))
  calc ρ k v = ρ (k * (a (r k))⁻¹) (ρ (a (r k)) v) := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right]
    _ = ρ (k * (a (r k))⁻¹) v := by rw [hH (r k) hkL]
    _ = v := hK _ ⟨hker, hmemN⟩

/-- If `r ∘ a = id`, `a(H) ⊆ N`, and `f : H → A` is `L₀`-bi-invariant with finite coset support
such that `ρ (a h)` commutes with `ρ k` for every `h` with `f h ≠ 0` and `k ∈ r.ker ⊓ N`, then
the retracted Hecke operator `heckeOperator (ρ.comp a) L₀ f` preserves the
`(L₀.comap r ⊓ N)`-invariants. -/
theorem heckeOperator_comp_apply_mem_weightSpace_comap_inf (hr : LeftInverse r a)
    (hN : ∀ h : H, a h ∈ N) {f : H → A} (hf_right : ∀ h, ∀ l ∈ L₀, f (h * l) = f h)
    (hf_left : ∀ l ∈ L₀, ∀ h, f (l * h) = f h)
    (hf_fin : (support fun q : H ⧸ L₀ ↦ f q.out).Finite)
    (hcomm : ∀ h, f h ≠ 0 → ∀ k ∈ r.ker ⊓ N, Commute (ρ (a h)) (ρ k))
    {v : W} (hv : v ∈ weightSpace (ρ.comp (L₀.comap r ⊓ N).subtype) 1) :
    heckeOperator (ρ.comp a) L₀ f v ∈ weightSpace (ρ.comp (L₀.comap r ⊓ N).subtype) 1 := by
  rw [weightSpace_comp_comap_inf_eq_inf hr hN] at hv ⊢
  refine ⟨heckeOperator_apply_mem_weightSpace hf_right hf_fin
      (fun l h ↦ by simpa using hf_left l l.property h) hv.left,
    mem_weightSpace_comp_subgroup_subtype_one_iff.mpr fun k hk ↦ ?_⟩
  rw [heckeOperator_apply_map (ρ' := ρ.comp a) hf_fin (ρ k) (fun h hh x ↦ by
      simpa [MonoidHom.comp_apply, mul_apply_eq_comp] using
        LinearMap.congr_fun (hcomm h hh k hk).symm.eq x),
    mem_weightSpace_comp_subgroup_subtype_one_iff.mp hv.right k hk]

/-- For a retraction `r ∘ a = id` with `a(H) ⊆ N`, a right `L₀`-invariant `f : H → A` supported on
finitely many cosets of `L₀`, and a `(L₀.comap r ⊓ N)`-invariant vector `v`, the ambient Hecke
operator of `Set.indicator (N : Set G) (f ∘ r)` at level `L₀.comap r ⊓ N` agrees with the
retracted Hecke operator `heckeOperator (ρ.comp a) L₀ f` on `v`. -/
theorem heckeOperator_indicator_comp_apply (hr : LeftInverse r a) (hN : ∀ h : H, a h ∈ N)
    {f : H → A} (hf : ∀ h, ∀ l ∈ L₀, f (h * l) = f h)
    (hf_fin : (support fun q : H ⧸ L₀ ↦ f q.out).Finite)
    {v : W} (hv : v ∈ weightSpace (ρ.comp (L₀.comap r ⊓ N).subtype) 1) :
    ρ.heckeOperator (L₀.comap r ⊓ N) (indicator (N : Set G) (f ∘ r)) v =
      heckeOperator (ρ.comp a) L₀ f v := by
  have h_right : ∀ g, ∀ k ∈ L₀.comap r ⊓ N,
      indicator (N : Set G) (f ∘ r) (g * k) = indicator (N : Set G) (f ∘ r) g := by
    intro g k ⟨hkL, hkN⟩
    by_cases hg : g ∈ N
    · simp [indicator_of_mem hg, indicator_of_mem (N.mul_mem hg hkN), hf _ _ hkL]
    · simp [indicator_of_notMem hg,
        indicator_of_notMem (fun h ↦ hg ((N.mul_mem_cancel_right hkN).mp h))]
  have h_injG : InjOn (fun q : H ⧸ L₀ ↦ (a q.out : G ⧸ (L₀.comap r ⊓ N))) hf_fin.toFinset := by
    intro q₁ _ q₂ _ hq
    have hmem : r ((a q₁.out)⁻¹ * a q₂.out) ∈ L₀ := (QuotientGroup.eq.mp hq).left
    rw [map_mul, map_inv, hr q₁.out, hr q₂.out] at hmem
    simpa [QuotientGroup.out_eq'] using QuotientGroup.eq.mpr hmem
  have h_covG : ∀ g, indicator (N : Set G) (f ∘ r) g ≠ 0 →
      ∃ q ∈ hf_fin.toFinset, (a q.out : G ⧸ (L₀.comap r ⊓ N)) = g := by
    intro g hg
    have hgN : g ∈ N := mem_of_indicator_ne_zero hg
    have hfg : f (r g) ≠ 0 := by simpa [indicator_of_mem hgN] using hg
    refine ⟨(r g : H ⧸ L₀), hf_fin.mem_toFinset.mpr ?_, QuotientGroup.eq.mpr ⟨?_, ?_⟩⟩
    · simpa [QuotientGroup.apply_out_mk hf] using hfg
    · have hq : ((r g : H ⧸ L₀).out)⁻¹ * r g ∈ L₀ :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (r g : H ⧸ L₀))
      simpa [Subgroup.mem_comap, map_mul, map_inv, hr ((r g : H ⧸ L₀).out)] using hq
    · exact N.mul_mem (N.inv_mem (hN _)) hgN
  rw [heckeOperator_apply_eq_sum h_right hv h_injG h_covG,
    heckeOperator_apply_eq_sum hf ((weightSpace_comp_comap_inf_eq_inf hr hN).le hv).left
      (r := fun q : H ⧸ L₀ ↦ q.out) (fun _ _ _ _ hq ↦ by simpa using hq)
      (fun h hh ↦ ⟨h, hf_fin.mem_toFinset.mpr (by simpa [QuotientGroup.apply_out_mk hf] using hh),
        QuotientGroup.out_eq' _⟩)]
  exact Finset.sum_congr rfl fun q _ ↦ by simp [indicator_of_mem (hN q.out), hr q.out]

end RepresentationAction

section LeftTranslation

variable {A G H : Type*} [CommSemiring A] [Group G] [Group H]
  {a : H →* G} {r : G →* H} {L₀ : Subgroup H} {N : Subgroup G}

/-- Under left translation on `G → A`, the retracted Hecke operator of a right `L₀`-invariant
function `f : H → A` with finite coset support sends the indicator of `L₀.comap r ⊓ N` to
`Set.indicator (N : Set G) (f ∘ r)`. -/
theorem heckeOperator_comp_funLeft_indicator (hr : LeftInverse r a) (hN : ∀ h : H, a h ∈ N)
    {f : H → A} (hf : ∀ h, ∀ l ∈ L₀, f (h * l) = f h)
    (hf_fin : (support fun q : H ⧸ L₀ ↦ f q.out).Finite) :
    heckeOperator ((funLeft (trivial A G A) G).comp a) L₀ f
        (indicator ((L₀.comap r ⊓ N : Subgroup G) : Set G) 1) =
      indicator (N : Set G) (f ∘ r) := by
  ext x
  rw [heckeOperator_eq_sum hf_fin, LinearMap.sum_apply, Finset.sum_apply]
  have hterm (q : H ⧸ L₀) :
      (a q.out)⁻¹ * x ∈ ((L₀.comap r ⊓ N : Subgroup G) : Set G) ↔
        q = (r x : H ⧸ L₀) ∧ x ∈ N := by
    simp only [SetLike.mem_coe, Subgroup.mem_inf, Subgroup.mem_comap, map_mul, map_inv, hr q.out,
      N.mul_mem_cancel_left (N.inv_mem (hN q.out))]
    exact and_congr ⟨fun h ↦ by simpa [QuotientGroup.out_eq'] using QuotientGroup.eq.mpr h,
      fun h ↦ QuotientGroup.eq.mp (by simpa [QuotientGroup.out_eq'] using h)⟩ Iff.rfl
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply, funLeft_apply,
    trivial_apply]
  by_cases hxN : x ∈ N
  · by_cases hfx : f (r x) = 0
    · rw [indicator_of_mem hxN, comp_apply, hfx]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hq : q = (r x : H ⧸ L₀)
      · subst hq; simp [QuotientGroup.apply_out_mk hf, hfx]
      · rw [indicator_of_notMem (mt (hterm q).mp fun h ↦ hq h.left), mul_zero]
    · have hmem : (r x : H ⧸ L₀) ∈ hf_fin.toFinset :=
        hf_fin.mem_toFinset.mpr (by simpa [QuotientGroup.apply_out_mk hf] using hfx)
      rw [Finset.sum_eq_single (r x : H ⧸ L₀), indicator_of_mem hxN,
        indicator_of_mem ((hterm _).mpr ⟨rfl, hxN⟩), Pi.one_apply, mul_one,
        QuotientGroup.apply_out_mk hf, comp_apply]
      · exact fun q _ hq ↦ by rw [indicator_of_notMem (mt (hterm q).mp fun h ↦ hq h.left), mul_zero]
      · exact fun h ↦ absurd hmem h
  · rw [indicator_of_notMem hxN]
    exact Finset.sum_eq_zero fun q _ ↦ by
      rw [indicator_of_notMem (mt (hterm q).mp fun h ↦ hxN h.right), mul_zero]

end LeftTranslation

end Representation
