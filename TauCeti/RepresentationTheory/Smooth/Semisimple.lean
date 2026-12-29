/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.RelativeMaschke
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Semisimplicity of smooth representations of a group that is compact modulo a normal subgroup

Let `K` be a topological group and `Z` a normal subgroup with `K ⧸ Z` compact, for instance
`K = Fˣ GL_n(𝒪)` and `Z = Fˣ` for a nonarchimedean local field `F` with ring of integers `𝒪`. Let
`k` be a field in which the pro-order of `K ⧸ Z` is invertible, which is automatic in characteristic
zero. A smooth representation of `K` need not be semisimple, as `Z` may act by nontrivial
unipotent operators. It is semisimple as soon as `Z` acts semisimply: a `Z`-equivariant projection
of a cyclic subrepresentation is equivariant for an open subgroup containing `Z`, because the
subrepresentation is finitely generated over `k[Z]`, and can be averaged over the finite quotient.

If `Z` is central, an irreducible smooth representation `ρ` of `K` controls the action of `Z` on
other representations: some maximal ideal of `k[Z]` kills `ρ`, because `ρ` is finitely generated
over `k[Z]`. So a representation of `Z` killed by all the elements of `k[Z]` that kill `ρ` is
semisimple. No central character is needed, and `k` need not be algebraically closed.

## Main results

* `Representation.isSemisimpleRepresentation_of_comp_subtype_of_hasUnitProOrder`: a smooth
  representation of `K` whose restriction to `Z` is semisimple is semisimple.
* `Representation.IsIrreducible.isSemisimpleRepresentation_of_forall_asAlgebraHom_eq_zero`: a
  representation of `Z` killed by the annihilator in `k[Z]` of an irreducible smooth representation
  of `K` is semisimple.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §2.7, where `Z` acts by a character.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {k K V : Type*} [Field k] [Group K] [TopologicalSpace K] [SeparatelyContinuousMul K]
  [AddCommGroup V] [Module k V] {ρ : Representation k K V} {Z : Subgroup K}
  [CompactSpace (K ⧸ Z)]

/-- The orbit of a vector of a smooth representation is finite modulo a cocompact normal
subgroup. -/
private theorem exists_finite_forall_apply_eq [IsSmooth ρ] [Z.Normal] (v : V) :
    ∃ F : Set K, F.Finite ∧ ∀ g, ∃ f ∈ F, ∃ z ∈ Z, ρ g v = ρ z (ρ f v) := by
  let T : Subgroup (K ⧸ Z) := (ρ.stabilizer v).map (QuotientGroup.mk' Z)
  have hT : IsOpen (T : Set (K ⧸ Z)) :=
    QuotientGroup.isOpenMap_coe _ (IsSmooth.isOpen_stabilizer v)
  have : Finite ((K ⧸ Z) ⧸ T) := T.quotient_finite_of_isOpen hT
  refine ⟨Set.range fun q : (K ⧸ Z) ⧸ T ↦ q.out.out, Set.finite_range _, fun g ↦
    ⟨_, ⟨((g : K ⧸ Z) : (K ⧸ Z) ⧸ T), rfl⟩, ?_⟩⟩
  set f : K := (((g : K ⧸ Z) : (K ⧸ Z) ⧸ T)).out.out
  -- `f⁻¹ g = s z` with `s` fixing `v` and `z` in `Z`.
  have hf : ((f : K ⧸ Z) : (K ⧸ Z) ⧸ T) = ((g : K ⧸ Z) : (K ⧸ Z) ⧸ T) := by simp [f]
  obtain ⟨s, hs, hsg⟩ := QuotientGroup.eq.1 hf
  have hz : s⁻¹ * (f⁻¹ * g) ∈ Z := QuotientGroup.eq.1 hsg
  refine ⟨_, ‹Z.Normal›.conj_mem _ hz (f * s), ?_⟩
  have hg : g = f * s * (s⁻¹ * (f⁻¹ * g)) * (f * s)⁻¹ * (f * s) := by group
  conv_lhs => rw [hg]
  rw [map_mul, map_mul ρ f s, mul_apply_eq_comp, mul_apply_eq_comp, mem_stabilizer.1 hs]

/-- A linear map from a cyclic smooth representation to a smooth representation that is equivariant
for a cocompact normal subgroup `Z` is equivariant for an open subgroup containing `Z`. -/
private theorem exists_isOpen_forall_apply_eq [IsSmooth ρ] [Z.Normal] {v : V}
    (hv : Submodule.span k (Set.range fun g ↦ ρ g v) = ⊤) (p : V →ₗ[k] V)
    (hp : ∀ z ∈ Z, ∀ w, p (ρ z w) = ρ z (p w)) :
    ∃ H : Subgroup K, IsOpen (H : Set K) ∧ Z ≤ H ∧ ∀ h ∈ H, ∀ w, p (ρ h w) = ρ h (p w) := by
  obtain ⟨F, hF, hFv⟩ := exists_finite_forall_apply_eq (ρ := ρ) (Z := Z) v
  -- `S` fixes representatives of the orbit of `v` modulo `Z`, and their images under `p`.
  let S : Subgroup K := ⨅ f ∈ F, ρ.stabilizer (ρ f v) ⊓ ρ.stabilizer (p (ρ f v))
  have hSo : IsOpen (S : Set K) := by
    simp only [S, Subgroup.coe_iInf]
    exact hF.isOpen_biInter fun f _ ↦
      (IsSmooth.isOpen_stabilizer _).inter (IsSmooth.isOpen_stabilizer _)
  have hS (s : K) (hs : s ∈ S) : p ∘ₗ ρ s = ρ s ∘ₗ p := by
    refine LinearMap.ext_on hv ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨f, hf, z, hz, hg⟩ := hFv g
    have hsf := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hs f) hf
    have hsx (y : V) (hy : ρ s y = y) : ρ s (ρ z y) = ρ (s * z * s⁻¹) y := by
      conv_rhs => rw [← hy]
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel_right]
    beta_reduce
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, hsx _ (mem_stabilizer.1 hsf.1),
      hp _ (‹Z.Normal›.conj_mem z hz s), hp z hz, hsx _ (mem_stabilizer.1 hsf.2)]
  refine ⟨S ⊔ Z, Subgroup.isOpen_mono le_sup_left hSo, le_sup_right, fun h hh w ↦ ?_⟩
  obtain ⟨s, hs, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hh
  rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← hp z hz]
  exact LinearMap.congr_fun (hS s hs) _

/-- **Semisimplicity modulo a cocompact normal subgroup.** Let `Z` be a normal subgroup of `K` such
that `K ⧸ Z` is compact with pro-order invertible in the field `k`. A smooth representation of `K`
over `k` whose restriction to `Z` is semisimple is semisimple. -/
theorem isSemisimpleRepresentation_of_comp_subtype_of_hasUnitProOrder [IsSmooth ρ] [Z.Normal]
    (hU : TauCeti.HasUnitProOrder k (K ⧸ Z)) [IsSemisimpleRepresentation (ρ.comp Z.subtype)] :
    ρ.IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_iSup_eq_top (σ := fun v ↦ cyclicSubrepresentation ρ v)
    (fun v ↦ ?_) (Submodule.eq_top_iff'.2 fun v ↦
      Submodule.mem_iSup_of_mem v (mem_cyclicSubrepresentation_self v))
  set W := cyclicSubrepresentation ρ v
  have hWZ : IsSemisimpleRepresentation (W.toRepresentation.comp Z.subtype) :=
    (W.subtype.res Z.subtype).isSemisimpleRepresentation_of_injective <| by
      rw [IntertwiningMap.coe_res]
      exact W.subtype_injective
  have hv : Submodule.span k (Set.range fun g ↦
      W.toRepresentation g ⟨v, mem_cyclicSubrepresentation_self v⟩) = ⊤ := by
    refine Submodule.map_injective_of_injective W.toSubmodule.injective_subtype ?_
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact Submodule.ext fun _ ↦ mem_cyclicSubrepresentation_iff.symm
  -- Average a `Z`-equivariant projection `π`, which is equivariant for an open subgroup `H`.
  refine isSemisimpleRepresentation_iff_forall_exists_equivariant_projection.2 fun Y ↦ ?_
  obtain ⟨π, hπ, hπZ⟩ := Subrepresentation.exists_equivariant_projection (Y.res Z.subtype)
  obtain ⟨H, hHo, hZH, hH⟩ := exists_isOpen_forall_apply_eq hv (Y.toSubmodule.subtype ∘ₗ π)
    fun z hz ↦ hπZ ⟨z, hz⟩
  have : NeZero (H.index : k) := by
    rw [← H.index_map_eq (QuotientGroup.mk'_surjective Z) (by rwa [QuotientGroup.ker_mk'])]
    exact ⟨(hU.isUnit_index (QuotientGroup.isOpenMap_coe _ hHo)).ne_zero⟩
  exact Y.exists_equivariant_projection_of_neZero_index H π hπ hH

/-- An irreducible smooth representation of a group `K` is finitely generated over the group algebra
of a cocompact normal subgroup. -/
private theorem finite_asModule_comp_subtype [ρ.IsIrreducible] [IsSmooth ρ] [Z.Normal] :
    Module.Finite k[Z] (asModule (ρ.comp Z.subtype)) := by
  have := ‹ρ.IsIrreducible›.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨F, hF, hFv⟩ := exists_finite_forall_apply_eq (ρ := ρ) (Z := Z) v
  have := hF.to_subtype
  have htop : ⨆ f : F, (cyclicSubrepresentation (ρ.comp Z.subtype) (ρ f v)).asSubmodule = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x ↦ Subrepresentation.mem_iSup_asSubmodule_iff.2 ?_
    refine mem_of_mem_cyclicSubrepresentation (ρ := ρ) (v := v) (fun g ↦ ?_) ?_
    · obtain ⟨f, hf, z, hz, hg⟩ := hFv g
      rw [hg]
      exact Submodule.mem_iSup_of_mem ⟨f, hf⟩
        ((cyclicSubrepresentation (ρ.comp Z.subtype) (ρ f v)).apply_mem_toSubmodule ⟨z, hz⟩
          (mem_cyclicSubrepresentation_self _))
    · rw [(eq_bot_or_eq_top (cyclicSubrepresentation ρ v)).resolve_left fun h ↦
        hv (Subrepresentation.mem_bot.1 (h ▸ mem_cyclicSubrepresentation_self v))]
      exact Subrepresentation.mem_top
  refine ⟨htop ▸ Submodule.fg_iSup _ fun f ↦ ?_⟩
  rw [asSubmodule_cyclicSubrepresentation]
  exact Submodule.fg_span_singleton _

/-- **The centre acts semisimply wherever it acts as on an irreducible.** Let `Z` be a central
subgroup of `K` with `K ⧸ Z` compact and `ρ` an irreducible smooth representation of `K`. A
representation `τ` of `Z` killed by every element of `k[Z]` that kills `ρ` is semisimple. -/
theorem IsIrreducible.isSemisimpleRepresentation_of_forall_asAlgebraHom_eq_zero
    [ρ.IsIrreducible] [IsSmooth ρ] (hZ : Z ≤ Subgroup.center K) {U : Type*} [AddCommGroup U]
    [Module k U] (τ : Representation k Z U)
    (hτ : ∀ r : k[Z], asAlgebraHom (ρ.comp Z.subtype) r = 0 → τ.asAlgebraHom r = 0) :
    τ.IsSemisimpleRepresentation := by
  let : CommGroup Z :=
    { mul_comm a b := Subtype.ext (Subgroup.mem_center_iff.1 (hZ b.property) a) }
  have := Subgroup.normal_of_le_center hZ
  have := finite_asModule_comp_subtype (ρ := ρ) (Z := Z)
  obtain ⟨m, hm, hmρ⟩ := exists_isMaximal_forall_asAlgebraHom_eq_zero (ρ := ρ)
    (ρ.comp Z.subtype) fun g z ↦ by
      rw [commute_iff_eq, MonoidHom.comp_apply, ← map_mul, ← map_mul]
      exact congrArg ρ (Subgroup.mem_center_iff.1 (hZ z.property) g)
  exact isSemisimpleRepresentation_of_isMaximal τ fun r hr ↦ hτ r (hmρ r hr)

end Representation
