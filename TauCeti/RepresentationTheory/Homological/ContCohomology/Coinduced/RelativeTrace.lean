/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.FiniteIndex
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Transitivity
public import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.Coset.Basic

/-!
# Relative trace between coinduced modules

For `V ≤ U ≤ G`, a `U`-module `A` need not have a `G`-action. Nevertheless there is a
`G`-equivariant trace `Coind_V^G A → Coind_U^G A` when `V` has finite index in `U`.
It uses `DiscreteCoind.transEquiv`, `DiscreteCoind.map`, and `DiscreteCoind.trace`:
the trace inside `U` is coinduced to `G` through transitivity of coinduction.
Its value at `g` is `∑ t : U/V, t • f (t⁻¹ g)`. For open `V` it carries the coinduced function
supported on one coset `V * g` to the one supported on `U * g` with the same value at `g`
(`relativeTrace_single`). On the unit `M → Coind_V^G M` of a discrete `G`-module it is `[U : V]`
times the unit (`relativeTrace_unit`). It is natural in `A` (`relativeTrace_mapHom`) and transitive
in `V ≤ U` (`relativeTrace_self`, `relativeTrace_relativeTrace`).

The actions on `A` of `V` and its copy `V.subgroupOf U` are explicit parameters, with
their compatibility stated by `hsmul`. This preserves the coefficient instances chosen
by callers. Relative compactness of `U` suffices for the transitivity equivalence.

For example, take `V = 1` and `U = C₂ = ⟨s⟩`, with `A = ℤ` and the sign action
`s • a = -a`. The representatives `1, s` and the equality `s⁻¹ = s` give
`relativeTrace f (g) = f (g) - f (s * g)`. Thus the coefficient action contributes
the minus sign even though the outer group acts on coinduced functions by translation.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, §9.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, second edition,
  (1.6.4), with the terminology footnote on p. 61.
* L. Ribes, P. Zalesskii, *Profinite Groups*, second edition, Theorem 6.10.5.
-/

public section

namespace TauCeti.DiscreteCoind

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U V : Subgroup G) (hVU : V ≤ U) (A : Type*) [AddCommGroup A]
  [DistribMulAction U A] [DistribMulAction V A]
  (hsmul : ∀ (v : V.subgroupOf U) (w : V) (a : A),
    ((v : U) : G) = (w : G) → w • a = v • a)
  (hU : IsCompact (closure (U : Set G))) [(V.subgroupOf U).FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- The relative trace from coinduction at `V` to coinduction at `U`, obtained by
coinducing the trace `Coind_V^U A → A`. No action of `G` on `A` is required. -/
noncomputable def relativeTrace : DiscreteCoind G V A →+[G] DiscreteCoind G U A where
  toAddMonoidHom :=
    (map (G := G) (DiscreteCoind.trace U (V.subgroupOf U) A).toIntLinearMap
      (by
        intro u f
        exact _root_.map_smul (DiscreteCoind.trace U (V.subgroupOf U) A) u f)).toAddMonoidHom.comp
        (transEquiv (Subgroup.map_subgroupOf_eq_of_le hVU) hsmul hU).symm.toAddMonoidHom
  map_smul' g f := by
    -- The bundled composite has the values of its two additive maps.
    change map _ _ ((transEquiv _ _ _).symm (g • f)) =
      g • map _ _ ((transEquiv _ _ _).symm f)
    rw [transEquiv_symm_smul]
    exact map_smul (G := G) (U := U) (R := ℤ)
      (DiscreteCoind.trace U (V.subgroupOf U) A).toIntLinearMap
      (by intro u a; exact _root_.map_smul (DiscreteCoind.trace U (V.subgroupOf U) A) u a)
      g _

/-- The relative trace at `g` is the inner trace of `u ↦ f (u g)` under transitivity. -/
theorem relativeTrace_apply (f : DiscreteCoind G V A) (g : G) :
    relativeTrace U V hVU A hsmul hU f g =
      DiscreteCoind.trace U (V.subgroupOf U) A
        ((transEquiv (Subgroup.map_subgroupOf_eq_of_le hVU) hsmul hU).symm f g) := by
  exact map_apply _ _ _ _

/-- The finite-sum formula for the relative trace. The cosets and action belong to `U`;
only the argument of the coinduced function belongs to `G`. -/
theorem relativeTrace_apply_eq_sum (f : DiscreteCoind G V A) (g : G) :
    relativeTrace U V hVU A hsmul hU f g =
      ∑ x : U ⧸ V.subgroupOf U, x.out • f (((x.out⁻¹ : U) : G) * g) := by
  simp only [relativeTrace_apply, trace_apply, transEquiv_symm_apply]

/-- Relative trace after the transitivity equivalence is pointwise coinduction of
the trace inside `U`. This equation connects the relative trace to coefficient maps. -/
theorem relativeTrace_transEquiv (f : DiscreteCoind G U (DiscreteCoind U (V.subgroupOf U) A)) :
    relativeTrace U V hVU A hsmul hU
        (transEquiv (Subgroup.map_subgroupOf_eq_of_le hVU) hsmul hU f) =
      map (G := G) (DiscreteCoind.trace U (V.subgroupOf U) A).toIntLinearMap
        (by intro u a; exact _root_.map_smul (DiscreteCoind.trace U (V.subgroupOf U) A) u a) f := by
  ext g
  rw [relativeTrace_apply, AddEquiv.symm_apply_apply]
  exact (map_apply (G := G) (U := U) (R := ℤ)
    (DiscreteCoind.trace U (V.subgroupOf U) A).toIntLinearMap
    (by intro u a; exact _root_.map_smul (DiscreteCoind.trace U (V.subgroupOf U) A) u a)
    f g).symm

/-- The relative trace is natural in the coefficients. -/
theorem relativeTrace_mapHom {B : Type*} [AddCommGroup B] [DistribMulAction U B]
    [DistribMulAction V B]
    (hsmulB : ∀ (v : V.subgroupOf U) (w : V) (b : B), ((v : U) : G) = (w : G) → w • b = v • b)
    (φ : A →+ B) (hφU : ∀ (u : U) (a : A), φ (u • a) = u • φ a)
    (hφV : ∀ (v : V) (a : A), φ (v • a) = v • φ a) (f : DiscreteCoind G V A) :
    relativeTrace U V hVU B hsmulB hU (mapHom φ hφV f) =
      mapHom φ hφU (relativeTrace U V hVU A hsmul hU f) := by
  ext g
  simp only [relativeTrace_apply_eq_sum, mapHom_apply, _root_.map_sum, hφU]

/-- The relative trace from `U` to itself is the identity. -/
@[simp]
theorem relativeTrace_self [(U.subgroupOf U).FiniteIndex]
    (hsmulU : ∀ (v : U.subgroupOf U) (w : U) (a : A), ((v : U) : G) = (w : G) → w • a = v • a)
    (f : DiscreteCoind G U A) : relativeTrace U U le_rfl A hsmulU hU f = f := by
  ext g
  have : Subsingleton (U ⧸ U.subgroupOf U) := by
    rw [Subgroup.subgroupOf_self]
    exact QuotientGroup.subsingleton_quotient_top
  rw [relativeTrace_apply_eq_sum, Fintype.sum_subsingleton _ (QuotientGroup.mk 1), apply_mul,
    smul_inv_smul]

/-- **Transitivity of the relative trace** along `W ≤ V ≤ U`. -/
theorem relativeTrace_relativeTrace {W : Subgroup G} (hWV : W ≤ V) [DistribMulAction W A]
    (hsmulWV : ∀ (w' : W.subgroupOf V) (w : W) (a : A), ((w' : V) : G) = (w : G) → w • a = w' • a)
    (hsmulWU : ∀ (w' : W.subgroupOf U) (w : W) (a : A), ((w' : U) : G) = (w : G) → w • a = w' • a)
    (hV : IsCompact (closure (V : Set G))) [(W.subgroupOf V).FiniteIndex]
    [(W.subgroupOf U).FiniteIndex] (f : DiscreteCoind G W A) :
    relativeTrace U V hVU A hsmul hU (relativeTrace V W hWV A hsmulWV hV f) =
      relativeTrace U W (hWV.trans hVU) A hsmulWU hU f := by
  ext g
  -- `u ↦ u • f (u⁻¹ * g)` is constant on the cosets of `W` in `U`
  have hF (u : U) (w : U) (hw : w ∈ W.subgroupOf U) :
      (u * w) • f (((u * w)⁻¹ : U) * g) = u • f ((u⁻¹ : U) * g) := by
    have h := f.apply_mul (⟨w, hw⟩ : W)⁻¹ ((u⁻¹ : U) * g)
    rw [hsmulWU (⟨w, hw⟩ : W.subgroupOf U)⁻¹ _ _ rfl] at h
    rw [mul_inv_rev, Subgroup.coe_mul, mul_assoc]
    exact (congrArg ((u * w) • ·) h).trans (by simp [mul_smul, Subgroup.smul_def])
  simp only [relativeTrace_apply_eq_sum, Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  -- the products of representatives of `U ⧸ V` and of `V ⧸ W` represent `U ⧸ W`
  have hbij := Subgroup.mk_out_mul_map_out_bijective (H := W.subgroupOf V)
    (Subgroup.inclusion_injective hVU)
  have hmap : (W.subgroupOf V).map (Subgroup.inclusion hVU) = W.subgroupOf U := by
    rw [← Subgroup.comap_inclusion_subgroupOf hVU W, Subgroup.map_comap_eq,
      Subgroup.inclusion_range, inf_eq_right]
    exact Subgroup.comap_mono hWV
  rw [Subgroup.inclusion_range, hmap] at hbij
  refine Fintype.sum_bijective _ hbij _ _ fun p => ?_
  refine Eq.trans ?_ (QuotientGroup.apply_out_mk
    (f := fun u : U => u • f ((u⁻¹ : U) * g)) hF _).symm
  have h := hsmul ⟨Subgroup.inclusion hVU p.2.out, p.2.out.property⟩ p.2.out
    (f ((p.2.out⁻¹ : V) * ((p.1.out⁻¹ : U) * g))) rfl
  rw [h]
  simp [mul_smul, mul_assoc, Subgroup.smul_def]

section Single

variable [TopologicalSpace A] [DiscreteTopology A] [ContinuousSMul U A] [ContinuousSMul V A]
  (hV : IsOpen (V : Set G))

/-- **The relative trace carries singles to singles**: the coinduced function for `V` supported on
`V * g` with value `a` at `g` goes to the one for `U` supported on `U * g` with value `a` at `g`. -/
@[simp]
theorem relativeTrace_single (g : G) (a : A) :
    relativeTrace U V hVU A hsmul hU (single G V A hV g a) =
      single G U A (Subgroup.isOpen_mono hVU hV) g a := by
  ext x
  rw [relativeTrace_apply]
  by_cases hx : x * g⁻¹ ∈ U
  · obtain ⟨u, rfl⟩ : ∃ u : U, x = (u : G) * g := ⟨⟨x * g⁻¹, hx⟩, by simp⟩
    -- only the coset of `u` contributes to the trace inside `U`
    rw [trace_eq_inv_smul_apply _ u⁻¹ fun y hy => ?_, transEquiv_symm_apply, single_apply_mul]
    · simp
    · rw [transEquiv_symm_apply]
      refine single_apply_of_notMem hV a fun h => hy ?_
      simpa [Subgroup.mem_subgroupOf, mul_assoc] using h
  · rw [single_apply_of_notMem _ a hx, trace_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [transEquiv_symm_apply, single_apply_of_notMem hV a fun h => hx ?_, smul_zero]
    simpa [mul_assoc] using U.mul_mem y.out.property (hVU h)

end Single

section Unit

variable (M : Type*) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **The relative trace of the unit is multiplication by the relative index** `[U : V]`, for the
restrictions to `U` and `V` of the action on a discrete `G`-module. -/
@[simp]
theorem relativeTrace_unit (m : M) :
    relativeTrace U V hVU M (Subgroup.subgroupOf_smul_eq U V M) hU (unit G V M m) =
      V.relIndex U • unit G U M m := by
  ext g
  have h : (transEquiv (Subgroup.map_subgroupOf_eq_of_le hVU)
      (Subgroup.subgroupOf_smul_eq U V M) hU).symm (unit G V M m) g =
        unit U (V.subgroupOf U) M (g • m) := by
    ext u
    simp only [transEquiv_symm_apply, unit_apply, mul_smul, Subgroup.smul_def]
  rw [relativeTrace_apply, h, trace_unit, IsSMulApply.smul_apply, unit_apply, Subgroup.relIndex]

end Unit

end TauCeti.DiscreteCoind
