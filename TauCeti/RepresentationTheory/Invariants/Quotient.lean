/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Coinvariants.Semisimple
import TauCeti.RepresentationTheory.Stabilizer

/-!
# The quotient of a representation by the vectors fixed by a normal subgroup

Let `ρ` be a representation of a group `G` on `V` and let `N` be a normal subgroup of `G`. The space
`V^N` of the vectors that `N` fixes is stable under `G`, so `G` acts on `V / V^N`.

Let `Γ` be a subgroup of `G`. If `V / V^N` has no nonzero vector fixed by `Γ`, then `Γ` fixes only
vectors of `V^N`. When `Γ` and `N` generate `G`, these vectors are fixed by `G`. The converse holds
if the action of `N` on `V` is semisimple, because `V^N` then has the complement spanned by the
vectors `ρ n v - v`, and this complement is stable under `G`.

The main example is the adjoint representation of a reductive group `N`. There `V / V^N` is the
Lie algebra modulo the Lie algebra of the centre, usually written `Ad⁰`.

## Main definitions

* `Representation.quotientInvariants`: the action of `G` on `V / V^N`.

## Main results

* `Representation.quotientInvariants_apply_mk`: the action on the class of a vector.
* `Representation.mk_mem_invariants_quotientInvariants_iff`: `Γ` fixes the class of `v` exactly when
  each `ρ γ v - v` lies in `V^N`.
* `Representation.invariants_quotientInvariants_eq_bot_iff`: `V / V^N` has no nonzero vector fixed
  by `Γ` exactly when each vector of `V` fixed by `Γ` is fixed by `G`.
-/

public section

namespace Representation

variable {k G V : Type*} [Group G] [AddCommGroup V]

/-- The action of `G` on the quotient `V / V^N` of a representation `V` by the vectors that a normal
subgroup `N` fixes. -/
noncomputable abbrev quotientInvariants [CommRing k] [Module k V] (ρ : Representation k G V)
    (N : Subgroup G) [N.Normal] : Representation k G (V ⧸ invariants (ρ.comp N.subtype)) :=
  ρ.quotient _ (le_comap_invariants ρ N)

/-- The action on the class of `v` in `V / V^N` is the class of the action on `v`. -/
theorem quotientInvariants_apply_mk [CommRing k] [Module k V] (ρ : Representation k G V)
    (N : Subgroup G) [N.Normal] (g : G) (v : V) :
    ρ.quotientInvariants N g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v) := by
  rw [quotient_apply, Submodule.mapQ_apply]

/-- A subgroup `Γ` fixes the class of `v` in `V / V^N` exactly when `N` fixes each `ρ γ v - v`. -/
theorem mk_mem_invariants_quotientInvariants_iff [CommRing k] [Module k V]
    {ρ : Representation k G V} {N Γ : Subgroup G} [N.Normal] {v : V} :
    Submodule.Quotient.mk v ∈ invariants ((ρ.quotientInvariants N).comp Γ.subtype) ↔
      ∀ γ ∈ Γ, ρ γ v - v ∈ invariants (ρ.comp N.subtype) := by
  simp only [mem_invariants _ (Submodule.Quotient.mk v), MonoidHom.comp_apply,
    Subgroup.subtype_apply, Subtype.forall, quotientInvariants_apply_mk, Submodule.Quotient.eq]

/-- If `Γ` and `N` generate `G` and `V / V^N` has no nonzero vector fixed by `Γ`, then each vector
of `V` fixed by `Γ` is fixed by `G`. -/
theorem invariants_comp_subtype_le_of_invariants_quotientInvariants_eq_bot [CommRing k] [Module k V]
    {ρ : Representation k G V} {N Γ : Subgroup G} [N.Normal] (h : Γ ⊔ N = ⊤)
    (hbot : invariants ((ρ.quotientInvariants N).comp Γ.subtype) = ⊥) :
    invariants (ρ.comp Γ.subtype) ≤ ρ.invariants := by
  intro v hv
  have hN : v ∈ invariants (ρ.comp N.subtype) := by
    have hmk : Submodule.Quotient.mk v ∈ invariants ((ρ.quotientInvariants N).comp Γ.subtype) :=
      mk_mem_invariants_quotientInvariants_iff.mpr fun γ hγ ↦ by
        rw [mem_stabilizer.mp (mem_invariants_comp_subtype_iff.mp hv hγ), sub_self]
        exact zero_mem _
    rwa [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmk
  rw [← stabilizer_eq_top_iff_mem_invariants, eq_top_iff, ← h]
  exact sup_le (mem_invariants_comp_subtype_iff.mp hv) (mem_invariants_comp_subtype_iff.mp hN)

/-- If `N` acts semisimply and each vector of `V` fixed by `Γ` is fixed by `G`, then `V / V^N` has
no nonzero vector fixed by `Γ`. -/
theorem invariants_quotientInvariants_eq_bot_of_le [Field k] [Module k V]
    {ρ : Representation k G V} {N Γ : Subgroup G} [N.Normal]
    [IsSemisimpleRepresentation (ρ.comp N.subtype)]
    (h : invariants (ρ.comp Γ.subtype) ≤ ρ.invariants) :
    invariants ((ρ.quotientInvariants N).comp Γ.subtype) = ⊥ := by
  have hc := isCompl_invariants_coinvariantsKer (ρ.comp N.subtype)
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := v))
  -- Both summands are stable under `G`, so `Γ` fixes the component `b` outside `V^N`.
  have hb' : b ∈ invariants (ρ.comp Γ.subtype) := mem_invariants_comp_subtype_iff.mpr fun γ hγ ↦ by
    have hsub : ρ γ b - b ∈ invariants (ρ.comp N.subtype) := by
      simpa [add_sub_add_comm] using sub_mem (mk_mem_invariants_quotientInvariants_iff.mp hx γ hγ)
        (sub_mem (le_comap_invariants ρ N γ ha) ha)
    exact mem_stabilizer.mpr <| sub_eq_zero.mp (Submodule.disjoint_def.mp hc.disjoint _ hsub
      (sub_mem (Coinvariants.le_comap_ker ρ N γ hb) hb))
  have hbN : b ∈ invariants (ρ.comp N.subtype) := mem_invariants_comp_subtype_iff.mpr <|
    le_top.trans_eq (stabilizer_eq_top_iff_mem_invariants.mpr (h hb')).symm
  exact (Submodule.Quotient.mk_eq_zero _).mpr (add_mem ha hbN)

/-- Suppose that `Γ` and `N` generate `G` and that `N` acts semisimply on `V`. Then `V / V^N` has no
nonzero vector fixed by `Γ` exactly when each vector of `V` fixed by `Γ` is fixed by `G`. -/
theorem invariants_quotientInvariants_eq_bot_iff [Field k] [Module k V]
    {ρ : Representation k G V} {N Γ : Subgroup G} [N.Normal]
    [IsSemisimpleRepresentation (ρ.comp N.subtype)] (h : Γ ⊔ N = ⊤) :
    invariants ((ρ.quotientInvariants N).comp Γ.subtype) = ⊥ ↔
      invariants (ρ.comp Γ.subtype) ≤ ρ.invariants :=
  ⟨invariants_comp_subtype_le_of_invariants_quotientInvariants_eq_bot h,
    invariants_quotientInvariants_eq_bot_of_le⟩

end Representation
