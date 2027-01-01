/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.RepresentationTheory.Induction.Clifford.Basic
public import TauCeti.RepresentationTheory.Subrepresentation.RelativeMaschke
public import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Semisimplicity under restriction to normal and finite-index subgroups

Let `ρ` be a finite-dimensional semisimple representation of a group `G` over a field `k`. None of
the statements below asks `G` to be finite or `ρ` to factor through a finite quotient; only the
indices that occur are finite.

* **Restriction to a normal subgroup.** If `N` is normal, the restriction of `ρ` to `N` is
  semisimple, in any characteristic (`Representation.isSemisimpleRepresentation_comp_subtype`):
  `ρ` is spanned by its irreducible subrepresentations
  (`Representation.isSemisimpleRepresentation_iff_iSup_atoms_eq_top`), and each restricts
  semisimply by Clifford theory
  (`Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible`).
  If moreover `[G : N]` is invertible in `k`, the relative Maschke theorem gives the converse, so
  the restriction to `N` detects semisimplicity
  (`Representation.isSemisimpleRepresentation_comp_subtype_iff`).
* **Restriction to a subgroup containing a normal one.** If `N ≤ H` with `N` normal in `G` of
  `[H : N]` invertible in `k` (so finite), the restriction of `ρ` to `H` is semisimple
  (`Representation.isSemisimpleRepresentation_comp_subtype_of_normal_le`): restrict to `N`, then
  apply the relative Maschke theorem (`Representation.isSemisimpleRepresentation_of_comp_subtype`)
  to `N ≤ H`.
* **Restriction across a complementary normal kernel.** If `N₀ ⊔ K = ⊤` with `K` normal and
  `ρ : Representation k G V` kills `K`, then `ρ` is semisimple if and only if its restriction to
  `N₀` is semisimple (`Representation.isSemisimpleRepresentation_iff_comp_subtype_of_sup_eq_top`).
* **Restriction along a subgroup inclusion.** If `H ≤ M` with `H` normal in `G`, restriction of a
  finite-dimensional semisimple representation of `M` along `Subgroup.inclusion` to `H` is
  semisimple (`Representation.isSemisimpleRepresentation_comp_inclusion`).
* **Pullback along a homomorphism with normal range.** If `ι : H →* G` has normal range, pulling
  back `ρ` along `ι` preserves semisimplicity in any characteristic
  (`Representation.isSemisimpleRepresentation_comp_of_normal_range`): factor `ι` through its
  normal range and combine `isSemisimpleRepresentation_comp_subtype` with surjective pullback.
* **Cyclic image.** If the operators of `ρ` are the powers of the operator of one element `g₀`, then
  `ρ` is semisimple if this operator is
  (`Representation.isSemisimpleRepresentation_of_forall_exists_zpow`). Here `ρ` need not be
  finite-dimensional.

## References

* C. W. Curtis and I. Reiner, *Methods of Representation Theory, Vol. I*, §11 (Clifford theory).
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- **A representation with cyclic image is semisimple if a generator acts semisimply.** The space
need not be finite-dimensional: if a submodule `q` is invariant under a semisimple injective
operator `T`, then `T` maps `q` onto itself, so that `q` is invariant under `T⁻¹` too. -/
theorem isSemisimpleRepresentation_of_forall_exists_zpow (ρ : Representation k G V) {g₀ : G}
    (h : ∀ g, ∃ n : ℤ, ρ g = ρ (g₀ ^ n)) (hss : Module.End.IsSemisimple (ρ g₀)) :
    ρ.IsSemisimpleRepresentation := by
  rw [Module.End.isSemisimple_iff] at hss
  have hinj : Function.Injective (ρ g₀) := (ρ.apply_bijective g₀).1
  have hmap (q : Submodule k V) (hq : q ≤ q.comap (ρ g₀)) : q ≤ q.map (ρ g₀) := by
    have hq' : q.map (ρ g₀) ≤ q := Submodule.map_le_iff_le_comap.2 hq
    obtain ⟨r, hr, hqr⟩ := hss (q.map (ρ g₀)) (Submodule.map_le_iff_le_comap.1 <|
      Submodule.map_mono hq')
    -- The part of the complement `r` in `q` is mapped into `r` and into the image of `q`.
    have hbot : r ⊓ q = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx ↦ hinj <| by
      rw [map_zero]
      exact Submodule.disjoint_def.1 hqr.disjoint _ (Submodule.mem_map_of_mem hx.2) (hr hx.1)
    calc q = (q.map (ρ g₀) ⊔ r) ⊓ q := by rw [hqr.sup_eq_top, top_inf_eq]
      _ = q.map (ρ g₀) := by rw [sup_inf_assoc_of_le _ hq', hbot, sup_bot_eq]
      _ ≤ _ := le_rfl
  refine ⟨fun U ↦ ?_⟩
  obtain ⟨q, hq, hUq⟩ := hss U.toSubmodule (U.apply_mem_toSubmodule g₀)
  have hpow (n : ℤ) : ∀ x ∈ q, ρ (g₀ ^ n) x ∈ q := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      rw [zpow_add_one, map_mul, mul_apply_eq_comp]
      exact ih _ (hq hx)
    | pred n ih =>
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hmap q hq hx
      rw [← mul_apply_eq_comp, ← map_mul, zpow_sub_one, inv_mul_cancel_right]
      exact ih y hy
  refine ⟨⟨q, fun g x hx ↦ ?_⟩, Subrepresentation.isCompl_toSubmodule.1 hUq⟩
  obtain ⟨n, hn⟩ := h g
  exact hn ▸ hpow n x hx

/-- **Restriction to a normal subgroup preserves semisimplicity.** The restriction of a
finite-dimensional semisimple representation to a normal subgroup is semisimple, in any
characteristic. -/
theorem isSemisimpleRepresentation_comp_subtype (ρ : Representation k G V)
    (N : Subgroup G) [N.Normal] [FiniteDimensional k V] [ρ.IsSemisimpleRepresentation] :
    IsSemisimpleRepresentation (ρ.comp N.subtype) := by
  refine isSemisimpleRepresentation_of_iSup_eq_top
    (σ := fun σ : {σ : Subrepresentation ρ // IsAtom σ} ↦ σ.val.res N.subtype) (fun σ ↦ ?_)
    (isSemisimpleRepresentation_iff_iSup_atoms_eq_top.mp ‹_›)
  have := isIrreducible_toRepresentation_of_isAtom σ.property
  rw [Subrepresentation.toRepresentation_res]
  exact isSemisimpleRepresentation_comp_subtype_of_isIrreducible (N := N) σ.val.toRepresentation

/-- **Restriction to a normal subgroup of invertible index detects semisimplicity.** A
finite-dimensional representation is semisimple if and only if its restriction to a normal
subgroup `N` with `[G : N]` invertible in `k` is: restriction preserves semisimplicity
(`Representation.isSemisimpleRepresentation_comp_subtype`), and the relative Maschke theorem
(`Representation.isSemisimpleRepresentation_of_comp_subtype`) gives the converse. -/
@[simp]
theorem isSemisimpleRepresentation_comp_subtype_iff (ρ : Representation k G V) (N : Subgroup G)
    [N.Normal] [NeZero (N.index : k)] [FiniteDimensional k V] :
    IsSemisimpleRepresentation (ρ.comp N.subtype) ↔ IsSemisimpleRepresentation ρ :=
  ⟨fun _ ↦ isSemisimpleRepresentation_of_comp_subtype ρ N,
    fun _ ↦ isSemisimpleRepresentation_comp_subtype ρ N⟩

/-- **Restriction to a subgroup containing a normal one.** Let `N ≤ H ≤ G` with `N` normal in `G`
and `[H : N]` invertible in `k` (so finite). Then the restriction of a finite-dimensional
semisimple representation of `G` to `H` is semisimple. -/
theorem isSemisimpleRepresentation_comp_subtype_of_normal_le (ρ : Representation k G V)
    {N H : Subgroup G} [N.Normal] (hNH : N ≤ H) [NeZero ((N.subgroupOf H).index : k)]
    [FiniteDimensional k V] [ρ.IsSemisimpleRepresentation] :
    IsSemisimpleRepresentation (ρ.comp H.subtype) := by
  have := isSemisimpleRepresentation_comp_subtype ρ N
  have e : (ρ.comp H.subtype).comp (N.subgroupOf H).subtype =
      (ρ.comp N.subtype).comp (Subgroup.subgroupOfEquivOfLe hNH).toMonoidHom :=
    MonoidHom.ext fun _ ↦ rfl
  have : IsSemisimpleRepresentation ((ρ.comp H.subtype).comp (N.subgroupOf H).subtype) := by
    rw [e, MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _
      (Subgroup.subgroupOfEquivOfLe hNH).surjective]
    infer_instance
  exact isSemisimpleRepresentation_of_comp_subtype _ (N.subgroupOf H)

/-- **Restriction along an inclusion of a normal subgroup preserves semisimplicity.** If `H ≤ M`
with `H` normal in `M` (`(H.subgroupOf M).Normal`), then restricting a finite-dimensional
semisimple representation of `M` along `Subgroup.inclusion hHM : H →* M` yields a semisimple
representation of `H`. -/
theorem isSemisimpleRepresentation_comp_inclusion {H M : Subgroup G} (hHM : H ≤ M)
    [(H.subgroupOf M).Normal] (ρ : Representation k M V) [FiniteDimensional k V]
    [ρ.IsSemisimpleRepresentation] :
    IsSemisimpleRepresentation (ρ.comp (Subgroup.inclusion hHM)) := by
  let S : Subgroup M := H.subgroupOf M
  -- `S.subtype ((Subgroup.subgroupOfEquivOfLe hHM).symm g)` and `Subgroup.inclusion hHM g` are
  -- both `⟨(g : G), hHM g.2⟩` in `M`.
  have e : ρ.comp (Subgroup.inclusion hHM) =
      (ρ.comp S.subtype).comp (Subgroup.subgroupOfEquivOfLe hHM).symm.toMonoidHom :=
    MonoidHom.ext fun _ ↦ rfl
  rw [e]
  exact (MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _
    (Subgroup.subgroupOfEquivOfLe hHM).symm.surjective _).mpr
    (isSemisimpleRepresentation_comp_subtype ρ S)

/-- If `N₀ ⊔ K = ⊤` with `K` normal and `ρ : Representation k G V` kills `K`, then `ρ` is
semisimple if and only if its restriction to `N₀` is semisimple. -/
theorem isSemisimpleRepresentation_iff_comp_subtype_of_sup_eq_top (ρ : Representation k G V)
    {N₀ K : Subgroup G} [K.Normal] (h_sup : N₀ ⊔ K = ⊤) (h_ker : K ≤ ρ.ker) :
    ρ.IsSemisimpleRepresentation ↔ IsSemisimpleRepresentation (ρ.comp N₀.subtype) := by
  let ρbar : Representation k (G ⧸ K) V := QuotientGroup.lift K ρ h_ker
  have h_eq : ρbar.comp (QuotientGroup.mk' K) = ρ := by
    ext g v; simp [ρbar]
  have h_eq₀ : ρbar.comp ((QuotientGroup.mk' K).comp N₀.subtype) = ρ.comp N₀.subtype := by
    ext x v; simp [ρbar]
  rw [← h_eq₀, ← h_eq,
    MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _ (QuotientGroup.mk'_surjective K),
    MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _
      (TauCeti.QuotientGroup.mk'_comp_subtype_surjective_of_sup_eq_top h_sup)]

/-- **Pullback along a homomorphism with normal range preserves semisimplicity.** Pulling back a
finite-dimensional semisimple representation along a group homomorphism `ι : H →* G` whose range is
normal preserves semisimplicity, in any characteristic. -/
theorem isSemisimpleRepresentation_comp_of_normal_range (ρ : Representation k G V)
    [FiniteDimensional k V] [ρ.IsSemisimpleRepresentation] {H : Type*} [Group H]
    (ι : H →* G) [ι.range.Normal] :
    IsSemisimpleRepresentation (ρ.comp ι) := by
  have hsub := isSemisimpleRepresentation_comp_subtype ρ ι.range
  rw [← ι.subtype_comp_rangeRestrict, ← MonoidHom.comp_assoc]
  exact (ι.rangeRestrict.isSemisimpleRepresentation_comp_surjective_iff
    ι.rangeRestrict_surjective _).mpr hsub

end Representation
