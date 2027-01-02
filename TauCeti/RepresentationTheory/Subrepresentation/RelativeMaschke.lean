/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.RelativeNorm
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Relative Maschke theorem

Let `H` be a subgroup of finite index in a group `G`, and suppose the index `[G : H]` is invertible
in the field `k`. A representation `ρ` of `G` over `k` is semisimple as soon as its restriction to
`H` is (`Representation.isSemisimpleRepresentation_of_comp_subtype`). No finiteness of `G`, of `H`
or of the dimension is needed. For `H = ⊥` and `G` finite this is Maschke's theorem.

The proof averages a projection. Given a subrepresentation `W` of `ρ`, semisimplicity of the
restriction gives an `H`-equivariant linear projection `π` of `V` onto `W`
(`Subrepresentation.exists_equivariant_projection`). Its relative norm
`∑_{q ∈ G ⧸ H} ρ(q) π ρ(q)⁻¹` over coset representatives (`Representation.relNorm` of the
conjugation action) is `G`-equivariant, maps into `W`, and is
`[G : H]` on `W`; dividing by the index gives a `G`-equivariant projection onto `W`
(`Subrepresentation.exists_equivariant_projection_of_neZero_index`), whose kernel is a `G`-stable
complement of `W`.

The same average shows that a `G`-equivariant map `p : W → V` with an `H`-equivariant linear section
has a `G`-equivariant section (`Representation.IntertwiningMap.exists_comp_eq_id_of_isUnit_index`).
Thus each representation of `G` is projective relative to `H` if the index is invertible. This is a
special case of Higman's criterion.

## Main results

* `Representation.IntertwiningMap.exists_comp_eq_id_of_isUnit_index`: an `H`-equivariant section of
  an intertwining map can be averaged to a `G`-equivariant one.
* `Subrepresentation.exists_equivariant_projection_of_neZero_index`: an `H`-equivariant projection
  onto a subrepresentation can be averaged to a `G`-equivariant one.
* `Representation.isSemisimpleRepresentation_of_comp_subtype`: a representation whose restriction
  to a subgroup of finite index invertible in `k` is semisimple is itself semisimple.

## References

* W. Gaschütz, *Über den Fundamentalsatz von Maschke zur Darstellungstheorie der endlichen
  Gruppen*, Math. Z. **56** (1952), 376–387.
* D. G. Higman, *Modules with a group of operators*, Duke Math. J. **21** (1954), 369–376, for
  the averaging of a projection over a transversal of a subgroup.
-/

public section

namespace Representation

variable {k G V : Type*} [Group G]

/-- **Averaging a projection.** Let `W` be a subrepresentation of a representation of `G`, and `H` a
subgroup of finite index invertible in `k`. If there is an `H`-equivariant linear projection onto
`W`, then there is a `G`-equivariant one. -/
theorem _root_.Subrepresentation.exists_equivariant_projection_of_neZero_index
    [Semifield k] [AddCommMonoid V] [Module k V] {ρ : Representation k G V}
    (W : Subrepresentation ρ) (H : Subgroup G) [NeZero (H.index : k)]
    (π₀ : V →ₗ[k] W.toSubmodule) (hπid₀ : ∀ x : W.toSubmodule, π₀ x = x)
    (hπH₀ : ∀ h ∈ H, ∀ x, (π₀ (ρ h x) : V) = ρ h (π₀ x)) :
    ∃ P : V →ₗ[k] W.toSubmodule, (∀ x : W.toSubmodule, P x = x) ∧
      ∀ g x, (P (ρ g x) : V) = ρ g (P x) := by
  classical
  -- An infinite index is `0`, which is not invertible.
  have : H.FiniteIndex := ⟨fun h ↦ NeZero.ne (H.index : k) (by simp [h])⟩
  have : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let π : V →ₗ[k] V := W.toSubmodule.subtype ∘ₗ π₀
  have hπW (x : V) : π x ∈ W.toSubmodule := (π₀ x).property
  have hπid (x : V) (hx : x ∈ W.toSubmodule) : π x = x := congrArg Subtype.val (hπid₀ ⟨x, hx⟩)
  have hπH (h : H) (x : V) : π (ρ h x) = ρ h (π x) := hπH₀ h h.property x
  -- The averaged projection `P = [G : H]⁻¹ ∑ ρ(q) π ρ(q)⁻¹`.
  let P : V →ₗ[k] V := (H.index : k)⁻¹ • relNorm (linHom ρ ρ) H π
  have hP : LinearMap.IsProj W.toSubmodule P :=
    isProj_inv_index_smul_relNorm_linHom ρ (fun g _ hx ↦ W.apply_mem_toSubmodule g hx)
      ⟨hπW, hπid⟩ (NeZero.ne _)
  refine ⟨P.codRestrict W.toSubmodule hP.map_mem, fun x ↦ Subtype.ext (hP.map_id x x.property),
    fun g x ↦ ?_⟩
  rw [LinearMap.codRestrict_apply, LinearMap.codRestrict_apply, LinearMap.smul_apply,
    relNorm_linHom_apply_comm ρ ρ hπH, LinearMap.smul_apply, map_smul]

/-- **Averaging a section.** Let `p` be an intertwining map of representations of `G` over a
commutative semiring `k`, and `H` a subgroup whose index is a unit of `k`. If `p` has an
`H`-equivariant linear section, then it has a `G`-equivariant one. -/
theorem IntertwiningMap.exists_comp_eq_id_of_isUnit_index [CommSemiring k] [AddCommMonoid V]
    [Module k V] {W : Type*} [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (p : IntertwiningMap σ ρ) (H : Subgroup G)
    (hH : IsUnit (H.index : k)) (s : V →ₗ[k] W) (hs : ∀ h ∈ H, ∀ x, s (ρ h x) = σ h (s x))
    (hps : ∀ x, p (s x) = x) : ∃ i : IntertwiningMap ρ σ, p.comp i = .id ρ := by
  rcases subsingleton_or_nontrivial k with _ | _
  · have := Module.subsingleton k V
    exact ⟨0, IntertwiningMap.ext (Subsingleton.elim _ _)⟩
  -- An infinite index is `0`, which is not a unit.
  have : H.FiniteIndex := ⟨fun h ↦ hH.ne_zero (by simp [h])⟩
  have : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  refine ⟨⟨(↑hH.unit⁻¹ : k) • relNorm (linHom ρ σ) H s, fun g ↦ LinearMap.ext fun x ↦ ?_⟩,
    IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
  · simp [relNorm_linHom_apply_comm ρ σ (fun h : H ↦ hs h h.property)]
  · have hq (q : G ⧸ H) : p (σ q.out (s (ρ q.out⁻¹ x))) = x := by
      rw [p.isIntertwining, hps, self_inv_apply]
    simp [relNorm_linHom_apply, hq, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card,
      ← Nat.cast_smul_eq_nsmul k, smul_smul]

/-- **The relative Maschke theorem.** If `H` has finite index in `G` that is invertible in `k`, and
the restriction of `ρ` to `H` is semisimple, then `ρ` is semisimple. -/
theorem isSemisimpleRepresentation_of_comp_subtype [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [NeZero (H.index : k)]
    [IsSemisimpleRepresentation (ρ.comp H.subtype)] :
    IsSemisimpleRepresentation ρ := by
  refine isSemisimpleRepresentation_iff_forall_exists_equivariant_projection.2 fun W ↦ ?_
  obtain ⟨π, hπ, hπH⟩ := Subrepresentation.exists_equivariant_projection (W.res H.subtype)
  exact W.exists_equivariant_projection_of_neZero_index H π hπ fun h hh ↦ hπH ⟨h, hh⟩

end Representation
