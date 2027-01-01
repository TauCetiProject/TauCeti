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

## Main results

* `Subrepresentation.exists_equivariant_projection_of_neZero_index`: an `H`-equivariant projection
  onto a subrepresentation can be averaged to a `G`-equivariant one.
* `Representation.isSemisimpleRepresentation_of_comp_subtype`: a representation whose restriction
  to a subgroup of finite index invertible in `k` is semisimple is itself semisimple.
* `Representation.IntertwiningMap.exists_comp_comp_eq_of_neZero_index`: an `H`-equivariant lift or
  extension of a `G`-equivariant map can be averaged to a `G`-equivariant one.

## References

* W. Gaschütz, *Über den Fundamentalsatz von Maschke zur Darstellungstheorie der endlichen
  Gruppen*, Math. Z. **56** (1952), 376–387.
* D. G. Higman, *Modules with a group of operators*, Duke Math. J. **21** (1954), 369–376, for
  relative projectivity and averaging over a transversal of a subgroup.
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

/-- **The relative Maschke theorem.** If `H` has finite index in `G` that is invertible in `k`, and
the restriction of `ρ` to `H` is semisimple, then `ρ` is semisimple. -/
theorem isSemisimpleRepresentation_of_comp_subtype [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [NeZero (H.index : k)]
    [IsSemisimpleRepresentation (ρ.comp H.subtype)] :
    IsSemisimpleRepresentation ρ := by
  refine isSemisimpleRepresentation_iff_forall_exists_equivariant_projection.2 fun W ↦ ?_
  obtain ⟨π, hπ, hπH⟩ := Subrepresentation.exists_equivariant_projection (W.res H.subtype)
  exact W.exists_equivariant_projection_of_neZero_index H π hπ fun h hh ↦ hπH ⟨h, hh⟩

/-- **Averaging an intertwining map.** Let `H` be a subgroup of finite index in `G` that is
invertible in `k`. If `g` is an `H`-equivariant map from `ρ` to `ρ'` such that `p ∘ g ∘ i` is a
`G`-equivariant map `f`, for `G`-equivariant maps `i` to `ρ` and `p` from `ρ'`, then some
`G`-equivariant map from `ρ` to `ρ'` has the same property. If `i` is the identity, this says that a
lift of `f` along `p` can be averaged, and if `p` is the identity, that an extension of `f` along
`i` can be averaged. -/
theorem IntertwiningMap.exists_comp_comp_eq_of_neZero_index {U V' U' : Type*}
    [Semifield k] [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V]
    [AddCommMonoid V'] [Module k V'] [AddCommMonoid U'] [Module k U']
    {α : Representation k G U} {ρ : Representation k G V} {ρ' : Representation k G V'}
    {β : Representation k G U'} (H : Subgroup G) [NeZero (H.index : k)]
    (i : IntertwiningMap α ρ) (p : IntertwiningMap ρ' β) (f : IntertwiningMap α β)
    (g : IntertwiningMap (ρ.comp H.subtype) (ρ'.comp H.subtype)) (hg : ∀ u, p (g (i u)) = f u) :
    ∃ g' : IntertwiningMap ρ ρ', p.comp (g'.comp i) = f := by
  -- An infinite index is `0`, which is not invertible.
  have : H.FiniteIndex := ⟨fun h ↦ NeZero.ne (H.index : k) (by simp [h])⟩
  have : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  have hH (h : H) (v : V) : g.toLinearMap (ρ h v) = ρ' h (g.toLinearMap v) :=
    IntertwiningMap.isIntertwining _ _ g h v
  refine ⟨⟨(H.index : k)⁻¹ • relNorm (linHom ρ ρ') H g.toLinearMap, fun a ↦
    LinearMap.ext fun v ↦ ?_⟩, IntertwiningMap.ext (LinearMap.ext fun u ↦ ?_)⟩
  · simp [relNorm_linHom_apply_comm ρ ρ' hH]
  · have hterm (q : G ⧸ H) : p (ρ' q.out (g (ρ q.out⁻¹ (i u)))) = f u := by
      rw [p.isIntertwining, ← i.isIntertwining, hg, ← f.isIntertwining]
      simp
    have hsum : p (relNorm (linHom ρ ρ') H g.toLinearMap (i u)) = H.index • f u := by
      rw [relNorm_linHom_apply, map_sum]
      simp [hterm, Subgroup.index_eq_card]
    simp [hsum, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ (NeZero.ne (H.index : k))]

end Representation
