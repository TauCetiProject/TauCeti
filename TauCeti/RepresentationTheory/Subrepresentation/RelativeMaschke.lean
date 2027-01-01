/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.RelativeNorm
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Intertwining.Subgroup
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
complement of `W`. The same average turns an `H`-equivariant lift or extension of a `G`-equivariant
map into a `G`-equivariant one, over every commutative semiring in which the index is invertible
(`Representation.IntertwiningMap.exists_comp_comp_eq_of_isUnit_index`), and the projection is the
case of an extension of the identity of `W`.

## Main results

* `Subrepresentation.exists_equivariant_projection_of_neZero_index`: an `H`-equivariant projection
  onto a subrepresentation can be averaged to a `G`-equivariant one.
* `Representation.isSemisimpleRepresentation_of_comp_subtype`: a representation whose restriction
  to a subgroup of finite index invertible in `k` is semisimple is itself semisimple.
* `Representation.IntertwiningMap.exists_comp_comp_eq_of_isUnit_index`: an `H`-equivariant lift or
  extension of a `G`-equivariant map can be averaged to a `G`-equivariant one.
* `Representation.IntertwiningMap.exists_comp_comp_eq_of_apply_eq_smul`: the same if only `H ⊔ Z`
  has invertible index, for a subgroup `Z` that acts on both sides by the same scalars.

## References

* W. Gaschütz, *Über den Fundamentalsatz von Maschke zur Darstellungstheorie der endlichen
  Gruppen*, Math. Z. **56** (1952), 376–387.
* D. G. Higman, *Modules with a group of operators*, Duke Math. J. **21** (1954), 369–376, for
  relative projectivity and averaging over a transversal of a subgroup.
-/

public section

namespace Representation

variable {k G V : Type*} [Group G]

/-- **Averaging an intertwining map.** Let `H` be a subgroup of `G` whose index is invertible in the
commutative semiring `k`. If `g` is an `H`-equivariant map from `ρ` to `ρ'` such that `p ∘ g ∘ i` is
a `G`-equivariant map `f`, for `G`-equivariant maps `i` to `ρ` and `p` from `ρ'`, then some
`G`-equivariant map from `ρ` to `ρ'` has the same property. If `i` is the identity, this says that a
lift of `f` along `p` can be averaged, and if `p` is the identity, that an extension of `f` along
`i` can be averaged. -/
theorem IntertwiningMap.exists_comp_comp_eq_of_isUnit_index {U V' U' : Type*}
    [CommSemiring k] [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V]
    [AddCommMonoid V'] [Module k V'] [AddCommMonoid U'] [Module k U']
    {α : Representation k G U} {ρ : Representation k G V} {ρ' : Representation k G V'}
    {β : Representation k G U'} {H : Subgroup G} (hindex : IsUnit (H.index : k))
    (i : IntertwiningMap α ρ) (p : IntertwiningMap ρ' β) (f : IntertwiningMap α β)
    (g : IntertwiningMap (ρ.comp H.subtype) (ρ'.comp H.subtype)) (hg : ∀ u, p (g (i u)) = f u) :
    ∃ g' : IntertwiningMap ρ ρ', p.comp (g'.comp i) = f := by
  cases subsingleton_or_nontrivial k
  · have := Module.subsingleton k U'
    exact ⟨0, IntertwiningMap.ext (Subsingleton.elim _ _)⟩
  -- An infinite index is `0`, which is not invertible.
  have : H.FiniteIndex := ⟨fun h ↦ hindex.ne_zero (by simp [h])⟩
  have : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  obtain ⟨c, hc⟩ := hindex.exists_left_inv
  refine ⟨⟨c • relNorm (linHom ρ ρ') H g.toLinearMap, fun a ↦ LinearMap.ext fun v ↦ ?_⟩,
    IntertwiningMap.ext (LinearMap.ext fun u ↦ ?_)⟩
  · simp [relNorm_linHom_apply_comm ρ ρ' (IntertwiningMap.isIntertwining _ _ g)]
  · have hsum : p (relNorm (linHom ρ ρ') H g.toLinearMap (i u)) = H.index • f u := by
      have h := map_relNorm_of_forall_apply_eq (H := H) (linHom ρ ρ')
        (p.toLinearMap ∘ₗ LinearMap.applyₗ (i u)) (x := g.toLinearMap) fun a ↦ by
          simp [p.isIntertwining, ← i.isIntertwining, hg, f.isIntertwining]
      simpa [hg] using h
    simp [hsum, ← Nat.cast_smul_eq_nsmul k, smul_smul, hc]

/-- **Averaging an intertwining map modulo scalars.** Let `H` and `Z` be subgroups of `G` such that
the index of `H ⊔ Z` is invertible in `k`, and let `Z`, for instance the centre, act on `ρ` and `ρ'`
by the same scalars. If `g` is an `H`-equivariant map from `ρ` to `ρ'` such that `p ∘ g ∘ i` is a
`G`-equivariant map `f`, for `G`-equivariant maps `i` to `ρ` and `p` from `ρ'`, then some
`G`-equivariant map from `ρ` to `ρ'` has the same property. -/
theorem IntertwiningMap.exists_comp_comp_eq_of_apply_eq_smul {U V' U' : Type*}
    [CommSemiring k] [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V]
    [AddCommMonoid V'] [Module k V'] [AddCommMonoid U'] [Module k U']
    {α : Representation k G U} {ρ : Representation k G V} {ρ' : Representation k G V'}
    {β : Representation k G U'} {H Z : Subgroup G} {ω : Z → k}
    (hindex : IsUnit ((H ⊔ Z).index : k)) (hρ : ∀ (z : Z) v, ρ z v = ω z • v)
    (hρ' : ∀ (z : Z) v, ρ' z v = ω z • v)
    (i : IntertwiningMap α ρ) (p : IntertwiningMap ρ' β) (f : IntertwiningMap α β)
    (g : IntertwiningMap (ρ.comp H.subtype) (ρ'.comp H.subtype)) (hg : ∀ u, p (g (i u)) = f u) :
    ∃ g' : IntertwiningMap ρ ρ', p.comp (g'.comp i) = f := by
  obtain ⟨g₁, hg₁⟩ := g.exists_forall_apply_eq_of_apply_eq_smul hρ hρ'
  exact exists_comp_comp_eq_of_isUnit_index hindex i p f g₁ fun u ↦ by rw [hg₁, hg]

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
  obtain ⟨P, hP⟩ := IntertwiningMap.exists_comp_comp_eq_of_isUnit_index
    (NeZero.ne (H.index : k)).isUnit W.subtype (.id W.toRepresentation) (.id W.toRepresentation)
    ⟨π₀, fun h ↦ LinearMap.ext fun x ↦ Subtype.ext (hπH₀ h h.property x)⟩ fun x ↦ by
      simpa using hπid₀ x
  refine ⟨P.toLinearMap, fun x ↦ by simpa using congr($hP x), fun g x ↦ ?_⟩
  rw [IntertwiningMap.toLinearMap_apply, P.isIntertwining,
    Subrepresentation.coe_toRepresentation_apply, IntertwiningMap.toLinearMap_apply]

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
