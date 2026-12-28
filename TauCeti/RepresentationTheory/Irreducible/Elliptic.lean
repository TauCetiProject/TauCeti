/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.GroupTheory.Subgroup.Elliptic
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.LinearAlgebra.End.Idempotent
import TauCeti.RepresentationTheory.Normalizer
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Elliptic and irreducible representations

Let `V` be a nonzero finite-dimensional vector space over an algebraically closed field `k`. A
semisimple representation of a group on `V` is irreducible exactly when its image is an elliptic
subgroup of `GL(V)` (`Subgroup.IsEllipticIn`), that is, when the group of its automorphisms is
finite modulo the scalars. If the representation is irreducible, then its automorphisms are the
scalars by Schur's lemma (`Representation.IsIrreducible.centralizer_range_asGroupHom`), so the
quotient is trivial. If `V = W ⊕ W'` is a sum of two nonzero subrepresentations, then the
automorphisms that are a scalar `t` on `W` and the identity on `W'` form an infinite group that
contains no central element except the identity (`IsIdempotentElem.torus_mem_center_iff`). This
second argument needs only an infinite field, and `V` can have any dimension.

This is the case of the general linear group in the theory of elliptic Langlands parameters. In
particular a sum of two characters is not elliptic. Semisimplicity cannot be omitted: the
representation of the group of invertible upper triangular matrices on `k²` is reducible, but its
automorphisms are the scalars.

## Main results

* `Representation.eq_bot_or_eq_top_of_isEllipticIn`: over an infinite field, a semisimple
  representation with elliptic image has no proper nonzero subrepresentation.
* `Representation.isEllipticIn_range_asGroupHom_iff_isIrreducible`: for a semisimple representation
  elliptic means irreducible.

## References

* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §1.
-/

public section

open Subgroup

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- Over an infinite field, if the image of a semisimple representation is elliptic, then each
subrepresentation is zero or everything. -/
theorem eq_bot_or_eq_top_of_isEllipticIn [Infinite k] [IsSemisimpleRepresentation ρ]
    (h : IsEllipticIn ρ.asGroupHom.range ⊤) (W : Subrepresentation ρ) : W = ⊥ ∨ W = ⊤ := by
  obtain ⟨P, hP, hPρ⟩ := Subrepresentation.exists_equivariant_projection W
  let p : Module.End k V := W.toSubmodule.subtype ∘ₗ P
  have hpP (v : V) : p v = P v := by rw [LinearMap.comp_apply, Submodule.subtype_apply]
  have hpW (v : V) : p v ∈ W.toSubmodule := hpP v ▸ (P v).property
  have hpw {w : V} (hw : w ∈ W.toSubmodule) : p w = w := by rw [hpP, hP ⟨w, hw⟩]
  have hp : IsIdempotentElem p := LinearMap.IsProj.isIdempotentElem ⟨hpW, fun _ ↦ hpw⟩
  have hpρ (g : G) : Commute p (ρ g) := LinearMap.ext fun v ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hpP, hpP, hPρ]
  have hcomm : (hp.torus (S := k)).range ≤
      centralizer (ρ.asGroupHom.range : Set (V →ₗ[k] V)ˣ) := by
    rintro _ ⟨t, rfl⟩
    rw [mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, asGroupHom_apply, hp.val_torus]
    exact (((hpρ g).smul_left (t : k)).add_left ((Commute.one_left _).sub_left (hpρ g))).eq.symm
  by_contra! hW
  have h0 : p ≠ 0 := fun h0 ↦ hW.1 <| Subrepresentation.toSubmodule_injective <|
    (Submodule.eq_bot_iff _).mpr fun w hw ↦ by rw [← hpw hw, h0, LinearMap.zero_apply]
  have h1 : p ≠ 1 := fun h1 ↦ hW.2 <| Subrepresentation.toSubmodule_injective <|
    Submodule.eq_top_iff'.mpr fun v ↦ by simpa [h1] using hpW v
  -- The torus of `p` commutes with the image and meets the centre trivially, so it is finite.
  have hbot : (center (V →ₗ[k] V)ˣ).comap (hp.torus (S := k)) = ⊥ :=
    (eq_bot_iff_forall _).mpr fun _ ht ↦ (hp.torus_mem_center_iff h0 h1).mp ht
  have hfin := h.finiteIndex_comap_center hcomm le_top
  rw [hbot, finiteIndex_bot_iff] at hfin
  exact not_finite kˣ

/-- **For the general linear group, elliptic means irreducible.** A semisimple representation on a
nonzero finite-dimensional vector space over an algebraically closed field is irreducible exactly
when its image is an elliptic subgroup of the general linear group. -/
theorem isEllipticIn_range_asGroupHom_iff_isIrreducible [IsAlgClosed k] [FiniteDimensional k V]
    [Nontrivial V] [IsSemisimpleRepresentation ρ] :
    IsEllipticIn ρ.asGroupHom.range ⊤ ↔ ρ.IsIrreducible := by
  refine ⟨fun h ↦ { eq_bot_or_eq_top := eq_bot_or_eq_top_of_isEllipticIn h }, fun h ↦ ?_⟩
  exact isEllipticIn_of_centralizer_inf_le <| inf_le_left.trans h.centralizer_range_asGroupHom.le

end Representation
