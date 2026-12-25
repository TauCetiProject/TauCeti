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
import Mathlib.LinearAlgebra.Transvection.Basic
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Normalizer
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Elliptic and irreducible representations

Let `V` be a nonzero finite-dimensional vector space over an algebraically closed field `k`. A
semisimple representation of a group on `V` is irreducible exactly when its image is an elliptic
subgroup of `GL(V)` (`Subgroup.IsEllipticIn`), that is, when the group of its automorphisms is
finite modulo the scalars. If the representation is irreducible, then its automorphisms are the
scalars by Schur's lemma, so the quotient is trivial. If `V = W ⊕ W'` is a sum of two nonzero
subrepresentations, then the automorphisms that are a scalar `t` on `W` and the identity on `W'`
form an infinite group that contains no central element except the identity. This second argument
needs only an infinite field, and `V` can have any dimension.

This is the case of the general linear group in the theory of elliptic Langlands parameters. In
particular a sum of two characters is not elliptic. Semisimplicity cannot be omitted: the
representation of the group of invertible upper triangular matrices on `k²` is reducible, but its
automorphisms are the scalars.

## Main results

* `Representation.IsIrreducible.centralizer_range_asGroupHom`: Schur's lemma as the statement that
  the centralizer of the image is the centre.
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

/-- **Schur's lemma for the image.** The centralizer of the image of an irreducible representation
is the centre of the general linear group. -/
theorem IsIrreducible.centralizer_range_asGroupHom [IsAlgClosed k] [FiniteDimensional k V]
    (h : ρ.IsIrreducible) :
    centralizer (ρ.asGroupHom.range : Set (V →ₗ[k] V)ˣ) = center (V →ₗ[k] V)ˣ :=
  ρ.centralizer_range_asGroupHom_of_span_range_eq_top (span_range_eq_top_of_isIrreducible h)

/-- The torus of the automorphisms that are the scalar `t` on the range of an idempotent `p` and the
identity on its kernel. -/
private noncomputable def idempotentTorus {p : Module.End k V} (hp : IsIdempotentElem p) :
    kˣ →* (V →ₗ[k] V)ˣ :=
  MonoidHom.toHomUnits
    { toFun t := (t : k) • p + (1 - p)
      map_one' := by simp
      map_mul' s t := by
        simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, hp.eq,
          mul_one, one_mul, sub_self, Units.val_mul]
        module }

private theorem idempotentTorus_apply {p : Module.End k V} (hp : IsIdempotentElem p) (t : kˣ)
    (v : V) : (idempotentTorus hp t).val v = (t : k) • p v + (v - p v) := by
  simp [idempotentTorus]

/-- If the idempotent `p` is neither zero nor the identity, then only the identity of its torus is
central: the other elements do not commute with a transvection from the kernel to the range. -/
private theorem eq_one_of_idempotentTorus_mem_center {p : Module.End k V} (hp : IsIdempotentElem p)
    {v w : V} (hw : p w = w) (hw0 : w ≠ 0) (hv : p v ≠ v) {t : kˣ}
    (ht : idempotentTorus hp t ∈ center (V →ₗ[k] V)ˣ) : t = 1 := by
  have hv' : v ∉ LinearMap.range p := by
    rintro ⟨u, rfl⟩
    exact hv (LinearMap.congr_fun hp.eq u)
  obtain ⟨f, hfv, hf⟩ := (LinearMap.range p).exists_dual_map_eq_bot_of_notMem hv' inferInstance
  have hf' (x : V) : f (p x) = 0 :=
    (Submodule.mem_bot k).mp (hf ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self p x))
  have hfw : f w = 0 := hw ▸ hf' w
  let τ := LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.transvection hfw)
  have hτx (x : V) : τ.val x = x + f x • w := LinearEquiv.transvection.apply hfw x
  have h : τ.val ((idempotentTorus hp t).val v) = (idempotentTorus hp t).val (τ.val v) :=
    LinearMap.congr_fun (congrArg Units.val (mem_center_iff.mp ht τ)) v
  simp only [hτx, idempotentTorus_apply, map_add, map_smul, map_sub, hf', hw, smul_zero, sub_zero,
    zero_add] at h
  have key : ((t : k) - 1) • f v • w = 0 := by
    rw [← sub_eq_zero.mpr h.symm]
    module
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp key).resolve_right (smul_ne_zero hfv hw0)))

/-- Over an infinite field, if the image of a semisimple representation is elliptic, then each
subrepresentation is zero or everything. -/
theorem eq_bot_or_eq_top_of_isEllipticIn [Infinite k] [IsSemisimpleRepresentation ρ]
    (h : IsEllipticIn ρ.asGroupHom.range ⊤) (W : Subrepresentation ρ) : W = ⊥ ∨ W = ⊤ := by
  obtain ⟨P, hP, hPρ⟩ := Subrepresentation.exists_equivariant_projection W
  let p : Module.End k V := W.toSubmodule.subtype ∘ₗ P
  have hp : IsIdempotentElem p := LinearMap.ext fun v ↦ congrArg Subtype.val (hP (P v))
  have hcomm : (idempotentTorus hp).range ≤
      centralizer (ρ.asGroupHom.range : Set (V →ₗ[k] V)ˣ) := by
    rintro _ ⟨t, rfl⟩
    rw [mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    refine Units.ext (LinearMap.ext fun v ↦ ?_)
    have hv : p (ρ g v) = ρ g (p v) := hPρ g v
    simp only [Units.val_mul, mul_apply_eq_comp, idempotentTorus_apply, asGroupHom_apply, map_add,
      map_sub, map_smul, hv]
  by_contra! hW
  obtain ⟨w, hw, hw0⟩ := W.toSubmodule.exists_mem_ne_zero_of_ne_bot fun h0 ↦
    hW.1 (Subrepresentation.toSubmodule_injective h0)
  obtain ⟨v, hv⟩ := SetLike.exists_notMem_of_ne_top W.toSubmodule fun h1 ↦
    hW.2 (Subrepresentation.toSubmodule_injective h1)
  have hpv : p v ≠ v := fun hpv ↦ hv (hpv ▸ (P v).property)
  -- The torus of `p` commutes with the image and meets the centre trivially, so it is finite.
  have hbot : (center (V →ₗ[k] V)ˣ).comap (idempotentTorus hp) = ⊥ :=
    (eq_bot_iff_forall _).mpr fun _ ht ↦ eq_one_of_idempotentTorus_mem_center hp
      (congrArg Subtype.val (hP ⟨w, hw⟩)) hw0 hpv ht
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
