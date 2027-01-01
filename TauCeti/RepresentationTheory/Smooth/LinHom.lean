/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Smoothness of the representation on linear maps, and of the units of a Galois extension

For representations `ρ` and `σ` of a topological group `G` on `V` and `W`, the group acts on the
linear maps `V →ₗ[k] W` by `ρ.linHom σ`. If `ρ` and `σ` are smooth and `V` is finitely generated,
then `ρ.linHom σ` is smooth: an element of `G` that fixes a finite set of generators of `V` and
their images under a linear map `f` also fixes `f`. Without the finiteness this fails, and one has
to pass to the smooth vectors.

The second result is that the action of `Gal(K/k)` on the units of an integral extension `K` of `k`
is smooth. Together the two results show that the group of points with values in `Kˣ` of a torus
with finitely generated character group is a discrete Galois module.

## Main results

* `Representation.instIsSmoothLinHom`: the representation on linear maps between smooth
  representations, with finitely generated source, is smooth.
* `Representation.instIsSmoothOfMulDistribMulActionGalUnits`: the representation of the Galois
  group on the units of an integral extension is smooth.
-/

public section

namespace Representation

section LinHom

variable {k G V W : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- The representation on the linear maps between two smooth representations is smooth if the
source is finitely generated. -/
instance instIsSmoothLinHom [Module.Finite k V] [IsSmooth ρ] [IsSmooth σ] :
    IsSmooth (ρ.linHom σ) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := V)
  let H : Subgroup G := ⨅ x ∈ s, ρ.stabilizer x ⊓ σ.stabilizer (f x)
  have hH : IsOpen (H : Set G) := by
    simp only [H, Subgroup.coe_iInf, Subgroup.coe_inf]
    exact s.finite_toSet.isOpen_biInter fun x _ ↦
      (IsSmooth.isOpen_stabilizer x).inter (IsSmooth.isOpen_stabilizer (f x))
  refine Subgroup.isOpen_mono (fun g hg ↦ ?_) hH
  refine mem_stabilizer.mpr (LinearMap.ext_on hs fun x hx ↦ ?_)
  have h (y : V) (hy : y ∈ s) : ρ g y = y ∧ σ g (f y) = f y := by
    have := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg y) hy
    simpa only [Subgroup.mem_inf, mem_stabilizer] using this
  have hx' : ρ g⁻¹ x = x := by
    conv_lhs => rw [← (h x hx).1]
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rw [linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, hx', (h x hx).2]

end LinHom

section Units

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra.IsIntegral k K]

/-- The Galois group of an integral extension `K / k` acts smoothly on the units of `K`. -/
instance instIsSmoothOfMulDistribMulActionGalUnits :
    IsSmooth (ofMulDistribMulAction (K ≃ₐ[k] K) Kˣ) := by
  refine ⟨fun a ↦ ?_⟩
  have h := stabilizer_isOpen_of_isIntegral (K := k) (a.toMul : K)
  convert h using 1
  ext g
  rw [SetLike.mem_coe, mem_stabilizer, ofMulDistribMulAction_apply_apply, SetLike.mem_coe,
    MulAction.mem_stabilizer_iff]
  exact ⟨fun h ↦ congrArg (fun b : Additive Kˣ ↦ (b.toMul : K)) h,
    fun h ↦ congrArg Additive.ofMul (Units.ext h)⟩

end Units

end Representation

end
