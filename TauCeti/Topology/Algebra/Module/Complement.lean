/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel

/-!
# Complemented submodules and continuous linear sections

Topological complementedness is preserved by continuous semilinear equivalences, allowing
continuous projections to be transported between different presentations of a module. It is also
preserved by restriction of scalars.
A continuous linear map is unchanged by the projection along its kernel onto a topological
complement of that kernel. The kernel of a continuous linear map restricting to an isomorphism
from a submodule onto the codomain is a topological complement of that submodule
(`ContinuousLinearMap.isTopCompl_ker_of_isInvertible_comp_subtypeL`).
A continuous linear quotient map admits a continuous linear section exactly when its kernel is
continuously complemented; the section is obtained by descending the complementary projection
through the quotient. An affine combination of continuous linear right inverses is again a
right inverse (`ContinuousLinearMap.rightInverse_smul_add_smul`).
A continuous linear functional taking a nonzero value on a vector `u` splits the space as the
product of the scalars and the kernel (`TauCeti.exists_homeomorph_prod_ker`).
For a `u`-invariant submodule `p` with topological complement `q`, the restriction of `u` to `p`
is inclusion into the ambient module, followed by `u`, then projection onto `p` along `q`
(`ContinuousLinearMap.restrict_eq_projectionOntoL_comp`). More generally, a continuous linear map
preserving both summands of a topological direct sum commutes with the projection onto one summand
along the other (`Submodule.projectionL_apply_of_mapsTo`, and
`Submodule.projectionOntoL_apply_of_mapsTo` for the projection valued in the summand).
-/

public section

namespace Submodule

section Map

variable {R S M N : Type*} [Ring R] [Ring S]
  [AddCommGroup M] [AddCommGroup N] [TopologicalSpace M] [TopologicalSpace N]
  [Module R M] [Module S N] {σ : R →+* S} {τ : S →+* R}
  [RingHomInvPair σ τ] [RingHomInvPair τ σ]

/-- A continuous semilinear equivalence carries a complemented submodule to a complemented
submodule. -/
theorem ClosedComplemented.map {p : Submodule R M} (hp : p.ClosedComplemented)
    (e : M ≃SL[σ] N) : (p.map e.toLinearMap).ClosedComplemented := by
  obtain ⟨P, hP⟩ := hp
  let ep := e.submoduleMap p
  refine ⟨ep.toContinuousLinearMap.comp (P.comp e.symm.toContinuousLinearMap), fun y ↦ ?_⟩
  simpa [ep] using congrArg ep (hP (ep.symm y))

/-- Complementedness is invariant under a continuous semilinear equivalence. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.closedComplemented_map_iff (e : M ≃SL[σ] N)
    (p : Submodule R M) : (p.map e.toLinearMap).ClosedComplemented ↔ p.ClosedComplemented := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e⟩
  have hmap : (p.map e.toLinearMap).map e.symm.toLinearMap = p := by
    ext x
    simp
  exact hmap ▸ h.map e.symm

end Map

section RestrictScalars

variable (R : Type*) {A M : Type*} [Ring R] [Ring A] [AddCommGroup M] [TopologicalSpace M]
  [Module R M] [Module A M] [SMul R A] [IsScalarTower R A M]

/-- A complemented submodule stays complemented after restricting scalars: a continuous
`A`-linear projection onto `p` is in particular a continuous `R`-linear one. -/
theorem ClosedComplemented.restrictScalars {p : Submodule A M} (hp : p.ClosedComplemented) :
    (p.restrictScalars R).ClosedComplemented := by
  obtain ⟨P, hP⟩ := hp
  exact ⟨ContinuousLinearMap.codRestrict
    (ContinuousLinearMap.restrictScalars R (p.subtypeL.comp P)) (p.restrictScalars R)
    fun x ↦ (P x).property, fun x ↦ Subtype.ext (congrArg Subtype.val (hP ⟨x, x.property⟩))⟩

end RestrictScalars

section Projection

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  {p q : Submodule R M}

/-- A continuous linear map preserving both summands of a topological direct sum `M = p ⊕ q`
commutes with the projection onto `p` along `q`. -/
theorem projectionL_apply_of_mapsTo (h : IsTopCompl p q) {f : M →L[R] M}
    (hp : Set.MapsTo f p p) (hq : Set.MapsTo f q q) (x : M) :
    p.projectionL q h (f x) = f (p.projectionL q h x) := by
  have hc : Commute (p.projectionL q h) f := by
    rw [ContinuousLinearMap.IsIdempotentElem.commute_iff (isIdempotentElem_projectionL h),
      range_projectionL, ker_projectionL]
    exact ⟨hp, hq⟩
  simpa only [mul_apply_eq_comp] using congr($hc.eq x)

/-- `Submodule.projectionL_apply_of_mapsTo` for the projection `projectionOntoL` valued in `p`: a
continuous linear map preserving both summands of a topological direct sum `M = p ⊕ q` commutes
with the projection onto `p` along `q`, acting on `p` by its restriction. -/
theorem projectionOntoL_apply_of_mapsTo (h : IsTopCompl p q) {f : M →L[R] M}
    (hp : Set.MapsTo f p p) (hq : Set.MapsTo f q q) (x : M) :
    p.projectionOntoL q h (f x) = f.restrict (fun _ hy ↦ hp hy) (p.projectionOntoL q h x) :=
  Subtype.ext <| by
    rw [ContinuousLinearMap.coe_restrict_apply, coe_projectionOntoL_apply,
      coe_projectionOntoL_apply]
    exact projectionL_apply_of_mapsTo h hp hq x

end Projection

end Submodule

namespace ContinuousLinearMap

open Topology

/-- The restriction of an invariant endomorphism `u` to a topologically complemented submodule `p`
factors as the projection onto `p` composed with `u` on `p.subtypeL`. -/
theorem restrict_eq_projectionOntoL_comp {R M : Type*} [Ring R] [TopologicalSpace M]
    [AddCommGroup M] [Module R M] (u : M →L[R] M) {p q : Submodule R M} (h : p.IsTopCompl q)
    (hu_maps : ∀ x ∈ p, u x ∈ p) :
    u.restrict hu_maps = (p.projectionOntoL q h).comp (u.comp p.subtypeL) := by
  refine ext fun x ↦ Subtype.ext ?_
  rw [coe_restrict_apply, comp_apply, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    Submodule.coe_projectionOntoL_apply]
  exact (Submodule.projectionL_apply_left h ⟨u x, hu_maps x x.property⟩).symm

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]

/-- A continuous linear map is unchanged by the projection along its kernel onto a topological
complement of that kernel. -/
theorem apply_projectionL_ker (f : E →L[R] F) {q : Submodule R E} (h : q.IsTopCompl f.ker)
    (x : E) : f (q.projectionL f.ker h x) = f x := by
  have hk : f (f.ker.projection q h.isCompl.symm x) = 0 :=
    LinearMap.mem_ker.mp (Submodule.projection_apply_mem _ x)
  simpa [hk] using congrArg f (Submodule.projection_add_projection_eq_self h.isCompl x)

/-- **A kernel complementing a submodule it is invertible on.** If a continuous linear map `f`
restricts to an isomorphism of topological modules from the submodule `p` onto its codomain, then
the kernel of `f` is a topological complement of `p`: the projection onto `p` along `ker f` is
`x ↦ (f|_p)⁻¹ (f x)`. For instance `p` may be finite-dimensional, and `f` given by finitely many
continuous linear functionals whose restrictions to `p` form a basis of its dual. -/
theorem isTopCompl_ker_of_isInvertible_comp_subtypeL {p : Submodule R E} {f : E →L[R] F}
    (hf : (f ∘L p.subtypeL).IsInvertible) : p.IsTopCompl f.ker := by
  obtain ⟨e, he⟩ := hf
  have hproj (x : p) : (e.symm.toContinuousLinearMap ∘L f) x = x := by
    have hx : e x = f x := by simpa using congr($he x)
    simp [← hx]
  have hker : (e.symm.toContinuousLinearMap ∘L f).ker = f.ker := by
    ext x
    simp
  simpa only [hker] using isTopCompl_of_proj hproj

variable [ContinuousSub E]

/-- A continuous linear quotient map admits a continuous linear right inverse if and only if its
kernel is continuously complemented. -/
theorem exists_rightInverse_iff_closedComplemented_ker (f : E →L[R] F) (hf : IsQuotientMap f) :
    (∃ s : F →L[R] E, Function.RightInverse s f) ↔ f.ker.ClosedComplemented := by
  refine ⟨fun ⟨s, hs⟩ ↦ f.closedComplemented_ker_of_rightInverse s hs, fun h ↦ ?_⟩
  obtain ⟨q, hq⟩ := h.exists_isTopCompl
  -- The projection onto `q` along `ker f` is constant on the fibres of `f`, so it descends
  -- through the quotient map `f` to the desired section.
  let g := q.projectionL f.ker hq.symm
  have hg : f.ker ≤ g.ker := (Submodule.ker_projectionL hq.symm).ge
  let s := f.toLinearMap.liftOfSurjective hf.surjective ⟨g.toLinearMap, hg⟩
  have hs (x : E) : s (f x) = g x := LinearMap.equivOfSurjective_apply hf.surjective hg
  refine ⟨⟨s, hf.continuous_iff.mpr (g.continuous.congr fun x ↦ (hs x).symm)⟩, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf.surjective y
  exact (congrArg f (hs x)).trans (f.apply_projectionL_ker hq.symm x)

/-- An affine combination `a • s + b • s'`, `a + b = 1`, of continuous linear right inverses of
`f` is again a right inverse of `f`. -/
theorem rightInverse_smul_add_smul {R E F : Type*} [CommSemiring R] [AddCommMonoid E]
    [Module R E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul R E]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F] {f : E →L[R] F} {s s' : F →L[R] E}
    (hs : Function.RightInverse s f) (hs' : Function.RightInverse s' f) {a b : R}
    (hab : a + b = 1) : Function.RightInverse (a • s + b • s') f := fun y ↦ by
  simp [hs y, hs' y, ← add_smul, hab]

end ContinuousLinearMap

namespace TauCeti

section KerProd

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [Module 𝕜 E] [ContinuousSMul 𝕜 E]

/-- **Coordinates along a vector** `u` on which a continuous linear functional `φ` takes the value
`L ≠ 0`, based at `p`: a homeomorphism `E ≃ₜ 𝕜 × ker φ` sending `x` to
`(φ (x - p), (x - p) - (φ (x - p) / L) • u)`, with inverse `y ↦ p + (y.1 / L) • u + y.2`. -/
theorem exists_homeomorph_prod_ker {φ : StrongDual 𝕜 E} {u : E} {L : 𝕜} (hu : φ u = L)
    (hL : L ≠ 0) (p : E) :
    ∃ e : E ≃ₜ 𝕜 × LinearMap.ker (φ : E →ₗ[𝕜] 𝕜), (∀ x, (e x).1 = φ (x - p)) ∧
      (∀ x, ((e x).2 : E) = (x - p) - (φ (x - p) / L) • u) ∧
      ∀ y, e.symm y = p + (y.1 / L) • u + y.2 := by
  let ψ : 𝕜 →L[𝕜] E := ContinuousLinearMap.toSpanSingleton 𝕜 (L⁻¹ • u)
  have hψ (r : 𝕜) : ψ r = (r / L) • u := by
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_smul, div_eq_mul_inv]
  have hψφ : Function.RightInverse ψ φ := fun r ↦ by
    rw [hψ, map_smul, hu, smul_eq_mul, div_mul_cancel₀ _ hL]
  refine ⟨(Homeomorph.subRight p).trans
    (ContinuousLinearEquiv.equivOfRightInverse φ ψ hψφ).toHomeomorph, fun x ↦ ?_, fun x ↦ ?_,
    fun y ↦ ?_⟩
  · simp only [Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      ContinuousLinearEquiv.fst_equivOfRightInverse, Homeomorph.coe_subRight]
  · simp only [Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      ContinuousLinearEquiv.snd_equivOfRightInverse, Homeomorph.coe_subRight, hψ]
  · simp only [Homeomorph.symm_trans_apply, ContinuousLinearEquiv.coe_symm_toHomeomorph,
      ContinuousLinearEquiv.equivOfRightInverse_symm_apply, hψ, Homeomorph.subRight_symm_apply]
    abel

end KerProd

end TauCeti
