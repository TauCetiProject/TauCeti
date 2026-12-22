/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Unitary
public import TauCeti.RingTheory.CentralIdempotent
import TauCeti.Algebra.MonoidAlgebra.Center
import TauCeti.Algebra.MonoidAlgebra.PositiveInvolution
import TauCeti.RepresentationTheory.Intertwining.Semilinear

/-!
# Central idempotents and transported inner products

Central idempotents of the real or complex group algebra act by orthogonal projections in
unitary representations. The same symmetry holds for a pairing transported through a
semilinear intertwiner: the coefficient map preserves central idempotents even when it
does not preserve complex conjugation. For a sesquilinear form invariant under the
representation, a conjugate-symmetric group-algebra element, in particular a central idempotent
of the complex group algebra, is self-adjoint
(`Representation.IsInvariantSesqForm.apply_asAlgebraHom_left`,
`Representation.IsInvariantSesqForm.apply_asAlgebraHom_left_of_mem_centralIdempotents`).

The transported pairing is the group-algebra part of `New.DescentPair.innerAt_groupAlgAction`
in `grh/src/New/OneLift/TestedForms.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/TestedForms.lean
-/

public section

open TauCeti
open scoped InnerProductSpace

namespace Representation

/-- In a unitary representation, a central idempotent acts by a symmetric idempotent operator.
No finiteness assumption on the group or the representation is needed. -/
theorem isSymmetricProjection_asAlgebraHom_of_mem_centralIdempotents
    {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (ρ : Representation 𝕜 G V) (hρ : ∀ g v w, ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {e : MonoidAlgebra 𝕜 G} (he : e ∈ centralIdempotents (MonoidAlgebra 𝕜 G)) :
    (ρ.asAlgebraHom e).IsSymmetricProjection := by
  refine ρ.isSymmetricProjection_asAlgebraHom hρ (fun g ↦ ?_)
    (isIdempotentElem_of_mem_centralIdempotents he)
  have h := congrArg (fun a : MonoidAlgebra 𝕜 G ↦ a.coeff g⁻¹)
    (star_eq_self_of_mem_centralIdempotents he)
  simpa only [MonoidAlgebra.coeff_star, inv_inv] using h.symm

/-- A central idempotent is symmetric for the pairing pulled back along a semilinear
intertwiner into a unitary representation. If the scalar map is an isomorphism, applying its
inverse to both sides gives the same equality for the conjugated sesquilinear pairing. -/
theorem inner_map_asAlgebraHom_eq_of_mem_centralIdempotents
    {R 𝕜 G V W : Type*} [CommRing R] [RCLike 𝕜] [Group G] [AddCommMonoid V] [Module R V]
    [SeminormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (ρ : Representation R G V) {τ : Representation 𝕜 G W} {σ : R →+* 𝕜}
    (f : V →ₛₗ[σ] W) (hf : ∀ g v, f (ρ g v) = τ g (f v))
    (hτ : ∀ g v w, ⟪τ g v, τ g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {e : MonoidAlgebra R G} (he : e ∈ centralIdempotents (MonoidAlgebra R G)) (v w : V) :
    ⟪f (ρ.asAlgebraHom e v), f w⟫_𝕜 = ⟪f v, f (ρ.asAlgebraHom e w)⟫_𝕜 := by
  have hc := mem_centralIdempotents.mp he
  have hc' : e ∈ Subalgebra.center R (MonoidAlgebra R G) :=
    Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp hc.2)
  have hmap : MonoidAlgebra.mapRingHom G σ e ∈ centralIdempotents (MonoidAlgebra 𝕜 G) :=
    mem_centralIdempotents.mpr ⟨hc.1.map _, Subring.mem_center_iff.mpr
      (Subalgebra.mem_center_iff.mp (MonoidAlgebra.mapRingHom_mem_center G σ hc'))⟩
  simp only [f.map_asAlgebraHom_apply_of_intertwines hf]
  exact (τ.isSymmetricProjection_asAlgebraHom_of_mem_centralIdempotents hτ hmap).isSymmetric
    (f v) (f w)

section SesqForm

variable {R G V : Type*} [CommRing R] [StarRing R] [Group G] [AddCommGroup V] [Module R V]
  {ρ : Representation R G V} {H : V →ₗ⋆[R] V →ₗ[R] R}

/-- **A conjugate-symmetric group-algebra element is self-adjoint for an invariant sesquilinear
form.** If `H` is invariant under `ρ` and `a(g⁻¹) = conj (a(g))` for every `g`, then
`H (ρ(a) x) y = H x (ρ(a) y)`. -/
theorem IsInvariantSesqForm.apply_asAlgebraHom_left (hH : IsInvariantSesqForm ρ H)
    {a : MonoidAlgebra R G} (ha : ∀ g, a.coeff g⁻¹ = star (a.coeff g)) (x y : V) :
    H (ρ.asAlgebraHom a x) y = H x (ρ.asAlgebraHom a y) := by
  have hsupp : ∀ g ∈ a.coeff.support, g⁻¹ ∈ a.coeff.support := fun g hg ↦ by
    rw [Finsupp.mem_support_iff, ha, star_ne_zero]
    exact Finsupp.mem_support_iff.mp hg
  simp only [asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smulₛₗ, LinearMap.smul_apply]
  refine Finset.sum_nbij' (·⁻¹) (·⁻¹) hsupp hsupp (by simp) (by simp) fun g _ ↦ ?_
  have hinv : H (ρ g x) y = H x (ρ g⁻¹ y) := by
    rw [← hH.apply g x (ρ g⁻¹ y), ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  simp [ha, hinv, starRingEnd_apply]

/-- **A central idempotent of the complex group algebra is self-adjoint for an invariant
sesquilinear form**: `H (ρ(e) x) y = H x (ρ(e) y)`. -/
theorem IsInvariantSesqForm.apply_asAlgebraHom_left_of_mem_centralIdempotents
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hH : IsInvariantSesqForm ρ H) {e : MonoidAlgebra ℂ G}
    (he : e ∈ centralIdempotents (MonoidAlgebra ℂ G)) (x y : V) :
    H (ρ.asAlgebraHom e x) y = H x (ρ.asAlgebraHom e y) := by
  refine hH.apply_asAlgebraHom_left (fun g ↦ ?_) x y
  have h := congrArg (fun a : MonoidAlgebra ℂ G ↦ a.coeff g⁻¹)
    (star_eq_self_of_mem_centralIdempotents he)
  simpa only [MonoidAlgebra.coeff_star, inv_inv] using h.symm

end SesqForm

end Representation
