/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.FiniteRange
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Admissible L-homomorphisms

Let `E` be a topological field of characteristic zero, and let `W` act on two affine groups `G₁` and
`G₂` over `E` through finite quotients. An L-homomorphism `(f, a)` from `G₁(E) ⋊ W` to `G₂(E) ⋊ W`
is *admissible* if its point homomorphism `ρ` takes semisimple values on `W`, that is, if
`ρ(1, w) = (a(w), w)` is semisimple for every `w`.

Equivalently, `ρ` maps semisimple elements to semisimple elements. So composites of admissible
L-homomorphisms are admissible, and an admissible L-homomorphism maps semisimple conjugacy classes
to semisimple conjugacy classes. For a single semisimple element `(h, w)` it is enough that
`ρ(1, w)` is semisimple, and this holds over every perfect field
(`TauCeti.Langlands.LHom.isSemisimple_pointHom`).

Admissibility is defined only in characteristic zero. In characteristic `p` the element `(1, w)` is
semisimple only if `w` acts with order prime to `p`
(`TauCeti.Langlands.LGroup.isSemisimple_inr_iff`), so the identity could fail the condition. The
condition itself does not mention the characteristic. `TauCeti.Langlands.LHom.IsAdmissible` is a
structure with `[CharZero E]` as a parameter, so it cannot be stated in positive characteristic.

## Main definitions

* `TauCeti.Langlands.LHom.IsAdmissible`: admissible L-homomorphisms.

## Main results

* `TauCeti.Langlands.LHom.isSemisimple_pointHom`: the point homomorphism preserves a semisimple
  element `(h, w)` if `ρ(1, w)` is semisimple and `E` is perfect.
* `TauCeti.Langlands.LHom.isAdmissible_iff_forall_isSemisimple`: an L-homomorphism is admissible
  exactly when its point homomorphism preserves semisimple elements.
* `TauCeti.Langlands.LHom.isAdmissible_of_forall_isSemisimplePoint`: if all points of `G₂` are
  semisimple, then every L-homomorphism is admissible.
* `TauCeti.Langlands.LHom.isAdmissible_id`, `TauCeti.Langlands.LHom.IsAdmissible.comp`,
  `TauCeti.Langlands.LHom.isAdmissible_smul_iff`, `TauCeti.Langlands.LHom.IsAdmissible.comap`:
  identities, composites, conjugates and pull-backs.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
-/

public section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B C : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C}

/-- **L-homomorphisms over a perfect field preserve semisimple elements** `x = (h, w)` for which
`ρ(1, w)` is semisimple. -/
theorem isSemisimple_pointHom [PerfectField E] [Finite σ.range] [Finite τ.range] (φ : LHom σ τ)
    {x : LGroup σ E} (hφ : LGroup.IsSemisimple (φ.pointHom (inr x.right)))
    (hx : LGroup.IsSemisimple x) : LGroup.IsSemisimple (φ.pointHom x) := by
  have hτ : (orderOf (τ x.right) : E) ≠ 0 := by
    simpa only [pointHom_right, right_inr] using hφ.natCast_orderOf_apply_right_ne_zero
  -- For the product `n` of the two orders, `w ^ n` acts trivially on both groups.
  set n := orderOf (σ x.right) * orderOf (τ x.right) with hn
  have hn0 : (n : E) ≠ 0 := by
    rw [hn, Nat.cast_mul]
    exact mul_ne_zero hx.natCast_orderOf_apply_right_ne_zero hτ
  have hσn : σ (x ^ n).right = 1 := by
    rw [pow_right, map_pow, hn, pow_mul, pow_orderOf_eq_one, one_pow]
  have hdecomp : x ^ n = inl (x ^ n).left * inr (x.right ^ n) := by
    rw [← pow_right, ← mk_eq_inl_mul_inr]
  have hcomm : Commute (inl (x ^ n).left : LGroup σ E) (inr (x.right ^ n)) :=
    (commute_inr_inl (by
      rw [← pow_right, MonoidHom.mem_ker.mp (ker_le_ker_pointsAction σ E hσn),
        MulAut.one_apply])).symm
  rw [← LGroup.isSemisimple_pow_iff hn0, ← map_pow, hdecomp, map_mul]
  refine .mul_of_commute ?_ ?_ (hcomm.map φ.pointHom)
  · rw [pointHom_inl, LGroup.isSemisimple_inl_iff]
    exact ((LGroup.isSemisimple_iff_of_map_right_eq_one hσn).mp (hx.pow n)).mapDomain _
  · rw [map_pow, map_pow]
    exact hφ.pow n

/-- **Admissible L-homomorphisms** over a topological field of characteristic zero. An
L-homomorphism is admissible if its point homomorphism takes semisimple values on `W`. -/
structure IsAdmissible [CharZero E] [Finite τ.range] (φ : LHom σ τ) : Prop where
  /-- The point homomorphism of an admissible L-homomorphism takes semisimple values on `W`. -/
  isSemisimple_pointHom_inr (w : W) : LGroup.IsSemisimple (φ.pointHom (inr w))

variable [CharZero E]

theorem isAdmissible_iff [Finite τ.range] {φ : LHom σ τ} :
    φ.IsAdmissible ↔ ∀ w : W, LGroup.IsSemisimple (φ.pointHom (inr w)) :=
  ⟨fun hφ ↦ hφ.isSemisimple_pointHom_inr, fun h ↦ ⟨h⟩⟩

/-- **Admissible L-homomorphisms preserve semisimple elements.** -/
theorem IsAdmissible.isSemisimple_pointHom [Finite σ.range] [Finite τ.range]
    {φ : LHom σ τ} (hφ : φ.IsAdmissible) {x : LGroup σ E} (hx : LGroup.IsSemisimple x) :
    LGroup.IsSemisimple (φ.pointHom x) :=
  φ.isSemisimple_pointHom (hφ.isSemisimple_pointHom_inr x.right) hx

/-- **The characterization of admissible L-homomorphisms.** An L-homomorphism is admissible exactly
when its point homomorphism preserves semisimple elements. -/
theorem isAdmissible_iff_forall_isSemisimple [Finite σ.range] [Finite τ.range] {φ : LHom σ τ} :
    φ.IsAdmissible ↔
      ∀ x : LGroup σ E, LGroup.IsSemisimple x → LGroup.IsSemisimple (φ.pointHom x) :=
  ⟨fun hφ _ ↦ hφ.isSemisimple_pointHom, fun h ↦ ⟨fun w ↦ h _ (LGroup.isSemisimple_inr w)⟩⟩

/-- If all points of the target group are semisimple, as for a torus, then every L-homomorphism is
admissible. -/
theorem isAdmissible_of_forall_isSemisimplePoint [Finite τ.range]
    (h : ∀ g : WithConv (B →ₐ[E] E), HopfAlgebra.IsSemisimplePoint g) (φ : LHom σ τ) :
    φ.IsAdmissible :=
  isAdmissible_iff.mpr fun _ ↦ LGroup.forall_isSemisimple_iff.mpr h _

/-- The L-homomorphism of an equivariant homomorphism of affine groups is admissible. -/
@[simp]
theorem isAdmissible_ofEquivariant [Finite τ.range] (f : B ⟶ A)
    (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom) :
    (ofEquivariant f hf).IsAdmissible := isAdmissible_iff.mpr fun w ↦ by
  rw [pointHom_ofEquivariant_apply, LGroup.map_inr]
  exact LGroup.isSemisimple_inr _

/-- **The identity is admissible.** -/
@[simp]
theorem isAdmissible_id [Finite σ.range] : (LHom.id σ).IsAdmissible :=
  isAdmissible_iff.mpr fun w ↦ by simp

/-- **Composites of admissible L-homomorphisms are admissible.** -/
theorem IsAdmissible.comp [Finite τ.range] [Finite υ.range] {ψ : LHom τ υ}
    {φ : LHom σ τ} (hψ : ψ.IsAdmissible) (hφ : φ.IsAdmissible) : (ψ.comp φ).IsAdmissible :=
  isAdmissible_iff.mpr fun w ↦ by
    rw [pointHom_comp]
    exact hψ.isSemisimple_pointHom (hφ.isSemisimple_pointHom_inr w)

/-- Conjugate L-homomorphisms are both admissible or both not admissible. -/
@[simp]
theorem isAdmissible_smul_iff [Finite τ.range] [SeparatelyContinuousMul (LGroup τ E)]
    (g : WithConv (B →ₐ[E] E)) (φ : LHom σ τ) : (g • φ).IsAdmissible ↔ φ.IsAdmissible := by
  simp only [isAdmissible_iff, pointHom_smul_apply, LGroup.isSemisimple_conj_iff]

section Comap

variable {W' : Type*} [Group W'] [TopologicalSpace W'] {ι : W' →ₜ* W}

/-- **Pull-backs of admissible L-homomorphisms are admissible.** This applies to inflation from
the Galois form to the Weil form and to restriction to a place. -/
theorem IsAdmissible.comap [Finite τ.range] {φ : LHom σ τ}
    (hφ : φ.IsAdmissible) : (φ.comap ι).IsAdmissible := isAdmissible_iff.mpr fun w ↦ by
  have hτ : (orderOf (τ (ι w)) : E) ≠ 0 := by
    simpa only [pointHom_right, right_inr] using
      (hφ.isSemisimple_pointHom_inr (ι w)).natCast_orderOf_apply_right_ne_zero
  have h := map_pointHom_comap_apply φ ι (inr w)
  rw [LGroup.map_inr] at h
  refine (LGroup.isSemisimple_map_iff_of_surjective (σ' := τ) (φ := 𝟙 B) (f := (ι : W' →* W))
    (x := (φ.comap ι).pointHom (inr w)) (fun _ ↦ by simp) Function.surjective_id ?_).mp ?_
  · rwa [pointHom_right, right_inr]
  · rw [h]
    exact hφ.isSemisimple_pointHom_inr (ι w)

end Comap

end TauCeti.Langlands.LHom
