/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Basic
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.LGroup
public import TauCeti.RepresentationTheory.Langlands.LGroup.ConjClass

/-!
# Unramified Arthur homomorphisms of a local field and their Satake classes

Let `L` be a nonarchimedean local field with Weil group `W_L`, and let `ψ` be an Arthur homomorphism
`W_L × SL₂(k) → G(k) ⋊ Q`. It is *unramified* if it is trivial on the inertia group. Then its value
at a lift `Φ` of the geometric Frobenius does not depend on `Φ`, and for a unit `u` of `k` the class
of `ψ(Φ, diag(u, u⁻¹))` under conjugation by `G(k)` is the *Satake class* of `ψ` at `u`. In practice
`u` is a square root of the number of elements of the residue field of `L`. The choice of the square
root matters: `ψ(Φ, diag(-u, -u⁻¹))` is the product of `ψ(Φ, diag(u, u⁻¹))` and the value of `ψ` at
the central element `-1` of `SL₂`. The Satake classes at `u` and `u⁻¹` are equal.

The degree `TauCeti.ClassFieldTheory.weilDegree` is normalized by the arithmetic Frobenius, so the
lifts of the geometric Frobenius are the elements of degree `-1`.

## Main definitions

* `TauCeti.Langlands.LArthurHom.IsUnramified`: unramified Arthur homomorphisms.
* `TauCeti.Langlands.LArthurHom.IsFrobeniusSemisimple`: the values at the lifts of the geometric
  Frobenius are semisimple.
* `TauCeti.Langlands.LArthurHom.satakeClass`: the Satake class.

## Main results

* `TauCeti.Langlands.LArthurHom.IsUnramified.satakeClass_eq_mk`: the Satake class is computed by
  every lift of the geometric Frobenius.
* `TauCeti.Langlands.LArthurHom.IsUnramified.right_satakeClass`: its component in `Q`.
* `TauCeti.Langlands.LArthurHom.IsUnramified.isSemisimple_satakeClass_iff`: it is semisimple exactly
  when `ψ` is Frobenius-semisimple.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §1.2.
* A. Borel, *Automorphic L-functions*, §6.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.ClassFieldTheory Matrix.SpecialLinearGroup WithConv
open scoped MatrixGroups

namespace TauCeti.Langlands.LArthurHom

universe u

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type*} [Group Q]
  {ρ : Q →* Aut H} {η : WeilGroup L →* Q}

/-- An Arthur homomorphism of `W_L` is **unramified** if it is trivial on the inertia group. -/
def IsUnramified (ψ : LArthurHom ρ η) : Prop :=
  ∀ σ : inertiaSubgroup L, ψ.weil (inertiaToWeil L σ) = 1

/-- The definition of unramified Arthur homomorphisms. -/
theorem isUnramified_iff {ψ : LArthurHom ρ η} :
    ψ.IsUnramified ↔ ∀ σ : inertiaSubgroup L, ψ.weil (inertiaToWeil L σ) = 1 :=
  .rfl

/-- An Arthur homomorphism is unramified exactly when it is trivial on the elements of degree `0`.
-/
theorem isUnramified_iff_ker_weilDegree_le {ψ : LArthurHom ρ η} :
    ψ.IsUnramified ↔ (weilDegree L).ker ≤ ψ.weil.ker := by
  rw [ker_weilDegree, ← range_inertiaToWeil, MonoidHom.range_le_ker_iff, MonoidHom.ext_iff]
  simp only [isUnramified_iff, MonoidHom.comp_apply, one_apply]

/-- Conjugation does not affect whether an Arthur homomorphism is unramified. -/
@[simp]
theorem isUnramified_smul_iff (g : WithConv (H →ₐ[k] k)) (ψ : LArthurHom ρ η) :
    (g • ψ).IsUnramified ↔ ψ.IsUnramified := by
  simp only [isUnramified_iff, weil_smul_apply, conj_eq_one_iff]

variable {ψ : LArthurHom ρ η}

/-- The value of an unramified Arthur homomorphism at `w` depends only on the degree of `w`. -/
theorem IsUnramified.weil_eq_of_weilDegree_eq (hψ : ψ.IsUnramified) {w w' : WeilGroup L}
    (h : weilDegree L w = weilDegree L w') : ψ.weil w = ψ.weil w' :=
  (ψ.weil.eq_iff).2 <| isUnramified_iff_ker_weilDegree_le.1 hψ <| (weilDegree L).eq_iff.1 h

variable (ψ) in
/-- **The Satake class** of an Arthur homomorphism of `W_L` at a unit `u` of `k`: the class of
`ψ(Φ, diag(u, u⁻¹))` under conjugation by `G(k)`, for a lift `Φ` of the geometric Frobenius. The
definition chooses a lift; if `ψ` is unramified, every lift gives the same class
(`TauCeti.Langlands.LArthurHom.IsUnramified.satakeClass_eq_mk`). -/
def satakeClass (u : kˣ) : LGroup.ConjClass ρ k :=
  .mk (ψ.toMonoidHom (Function.surjInv (surjective_weilDegree L) (.ofAdd (-1)),
    diag2nUnit zero_ne_one u))

/-- **The Satake class does not depend on the lift of Frobenius**: it is the class of
`ψ(Φ, diag(u, u⁻¹))` for every lift `Φ` of the geometric Frobenius. -/
theorem IsUnramified.satakeClass_eq_mk (hψ : ψ.IsUnramified) {Φ : WeilGroup L}
    (hΦ : weilDegree L Φ = .ofAdd (-1)) (u : kˣ) :
    ψ.satakeClass u = .mk (ψ.toMonoidHom (Φ, diag2nUnit zero_ne_one u)) := by
  rw [satakeClass, toMonoidHom_apply, toMonoidHom_apply, hψ.weil_eq_of_weilDegree_eq
    ((Function.surjInv_eq (surjective_weilDegree L) _).trans hΦ.symm)]

/-- The Satake class of an unramified Arthur homomorphism trivial on `SL₂` is the class of its value
at a lift of the geometric Frobenius. -/
theorem IsUnramified.satakeClass_ofWeil {φ : WeilGroup L →* LGroup ρ k}
    {hφ : ∀ w, (φ w).right = η w} (h : (ofWeil φ hφ).IsUnramified) {Φ : WeilGroup L}
    (hΦ : weilDegree L Φ = .ofAdd (-1)) (u : kˣ) : (ofWeil φ hφ).satakeClass u = .mk (φ Φ) := by
  rw [h.satakeClass_eq_mk hΦ, toMonoidHom_ofWeil_apply]

/-- The Satake class of an unramified Arthur homomorphism given by `s : SL₂ → G` is the class of
`(1, η Φ) s(diag(u, u⁻¹))`, for a lift `Φ` of the geometric Frobenius. -/
theorem IsUnramified.satakeClass_ofSl2 {s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2}
    {hs : ∀ (w : WeilGroup L) (x : SL(2, k)), Commute (inr (η w)) (LGroup.algebraicHom ρ s x)}
    (h : (ofSl2 s hs).IsUnramified) {Φ : WeilGroup L} (hΦ : weilDegree L Φ = .ofAdd (-1))
    (u : kˣ) : (ofSl2 s hs).satakeClass u =
      .mk (inr (η Φ) * LGroup.algebraicHom ρ s (diag2nUnit zero_ne_one u)) := by
  rw [h.satakeClass_eq_mk hΦ, toMonoidHom_ofSl2_apply]

/-- The Satake class lies in the component of Frobenius. -/
theorem IsUnramified.right_satakeClass (hψ : ψ.IsUnramified) {Φ : WeilGroup L}
    (hΦ : weilDegree L Φ = .ofAdd (-1)) (u : kˣ) : (ψ.satakeClass u).right = η Φ := by
  rw [hψ.satakeClass_eq_mk hΦ, InlConjClasses.right_mk, right_toMonoidHom]

variable (ψ)

/-- Conjugate Arthur homomorphisms have the same Satake class. -/
@[simp]
theorem satakeClass_smul (g : WithConv (H →ₐ[k] k)) (u : kˣ) :
    (g • ψ).satakeClass u = ψ.satakeClass u := by
  rw [satakeClass, toMonoidHom_smul_apply, InlConjClasses.mk_conj_inl, satakeClass]

/-- The Satake classes at `u` and `u⁻¹` are equal, by conjugation with the Weyl element of `SL₂`. -/
@[simp]
theorem satakeClass_inv (u : kˣ) : ψ.satakeClass u⁻¹ = ψ.satakeClass u := by
  obtain ⟨g, hg⟩ := ψ.exists_toMonoidHom_diag2nUnit_inv
  rw [satakeClass, hg, InlConjClasses.mk_conj_inl, satakeClass]

end CommRing

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type*} [Group Q]
  {ρ : Q →* Aut H} [Finite ρ.range] {η : WeilGroup L →* Q} {ψ : LArthurHom ρ η}

/-- An Arthur homomorphism of `W_L` is **Frobenius-semisimple** if its values at the lifts of the
geometric Frobenius are semisimple. -/
def IsFrobeniusSemisimple (ψ : LArthurHom ρ η) : Prop :=
  ∀ Φ : WeilGroup L, weilDegree L Φ = .ofAdd (-1) → LGroup.IsSemisimple (ψ.weil Φ)

/-- The definition of Frobenius-semisimple Arthur homomorphisms. -/
theorem isFrobeniusSemisimple_iff :
    ψ.IsFrobeniusSemisimple ↔
      ∀ Φ : WeilGroup L, weilDegree L Φ = .ofAdd (-1) → LGroup.IsSemisimple (ψ.weil Φ) :=
  .rfl

/-- Conjugation does not affect Frobenius-semisimplicity. -/
@[simp]
theorem isFrobeniusSemisimple_smul_iff (g : WithConv (H →ₐ[k] k)) (ψ : LArthurHom ρ η) :
    (g • ψ).IsFrobeniusSemisimple ↔ ψ.IsFrobeniusSemisimple := by
  simp only [isFrobeniusSemisimple_iff, weil_smul_apply, LGroup.isSemisimple_conj_iff]

/-- **The Satake class is semisimple** exactly when `ψ` is Frobenius-semisimple. -/
theorem IsUnramified.isSemisimple_satakeClass_iff (hψ : ψ.IsUnramified) (u : kˣ) :
    (ψ.satakeClass u).IsSemisimple ↔ ψ.IsFrobeniusSemisimple := by
  have h {Φ : WeilGroup L} (hΦ : weilDegree L Φ = .ofAdd (-1)) :
      (ψ.satakeClass u).IsSemisimple ↔ LGroup.IsSemisimple (ψ.weil Φ) := by
    rw [hψ.satakeClass_eq_mk hΦ, LGroup.ConjClass.isSemisimple_mk,
      isSemisimple_toMonoidHom_diag2nUnit_iff]
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree L (.ofAdd (-1))
  exact ⟨fun hs Φ' hΦ' ↦ (h hΦ').1 hs, fun hs ↦ (h hΦ).2 (hs Φ hΦ)⟩

end Field

end TauCeti.Langlands.LArthurHom
