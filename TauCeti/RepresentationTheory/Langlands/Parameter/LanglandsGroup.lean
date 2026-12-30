/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Topology
public import TauCeti.RepresentationTheory.Langlands.LGroup.Algebraic
public import TauCeti.RepresentationTheory.Langlands.Parameter.Basic

/-!
# Langlands parameters of `W × SL₂(K)` and of `W`

A Langlands parameter `TauCeti.Langlands.Parameter σ S` is a homomorphism from `W × S(K)`, where
`S` is an affine group over `K` given by its coordinate Hopf algebra. This file describes the
parameters for the two groups `S` that occur for a local field with Weil group `W`.

* If the field is nonarchimedean, then `S = SL₂`. The parameters are the continuous homomorphisms
  `W × SL₂(K) → G(K) ⋊ W` over `W` that have semisimple values on `W` and are algebraic on `SL₂(K)`.
  Here `SL₂(K)` is the group of matrices with its usual topology.
* If the field is archimedean, then `S` is the trivial group, with coordinate ring `K`. The
  parameters are the continuous homomorphisms `W → G(K) ⋊ W` over `W` with semisimple values. This
  holds more generally if the only homomorphism `S → G` is the trivial one, for example if `S = SL₂`
  and `G` is commutative.

## Main definitions

* `TauCeti.Langlands.Parameter.equivOfPoints`: parameters as homomorphisms from `W × P`, for a
  topological group `P` identified with `S(K)`.
* `TauCeti.Langlands.Parameter.sl2Equiv`: parameters as homomorphisms from `W × SL₂(K)`.
* `TauCeti.Langlands.Parameter.weilEquiv`: parameters as homomorphisms from `W`, if every
  homomorphism `S → G` is trivial.

## References

* A. Borel, *Automorphic L-functions*, §8.
* B. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, §3.2.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat
open scoped MatrixGroups

namespace TauCeti.Langlands.Parameter

universe u

variable {K : Type u} [Field K] [TopologicalSpace K] {H : _root_.CommHopfAlgCat.{u} K}
  {W : Type*} [Group W] [TopologicalSpace W] {σ : W →* Aut H} [Finite σ.range]

section Points

variable {S : _root_.CommHopfAlgCat.{u} K} {P : Type*} [Group P] [TopologicalSpace P]
  (e : WithConv (S →ₐ[K] K) ≃ₜ* P)

/-- Let the topological group `S(K)` be identified with `P` by `e`. Then the parameters with
auxiliary group `S` are the continuous homomorphisms `W × P → G(K) ⋊ W` over `W` with semisimple
values on `W`, whose restriction to `P` is given by a homomorphism `S → G` of affine groups. -/
def equivOfPoints : Parameter σ S ≃
    {f : W × P →ₜ* LGroup σ K // (∀ x, (f x).right = x.1) ∧
      (∀ w, LGroup.IsSemisimple (f (w, 1))) ∧
      ∃ s : H ⟶ S, ∀ p, f (1, p) = inl (BialgHom.mapDomain s.hom (e.symm p))} where
  toFun φ := ⟨φ.toContinuousMonoidHom.comp ((ContinuousMonoidHom.id W).prodMap (.ofClass e.symm)),
    fun _ ↦ φ.right_apply _, fun w ↦ by simpa using φ.isSemisimple w,
    φ.algebraicHom, fun _ ↦ φ.apply_one_left _⟩
  invFun f :=
    { f.val.comp ((ContinuousMonoidHom.id W).prodMap (.ofClass e)) with
      right_apply' _ := f.property.1 _
      isSemisimple' w := by simpa using f.property.2.1 w
      exists_algebraic' := f.property.2.2.imp fun s hs g ↦ by simpa using hs (e g) }
  left_inv φ := ext fun x ↦ congrArg φ (Prod.ext rfl (e.symm_apply_apply x.2))
  right_inv f := Subtype.ext <| ContinuousMonoidHom.ext fun x ↦ by simp

@[simp]
theorem coe_equivOfPoints_apply (φ : Parameter σ S) (x : W × P) :
    (equivOfPoints e φ).val x = φ (x.1, e.symm x.2) := (rfl)

@[simp]
theorem equivOfPoints_symm_apply (f) (x : W × WithConv (S →ₐ[K] K)) :
    (equivOfPoints (σ := σ) e).symm f x = f.val (x.1, e x.2) := (rfl)

end Points

/-- **Parameters of `W × SL₂(K)`.** The parameters with auxiliary group `SL₂` are the continuous
homomorphisms `W × SL₂(K) → G(K) ⋊ W` over `W` with semisimple values on `W` and with algebraic
restriction to `SL₂(K)`. -/
def sl2Equiv [IsTopologicalRing K] : Parameter σ (SpecialLinear.coordinateHopfAlgebra K 2) ≃
    {f : W × SL(2, K) →ₜ* LGroup σ K // (∀ x, (f x).right = x.1) ∧
      (∀ w, LGroup.IsSemisimple (f (w, 1))) ∧
      LGroup.IsAlgebraic ((f : W × SL(2, K) →* LGroup σ K).comp (MonoidHom.inr W SL(2, K)))} :=
  (equivOfPoints (SpecialLinear.pointsContinuousMulEquiv K K 2)).trans <|
    Equiv.subtypeEquivRight fun f ↦ and_congr_right' <| and_congr_right' <| by
      -- Compare the values of the two homomorphisms at each matrix `g`.
      rw [LGroup.isAlgebraic_iff]
      refine exists_congr fun s ↦ .trans (forall_congr' fun g ↦ ?_) MonoidHom.ext_iff.symm
      rw [eq_comm, SpecialLinear.pointsContinuousMulEquiv_symm_apply, LGroup.algebraicHom_apply]
      rfl

@[simp]
theorem coe_sl2Equiv_apply [IsTopologicalRing K]
    (φ : Parameter σ (SpecialLinear.coordinateHopfAlgebra K 2)) (x : W × SL(2, K)) :
    (sl2Equiv φ).val x = φ (x.1, (SpecialLinear.pointsMulEquiv (R := K) (A := K) 2).symm x.2) := by
  rw [sl2Equiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, coe_equivOfPoints_apply,
    SpecialLinear.pointsContinuousMulEquiv_symm_apply]

@[simp]
theorem sl2Equiv_symm_apply [IsTopologicalRing K] (f)
    (x : W × WithConv (SpecialLinear.coordinateHopfAlgebra K 2 →ₐ[K] K)) :
    (sl2Equiv (σ := σ)).symm f x =
      f.val (x.1, SpecialLinear.pointsMulEquiv (R := K) (A := K) 2 x.2) := by
  rw [sl2Equiv, Equiv.symm_trans_apply, equivOfPoints_symm_apply,
    Equiv.subtypeEquivRight_symm_apply_coe, SpecialLinear.pointsContinuousMulEquiv_apply]

section Weil

variable {S : _root_.CommHopfAlgCat.{u} K} [Subsingleton (H ⟶ S)]

/-- If every homomorphism `S → G` is trivial, then a parameter is trivial on `S(K)`. -/
@[simp]
theorem apply_one_left_of_subsingleton (φ : Parameter σ S) (g : WithConv (S →ₐ[K] K)) :
    φ (1, g) = 1 := by
  rw [apply_one_left, Subsingleton.elim φ.algebraicHom (_root_.CommHopfAlgCat.ofHom
    ((Bialgebra.unitBialgHom K S).comp (Bialgebra.counitBialgHom K H))),
    _root_.CommHopfAlgCat.hom_ofHom, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom,
    map_one]

/-- If every homomorphism `S → G` is trivial, then a parameter is determined by its restriction to
`W`. -/
theorem apply_eq_of_subsingleton (φ : Parameter σ S) (x : W × WithConv (S →ₐ[K] K)) :
    φ x = φ (x.1, 1) := by
  rw [apply_eq_mul, ← apply_one_left, apply_one_left_of_subsingleton, mul_one]

/-- **Parameters of `W`.** If every homomorphism `S → G` is trivial, for example if `S` is trivial,
then the parameters are the continuous homomorphisms `W → G(K) ⋊ W` over `W` with semisimple
values. -/
def weilEquiv : Parameter σ S ≃
    {r : W →ₜ* LGroup σ K //
      (∀ w, (r w).right = w) ∧ ∀ w, LGroup.IsSemisimple (r w)} where
  toFun φ := ⟨φ.toContinuousMonoidHom.comp (.inl W _), fun _ ↦ φ.right_apply _, φ.isSemisimple⟩
  invFun r :=
    { r.val.comp (.fst W _) with
      right_apply' _ := r.property.1 _
      isSemisimple' := r.property.2
      exists_algebraic' := ⟨_root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom K S).comp (Bialgebra.counitBialgHom K H)), fun g ↦ by
          rw [_root_.CommHopfAlgCat.hom_ofHom, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom,
            map_one]
          exact map_one r.val⟩ }
  left_inv φ := ext fun x ↦ (φ.apply_eq_of_subsingleton x).symm
  right_inv _ := rfl

@[simp]
theorem coe_weilEquiv_apply (φ : Parameter σ S) (w : W) : (weilEquiv φ).val w = φ (w, 1) := (rfl)

@[simp]
theorem weilEquiv_symm_apply (r) (x : W × WithConv (S →ₐ[K] K)) :
    (weilEquiv (σ := σ) (S := S)).symm r x = r.val x.1 := (rfl)

end Weil

end TauCeti.Langlands.Parameter
