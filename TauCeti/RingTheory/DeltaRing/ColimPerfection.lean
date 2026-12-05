/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import TauCeti.RingTheory.DeltaRing.Free

/-!
# The direct perfection of a `δ`-ring

For a `δ`-ring `A` with Frobenius lift `φ`, the direct limit `colim_φ A` of
`A → A → A → ⋯` along `φ` (`TauCeti.DeltaRing.colimPerfection`) is built from Mathlib's
`DirectLimit`, with transition maps `φ ^ (j - i)` from stage `i` to stage `j`. Write
`of n : A → colim_φ A` for the map from the `n`-th stage, so that `of (n + 1) (φ x) = of n x`.
Since `φ` commutes with `δ` (`TauCeti.DeltaRing.delta_frobenius`), the stagewise `δ` is
compatible with the transition maps, so `colim_φ A` is a `δ`-ring and each `of n` is a
`δ`-map. Its Frobenius lift is stagewise; it is bijective, with inverse the shift
`of n x ↦ of (n + 1) x`, so `colim_φ A` is a perfect `δ`-ring.

By Remark 2.27 of Bhatt and Scholze, `colim_φ` is left adjoint to the inclusion of perfect
`δ`-rings into `δ`-rings. This file proves the bijection on hom-sets of that adjunction: for a
perfect `δ`-ring `P`, composing with `of 0` is a bijection from `δ`-maps `colim_φ A → P` to
`δ`-maps `A → P` (`TauCeti.DeltaRing.colimPerfection.lift`). The inverse sends `g` to
`of n x ↦ φ⁻ⁿ (g x)`. Naturality of this bijection in `A` and `P` is not stated here. The right
adjoint `lim_φ` is `TauCeti.DeltaRing.limPerfection`.

## Main definitions

* `TauCeti.DeltaRing.colimPerfection p A`: the direct perfection `colim_φ A`, with its
  `δ`-structure `TauCeti.DeltaRing.colimPerfection.instDeltaRing`.
* `TauCeti.DeltaRing.colimPerfection.of p A n`: the map `A →+* colim_φ A` from the `n`-th stage.
* `TauCeti.DeltaRing.colimPerfection.lift`: the hom-set bijection of the adjunction.
* `TauCeti.DeltaRing.colimPerfection.ofZeroEquiv`: for perfect `A`, the zeroth stage map is an
  isomorphism `A ≃+* colim_φ A`.

## Main results

* `TauCeti.DeltaRing.colimPerfection.isDeltaMap_of`: the stage maps are `δ`-maps.
* `TauCeti.DeltaRing.colimPerfection.frobenius_of`: the Frobenius lift is stagewise.
* `TauCeti.DeltaRing.colimPerfection.isPerfect`: `colim_φ A` is perfect.
* `TauCeti.DeltaRing.colimPerfection.frobeniusEquiv_symm_of`: the inverse of its Frobenius lift
  is the shift.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Definition 2.26 and Remark 2.27.
-/

public section

namespace TauCeti.DeltaRing

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A]

/-- The transition map `φ ^ (j - i) : A →+* A` from stage `i` to stage `j` of the system
`A → A → A → ⋯` along the Frobenius lift `φ`. -/
noncomputable def colimPerfectionMap (i j : ℕ) (_ : i ≤ j) : A →+* A :=
  frobenius p A ^ (j - i)

variable {p A} in
/-- The transition map from stage `i` to stage `j` is the `(j - i)`-fold iterate of `φ`. -/
theorem colimPerfectionMap_apply (i j : ℕ) (h : i ≤ j) (x : A) :
    colimPerfectionMap p A i j h x = (frobenius p A)^[j - i] x := by
  rw [colimPerfectionMap, RingHom.coe_pow]

/-- The iterates of `φ` form a directed system. -/
instance instDirectedSystemColimPerfectionMap :
    DirectedSystem (fun _ : ℕ ↦ A) (colimPerfectionMap p A · · ·) where
  map_self i x := by rw [colimPerfectionMap_apply, Nat.sub_self, Function.iterate_zero_apply]
  map_map k j i hij hjk x := by
    rw [colimPerfectionMap_apply, colimPerfectionMap_apply, colimPerfectionMap_apply,
      ← Function.iterate_add_apply, Nat.sub_add_sub_cancel hjk hij]

/-- The **direct perfection** `colim_φ A` of a `δ`-ring: the direct limit of
`A → A → A → ⋯` along the Frobenius lift `φ`. -/
def colimPerfection : Type _ :=
  DirectLimit (fun _ : ℕ ↦ A) (colimPerfectionMap p A)

namespace colimPerfection

noncomputable instance instCommRing : CommRing (colimPerfection p A) :=
  inferInstanceAs (CommRing (DirectLimit (fun _ : ℕ ↦ A) (colimPerfectionMap p A)))

/-- The map `A →+* colim_φ A` from the `n`-th stage. -/
noncomputable def of (n : ℕ) : A →+* colimPerfection p A :=
  DirectLimit.Ring.of (fun _ : ℕ ↦ A) (colimPerfectionMap p A) n

variable {p A}

/-- Stage maps are compatible with the iterates of `φ`: `of j (φ^(j - i) x) = of i x`. -/
theorem of_iterate_frobenius {i j : ℕ} (h : i ≤ j) (x : A) :
    of p A j ((frobenius p A)^[j - i] x) = of p A i x := by
  rw [← colimPerfectionMap_apply i j h]
  exact DirectLimit.Ring.of_f (G := fun _ : ℕ ↦ A) (f := colimPerfectionMap p A) h x

/-- `of (n + 1) (φ x) = of n x`. -/
@[simp]
theorem of_succ_frobenius (n : ℕ) (x : A) : of p A (n + 1) (frobenius p A x) = of p A n x := by
  simpa using of_iterate_frobenius (Nat.le_succ n) x

/-- Every element of `colim_φ A` comes from some stage. -/
theorem exists_of (z : colimPerfection p A) : ∃ n x, of p A n x = z := by
  obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk _ z
  exact ⟨n, x, rfl⟩

/-- Two elements of `colim_φ A` come from a common stage. -/
theorem exists_of₂ (z w : colimPerfection p A) : ∃ n x y, of p A n x = z ∧ of p A n y = w := by
  obtain ⟨n, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ z w
  exact ⟨n, x, y, rfl, rfl⟩

/-- The stagewise `δ` on `colim_φ A`, `of n x ↦ of n (δ x)`; well defined since `φ` commutes
with `δ`. -/
noncomputable def deltaAux : colimPerfection p A → colimPerfection p A :=
  DirectLimit.map (colimPerfectionMap p A) (colimPerfectionMap p A) (fun _ ↦ delta p)
    fun i j h x ↦ by
      rw [colimPerfectionMap_apply, colimPerfectionMap_apply]
      exact ((Function.Commute.iterate_right (f := delta p) (g := frobenius p A)
        delta_frobenius _).eq x).symm

/-- `deltaAux` is stagewise. -/
theorem deltaAux_of (n : ℕ) (x : A) : deltaAux (of p A n x) = of p A n (delta p x) :=
  (rfl)

variable (p A) in
/-- The `δ`-structure on `colim_φ A`, applying `δ` in each stage. -/
noncomputable instance instDeltaRing : DeltaRing p (colimPerfection p A) where
  delta := deltaAux
  delta_zero := by rw [← map_zero (of p A 0), deltaAux_of, delta_zero, map_zero]
  delta_one := by rw [← map_one (of p A 0), deltaAux_of, delta_one, map_zero]
  delta_add z w := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_of₂ z w
    rw [← map_add, deltaAux_of, deltaAux_of, deltaAux_of, delta_add, map_add, map_add,
      map_addCorrection]
  delta_mul z w := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_of₂ z w
    rw [← map_mul, deltaAux_of, deltaAux_of, deltaAux_of, delta_mul]
    simp only [map_add, map_mul, map_pow, map_natCast]

/-- `δ` on `colim_φ A` is stagewise. -/
@[simp]
theorem delta_of (n : ℕ) (x : A) : delta p (of p A n x) = of p A n (delta p x) :=
  (rfl)

variable (p A) in
/-- **The stage maps `A → colim_φ A` are `δ`-maps.** -/
theorem isDeltaMap_of (n : ℕ) : IsDeltaMap p (of p A n) :=
  ⟨fun x ↦ (delta_of n x).symm⟩

/-- The Frobenius lift of `colim_φ A` is stagewise. -/
@[simp]
theorem frobenius_of (n : ℕ) (x : A) :
    frobenius p (colimPerfection p A) (of p A n x) = of p A n (frobenius p A x) :=
  ((isDeltaMap_of p A n).map_frobenius x).symm

/-- `φ (of (n + 1) x) = of n x`. -/
theorem frobenius_of_succ (n : ℕ) (x : A) :
    frobenius p (colimPerfection p A) (of p A (n + 1) x) = of p A n x := by
  rw [frobenius_of, of_succ_frobenius]

variable (p A) in
/-- The shift `of n x ↦ of (n + 1) x` on `colim_φ A`. -/
private noncomputable def shift : colimPerfection p A →+* colimPerfection p A :=
  DirectLimit.Ring.lift (fun _ : ℕ ↦ A) (colimPerfectionMap p A) _ (fun n ↦ of p A (n + 1))
    fun i j h x ↦ by
      rw [colimPerfectionMap_apply, ← Nat.add_sub_add_right j 1 i]
      exact of_iterate_frobenius (Nat.succ_le_succ h) x

private theorem shift_of (n : ℕ) (x : A) : shift p A (of p A n x) = of p A (n + 1) x :=
  (rfl)

variable (p A) in
/-- **`colim_φ A` is a perfect `δ`-ring**: its Frobenius lift is bijective, with inverse the
shift `of n x ↦ of (n + 1) x`. -/
theorem isPerfect : IsPerfect p (colimPerfection p A) := by
  refine isPerfect_iff.2 (Function.bijective_iff_has_inverse.2 ⟨shift p A, fun z ↦ ?_, fun z ↦ ?_⟩)
  · obtain ⟨n, x, rfl⟩ := exists_of z
    rw [frobenius_of, shift_of, of_succ_frobenius]
  · obtain ⟨n, x, rfl⟩ := exists_of z
    rw [shift_of, frobenius_of_succ]

/-- The inverse of the Frobenius lift of `colim_φ A` is the shift `of n x ↦ of (n + 1) x`. -/
@[simp]
theorem frobeniusEquiv_symm_of (n : ℕ) (x : A) :
    (isPerfect p A).frobeniusEquiv.symm (of p A n x) = of p A (n + 1) x := by
  rw [RingEquiv.symm_apply_eq, IsPerfect.frobeniusEquiv_apply, frobenius_of_succ]

section Lift

variable {P : Type*} [CommRing P] [DeltaRing p P] (hP : IsPerfect p P)

/-- `φ⁻ⁿ` undoes `φⁿ` in a perfect `δ`-ring. -/
private theorem iterate_frobeniusEquiv_symm_iterate_frobenius (n : ℕ) (y : P) :
    hP.frobeniusEquiv.symm^[n] ((frobenius p P)^[n] y) = y :=
  Function.LeftInverse.iterate (hP.frobeniusEquiv_symm_frobenius) n y

/-- The ring homomorphism `of n x ↦ g (φ⁻ⁿ x)` out of `colim_φ A`, for a `δ`-map `g : A → P` into
a perfect `δ`-ring. -/
private noncomputable def liftRingHom (g : A →+* P) (hg : IsDeltaMap p g) :
    colimPerfection p A →+* P :=
  DirectLimit.Ring.lift (fun _ : ℕ ↦ A) (colimPerfectionMap p A) P
    (fun n ↦ ((hP.frobeniusEquiv.symm : P →+* P) ^ n).comp g) fun i j h x ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [RingHom.comp_apply, RingHom.coe_pow, RingEquiv.coe_toRingHom,
        colimPerfectionMap_apply, Nat.add_sub_cancel_left]
      rw [(Function.Semiconj.iterate_right hg.map_frobenius m).eq x,
        Function.iterate_add_apply, iterate_frobeniusEquiv_symm_iterate_frobenius]

private theorem liftRingHom_of (g : A →+* P) (hg : IsDeltaMap p g) (n : ℕ) (x : A) :
    liftRingHom hP g hg (of p A n x) = hP.frobeniusEquiv.symm^[n] (g x) := by
  change (((hP.frobeniusEquiv.symm : P →+* P) ^ n).comp g) x = _
  rw [RingHom.comp_apply, RingHom.coe_pow]
  rfl

private theorem isDeltaMap_liftRingHom (g : A →+* P) (hg : IsDeltaMap p g) :
    IsDeltaMap p (liftRingHom hP g hg) := ⟨fun z ↦ by
  obtain ⟨n, x, rfl⟩ := exists_of z
  rw [delta_of, liftRingHom_of, liftRingHom_of, hg.map_delta,
    Function.Commute.iterate_right (f := delta p) hP.delta_frobeniusEquiv_symm n]⟩

/-- A `δ`-map `f : colim_φ A → P` into a perfect `δ`-ring is determined by its restriction to the
zeroth stage: `f (of n x) = φ⁻ⁿ (f (of 0 x))`. -/
private theorem apply_of_eq {f : colimPerfection p A →+* P} (hf : IsDeltaMap p f) (n : ℕ)
    (x : A) : f (of p A n x) = hP.frobeniusEquiv.symm^[n] (f (of p A 0 x)) := by
  rw [← of_iterate_frobenius (Nat.zero_le n) x, Nat.sub_zero,
    (Function.Semiconj.iterate_right (f := of p A n) (fun y ↦ (frobenius_of n y).symm) n).eq x,
    (Function.Semiconj.iterate_right hf.map_frobenius n).eq,
    iterate_frobeniusEquiv_symm_iterate_frobenius]

variable (p A) in
/-- **The hom-set bijection of the adjunction between `colim_φ` and the inclusion of perfect
`δ`-rings**: for a perfect `δ`-ring `P`, `δ`-maps `A → P` correspond to `δ`-maps
`colim_φ A → P`, by composing with the zeroth stage map (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Remark 2.27). Naturality in `A` and `P` is not stated here. -/
noncomputable def lift :
    {g : A →+* P // IsDeltaMap p g} ≃ {f : colimPerfection p A →+* P // IsDeltaMap p f} where
  toFun g := ⟨liftRingHom hP g.val g.property, isDeltaMap_liftRingHom hP g.val g.property⟩
  invFun f := ⟨f.val.comp (of p A 0), f.property.comp (isDeltaMap_of p A 0)⟩
  left_inv g := Subtype.ext (RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, liftRingHom_of, Function.iterate_zero_apply])
  right_inv f := Subtype.ext (RingHom.ext fun z ↦ by
    obtain ⟨n, x, rfl⟩ := exists_of z
    rw [liftRingHom_of, apply_of_eq hP f.property n x, RingHom.comp_apply])

/-- The `δ`-map `colim_φ A → P` attached to `g` sends `of n x` to `φ⁻ⁿ (g x)`. -/
@[simp]
theorem lift_apply_of (g : {g : A →+* P // IsDeltaMap p g}) (n : ℕ) (x : A) :
    (lift p A hP g).val (of p A n x) = hP.frobeniusEquiv.symm^[n] (g.val x) :=
  liftRingHom_of hP g.val g.property n x

/-- The `δ`-map `colim_φ A → P` attached to `g` extends `g` along the zeroth stage map. -/
theorem lift_apply_of_zero (g : {g : A →+* P // IsDeltaMap p g}) (x : A) :
    (lift p A hP g).val (of p A 0 x) = g.val x := by
  rw [lift_apply_of, Function.iterate_zero_apply]

/-- The `δ`-map `A → P` attached to `f : colim_φ A → P` is its restriction to the zeroth stage. -/
@[simp]
theorem lift_symm_apply (f : {f : colimPerfection p A →+* P // IsDeltaMap p f}) (x : A) :
    ((lift p A hP).symm f).val x = f.val (of p A 0 x) :=
  (rfl)

end Lift

section Perfect

variable (hA : IsPerfect p A)

/-- For a perfect `δ`-ring `A`, the `δ`-map `colim_φ A → A` extending the identity. -/
private noncomputable def retraction : colimPerfection p A →+* A :=
  (lift p A hA ⟨RingHom.id A, isDeltaMap_id p A⟩).val

private theorem retraction_of_zero (x : A) : retraction hA (of p A 0 x) = x :=
  lift_apply_of_zero hA _ x

private theorem of_zero_retraction (z : colimPerfection p A) :
    of p A 0 (retraction hA z) = z := by
  have h := (lift p A (isPerfect p A)).symm.injective (a₁ := ⟨(of p A 0).comp (retraction hA),
    (isDeltaMap_of p A 0).comp (lift p A hA ⟨RingHom.id A, isDeltaMap_id p A⟩).property⟩)
    (a₂ := ⟨RingHom.id _, isDeltaMap_id p _⟩) (Subtype.ext (RingHom.ext fun x ↦ by
      simp only [lift_symm_apply, RingHom.comp_apply, retraction_of_zero, RingHom.id_apply]))
  exact RingHom.congr_fun (congrArg Subtype.val h) z

/-- **For a perfect `δ`-ring `A`, the zeroth stage map is an isomorphism `A ≃+* colim_φ A`**: the
unit of the adjunction is an isomorphism on perfect `δ`-rings. -/
noncomputable def ofZeroEquiv : A ≃+* colimPerfection p A :=
  RingEquiv.ofRingHom (of p A 0) (retraction hA)
    (RingHom.ext (of_zero_retraction hA)) (RingHom.ext (retraction_of_zero hA))

/-- `ofZeroEquiv` is the zeroth stage map. -/
@[simp]
theorem ofZeroEquiv_apply (x : A) : ofZeroEquiv hA x = of p A 0 x :=
  (rfl)

/-- The inverse of `ofZeroEquiv` sends `of n x` to `φ⁻ⁿ x`. -/
@[simp]
theorem ofZeroEquiv_symm_of (n : ℕ) (x : A) :
    (ofZeroEquiv hA).symm (of p A n x) = hA.frobeniusEquiv.symm^[n] x :=
  lift_apply_of hA _ n x

end Perfect

end colimPerfection

end TauCeti.DeltaRing
