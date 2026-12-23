/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Colimit.Ring.Iterate
public import TauCeti.RingTheory.DeltaRing.Free

/-!
# The direct perfection of a `δ`-ring

For a `δ`-ring `A` with Frobenius lift `φ`, the direct limit `colim_φ A` of
`A → A → A → ⋯` along `φ` (`TauCeti.DeltaRing.ColimPerfection`) is the iterate colimit
`RingHom.IterateColimit (frobenius p A)`, whose general API it uses. Write `mk n : A → colim_φ A`
for the map from the `n`-th stage (`RingHom.IterateColimit.mk`), so that
`mk (n + 1) (φ x) = mk n x`, and `of = mk 0`. Since `φ` commutes with `δ`
(`TauCeti.DeltaRing.delta_frobenius`), the stagewise `δ` is compatible with the transition maps,
so `colim_φ A` is a `δ`-ring and each `mk n` is a `δ`-map. Its Frobenius lift is the automorphism
`RingHom.IterateColimit.ringEquiv` induced by `φ`, so `colim_φ A` is a perfect `δ`-ring.

By Remark 2.27 of Bhatt and Scholze, `colim_φ` is left adjoint to the inclusion of perfect
`δ`-rings into `δ`-rings. This file proves the bijection on hom-sets of that adjunction: for a
perfect `δ`-ring `P`, composing with `of` is a bijection from `δ`-maps `colim_φ A → P` to
`δ`-maps `A → P` (`TauCeti.DeltaRing.ColimPerfection.lift`). The inverse sends `g` to
`mk n x ↦ φ⁻ⁿ (g x)`. It is natural in `A` and `P`: see
`TauCeti.DeltaRingCat.colimPerfectionAdjunction` for the adjunction of functors. The right adjoint
`lim_φ` is `TauCeti.DeltaRing.limPerfection`.

## Main definitions

* `TauCeti.DeltaRing.ColimPerfection p A`: the direct perfection `colim_φ A`, with its
  `δ`-structure `TauCeti.DeltaRing.ColimPerfection.instDeltaRing`.
* `TauCeti.DeltaRing.ColimPerfection.map`: the `δ`-map `colim_φ A → colim_φ B` induced by a `δ`-map
  `A → B`.
* `TauCeti.DeltaRing.ColimPerfection.lift`: the hom-set bijection of the adjunction.
* `TauCeti.DeltaRing.ColimPerfection.ofEquiv`: for perfect `A`, the canonical map is an
  isomorphism `A ≃+* colim_φ A`.

## Main results

* `TauCeti.DeltaRing.ColimPerfection.isDeltaMap_mk`: the stage maps are `δ`-maps.
* `TauCeti.DeltaRing.ColimPerfection.frobenius_eq_ringEquiv`: the Frobenius lift is the
  automorphism induced by `φ`.
* `TauCeti.DeltaRing.ColimPerfection.isPerfect`: `colim_φ A` is perfect.
* `TauCeti.DeltaRing.ColimPerfection.frobeniusEquiv_symm_mk`: the inverse of its Frobenius lift
  is the shift `mk n x ↦ mk (n + 1) x`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Definition 2.26 and Remark 2.27.
-/

public section

namespace TauCeti.DeltaRing

open RingHom (IterateColimit)
open RingHom.IterateColimit

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A]

/-- The **direct perfection** `colim_φ A` of a `δ`-ring: the direct limit of
`A → A → A → ⋯` along the Frobenius lift `φ`, the iterate colimit of `frobenius p A`. It is an
abbreviation so that it inherits the ring structure and the API of `RingHom.IterateColimit`. -/
abbrev ColimPerfection : Type _ :=
  (frobenius p A).IterateColimit

namespace ColimPerfection

variable {p A}

/-- The stagewise `δ` on `colim_φ A`, `mk n x ↦ mk n (δ x)`; well defined since `φ` commutes
with `δ`. -/
noncomputable def deltaAux : ColimPerfection p A → ColimPerfection p A :=
  DirectLimit.map (transition (frobenius p A)) (transition (frobenius p A)) (fun _ ↦ delta p)
    fun i j h x ↦ by
      rw [transition_apply, transition_apply]
      exact ((Function.Commute.iterate_right (f := delta p) (g := frobenius p A)
        delta_frobenius _).eq x).symm

/-- `deltaAux` is stagewise. -/
private theorem deltaAux_mk (n : ℕ) (x : A) :
    deltaAux (IterateColimit.mk (frobenius p A) n x) =
      IterateColimit.mk (frobenius p A) n (delta p x) := by
  rw [mk_def, mk_def, deltaAux, DirectLimit.map_def]

variable (p A) in
/-- The `δ`-structure on `colim_φ A`, applying `δ` in each stage. -/
noncomputable instance instDeltaRing : DeltaRing p (ColimPerfection p A) where
  delta := deltaAux
  delta_zero := by
    rw [← map_zero (IterateColimit.mk (frobenius p A) 0), deltaAux_mk, delta_zero, map_zero]
  delta_one := by
    rw [← map_one (IterateColimit.mk (frobenius p A) 0), deltaAux_mk, delta_one, map_zero]
  delta_add z w := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_eq_mk₂ z w
    rw [← map_add, deltaAux_mk, deltaAux_mk, deltaAux_mk, delta_add, map_add, map_add,
      map_addCorrection]
  delta_mul z w := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_eq_mk₂ z w
    rw [← map_mul, deltaAux_mk, deltaAux_mk, deltaAux_mk, delta_mul]
    simp only [map_add, map_mul, map_pow, map_natCast]

/-- `δ` on `colim_φ A` is stagewise. -/
@[simp]
theorem delta_mk (n : ℕ) (x : A) :
    delta p (IterateColimit.mk (frobenius p A) n x) =
      IterateColimit.mk (frobenius p A) n (delta p x) :=
  deltaAux_mk n x

/-- `δ` on `colim_φ A` commutes with the canonical map. -/
@[simp]
theorem delta_of (x : A) : delta p (of (frobenius p A) x) = of (frobenius p A) (delta p x) := by
  rw [← mk_zero, delta_mk]

variable (p A) in
/-- **The stage maps `A → colim_φ A` are `δ`-maps.** -/
theorem isDeltaMap_mk (n : ℕ) : IsDeltaMap p (IterateColimit.mk (frobenius p A) n) :=
  ⟨fun x ↦ (delta_mk n x).symm⟩

variable (p A) in
/-- **The canonical map `A → colim_φ A` is a `δ`-map.** -/
theorem isDeltaMap_of : IsDeltaMap p (of (frobenius p A)) :=
  ⟨fun x ↦ (delta_of x).symm⟩

/-- The Frobenius lift of `colim_φ A` is stagewise. -/
@[simp]
theorem frobenius_mk (n : ℕ) (x : A) :
    frobenius p (ColimPerfection p A) (IterateColimit.mk (frobenius p A) n x) =
      IterateColimit.mk (frobenius p A) n (frobenius p A x) :=
  ((isDeltaMap_mk p A n).map_frobenius x).symm

/-- The Frobenius lift of `colim_φ A` commutes with the canonical map. -/
@[simp]
theorem frobenius_of (x : A) :
    frobenius p (ColimPerfection p A) (of (frobenius p A) x) =
      of (frobenius p A) (frobenius p A x) :=
  ((isDeltaMap_of p A).map_frobenius x).symm

variable (p A) in
/-- The Frobenius lift of `colim_φ A` is the automorphism `RingHom.IterateColimit.ringEquiv`
induced by the Frobenius lift of `A`. -/
theorem frobenius_eq_ringEquiv :
    frobenius p (ColimPerfection p A) = (ringEquiv (frobenius p A) : _ →+* _) := by
  ext n x
  simp

variable (p A) in
/-- **`colim_φ A` is a perfect `δ`-ring**: its Frobenius lift is bijective, with inverse the
shift `mk n x ↦ mk (n + 1) x`. -/
theorem isPerfect : IsPerfect p (ColimPerfection p A) := by
  rw [isPerfect_iff, frobenius_eq_ringEquiv]
  exact (ringEquiv (frobenius p A)).bijective

/-- The inverse of the Frobenius lift of `colim_φ A` is the shift `mk n x ↦ mk (n + 1) x`. -/
@[simp]
theorem frobeniusEquiv_symm_mk (n : ℕ) (x : A) :
    (isPerfect p A).frobeniusEquiv.symm (IterateColimit.mk (frobenius p A) n x) =
      IterateColimit.mk (frobenius p A) (n + 1) x := by
  rw [RingEquiv.symm_apply_eq, IsPerfect.frobeniusEquiv_apply, frobenius_eq_ringEquiv,
    RingHom.coe_coe, ← ringEquiv_symm_mk, RingEquiv.apply_symm_apply]

/-- The inverse of the Frobenius lift of `colim_φ A` sends `of x` to `mk 1 x`. -/
@[simp]
theorem frobeniusEquiv_symm_of (x : A) :
    (isPerfect p A).frobeniusEquiv.symm (of (frobenius p A) x) =
      IterateColimit.mk (frobenius p A) 1 x := by
  rw [← mk_zero, frobeniusEquiv_symm_mk]

section Map

variable {B C : Type*} [CommRing B] [DeltaRing p B] [CommRing C] [DeltaRing p C]

/-- The map `colim_φ A → colim_φ B` applying a `δ`-map `f : A → B` in every stage. -/
noncomputable def map (f : A →+* B) (hf : IsDeltaMap p f) :
    ColimPerfection p A →+* ColimPerfection p B :=
  IterateColimit.map (frobenius p A) (frobenius p B) f fun x ↦ hf.map_frobenius x

@[simp]
theorem map_mk (f : A →+* B) (hf : IsDeltaMap p f) (n : ℕ) (x : A) :
    map f hf (IterateColimit.mk (frobenius p A) n x) =
      IterateColimit.mk (frobenius p B) n (f x) :=
  IterateColimit.map_mk _ _ n x

@[simp]
theorem map_of (f : A →+* B) (hf : IsDeltaMap p f) (x : A) :
    map f hf (of (frobenius p A) x) = of (frobenius p B) (f x) :=
  IterateColimit.map_of _ _ x

/-- The map induced by a `δ`-map is a `δ`-map. -/
theorem isDeltaMap_map (f : A →+* B) (hf : IsDeltaMap p f) : IsDeltaMap p (map f hf) :=
  ⟨fun z ↦ by
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    rw [delta_mk, map_mk, map_mk, delta_mk, hf.map_delta]⟩

variable (p A) in
@[simp]
theorem map_id : map (RingHom.id A) (isDeltaMap_id p A) = RingHom.id _ :=
  IterateColimit.map_id

theorem map_comp (g : B →+* C) (hg : IsDeltaMap p g) (f : A →+* B) (hf : IsDeltaMap p f) :
    map (g.comp f) (hg.comp hf) = (map g hg).comp (map f hf) :=
  hom_ext fun n ↦ RingHom.ext fun x ↦ by simp

end Map

section Lift

variable {P : Type*} [CommRing P] [DeltaRing p P] (hP : IsPerfect p P)

/-- `φ⁻ⁿ` undoes `φⁿ` in a perfect `δ`-ring. -/
private theorem iterate_frobeniusEquiv_symm_iterate_frobenius (n : ℕ) (y : P) :
    hP.frobeniusEquiv.symm^[n] ((frobenius p P)^[n] y) = y :=
  Function.LeftInverse.iterate (hP.frobeniusEquiv_symm_frobenius) n y

/-- The ring homomorphism `mk n x ↦ φ⁻ⁿ (g x)` out of `colim_φ A`, for a `δ`-map `g : A → P` into
a perfect `δ`-ring. -/
private noncomputable def liftRingHom (g : A →+* P) (hg : IsDeltaMap p g) :
    ColimPerfection p A →+* P :=
  RingHom.IterateColimit.lift (frobenius p A)
    (fun n ↦ ((hP.frobeniusEquiv.symm : P →+* P) ^ n).comp g) fun n x ↦ by
      simp only [RingHom.comp_apply, RingHom.coe_pow, RingHom.coe_coe,
        Function.iterate_succ_apply, hg.map_frobenius, IsPerfect.frobeniusEquiv_symm_frobenius]

private theorem liftRingHom_mk (g : A →+* P) (hg : IsDeltaMap p g) (n : ℕ) (x : A) :
    liftRingHom hP g hg (IterateColimit.mk (frobenius p A) n x) =
      hP.frobeniusEquiv.symm^[n] (g x) := by
  refine (lift_mk _ _ n x).trans ?_
  rw [RingHom.comp_apply, RingHom.coe_pow, RingHom.coe_coe]

private theorem isDeltaMap_liftRingHom (g : A →+* P) (hg : IsDeltaMap p g) :
    IsDeltaMap p (liftRingHom hP g hg) := ⟨fun z ↦ by
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  rw [delta_mk, liftRingHom_mk, liftRingHom_mk, hg.map_delta,
    Function.Commute.iterate_right (f := delta p) hP.delta_frobeniusEquiv_symm n]⟩

/-- A `δ`-map `f : colim_φ A → P` into a perfect `δ`-ring is determined by its restriction to the
zeroth stage: `f (mk n x) = φ⁻ⁿ (f (of x))`. -/
theorem apply_mk_eq {f : ColimPerfection p A →+* P} (hf : IsDeltaMap p f) (n : ℕ)
    (x : A) : f (IterateColimit.mk (frobenius p A) n x) =
      hP.frobeniusEquiv.symm^[n] (f (of (frobenius p A) x)) := by
  rw [of_eq_mk n x,
    (Function.Semiconj.iterate_right (f := IterateColimit.mk (frobenius p A) n)
      (fun y ↦ (frobenius_mk n y).symm) n).eq x,
    (Function.Semiconj.iterate_right hf.map_frobenius n).eq,
    iterate_frobeniusEquiv_symm_iterate_frobenius]

variable (p A) in
/-- **The hom-set bijection of the adjunction between `colim_φ` and the inclusion of perfect
`δ`-rings**: for a perfect `δ`-ring `P`, `δ`-maps `A → P` correspond to `δ`-maps
`colim_φ A → P`, by composing with the canonical map `RingHom.IterateColimit.of` (Bhatt and
Scholze, *Prisms and prismatic cohomology*, Remark 2.27). -/
noncomputable def lift :
    {g : A →+* P // IsDeltaMap p g} ≃ {f : ColimPerfection p A →+* P // IsDeltaMap p f} where
  toFun g := ⟨liftRingHom hP g.val g.property, isDeltaMap_liftRingHom hP g.val g.property⟩
  invFun f := ⟨f.val.comp (of (frobenius p A)),
    f.property.comp (isDeltaMap_of p A)⟩
  left_inv g := Subtype.ext (RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, ← mk_zero, liftRingHom_mk, Function.iterate_zero_apply])
  right_inv f := Subtype.ext (hom_ext fun n ↦ RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, liftRingHom_mk, apply_mk_eq hP f.property n x,
      RingHom.comp_apply])

/-- The `δ`-map `colim_φ A → P` attached to `g` sends `mk n x` to `φ⁻ⁿ (g x)`. -/
@[simp]
theorem lift_apply_mk (g : {g : A →+* P // IsDeltaMap p g}) (n : ℕ) (x : A) :
    (lift p A hP g).val (IterateColimit.mk (frobenius p A) n x) =
      hP.frobeniusEquiv.symm^[n] (g.val x) :=
  liftRingHom_mk hP g.val g.property n x

/-- The `δ`-map `colim_φ A → P` attached to `g` extends `g` along the canonical map. -/
@[simp]
theorem lift_apply_of (g : {g : A →+* P // IsDeltaMap p g}) (x : A) :
    (lift p A hP g).val (of (frobenius p A) x) = g.val x := by
  rw [← mk_zero, lift_apply_mk, Function.iterate_zero_apply]

/-- The `δ`-map `A → P` attached to `f : colim_φ A → P` is its restriction along the canonical
map. -/
@[simp]
theorem lift_symm_apply (f : {f : ColimPerfection p A →+* P // IsDeltaMap p f}) (x : A) :
    ((lift p A hP).symm f).val x = f.val (of (frobenius p A) x) :=
  (rfl)

end Lift

section Perfect

variable (hA : IsPerfect p A)

/-- **For a perfect `δ`-ring `A`, the canonical map is an isomorphism `A ≃+* colim_φ A`**: the
unit of the adjunction is an isomorphism on perfect `δ`-rings. -/
noncomputable def ofEquiv : A ≃+* ColimPerfection p A :=
  RingEquiv.ofBijective (of (frobenius p A)) (of_bijective_iff.2 hA.bijective)

/-- `ofEquiv` is the canonical map. -/
@[simp]
theorem ofEquiv_apply (x : A) : ofEquiv hA x = of (frobenius p A) x :=
  (rfl)

/-- The inverse of `ofEquiv` sends `mk n x` to `φ⁻ⁿ x`. -/
@[simp]
theorem ofEquiv_symm_mk (n : ℕ) (x : A) :
    (ofEquiv hA).symm (IterateColimit.mk (frobenius p A) n x) = hA.frobeniusEquiv.symm^[n] x := by
  rw [RingEquiv.symm_apply_eq, ofEquiv_apply, of_eq_mk n,
    Function.RightInverse.iterate hA.frobenius_frobeniusEquiv_symm n x]

/-- The inverse of `ofEquiv` is a left inverse of the canonical map. -/
@[simp]
theorem ofEquiv_symm_of (x : A) : (ofEquiv hA).symm (of (frobenius p A) x) = x := by
  rw [RingEquiv.symm_apply_eq, ofEquiv_apply]

end Perfect

end ColimPerfection

end TauCeti.DeltaRing
