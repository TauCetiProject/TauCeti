/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import TauCeti.Algebra.BigOperators.Pi
public import TauCeti.Algebra.Algebra.Pi
public import TauCeti.RingTheory.HopfAlgebroid.Hom
public import TauCeti.RingTheory.Invariant.Free

/-!
# The Hopf algebroid of a finite group action

Let a finite group `G` act on a commutative `k`-algebra `B` by `k`-algebra automorphisms. The
action groupoid of `G` on `S = Spec B` has objects `S` and arrows `S × G`. Its ring of functions on
the arrows is `G → B`. The source is `b ↦ (g ↦ b)`, the target is `b ↦ (g ↦ g • b)`, and the
composition of the arrows labelled `g` and `h` is labelled `g * h`.

The arrow-ring map `a ⊗ b ↦ (g ↦ a * g • b)` and the identity on the object ring define a
morphism of Hopf algebroids from `(B, B ⊗_k B)` to `(B, G → B)`. On spectra the direction reverses.

## Main definitions

* `TauCeti.CommHopfAlgebroid.action`: the Hopf algebroid `(B, G → B)`.
* `TauCeti.CommHopfAlgebroid.codiscreteToAction`: the morphism `(B, B ⊗_k B) → (B, G → B)`.

## Main results

* `TauCeti.CommHopfAlgebroid.action_mul` identifies composition of points with convolution.
* `TauCeti.CommHopfAlgebroid.action_comul_apply` computes comultiplication for the finite action.
* `TauCeti.CommHopfAlgebroid.codiscreteToAction_arr_bijective`: the arrow-ring map is bijective
  for a free finite action with invariant ring `k`.
* `TauCeti.CommHopfAlgebroid.codiscreteToAction_arr_bijective_of_isGaloisGroup`: the arrow-ring
  map is bijective if `B` is a field and `G` is a finite Galois group for `B` over `k`.

## References

* P. Deligne, *Catégories tannakiennes*, 1.14–1.15.
-/

public section

open TensorProduct

namespace TauCeti.CommHopfAlgebroid

open _root_.AlgHom (Pushout)

variable (k B G : Type*) [CommRing k] [CommRing B] [Algebra k B] [Group G] [MulSemiringAction G B]
  [SMulCommClass G k B]

/-- The target `b ↦ (g ↦ g • b)` of the action groupoid. -/
private def actionTarget : B →ₐ[k] (G → B) :=
  AlgHom.pi fun g ↦ MulSemiringAction.toAlgHom k B g

/-- The inverse `φ ↦ (g ↦ g • φ g⁻¹)` of the action groupoid. -/
private def actionAntipode : (G → B) →ₐ[k] (G → B) :=
  AlgHom.pi fun g ↦ (MulSemiringAction.toAlgHom k B g).comp (Pi.evalAlgHom k _ g⁻¹)

private theorem actionAntipode_apply (φ : G → B) (g : G) :
    actionAntipode k B G φ g = g • φ g⁻¹ :=
  (rfl)

private theorem actionTarget_apply (b : B) (g : G) : actionTarget k B G b g = g • b :=
  (rfl)

/-- Comultiplication pulls a function back along multiplication of the labels. -/
private noncomputable def actionComul [Finite G] :
    (G → B) →ₐ[k] Pushout (actionTarget k B G) (Pi.constAlgHom k G B) :=
  letI := Fintype.ofFinite G
  letI := Classical.decEq G
  (Pushout.piEquiv (actionTarget k B G) G).symm.toAlgHom.comp
    (AlgHom.pi fun h ↦ TauCeti.AlgHom.funLeft k (fun _ : G ↦ B) (· * h))

private theorem actionComul_coord [Fintype G] [DecidableEq G] (φ : G → B) :
    actionComul k B G φ =
      (Pushout.piEquiv (actionTarget k B G) G).symm (fun h g ↦ φ (g * h)) := by
  have he : (AlgHom.pi fun h ↦ TauCeti.AlgHom.funLeft k (fun _ : G ↦ B) (· * h)) φ =
      (fun h g ↦ φ (g * h)) := by
    funext h g
    rw [AlgHom.pi_apply, TauCeti.AlgHom.funLeft_apply]
  simp only [actionComul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, he]
  congr!

private theorem actionComul_apply [Fintype G] [DecidableEq G] (φ : G → B) :
    actionComul k B G φ =
      ∑ g : G, ∑ h : G,
        Pushout.inl (actionTarget k B G) (Pi.constAlgHom k G B) (Pi.single g (φ (g * h))) *
        Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B) (Pi.single h 1) := by
  rw [actionComul_coord, ← Finset.univ_sum_single_single (fun h g : G ↦ φ (g * h))]
  simp only [map_sum, Pushout.piEquiv_symm_single]
  rw [Finset.sum_comm]

private theorem actionComul_const [Finite G] (b : B) :
    actionComul k B G (Pi.constAlgHom k G B b) =
      Pushout.inl _ _ (Pi.constAlgHom k G B b) := by
  classical
  have := Fintype.ofFinite G
  rw [actionComul_coord, AlgEquiv.symm_apply_eq]
  funext h g
  simp only [Pushout.piEquiv_inl_apply, Pi.constAlgHom_apply, Function.const_apply]

private theorem actionComul_target [Finite G] (b : B) :
    actionComul k B G (actionTarget k B G b) =
      Pushout.inr _ _ (actionTarget k B G b) := by
  classical
  have := Fintype.ofFinite G
  rw [actionComul_coord, AlgEquiv.symm_apply_eq]
  funext h g
  simp only [Pushout.piEquiv_inr_apply, actionTarget_apply, mul_smul]

/-- Postcomposition with any algebra map gives the convolution of its restrictions. -/
private theorem comp_actionComul [Fintype G] [DecidableEq G] {R : Type*} [CommRing R]
    [Algebra k R] (p : Pushout (actionTarget k B G) (Pi.constAlgHom k G B) →ₐ[k] R) :
    p.comp (actionComul k B G) = AlgHom.piConvolution
      (p.comp (Pushout.inl _ _)) (p.comp (Pushout.inr _ _)) := by
  refine AlgHom.ext fun φ ↦ ?_
  simp only [AlgHom.comp_apply, actionComul_apply, map_sum, map_mul, AlgHom.piConvolution_apply]

private theorem lift_comp_actionComul [Fintype G] [DecidableEq G] {R : Type*} [CommRing R]
    [Algebra k R] (u v : (G → B) →ₐ[k] R)
    (h : u.comp (actionTarget k B G) = v.comp (Pi.constAlgHom k G B)) :
    (Pushout.lift u v h).comp (actionComul k B G) = AlgHom.piConvolution u v := by
  rw [comp_actionComul, Pushout.lift_comp_inl, Pushout.lift_comp_inr]

/-- A homomorphism on the composable pairs, applied to the comultiplication of `φ`. -/
private theorem lift_actionComul [Fintype G] [DecidableEq G] {R : Type*} [CommRing R]
    [Algebra k R] (u v : (G → B) →ₐ[k] R)
    (h : u.comp (actionTarget k B G) = v.comp (Pi.constAlgHom k G B)) (φ : G → B) :
    Pushout.lift u v h (actionComul k B G φ) =
      ∑ g : G, ∑ g' : G, u (Pi.single g (φ (g * g'))) * v (Pi.single g' 1) := by
  rw [← AlgHom.comp_apply, lift_comp_actionComul, AlgHom.piConvolution_apply]

private theorem actionAntipode_single [DecidableEq G] (g : G) (b : B) :
    actionAntipode k B G (Pi.single g b) = Pi.single g⁻¹ (g⁻¹ • b) := by
  funext x
  rw [actionAntipode_apply]
  have h := congrFun (Pi.single_comp_equiv (Equiv.inv G) g b) x
  simp only [Function.comp_apply, Equiv.inv_symm, Equiv.inv_apply] at h
  rw [h]
  exact Pi.apply_single (fun (i : G) (y : B) ↦ i • y) (fun i ↦ smul_zero i) g⁻¹ b x

/-- **The Hopf algebroid of the action groupoid** of a finite group `G` on `Spec B`: the ring of
functions on the arrows is `G → B`, the source is `b ↦ (g ↦ b)` and the target is
`b ↦ (g ↦ g • b)`. -/
noncomputable def action [Finite G] : CommHopfAlgebroid k B (G → B) where
  source := Pi.constAlgHom k G B
  target := actionTarget k B G
  counit := Pi.evalAlgHom k (fun _ : G ↦ B) 1
  comul := actionComul k B G
  antipode := actionAntipode k B G
  counit_comp_source := by ext; simp
  counit_comp_target := by ext; simp [actionTarget_apply]
  comul_comp_source := AlgHom.ext (actionComul_const k B G)
  comul_comp_target := by
    exact AlgHom.ext fun b ↦ actionComul_target k B G b
  antipode_comp_source := by ext; simp [actionTarget_apply, actionAntipode_apply]
  antipode_comp_target := by ext; simp [actionTarget_apply, actionAntipode_apply]
  lift_counit_id_comp_comul := by
    classical
    have := Fintype.ofFinite G
    refine AlgHom.ext fun φ ↦ ?_
    rw [AlgHom.comp_apply, lift_actionComul, Finset.sum_eq_single 1]
    · conv_rhs => rw [AlgHom.id_apply, ← Finset.univ_sum_single φ]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp [← Pi.single_mul_right]
    · intro g _ hg
      simp [hg.symm]
    · simp
  lift_id_counit_comp_comul := by
    classical
    have := Fintype.ofFinite G
    refine AlgHom.ext fun φ ↦ ?_
    rw [AlgHom.comp_apply, lift_actionComul]
    conv_rhs => rw [AlgHom.id_apply, ← Finset.univ_sum_single φ]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_eq_single 1]
    · have : actionTarget k B G 1 = 1 := map_one _
      simp [this]
    · intro g' _ hg'
      have : actionTarget k B G 0 = 0 := map_zero _
      simp [hg'.symm, this]
    · simp
  coassoc := by
    classical
    have := Fintype.ofFinite G
    rw [lift_comp_actionComul, lift_comp_actionComul, lift_comp_actionComul,
      comp_actionComul, AlgHom.piConvolution_assoc]
  lift_id_antipode_comp_comul := by
    classical
    have := Fintype.ofFinite G
    refine AlgHom.ext fun φ ↦ ?_
    rw [AlgHom.comp_apply, lift_actionComul, Finset.sum_comm]
    simp only [AlgHom.id_apply, actionAntipode_single, smul_one]
    ext x
    have swap (g h : G) := mul_comm (Pi.single h (φ (h * g)) : G → B) (Pi.single g⁻¹ 1)
    simp only [swap]
    refine (Equiv.sum_single_mul_single_apply (Equiv.inv G)
      (fun _ _ ↦ 1) (fun g h ↦ φ (h * g)) x).trans ?_
    simp
  lift_antipode_id_comp_comul := by
    classical
    have := Fintype.ofFinite G
    refine AlgHom.ext fun φ ↦ ?_
    rw [AlgHom.comp_apply, lift_actionComul]
    simp only [AlgHom.id_apply, actionAntipode_single]
    ext x
    refine (Equiv.sum_single_mul_single_apply (Equiv.inv G)
      (fun g h ↦ g⁻¹ • φ (g * h)) (fun _ _ ↦ 1) x).trans ?_
    simp [actionTarget_apply]

section Lemmas

variable [Finite G]

/-- The source of the action groupoid sends `b` to the constant function. -/
@[simp]
theorem action_source : (action k B G).source = Pi.constAlgHom k G B :=
  (rfl)

/-- The target of the arrow labelled `g` is given by the action of `g`. -/
@[simp]
theorem action_target_apply (b : B) (g : G) : (action k B G).target b g = g • b :=
  (rfl)

/-- The identity arrows are the arrows labelled `1`. -/
@[simp]
theorem action_counit : (action k B G).counit = Pi.evalAlgHom k (fun _ : G ↦ B) 1 :=
  (rfl)

/-- The inverse of the arrow labelled `g` is labelled `g⁻¹`, and functions are twisted by `g`. -/
@[simp]
theorem action_antipode_apply (φ : G → B) (g : G) : (action k B G).antipode φ g = g • φ g⁻¹ :=
  (rfl)

end Lemmas

/-- Composition of two composable points of the action groupoid is convolution. -/
-- Keep this explicit so that the general laws for `mul` still apply before expansion.
theorem action_mul [Fintype G] [DecidableEq G] {R : Type*} [CommRing R] [Algebra k R]
    (u v : (G → B) →ₐ[k] R)
    (h : u.comp (action k B G).target = v.comp (action k B G).source) :
    (action k B G).mul u v h = AlgHom.piConvolution u v := by
  rw [mul_def]
  -- The pushout depends on the source and target fields of `action`. Unfold them together
  -- with the comultiplication to apply the formula for the lift.
  exact lift_comp_actionComul k B G u v h

/-- Comultiplication sums over the pairs of labels whose product indexes the input. -/
theorem action_comul_apply [Fintype G] [DecidableEq G] (φ : G → B) :
    (action k B G).comul φ =
      ∑ g : G, ∑ h : G,
        Pushout.inl (action k B G).target (action k B G).source (Pi.single g (φ (g * h))) *
        Pushout.inr (action k B G).target (action k B G).source (Pi.single h 1) := by
  -- The fields `comul`, `source` and `target` reduce to `actionComul`, `Pi.constAlgHom` and
  -- `actionTarget`. The pushout depends on the latter two, so we unfold them together.
  simpa only [action] using! actionComul_apply k B G φ

section Codiscrete

open _root_.TauCeti.MulSemiringAction (tensorToPi)

private theorem tensorToPi_comp_source [Finite G] :
    ((tensorToPi k B G).restrictScalars k).comp (codiscrete k B).source =
      (action k B G).source.comp (.id k B) := by
  refine AlgHom.ext fun b ↦ funext fun g ↦ ?_
  simp [codiscrete_source]

private theorem tensorToPi_comp_target [Finite G] :
    ((tensorToPi k B G).restrictScalars k).comp (codiscrete k B).target =
      (action k B G).target.comp (.id k B) := by
  refine AlgHom.ext fun b ↦ funext fun g ↦ ?_
  simp [codiscrete_target]

/-- The Hopf algebroid morphism from `codiscrete k B` to `action k B G` has arrow-ring map
`B ⊗_k B → (G → B)`, `a ⊗ b ↦ (g ↦ a * g • b)`, and it is the identity on the objects. -/
noncomputable def codiscreteToAction [Finite G] : Hom (codiscrete k B) (action k B G) where
  obj := .id k B
  arr := (tensorToPi k B G).restrictScalars k
  arr_comp_source := tensorToPi_comp_source k B G
  arr_comp_target := tensorToPi_comp_target k B G
  counit_comp_arr := by
    refine AlgHom.ext fun z ↦ ?_
    simp [codiscrete_counit, MulSemiringAction.tensorToPi_apply_one]
  comul_comp_arr := by
    have hs : ((tensorToPi k B G).restrictScalars k).comp (codiscrete k B).source =
        (action k B G).source.comp (.id k B) :=
      tensorToPi_comp_source k B G
    have ht : ((tensorToPi k B G).restrictScalars k).comp (codiscrete k B).target =
        (action k B G).target.comp (.id k B) :=
      tensorToPi_comp_target k B G
    rw [← mul_def]
    refine codiscrete_hom_ext ?_ ?_
    · rw [mul_comp_source]
      simp only [AlgHom.comp_assoc, hs, AlgHom.comp_id, comul_comp_source]
    · rw [mul_comp_target]
      simp only [AlgHom.comp_assoc, ht, AlgHom.comp_id, comul_comp_target]

/-- The morphism `codiscreteToAction` is the identity on the objects. -/
@[simp]
theorem codiscreteToAction_obj [Finite G] : (codiscreteToAction k B G).obj = .id k B :=
  (rfl)

/-- On the arrows, `codiscreteToAction` is `MulSemiringAction.tensorToPi`. -/
@[simp]
theorem codiscreteToAction_arr_apply [Finite G] (z : B ⊗[k] B) :
    (codiscreteToAction k B G).arr z = tensorToPi k B G z :=
  (rfl)

/-- For a free action of a finite group with invariant ring `k`, the arrow-ring map of
`codiscreteToAction` is bijective. -/
theorem codiscreteToAction_arr_bijective [Finite G] [Algebra.IsInvariant k B G]
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤) :
    Function.Bijective (codiscreteToAction k B G).arr := by
  have h : ⇑(codiscreteToAction k B G).arr = tensorToPi k B G :=
    funext (codiscreteToAction_arr_apply k B G)
  rw [h]
  exact MulSemiringAction.tensorToPi_bijective hG

/-- If `B` is a field and `G` is a finite Galois group for `B` over the commutative ring `k`,
the arrow-ring map of `codiscreteToAction` is bijective. -/
theorem codiscreteToAction_arr_bijective_of_isGaloisGroup {k B : Type*} [CommRing k] [Field B]
    [Algebra k B] [MulSemiringAction G B] [hGal : IsGaloisGroup G k B] [Finite G] :
    Function.Bijective (codiscreteToAction k B G).arr := by
  have := hGal.isInvariant
  have := hGal.faithful
  exact codiscreteToAction_arr_bijective k B G fun _ hg ↦
    MulSemiringAction.span_range_smul_sub_eq_top_of_faithfulSMul hg

end Codiscrete

end TauCeti.CommHopfAlgebroid
