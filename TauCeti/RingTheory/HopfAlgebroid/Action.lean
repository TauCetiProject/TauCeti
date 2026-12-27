/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import TauCeti.RingTheory.HopfAlgebroid.Hom
public import TauCeti.RingTheory.Invariant.Free

/-!
# The Hopf algebroid of a finite group action

Let a finite group `G` act on a commutative `k`-algebra `B` by `k`-algebra automorphisms. The
action groupoid of `G` on `S = Spec B` has objects `S` and arrows `S × G`. Its ring of functions on
the arrows is `G → B`. The source is `b ↦ (g ↦ b)`, the target is `b ↦ (g ↦ g • b)`, and the
composition of the arrows labelled `g` and `h` is labelled `g * h`.

The map `a ⊗ b ↦ (g ↦ a * g • b)` is a morphism to it from the Hopf algebroid `(B, B ⊗_k B)` of
`S × S`. It is bijective when the action is free with ring of invariants `k`, in particular when `B`
is a Galois extension of the field `k` with group `G`.

## Main definitions

* `TauCeti.CommHopfAlgebroid.action`: the Hopf algebroid `(B, G → B)`.
* `TauCeti.CommHopfAlgebroid.codiscreteToAction`: the morphism `(B, B ⊗_k B) → (B, G → B)`.

## Main results

* `TauCeti.CommHopfAlgebroid.bijective_codiscreteToAction_arr`: it is an isomorphism for a free
  action with invariant ring `k`.
* `TauCeti.CommHopfAlgebroid.bijective_codiscreteToAction_arr_of_isGaloisGroup`: it is an
  isomorphism for a Galois extension of fields.

## References

* P. Deligne, *Catégories tannakiennes*, 1.14–1.15.
-/

public section

open TensorProduct

namespace TauCeti.CommHopfAlgebroid

open AlgHom (Pushout)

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

section Sums

variable [Fintype G] [DecidableEq G] {R : Type*} [CommRing R] [Algebra k R]
  (u v : (G → B) →ₐ[k] R)

/-- The sum over the pairs of composable arrows. It defines the comultiplication. -/
private def actionSum (φ : G → B) : R :=
  ∑ p : G × G, u (Pi.single p.1 (φ (p.1 * p.2))) * v (Pi.single p.2 1)

omit [MulSemiringAction G B] [SMulCommClass G k B] in
private theorem actionSum_mul (φ ψ : G → B) :
    actionSum k B G u v (φ * ψ) = actionSum k B G u v φ * actionSum k B G u v ψ := by
  simp only [actionSum]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · rw [mul_mul_mul_comm, ← map_mul, ← map_mul, ← Pi.single_mul, ← Pi.single_mul, mul_one,
      Pi.mul_apply]
  · intro q _ hq
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul]
    obtain h | h : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      rw [← not_and_or, ← Prod.ext_iff]
      exact hq.symm
    · have : (Pi.single p.1 (φ (p.1 * p.2)) * Pi.single q.1 (ψ (q.1 * q.2)) : G → B) = 0 := by
        ext g
        by_cases hg : g = p.1
        · subst hg; simp [h]
        · simp [hg]
      rw [this, map_zero, zero_mul]
    · have : (Pi.single p.2 1 * Pi.single q.2 1 : G → B) = 0 := by
        ext g
        by_cases hg : g = p.2
        · subst hg; simp [h]
        · simp [hg]
      rw [this, map_zero, mul_zero]
  · simp

omit [MulSemiringAction G B] [SMulCommClass G k B] in
private theorem actionSum_const (b : B) :
    actionSum k B G u v (Pi.constAlgHom k G B b) = u (Pi.constAlgHom k G B b) := by
  simp only [actionSum, Pi.constAlgHom_apply, Function.const_apply]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← map_sum, ← Finset.sum_mul]
  -- `show`: the sum is the case `f = 1` of `Finset.univ_sum_single`, which a rewrite cannot find.
  rw [show (∑ g : G, Pi.single g (1 : B)) = 1 from Finset.univ_sum_single (1 : G → B), map_one,
    mul_one]
  exact congrArg u (Finset.univ_sum_single (Function.const G b))

private theorem actionSum_target
    (h : u.comp (actionTarget k B G) = v.comp (Pi.constAlgHom k G B)) (b : B) :
    actionSum k B G u v (actionTarget k B G b) = v (actionTarget k B G b) := by
  have key (g g' : G) : u (Pi.single g (actionTarget k B G b (g * g'))) * v (Pi.single g' 1) =
      u (Pi.single g 1) * v (Pi.single g' (g' • b)) := by
    have h₁ : (Pi.single g (actionTarget k B G b (g * g')) : G → B) =
        Pi.single g 1 * actionTarget k B G (g' • b) := by
      ext x
      by_cases hx : x = g
      · subst hx; simp [actionTarget_apply, mul_smul]
      · simp [hx]
    have h₂ : (Pi.constAlgHom k G B (g' • b) : G → B) * Pi.single g' 1 =
        Pi.single g' (g' • b) := by
      ext x
      by_cases hx : x = g'
      · subst hx; simp
      · simp [hx]
    rw [h₁, map_mul, ← AlgHom.comp_apply u (actionTarget k B G), h, AlgHom.comp_apply,
      _root_.mul_assoc, ← map_mul, h₂]
  simp only [actionSum, Fintype.sum_prod_type, key, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul]
  -- `show`: the sum is the case `f = 1` of `Finset.univ_sum_single`, which a rewrite cannot find.
  rw [show (∑ g : G, Pi.single g (1 : B)) = 1 from Finset.univ_sum_single (1 : G → B), map_one,
    one_mul]
  exact congrArg v (Finset.univ_sum_single (actionTarget k B G b))

omit [MulSemiringAction G B] in
private theorem sum_single_single (a b : G) (φ : G → B) :
    ∑ g : G, (Pi.single a ((Pi.single g (φ g) : G → B) (a * b)) : G → B) =
      Pi.single a (φ (a * b)) := by
  rw [Finset.sum_eq_single (a * b)]
  · simp
  · intro g _ hg
    simp [hg.symm]
  · simp

omit [MulSemiringAction G B] [SMulCommClass G k B] in
/-- The two ways to compose three arrows give the same sum. -/
private theorem actionSum_coassoc (p q t : (G → B) →ₐ[k] R) (φ : G → B) :
    ∑ g : G, ∑ c : G, (∑ a : G, ∑ b : G,
        p (Pi.single a ((Pi.single g (φ (g * c)) : G → B) (a * b))) * q (Pi.single b 1)) *
          t (Pi.single c 1) =
      ∑ a : G, ∑ g : G, p (Pi.single a (φ (a * g))) * ∑ b : G, ∑ c : G,
        q (Pi.single b ((Pi.single g 1 : G → B) (b * c))) * t (Pi.single c 1) := by
  -- Both sides are the sum over the composable triples `(a, b, c)`, labelled by `φ (a * b * c)`.
  trans ∑ a : G, ∑ b : G, ∑ c : G,
    p (Pi.single a (φ (a * b * c))) * q (Pi.single b 1) * t (Pi.single c 1)
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ c : G, ∑ a : G, ∑ b : G,
      p (Pi.single a (φ (a * b * c))) * q (Pi.single b 1) * t (Pi.single c 1)
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [← Finset.sum_mul, ← map_sum]
      rw [sum_single_single B G a b fun g ↦ φ (g * c)]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single (b * c)]
    · rw [Pi.single_eq_same, _root_.mul_assoc a b c, _root_.mul_assoc]
    · intro g _ hg
      simp [hg.symm]
    · simp

end Sums

/-- The comultiplication of the action groupoid. -/
private noncomputable def actionComul [Finite G] :
    (G → B) →ₐ[k] Pushout (actionTarget k B G) (Pi.constAlgHom k G B) :=
  letI := Fintype.ofFinite G
  letI := Classical.decEq G
  { toFun := actionSum k B G (Pushout.inl _ _) (Pushout.inr _ _)
    map_one' := by
      rw [← map_one (Pi.constAlgHom k G B), actionSum_const, map_one, map_one]
    map_mul' := actionSum_mul k B G _ _
    map_zero' := by simp [actionSum]
    map_add' φ ψ := by
      simp [actionSum, Pi.single_add, add_mul, Finset.sum_add_distrib]
    commutes' r := by
      have h : algebraMap k (G → B) r = Pi.constAlgHom k G B (algebraMap k B r) := rfl
      -- `change`: unfold the structure field `toFun`; no rewrite lemma exists for it.
      change actionSum k B G _ _ (algebraMap k (G → B) r) = _
      rw [h, actionSum_const, AlgHom.commutes, AlgHom.commutes] }

private theorem actionComul_apply [Fintype G] [DecidableEq G] (φ : G → B) :
    actionComul k B G φ = actionSum k B G (Pushout.inl _ _) (Pushout.inr _ _) φ := by
  have h : actionComul k B G φ =
      (letI := Fintype.ofFinite G
       letI := Classical.decEq G
       actionSum k B G (Pushout.inl _ _) (Pushout.inr _ _) φ) := (rfl)
  rw [h]
  unfold actionSum
  congr!

private theorem actionComul_const [Finite G] (b : B) :
    actionComul k B G (Pi.constAlgHom k G B b) =
      Pushout.inl _ _ (Pi.constAlgHom k G B b) := by
  classical
  have := Fintype.ofFinite G
  rw [actionComul_apply, actionSum_const]

/-- A homomorphism on the composable pairs, applied to the comultiplication of `φ`. -/
private theorem lift_actionComul [Fintype G] [DecidableEq G] {R : Type*} [CommRing R]
    [Algebra k R] (u v : (G → B) →ₐ[k] R)
    (h : u.comp (actionTarget k B G) = v.comp (Pi.constAlgHom k G B)) (φ : G → B) :
    Pushout.lift u v h (actionComul k B G φ) =
      ∑ g : G, ∑ g' : G, u (Pi.single g (φ (g * g'))) * v (Pi.single g' 1) := by
  simp only [actionComul_apply, actionSum, map_sum, map_mul, Pushout.lift_inl, Pushout.lift_inr,
    Fintype.sum_prod_type]

private theorem actionComul_target [Finite G] (b : B) :
    actionComul k B G (actionTarget k B G b) =
      Pushout.inr _ _ (actionTarget k B G b) := by
  classical
  have := Fintype.ofFinite G
  rw [actionComul_apply]
  exact actionSum_target k B G _ _ (Pushout.inl_comp _ _) b

private theorem actionComul_coassoc [Finite G] :
    (Pushout.lift ((Pushout.inl ((Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B)).comp
          (actionTarget k B G)) (Pi.constAlgHom k G B)).comp (actionComul k B G))
      (Pushout.inr ((Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B)).comp
          (actionTarget k B G)) (Pi.constAlgHom k G B)) (by
        classical
        have := Fintype.ofFinite G
        refine AlgHom.ext fun b ↦ ?_
        have h := DFunLike.congr_fun (Pushout.inl_comp
          ((Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B)).comp (actionTarget k B G))
          (Pi.constAlgHom k G B)) b
        simp only [AlgHom.comp_apply] at h ⊢
        rw [actionComul_target, h])).comp (actionComul k B G) =
    (Pushout.lift
      ((Pushout.inl ((Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B)).comp
          (actionTarget k B G)) (Pi.constAlgHom k G B)).comp
        (Pushout.inl (actionTarget k B G) (Pi.constAlgHom k G B)))
      ((Pushout.lift
        ((Pushout.inl ((Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B)).comp
            (actionTarget k B G)) (Pi.constAlgHom k G B)).comp
          (Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B)))
        (Pushout.inr ((Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B)).comp
            (actionTarget k B G)) (Pi.constAlgHom k G B)) (by
          rw [AlgHom.comp_assoc, Pushout.inl_comp])).comp (actionComul k B G)) (by
        classical
        have := Fintype.ofFinite G
        refine AlgHom.ext fun b ↦ ?_
        have h := actionComul_const k B G b
        have h' := DFunLike.congr_fun (Pushout.inl_comp (actionTarget k B G)
          (Pi.constAlgHom k G B)) b
        simp only [AlgHom.comp_apply] at h' ⊢
        rw [h, Pushout.lift_inl, AlgHom.comp_apply, ← h'])).comp (actionComul k B G) := by
  classical
  have := Fintype.ofFinite G
  refine AlgHom.ext fun φ ↦ ?_
  simp only [AlgHom.comp_apply, lift_actionComul]
  simp only [actionComul_apply, actionSum, Fintype.sum_prod_type, map_sum, map_mul]
  exact actionSum_coassoc k B G
    (((Pushout.inl ((Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B)).comp
      (actionTarget k B G)) (Pi.constAlgHom k G B))).comp
        (Pushout.inl (actionTarget k B G) (Pi.constAlgHom k G B)))
    (((Pushout.inl ((Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B)).comp
      (actionTarget k B G)) (Pi.constAlgHom k G B))).comp
        (Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B)))
    (Pushout.inr ((Pushout.inr (actionTarget k B G) (Pi.constAlgHom k G B)).comp
      (actionTarget k B G)) (Pi.constAlgHom k G B)) φ

private theorem lift_counit_actionComul [Finite G] :
    (Pushout.lift ((Pi.constAlgHom k G B).comp (Pi.evalAlgHom k (fun _ : G ↦ B) 1)) (.id k (G → B))
      (by ext; simp [actionTarget_apply])).comp (actionComul k B G) = .id k (G → B) := by
  classical
  have := Fintype.ofFinite G
  refine AlgHom.ext fun φ ↦ ?_
  rw [AlgHom.comp_apply, lift_actionComul, Finset.sum_eq_single 1]
  · conv_rhs => rw [AlgHom.id_apply, ← Finset.univ_sum_single φ]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    ext x
    by_cases hx : x = g
    · subst hx; simp
    · simp [hx]
  · intro g _ hg
    simp [hg.symm]
  · simp

private theorem lift_target_actionComul [Finite G] :
    (Pushout.lift (.id k (G → B)) ((actionTarget k B G).comp (Pi.evalAlgHom k (fun _ : G ↦ B) 1))
      (by ext; simp [actionTarget_apply])).comp (actionComul k B G) = .id k (G → B) := by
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

private theorem actionAntipode_single [DecidableEq G] (g : G) (b : B) :
    actionAntipode k B G (Pi.single g b) = Pi.single g⁻¹ (g⁻¹ • b) := by
  ext x
  rw [actionAntipode_apply]
  by_cases hx : x = g⁻¹
  · subst hx; simp
  · have : x⁻¹ ≠ g := fun h ↦ hx (by rw [← h, inv_inv])
    simp [hx, this]

private theorem lift_id_antipode_actionComul [Finite G] :
    (Pushout.lift (.id k (G → B)) (actionAntipode k B G)
      (by ext; simp [actionTarget_apply, actionAntipode_apply])).comp (actionComul k B G) =
      (Pi.constAlgHom k G B).comp (Pi.evalAlgHom k (fun _ : G ↦ B) 1) := by
  classical
  have := Fintype.ofFinite G
  refine AlgHom.ext fun φ ↦ ?_
  rw [AlgHom.comp_apply, lift_actionComul, Finset.sum_comm]
  simp only [AlgHom.id_apply, actionAntipode_single, smul_one]
  ext x
  rw [Finset.sum_apply, Finset.sum_eq_single x⁻¹]
  · rw [Finset.sum_apply, Finset.sum_eq_single x]
    · simp
    · intro g _ hg
      simp [hg.symm]
    · simp
  · intro g _ hg
    have : x ≠ g⁻¹ := fun h ↦ hg (by rw [h, inv_inv])
    simp [this]
  · simp

private theorem lift_antipode_id_actionComul [Finite G] :
    (Pushout.lift (actionAntipode k B G) (.id k (G → B))
      (by ext; simp [actionTarget_apply, actionAntipode_apply])).comp (actionComul k B G) =
      (actionTarget k B G).comp (Pi.evalAlgHom k (fun _ : G ↦ B) 1) := by
  classical
  have := Fintype.ofFinite G
  refine AlgHom.ext fun φ ↦ ?_
  rw [AlgHom.comp_apply, lift_actionComul]
  simp only [AlgHom.id_apply, actionAntipode_single]
  ext x
  rw [Finset.sum_apply, Finset.sum_eq_single x⁻¹]
  · rw [Finset.sum_apply, Finset.sum_eq_single x]
    · simp [actionTarget_apply]
    · intro g _ hg
      simp [hg.symm]
    · simp
  · intro g _ hg
    have : x ≠ g⁻¹ := fun h ↦ hg (by rw [h, inv_inv])
    simp [this]
  · simp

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
  lift_counit_id_comp_comul := lift_counit_actionComul k B G
  lift_id_counit_comp_comul := lift_target_actionComul k B G
  coassoc := actionComul_coassoc k B G
  lift_id_antipode_comp_comul := lift_id_antipode_actionComul k B G
  lift_antipode_id_comp_comul := lift_antipode_id_actionComul k B G

section Lemmas

variable [Finite G]

/-- The source of the action groupoid sends `b` to the constant function. -/
theorem action_source : (action k B G).source = Pi.constAlgHom k G B :=
  (rfl)

/-- The target of the arrow labelled `g` is given by the action of `g`. -/
@[simp]
theorem action_target_apply (b : B) (g : G) : (action k B G).target b g = g • b :=
  (rfl)

/-- The identity arrows are the arrows labelled `1`. -/
theorem action_counit : (action k B G).counit = Pi.evalAlgHom k (fun _ : G ↦ B) 1 :=
  (rfl)

/-- The inverse of the arrow labelled `g` is labelled `g⁻¹`, and functions are twisted by `g`. -/
@[simp]
theorem action_antipode_apply (φ : G → B) (g : G) : (action k B G).antipode φ g = g • φ g⁻¹ :=
  (rfl)

/-- A homomorphism on the composable pairs, applied to the comultiplication of `φ`: it is the sum
over the composable arrows `g`, `h`, with the value of `φ` at `g * h`. -/
theorem lift_action_comul [Fintype G] [DecidableEq G] {R : Type*} [CommRing R] [Algebra k R]
    (u v : (G → B) →ₐ[k] R)
    (h : u.comp (action k B G).target = v.comp (action k B G).source) (φ : G → B) :
    Pushout.lift u v h ((action k B G).comul φ) =
      ∑ g : G, ∑ g' : G, u (Pi.single g (φ (g * g'))) * v (Pi.single g' 1) :=
  lift_actionComul k B G u v h φ

end Lemmas

section Codiscrete

open _root_.TauCeti.MulSemiringAction (tensorToPi)

private theorem tensorToPi_comp_source [Finite G] :
    ((tensorToPi k B G).restrictScalars k).comp (codiscrete k B).source =
      (action k B G).source.comp (.id k B) := by
  refine AlgHom.ext fun b ↦ funext fun g ↦ ?_
  simp [action, codiscrete_source]

private theorem tensorToPi_comp_target [Finite G] :
    ((tensorToPi k B G).restrictScalars k).comp (codiscrete k B).target =
      (action k B G).target.comp (.id k B) := by
  refine AlgHom.ext fun b ↦ funext fun g ↦ ?_
  simp [action, codiscrete_target, actionTarget_apply]

/-- **The morphism from `S × S` to the action groupoid**: on the arrows it is the map
`B ⊗_k B → (G → B)`, `a ⊗ b ↦ (g ↦ a * g • b)`, and it is the identity on the objects. -/
noncomputable def codiscreteToAction [Finite G] : Hom (codiscrete k B) (action k B G) where
  obj := .id k B
  arr := (tensorToPi k B G).restrictScalars k
  arr_comp_source := tensorToPi_comp_source k B G
  arr_comp_target := tensorToPi_comp_target k B G
  counit_comp_arr := by
    refine AlgHom.ext fun z ↦ ?_
    simp [action, codiscrete_counit, MulSemiringAction.tensorToPi_apply_one]
  comul_comp_arr := by
    have hs : ((tensorToPi k B G).restrictScalars k).comp (codiscrete k B).source =
        (action k B G).source.comp (.id k B) :=
      tensorToPi_comp_source k B G
    have ht : ((tensorToPi k B G).restrictScalars k).comp (codiscrete k B).target =
        (action k B G).target.comp (.id k B) :=
      tensorToPi_comp_target k B G
    refine codiscrete_hom_ext ?_ ?_
    · rw [AlgHom.comp_assoc, hs, AlgHom.comp_id, (action k B G).comul_comp_source,
        AlgHom.comp_assoc, (codiscrete k B).comul_comp_source, ← AlgHom.comp_assoc,
        Pushout.lift_comp_inl, AlgHom.comp_assoc, hs, AlgHom.comp_id]
    · rw [AlgHom.comp_assoc, ht, AlgHom.comp_id, (action k B G).comul_comp_target,
        AlgHom.comp_assoc, (codiscrete k B).comul_comp_target, ← AlgHom.comp_assoc,
        Pushout.lift_comp_inr, AlgHom.comp_assoc, ht, AlgHom.comp_id]

/-- The morphism `codiscreteToAction` is the identity on the objects. -/
theorem codiscreteToAction_obj [Finite G] : (codiscreteToAction k B G).obj = .id k B :=
  (rfl)

/-- On the arrows, `codiscreteToAction` is `MulSemiringAction.tensorToPi`. -/
@[simp]
theorem codiscreteToAction_arr_apply [Finite G] (z : B ⊗[k] B) :
    (codiscreteToAction k B G).arr z = tensorToPi k B G z :=
  (rfl)

/-- For a free action of a finite group with invariant ring `k`, the groupoid `S × S` is the action
groupoid. -/
theorem bijective_codiscreteToAction_arr [Finite G] [Algebra.IsInvariant k B G]
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤) :
    Function.Bijective (codiscreteToAction k B G).arr :=
  MulSemiringAction.tensorToPi_bijective hG

/-- For a Galois extension `B / k` of fields with group `G`, the groupoid `S × S` is the action
groupoid. -/
theorem bijective_codiscreteToAction_arr_of_isGaloisGroup {k B : Type*} [Field k] [Field B]
    [Algebra k B] [MulSemiringAction G B] [hGal : IsGaloisGroup G k B] [Finite G] :
    Function.Bijective (codiscreteToAction k B G).arr := by
  have := hGal.isInvariant
  have := hGal.faithful
  refine bijective_codiscreteToAction_arr k B G fun g hg ↦ ?_
  obtain ⟨b, hb⟩ : ∃ b : B, g • b ≠ b := by
    by_contra! h
    exact hg (eq_of_smul_eq_smul fun b : B ↦ by rw [h, one_smul])
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨b, rfl⟩) (sub_ne_zero.mpr hb).isUnit

end Codiscrete

end TauCeti.CommHopfAlgebroid
