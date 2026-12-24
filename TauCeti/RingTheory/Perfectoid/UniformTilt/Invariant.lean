/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.Invariant
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Plus

/-!
# Fixed points of the tilt

Continuous ring endomorphisms act on the tilt by applying the endomorphism to every
coordinate of a compatible root sequence. In particular, sharp is equivariant. As in
`PreTilt.instMulSemiringAction`, the action comes from functoriality, here of `uniformTilt.map`.

`uniformTilt.fixedPointsEquiv` identifies the tilt of the fixed ring with the fixed ring of
the tilt, with the subspace topology. For a finite group the fixed ring is automatically
uniform Tate. The comparison itself only needs this property, not finiteness or perfectoidness.
It allows one to pass invariant elements between a quotient chart and its tilt without averaging.

## References

* P. Scholze, *Étale cohomology of diamonds*, Definition 3.9 and Lemmas 3.10–3.11.
-/

public section

open TauCeti.Huber

namespace TauCeti.Perfectoid.uniformTilt

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [UniformSpace A]
  [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  [IsUniform A] [Fact (IsTopologicallyNilpotent (p : A))]

section Action

variable {G : Type*} [Monoid G] [MulSemiringAction G A] [ContinuousConstSMul G A]

/-- The action on compatible root sequences induced by a continuous action on `A`. -/
noncomputable instance instMulSemiringAction : MulSemiringAction G (uniformTilt p A) :=
  MulSemiringAction.compHom (uniformTilt p A) (M := uniformTilt p A →+* uniformTilt p A)
    { toFun g := map (MulSemiringAction.toRingHom G A g)
        ((continuous_const_smul g).congr fun _ ↦ rfl)
      map_one' := by
        rw [RingHom.one_def]
        exact RingHom.ext fun x ↦ ext fun n ↦ by simp
      map_mul' g h := by
        rw [RingHom.mul_def]
        exact RingHom.ext fun x ↦ ext fun n ↦ by simp [mul_smul] }

/-- The endomorphism acting on the tilt is the tilt of the original endomorphism. -/
theorem smul_def (g : G) (x : uniformTilt p A) :
    g • x = map (MulSemiringAction.toRingHom G A g)
      ((continuous_const_smul g).congr fun _ ↦ rfl) x := (rfl)

/-- Each coordinate, in particular sharp at `n = 0`, is equivariant. -/
@[simp]
theorem coeff_smul (g : G) (x : uniformTilt p A) (n : ℕ) :
    coeff p A n (g • x) = g • coeff p A n x := by
  rw [smul_def, coeff_map, MulSemiringAction.toRingHom_apply]

instance instContinuousConstSMul : ContinuousConstSMul G (uniformTilt p A) where
  continuous_const_smul g := by
    simp only [smul_def]
    exact continuous_map _ _

/-- An endomorphism preserving a ring of integral elements preserves its integral tilt. -/
instance isInvariantSubring_plusSubring {S : Subring A} (h : IsRingOfIntegralElements S)
    [IsInvariantSubring G S] : IsInvariantSubring G (plusSubring p h) where
  smul_mem g _ hx := by
    rw [smul_def]
    exact map_mem_plusSubring _ _ (fun _ ha ↦ IsInvariantSubring.smul_mem g ha) hx

/-- Fixed points of the tilt are precisely the sequences of fixed points. -/
theorem mem_fixedPoints_iff {x : uniformTilt p A} :
    x ∈ FixedPoints.subring (uniformTilt p A) G ↔ ∀ n, coeff p A n x ∈ FixedPoints.subring A G := by
  constructor
  · intro hx n g
    rw [← coeff_smul, hx g]
  · intro hx g
    exact ext fun n ↦ (coeff_smul g x n).trans (hx n g)

end Action

variable (p A) (G : Type*) [Monoid G] [MulSemiringAction G A] [ContinuousConstSMul G A]
  [IsTateRing (FixedPoints.subring A G)] [IsUniform (FixedPoints.subring A G)]

/-- Tilting commutes with fixed points. The forward map is the tilt of the inclusion,
with codomain restricted to the fixed ring. -/
noncomputable def fixedPointsEquiv :
    uniformTilt p (FixedPoints.subring A G) ≃+* FixedPoints.subring (uniformTilt p A) G where
  __ := (map (p := p) (FixedPoints.subring A G).subtype
    (continuous_subtypeVal.congr fun _ ↦ rfl)).codRestrict
    (FixedPoints.subring (uniformTilt p A) G) fun x ↦ mem_fixedPoints_iff.mpr fun n ↦ by
      rw [coeff_map, Subring.subtype_apply]
      exact (coeff p _ n x).property
  invFun x := mk (fun n ↦ ⟨coeff p A n x, mem_fixedPoints_iff.mp x.property n⟩)
    fun n ↦ Subtype.ext (coeff_pow_p x.val n)
  left_inv x := ext fun n ↦ Subtype.ext <| by simp
  right_inv x := Subtype.ext <| ext fun n ↦ by simp

variable {p A G}

/-- After inclusion, the comparison is just the coordinatewise map of tilts. -/
@[simp]
theorem coe_fixedPointsEquiv_apply (x : uniformTilt p (FixedPoints.subring A G)) :
    (fixedPointsEquiv p A G x : uniformTilt p A) =
      map (FixedPoints.subring A G).subtype (continuous_subtypeVal.congr fun _ ↦ rfl) x := (rfl)

/-- The inverse comparison regards each coordinate as an element of the fixed subring. -/
@[simp]
theorem coe_coeff_fixedPointsEquiv_symm (x : FixedPoints.subring (uniformTilt p A) G) (n : ℕ) :
    (coeff p (FixedPoints.subring A G) n ((fixedPointsEquiv p A G).symm x) : A) =
      coeff p A n x := by
  simp [fixedPointsEquiv]

/-- The topology on the tilt of the fixed ring is the subspace topology from the tilt. -/
theorem isHomeomorph_fixedPointsEquiv : IsHomeomorph (fixedPointsEquiv p A G) := by
  apply (fixedPointsEquiv p A G).toEquiv.isHomeomorph_iff.mpr
  constructor
  · exact continuous_induced_rng.mpr <|
      (continuous_map (p := p) (FixedPoints.subring A G).subtype continuous_subtypeVal).congr
        fun x ↦ (coe_fixedPointsEquiv_apply x).symm
  · refine continuous_iff.mpr fun n ↦ continuous_induced_rng.mpr ?_
    exact ((continuous_coeff (p := p) (B := A) n).comp continuous_subtypeVal).congr
      fun x ↦ (coe_coeff_fixedPointsEquiv_symm x n).symm

end TauCeti.Perfectoid.uniformTilt
