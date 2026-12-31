/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Twist
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Changing the representative of an inner twist

A gauge `b` taking a continuous cocycle `c` to `b • c` identifies their twisted coefficient
groups by conjugation (`Twist.gaugeEquiv`). On cocycles this identification intertwines
translation by the twisting cocycle with the gauge action on the original coefficients.

On first cohomology the gauge disappears. For any two representatives of the same class,
`twistCongr` gives a canonical pointed equivalence between the two twisted cohomology sets.
It is characterized by commuting with translation to the original cohomology set, so it
agrees with the map induced by any gauge carrying one representative to the other.
This lets one change representatives before or after restriction or coefficient change.

## References

* M. Kim, *The motivic fundamental group of the projective line minus three points and the
  theorem of Siegel*, §1, proof of Proposition 1 (arXiv:math/0409456v1, pp. 5–7).
-/

public section

namespace TauCeti.NonabelianH1

variable {G A : Type*} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [MulDistribMulAction G A]

namespace Twist

variable [ContinuousMul A] [ContinuousSMul G A] (c : Cocycle G A) (b : A)

/-- Conjugation by a gauge identifies the corresponding inner twists as groups with topology.
It intertwines the two twisted actions (`gaugeEquiv_smul`). -/
def gaugeEquiv : Twist c ≃ₜ* Twist (b • c) :=
  ((continuousMulEquiv c).trans (ContinuousAut.conj b)).trans (continuousMulEquiv (b • c)).symm

@[simp]
theorem toOriginal_gaugeEquiv (x : Twist c) :
    (gaugeEquiv c b x).toOriginal = b * x.toOriginal * b⁻¹ := by
  simp [gaugeEquiv]

@[simp]
theorem toOriginal_gaugeEquiv_symm (y : Twist (b • c)) :
    ((gaugeEquiv c b).symm y).toOriginal = b⁻¹ * y.toOriginal * b := by
  simp [gaugeEquiv]

/-- Gauge transport is equivariant for the inner actions on its source and target. -/
theorem gaugeEquiv_smul (g : G) (x : Twist c) :
    gaugeEquiv c b (g • x) = g • gaugeEquiv c b x := by
  ext
  simp [smul_mul', smul_inv', mul_assoc]

/-- Applying first the gauge `b` and then `a` transports by `a * b`. We compare underlying
elements since the target twists are indexed by different expressions for the same cocycle. -/
theorem toOriginal_gaugeEquiv_gaugeEquiv (a : A) (x : Twist c) :
    (gaugeEquiv (b • c) a (gaugeEquiv c b x)).toOriginal =
      (gaugeEquiv c (a * b) x).toOriginal := by
  simp [mul_assoc]

/-- Gauge transport commutes with maps of twists along compatible pairs, in particular
with restriction along a continuous homomorphism. -/
theorem toOriginal_map_gaugeEquiv {G' A' : Type*} [Group G'] [TopologicalSpace G']
    [Group A'] [TopologicalSpace A'] [MulDistribMulAction G' A']
    [ContinuousMul A'] [ContinuousSMul G' A'] (ψ : G' →ₜ* G) (φ : A →ₜ* A')
    (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a) (x : Twist c) :
    (map (b • c) ψ φ h (gaugeEquiv c b x)).toOriginal =
      (gaugeEquiv (c.map ψ φ h) (φ b) (map c ψ φ h x)).toOriginal := by
  simp

end Twist

variable [IsTopologicalGroup A]

section Gauge

variable [ContinuousSMul G A] (c : Cocycle G A) (b : A)

/-- Translating a transported cocycle gives the gauge translate of the original translation. -/
@[simp]
theorem Cocycle.ofTwistEquiv_mapEquiv_gaugeEquiv (z : Cocycle G (Twist c)) :
    (b • c).ofTwistEquiv (mapEquiv (Twist.gaugeEquiv c b) (Twist.gaugeEquiv_smul c b) z) =
      b • c.ofTwistEquiv z := by
  ext
  simp [mul_assoc]

/-- After passing to gauge classes, transport preserves the translation to `H¹(G, A)`. -/
theorem ofTwistEquiv_mapEquiv_gaugeEquiv (x : NonabelianH1 G (Twist c)) :
    ofTwistEquiv (b • c) (mapEquiv (Twist.gaugeEquiv c b) (Twist.gaugeEquiv_smul c b) x) =
      ofTwistEquiv c x := by
  induction x using induction_on with | mk z =>
  simp only [mapEquiv_mk, ofTwistEquiv_mk, Cocycle.ofTwistEquiv_mapEquiv_gaugeEquiv, mk_smul]

end Gauge

variable {c d e : Cocycle G A}

/-- The canonical comparison between the cohomology sets of two twists by cohomologous
cocycles. Translation defines the bijection without choosing a gauge. The equality of classes
is exactly what makes it pointed. -/
def twistCongr (_h : mk c = mk d) : NonabelianH1 G (Twist c) ≃ NonabelianH1 G (Twist d) :=
  (ofTwistEquiv c).trans (ofTwistEquiv d).symm

/-- Evaluate the comparison by translating through the original cohomology set. -/
theorem twistCongr_apply (h : mk c = mk d) (x : NonabelianH1 G (Twist c)) :
    twistCongr h x = (ofTwistEquiv d).symm (ofTwistEquiv c x) :=
  (rfl)

/-- Translation sends `x` and `twistCongr h x` to the same class in `H¹(G, A)`. -/
@[simp]
theorem ofTwistEquiv_twistCongr (h : mk c = mk d) (x : NonabelianH1 G (Twist c)) :
    ofTwistEquiv d (twistCongr h x) = ofTwistEquiv c x := by
  rw [twistCongr_apply, Equiv.apply_symm_apply]

/-- Translation from one twist to another preserves the neutral class precisely when
the two twisting cocycles are cohomologous. -/
theorem ofTwistEquiv_symm_apply_ofTwistEquiv_one_eq_one_iff :
    (ofTwistEquiv d).symm (ofTwistEquiv c 1) = 1 ↔ mk c = mk d := by
  rw [Equiv.symm_apply_eq, ofTwistEquiv_one, ofTwistEquiv_one]

@[simp]
theorem twistCongr_one (h : mk c = mk d) : twistCongr h 1 = 1 := by
  rw [twistCongr_apply, ofTwistEquiv_symm_apply_ofTwistEquiv_one_eq_one_iff]
  exact h

/-- The comparison reflects the neutral class as well as preserving it. -/
@[simp]
theorem twistCongr_eq_one_iff (h : mk c = mk d) {x : NonabelianH1 G (Twist c)} :
    twistCongr h x = 1 ↔ x = 1 := by
  rw [← twistCongr_one h, (twistCongr h).apply_eq_iff_eq]

@[simp]
theorem twistCongr_refl (c : Cocycle G A) :
    twistCongr (rfl : mk c = mk c) = Equiv.refl _ := by
  ext x
  simp [twistCongr_apply]

@[simp]
theorem twistCongr_symm (h : mk c = mk d) : (twistCongr h).symm = twistCongr h.symm :=
  (rfl)

@[simp]
theorem twistCongr_trans (h : mk c = mk d) (k : mk d = mk e) :
    (twistCongr h).trans (twistCongr k) = twistCongr (h.trans k) := by
  ext x
  simp [twistCongr_apply]

/-- Commuting with translation characterizes the comparison among all maps of classes. -/
theorem eq_twistCongr_iff (h : mk c = mk d)
    {f : NonabelianH1 G (Twist c) → NonabelianH1 G (Twist d)} :
    f = ⇑(twistCongr h) ↔ ∀ x, ofTwistEquiv d (f x) = ofTwistEquiv c x := by
  rw [funext_iff]
  exact forall_congr' fun x ↦ by rw [twistCongr_apply, Equiv.eq_symm_apply]

/-- The pointed equivalence induced by conjugation is the canonical comparison.
In particular the induced map on classes is independent of the gauge witness. -/
@[simp]
theorem mapEquiv_gaugeEquiv [ContinuousSMul G A] (c : Cocycle G A) (b : A) :
    mapEquiv (Twist.gaugeEquiv c b) (Twist.gaugeEquiv_smul c b) =
      twistCongr (mk_smul b c).symm := by
  apply Equiv.coe_fn_injective
  exact (eq_twistCongr_iff _).2 (ofTwistEquiv_mapEquiv_gaugeEquiv c b)

/-- Changing representatives commutes with restriction and coefficient change along any
compatible pair. The target comparison uses the equality of the mapped classes. -/
theorem map_twistCongr {G' A' : Type*} [Group G'] [TopologicalSpace G'] [Group A']
    [TopologicalSpace A'] [IsTopologicalGroup A'] [MulDistribMulAction G' A']
    (ψ : G' →ₜ* G) (φ : A →ₜ* A') (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (hcd : mk c = mk d) (x : NonabelianH1 G (Twist c)) :
    map ψ (Twist.map d ψ φ h) (Twist.map_smul ψ φ h) (twistCongr hcd x) =
      twistCongr (c := c.map ψ φ h) (d := d.map ψ φ h)
        (by simpa only [map_mk] using congrArg (map ψ φ h) hcd)
        (map ψ (Twist.map c ψ φ h) (Twist.map_smul ψ φ h) x) := by
  apply (ofTwistEquiv (d.map ψ φ h)).injective
  simp only [ofTwistEquiv_twistCongr, ← map_ofTwistEquiv]

end TauCeti.NonabelianH1
