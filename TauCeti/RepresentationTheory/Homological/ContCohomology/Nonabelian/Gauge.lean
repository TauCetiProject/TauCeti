/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Twist
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Gauge stabilizers in continuous nonabelian cohomology

The left gauge action of `A` on continuous cocycles sends `c` to `c.twist a⁻¹` at `a : A`.
Its orbit relation is the relation defining `NonabelianH1`, and the stabilizer of `c` is
isomorphic as a topological group to the invariants of the inner twist `Twist c`.
Neither the cocycle space nor the set of classes needs a topology.

Suppose equivariant homomorphisms `i : A → U` and `p : U → V` identify `A` algebraically
with the kernel of `p`, and `i` is continuous. A gauge
`x : U` between the images of two cocycles projects to an invariant `p x`. The original
classes coincide exactly when `p x` lifts to the stabilizer of the first image cocycle
(`TauCeti.NonabelianH1.mk_eq_mk_iff_exists_mem_stabilizer`). In particular, vanishing of the
invariants of `V` suffices for injectivity on classes, even if `p` is not surjective.

## References

* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. 161 (2005), §1, gauge action and proof of Proposition 2.
-/

public section

namespace TauCeti.NonabelianH1

open _root_.MulAction

variable {G A : Type*} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [MulDistribMulAction G A]

section Gauge

variable [ContinuousMul A] [ContinuousSMul G A]

/-- The left gauge action, with inverse parameter relative to `Cocycle.twist`. -/
instance : MulAction A (Cocycle G A) where
  smul a c := c.twist a⁻¹
  one_smul c := (congrArg c.twist inv_one).trans c.twist_one
  mul_smul a b c := (congrArg c.twist (mul_inv_rev a b)).trans (c.twist_twist b⁻¹ a⁻¹).symm

/-- The gauge by `a` is the twist by `a⁻¹`. -/
theorem Cocycle.smul_def (a : A) (c : Cocycle G A) : a • c = c.twist a⁻¹ :=
  (rfl)

@[simp]
theorem Cocycle.smul_apply (a : A) (c : Cocycle G A) (g : G) :
    (a • c) g = a * c g * (g • a)⁻¹ := by
  simp [smul_def, smul_inv']

/-- Two cocycles have the same class exactly when a gauge carries the first to the second. -/
theorem mk_eq_mk_iff_exists_smul_eq {c d : Cocycle G A} :
    mk c = mk d ↔ ∃ a : A, a • c = d := by
  rw [mk_eq_mk_iff, ← Cocycle.equiv_iff, Cocycle.equiv_iff_exists_twist_eq]
  simp only [Cocycle.smul_def]
  exact (Equiv.inv A).exists_congr_left

/-- The cohomology relation is the orbit relation of the gauge action. -/
theorem Cocycle.setoid_eq_orbitRel :
    (Cocycle.setoid (G := G) (A := A)) = orbitRel A (Cocycle G A) := by
  refine Setoid.ext fun c d ↦ ?_
  rw [orbitRel_apply, mem_orbit_iff, ← mk_eq_mk_iff_exists_smul_eq, eq_comm, mk_eq_mk_iff]
  exact Cocycle.equiv_iff

@[simp]
theorem mk_smul (a : A) (c : Cocycle G A) : mk (a • c) = mk c := by
  rw [Cocycle.smul_def, mk_twist]

/-- Compatible pairs carry gauges to gauges under the coefficient homomorphism. -/
@[simp]
theorem Cocycle.map_smul {G' B : Type*} [Group G'] [TopologicalSpace G'] [Group B]
    [TopologicalSpace B] [MulDistribMulAction G' B] [ContinuousMul B] [ContinuousSMul G' B]
    (ψ : G' →ₜ* G) (φ : A →ₜ* B) (h : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (a : A) (c : Cocycle G A) : (a • c).map ψ φ h = φ a • c.map ψ φ h := by
  ext
  simp [h]

/-- The gauge stabilizer is the invariant subgroup for the inner action, not in general
for the original action. -/
theorem Cocycle.mem_stabilizer_iff {c : Cocycle G A} {a : A} :
    a ∈ stabilizer A c ↔ Twist.ofOriginal a ∈ FixedPoints.subgroup G (Twist c) := by
  rw [MulAction.mem_stabilizer_iff, Cocycle.ext_iff, FixedPoints.mem_subgroup]
  exact forall_congr' fun g ↦ by
    rw [smul_apply, mul_inv_eq_iff_eq_mul, Twist.smul_eq_self_iff, Twist.toOriginal_ofOriginal,
      eq_comm]

/-- The invariants of the twist identify with the gauge stabilizer by forgetting the twist. -/
def Twist.fixedPointsEquivStabilizer (c : Cocycle G A) :
    FixedPoints.subgroup G (Twist c) ≃ₜ* stabilizer A c :=
  (continuousMulEquiv c).ofSubgroups _ _ <| by
    ext a
    rw [Subgroup.mem_map_equiv, Cocycle.mem_stabilizer_iff, ← coe_continuousMulEquiv_symm]
    rfl

@[simp]
theorem Twist.coe_fixedPointsEquivStabilizer_apply (c : Cocycle G A)
    (s : FixedPoints.subgroup G (Twist c)) :
    (fixedPointsEquivStabilizer c s : A) = (s : Twist c).toOriginal := by
  simp [fixedPointsEquivStabilizer]

@[simp]
theorem Twist.coe_fixedPointsEquivStabilizer_symm_apply (c : Cocycle G A)
    (s : stabilizer A c) :
    ((fixedPointsEquivStabilizer c).symm s : Twist c) = ofOriginal (s : A) := by
  simp [fixedPointsEquivStabilizer]

end Gauge

section Kernel

variable {U V : Type*} [Group U] [TopologicalSpace U] [MulDistribMulAction G U]
  [Group V] [MulDistribMulAction G V]
  {i : A →ₜ* U} {p : U →* V}
  {hi : ∀ (g : G) (a : A), i (ContinuousMonoidHom.id G g • a) = g • i a}
  {c d : Cocycle G A} {x : U}

/-- An ambient twist between kernel-valued cocycles projects to an invariant. The pointwise
hypothesis uses the parameter convention of `mk_eq_mk_iff` and needs no continuity of the
operations on `U`. -/
theorem apply_mem_fixedPoints_of_twist (hp : ∀ (g : G) (u : U), p (g • u) = g • p u)
    (hpi : ∀ a, p (i a) = 1) (hx : ∀ g, i (d g) = x⁻¹ * i (c g) * g • x) :
    p x ∈ FixedPoints.subgroup G V := by
  refine (FixedPoints.mem_subgroup _ _ _).mpr fun g ↦ ?_
  symm
  simpa [hp, hpi, inv_mul_eq_one] using (congrArg p (hx g)).symm

omit [MulDistribMulAction G V] in
private theorem twist_map_iff (hinj : Function.Injective i) (a : A)
    (hi : ∀ (g : G) (a : A), i (g • a) = g • i a) :
    (∀ g, i (d g) = (i a)⁻¹ * i (c g) * g • i a) ↔ ∀ g, d g = a⁻¹ * c g * g • a := by
  refine forall_congr' fun g ↦ ?_
  rw [← hinj.eq_iff (a := d g)]
  simp [hi]

section Stabilizer

variable [ContinuousMul U] [ContinuousSMul G U]

omit [MulDistribMulAction G V] in
/-- Given an ambient gauge `x`, the classes in the kernel are equal iff `p x` lifts to the
stabilizer of the first ambient cocycle. This does not require `p` to be equivariant. -/
theorem mk_eq_mk_iff_exists_mem_stabilizer (hinj : Function.Injective i)
    (hex : Function.MulExact i p)
    (hx : x • c.map (ContinuousMonoidHom.id G) i hi = d.map (ContinuousMonoidHom.id G) i hi) :
    mk c = mk d ↔ ∃ t ∈ stabilizer U (c.map (ContinuousMonoidHom.id G) i hi), p t = p x := by
  have gauge (a : A) : i a⁻¹ • c.map (ContinuousMonoidHom.id G) i hi =
      d.map (ContinuousMonoidHom.id G) i hi ↔ ∀ g, d g = a⁻¹ * c g * g • a := by
    rw [Cocycle.ext_iff, ← twist_map_iff hinj a hi]
    simp [eq_comm]
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(i a⁻¹)⁻¹ * x, (smul_eq_smul_iff_inv_mul_mem_stabilizer _ _ _).mp
      ((gauge a).mpr ha |>.trans hx.symm), ?_⟩
    simp [hex.apply_apply_eq_one]
  · rintro ⟨t, ht, ht'⟩
    obtain ⟨a, ha⟩ := (hex (x * t⁻¹)).mp (by simp [ht'])
    refine ⟨a⁻¹, (gauge a⁻¹).mp ?_⟩
    rw [inv_inv, ha, mul_smul, MulAction.mem_stabilizer_iff.mp
      ((stabilizer U _).inv_mem ht), hx]

/-- A kernel inclusion induces an injection on classes if every invariant in the image of
`p` lifts to the gauge stabilizer of each kernel-valued cocycle. -/
theorem map_injective_of_stabilizer_lift (hinj : Function.Injective i)
    (hp : ∀ (g : G) (u : U), p (g • u) = g • p u) (hex : Function.MulExact i p)
    (hlift : ∀ (c : Cocycle G A) (x : U), p x ∈ FixedPoints.subgroup G V →
      ∃ t ∈ stabilizer U (c.map (ContinuousMonoidHom.id G) i hi), p t = p x) :
    Function.Injective (map (ContinuousMonoidHom.id G) i hi) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := mk_surjective a
  obtain ⟨d, rfl⟩ := mk_surjective b
  rw [map_mk, map_mk, mk_eq_mk_iff_exists_smul_eq] at hab
  obtain ⟨x, hx⟩ := hab
  apply (mk_eq_mk_iff_exists_mem_stabilizer hinj hex hx).mpr
  apply hlift
  -- A left gauge by `x` has twist parameter `x⁻¹`.
  have hfix : p x⁻¹ ∈ FixedPoints.subgroup G V := by
    apply apply_mem_fixedPoints_of_twist (c := c) (d := d) hp hex.apply_apply_eq_one
    simpa [Cocycle.ext_iff, smul_inv'] using hx.symm
  simpa using hfix

end Stabilizer

/-- A kernel inclusion induces an injection on classes if the target of `p` has trivial
invariants. This holds even when the topology on `U` does not support a full gauge action. -/
theorem map_injective_of_fixedPoints_eq_bot (hinj : Function.Injective i)
    (hp : ∀ (g : G) (u : U), p (g • u) = g • p u) (hex : Function.MulExact i p)
    (hV : FixedPoints.subgroup G V = ⊥) :
    Function.Injective (map (ContinuousMonoidHom.id G) i hi) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := mk_surjective a
  obtain ⟨d, rfl⟩ := mk_surjective b
  rw [map_mk, map_mk, mk_eq_mk_iff] at hab
  obtain ⟨x, hx⟩ := hab
  simp only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun] at hx
  have hfix := apply_mem_fixedPoints_of_twist (c := c) (d := d) hp hex.apply_apply_eq_one hx
  rw [hV, Subgroup.mem_bot] at hfix
  obtain ⟨a, rfl⟩ := (hex x).mp hfix
  exact mk_eq_mk_iff.mpr ⟨a, (twist_map_iff hinj a hi).mp hx⟩

end Kernel

section TwistedKernel

variable {B : Type*} [Group B] [TopologicalSpace B] [MulDistribMulAction G B]

/-- The twisted kernel inclusion is injective on classes if the *twisted* target has
trivial invariants. No quotient topology assumption on `p` is needed. -/
theorem Twist.map_ker_injective_of_fixedPoints_eq_bot (c : Cocycle G A) (p : A →ₜ* B)
    (hp : ∀ (g : G) (a : A), p (ContinuousMonoidHom.id G g • a) = g • p a)
    (hB : FixedPoints.subgroup G (Twist (c.map (ContinuousMonoidHom.id G) p hp)) = ⊥) :
    Function.Injective (NonabelianH1.map (ContinuousMonoidHom.id G)
      (ContinuousMonoidHom.subgroupSubtype (ker c p hp)) (fun g x ↦ coe_smul_ker g x)) := by
  refine map_injective_of_fixedPoints_eq_bot
    (p := (map c (ContinuousMonoidHom.id G) p hp).toMonoidHom) Subtype.val_injective
    (map_smul (ContinuousMonoidHom.id G) p hp) (fun x ↦ ?_) hB
  simpa [Subtype.exists] using (map_eq_one_iff_mem_ker (c := c) (p := p) (h := hp) (x := x))

end TwistedKernel

end TauCeti.NonabelianH1
