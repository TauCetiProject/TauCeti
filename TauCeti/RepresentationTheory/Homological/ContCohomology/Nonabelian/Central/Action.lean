/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Abelian
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Defect
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Fiber

/-!
# The action of `H¹(G, Z)` on `H¹(G, B)` for a central subgroup `Z`

Let a topological group `G` act on a topological group `B`, and let `i : Multiplicative M →ₜ* B`
be a continuous `G`-equivariant homomorphism from an additive topological `G`-module `M` whose
image is central in `B`. Multiplying a continuous cocycle `c` of `B` pointwise by the image of a
continuous additive cocycle `z` of `M`,

`g ↦ i z(g) * c(g)`,

is again a cocycle, because `i z(g)` commutes with everything. The class of the result depends
only on the classes of `z` and `c`, and so the abelian group `H¹(G, M)` acts on the pointed set
`H¹(G, B)` (`TauCeti.NonabelianH1.centralAddAction`). The orbit of the base point is the image of
`H¹(G, M) → H¹(G, B)`.

When `i` is the kernel of a short exact sequence `1 → M → B → C → 1` of topological `G`-groups
(`TauCeti.NonabelianH1.IsGroupExtension`), with `M` central in `B`:

* the action preserves the image in `H¹(G, C)`, and the fibres of `H¹(G, B) → H¹(G, C)` are
  exactly its orbits;
* the stabilizer of the class of a cocycle `c` is trivial as soon as the twist of `C` by the
  image of `c` has no `G`-invariant element other than `1`. Then the fibre of
  `H¹(G, B) → H¹(G, C)` through the class of `c` is a principal homogeneous space under `H¹(G, M)`
  (`TauCeti.NonabelianH1.IsGroupExtension.centralFiberEquiv`).

This is the first half of the inductive step in Kim's proof that the Selmer varieties of a
unipotent fundamental group are representable: along the central extensions
`1 → Γₙ₊₁U/Γₙ₊₂U → U⟨n+1⟩ → U⟨n⟩ → 1` given by the lower central series, the vanishing of
invariants makes each nonempty fibre of `H¹(G, U⟨n+1⟩) → H¹(G, U⟨n⟩)` a torsor under the abelian
group `H¹(G, Γₙ₊₁U/Γₙ₊₂U)`. The other
half, the obstruction to lifting a class to `H¹(G, B)`, is the connecting map to `H²` built
from `TauCeti.NonabelianH1.defect`.

## Main definitions

* `TauCeti.NonabelianH1.Cocycle.centralMul`: the cocycle `g ↦ i z(g) * c(g)`.
* `TauCeti.NonabelianH1.centralVAdd`: the action of `H¹(G, M)` on `H¹(G, B)`, packaged as an
  `AddAction` by `TauCeti.NonabelianH1.centralAddAction`.
* `TauCeti.NonabelianH1.IsGroupExtension.centralFiberEquiv`: when the invariants of the twist of
  `C` by the image of `c` vanish, the bijection
  `H¹(G, M) ≃ {y | y and [c] have the same image in H¹(G, C)}` given by acting on `[c]`.

## Main results

* `TauCeti.NonabelianH1.centralVAdd_one`: the orbit map of the base point is the map
  `H¹(G, M) → H¹(G, B)` induced by `i`.
* `TauCeti.NonabelianH1.IsGroupExtension.map_eq_map_iff_exists_centralVAdd`: the fibres of
  `H¹(G, B) → H¹(G, C)` are the orbits of `H¹(G, M)`.
* `TauCeti.NonabelianH1.IsGroupExtension.centralVAdd_mk_eq_self_iff`: the stabilizer of the class
  of `c` is trivial when the twist of `C` by the image of `c` has only the trivial invariant.

## References

* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. **161** (2005), §1, proof of Proposition 2.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.7: the action of `H¹(G, A)` on
  `H¹(G, B)` for a central subgroup `A` of `B`.
-/

public section

open Multiplicative Topology

namespace TauCeti.NonabelianH1

variable {G B M : Type*} [Group G] [TopologicalSpace G]
  [Group B] [TopologicalSpace B] [MulDistribMulAction G B]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  {i : Multiplicative M →ₜ* B}

omit [TopologicalSpace G] [IsTopologicalAddGroup M] in
/-- Gauging by a central element `i n` multiplies by the image of `n⁻¹ * g • n`. -/
private theorem inv_mul_mul_smul_eq_mul (hi : ∀ (g : G) (m : Multiplicative M), i (g • m) = g • i m)
    (hcent : i.toMonoidHom.range ≤ Subgroup.center B) (n : Multiplicative M) (b : B) (g : G) :
    (i n)⁻¹ * b * g • i n = i (n⁻¹ * g • n) * b := by
  rw [← hi, mul_assoc, ← (commute_of_range_le_center i hcent _ b).eq, ← mul_assoc, ← map_inv,
    ← map_mul]

section Cocycle

variable [ContinuousMul B] (hi : ∀ (g : G) (m : Multiplicative M), i (g • m) = g • i m)
  (hcent : i.toMonoidHom.range ≤ Subgroup.center B)

include hi hcent

/-- The cocycle `g ↦ i z(g) * c(g)`: the cocycle `c` of `B` multiplied pointwise by the image of
a continuous additive cocycle `z` of `M` under the equivariant homomorphism `i` with central
range. -/
def Cocycle.centralMul (z : ContCohomology.Z1 G M) (c : Cocycle G B) : Cocycle G B where
  toFun g := i (ofAdd ((z : G → M) g)) * c g
  continuous_toFun := by
    have hz : Continuous fun g ↦ ofAdd ((z : G → M) g) :=
      continuous_ofAdd.comp (ContCohomology.mem_Z1_iff.mp z.property).1
    fun_prop
  map_mul' := defect_eq_one_iff.mp <| funext fun p ↦ by
    -- The defect of `i ∘ z * c` is `i (d¹ z) * defect c`, and both factors vanish.
    have hz : ContCohomology.d1 G M z p = 0 := congrFun
      (ContCohomology.d1_apply_eq_zero_iff.mpr (ContCohomology.mem_Z1_iff.mp z.property).2) p
    rw [defect_central_mul (i := i.toMonoidHom) hi hcent, hz, ofAdd_zero, _root_.map_one, one_mul,
      c.defect_eq_one]

@[simp]
theorem Cocycle.centralMul_apply (z : ContCohomology.Z1 G M) (c : Cocycle G B) (g : G) :
    c.centralMul hi hcent z g = i (ofAdd ((z : G → M) g)) * c g :=
  (rfl)

/-- Multiplying by the zero cocycle does nothing. -/
@[simp]
theorem Cocycle.centralMul_zero (c : Cocycle G B) : c.centralMul hi hcent 0 = c :=
  Cocycle.ext fun g ↦ by simp

/-- Multiplying by `z` and then by `z'` is multiplying by `z' + z`. -/
theorem Cocycle.centralMul_centralMul (z z' : ContCohomology.Z1 G M) (c : Cocycle G B) :
    (c.centralMul hi hcent z).centralMul hi hcent z' = c.centralMul hi hcent (z' + z) :=
  Cocycle.ext fun g ↦ by simp [mul_assoc]

/-- Multiplying by a coboundary `g ↦ g • n - n` does not change the class. -/
theorem mk_centralMul_of_mem_B1 {z : ContCohomology.Z1 G M}
    (hz : (z : G → M) ∈ ContCohomology.B1 G M) (c : Cocycle G B) :
    mk (c.centralMul hi hcent z) = mk c := by
  obtain ⟨n, hn⟩ := ContCohomology.mem_B1_iff.mp hz
  -- Gauging `c` by `i n` multiplies it by `i (g • n - n) = i z(g)`.
  refine (mk_eq_mk_iff.mpr ⟨i (ofAdd n), fun g ↦ ?_⟩).symm
  rw [inv_mul_mul_smul_eq_mul hi hcent, Cocycle.centralMul_apply, ← hn g, ofAdd_sub,
    div_eq_inv_mul, Multiplicative.ofAdd_smul]

/-- Multiplying cohomologous cocycles by the same `z` gives cohomologous cocycles. -/
theorem mk_centralMul_eq_of_mk_eq (z : ContCohomology.Z1 G M) {c c' : Cocycle G B}
    (hc : mk c = mk c') : mk (c.centralMul hi hcent z) = mk (c'.centralMul hi hcent z) := by
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.mp hc
  refine mk_eq_mk_iff.mpr ⟨a, fun g ↦ ?_⟩
  rw [Cocycle.centralMul_apply, Cocycle.centralMul_apply, ha, mul_assoc a⁻¹,
    (commute_of_range_le_center i hcent _ a⁻¹).left_comm]
  simp only [mul_assoc]

/-- The class of `c.centralMul hi hcent z` depends only on the class of `c` and on `z` modulo
coboundaries. -/
theorem mk_centralMul_eq {z z' : ContCohomology.Z1 G M} {c c' : Cocycle G B}
    (hz : (z : G → M) - z' ∈ ContCohomology.B1 G M) (hc : mk c = mk c') :
    mk (c.centralMul hi hcent z) = mk (c'.centralMul hi hcent z') := by
  rw [mk_centralMul_eq_of_mk_eq hi hcent z hc, ← sub_add_cancel z z',
    ← Cocycle.centralMul_centralMul, mk_centralMul_of_mem_B1 hi hcent hz]

end Cocycle

section Action

variable [ContinuousMul B] [ContinuousSMul G M]
  (hi : ∀ (g : G) (m : Multiplicative M), i (g • m) = g • i m)
  (hcent : i.toMonoidHom.range ≤ Subgroup.center B)

/-- The **action of `H¹(G, M)` on `H¹(G, B)`** through an equivariant homomorphism
`i : Multiplicative M →ₜ* B` with central range: the class of `z` sends the class of `c` to the
class of `g ↦ i z(g) * c(g)` (`TauCeti.NonabelianH1.centralVAdd_mk`). Packaged as an `AddAction`
by `TauCeti.NonabelianH1.centralAddAction`. -/
def centralVAdd (z : ContCohomology.H1 G M) (x : NonabelianH1 G B) : NonabelianH1 G B :=
  lift (fun c ↦ Quotient.liftOn' z (fun z ↦ mk (c.centralMul hi hcent z))
      fun _ _ hz ↦ mk_centralMul_eq hi hcent
        (ContCohomology.H1pi_eq_iff.mp (Quotient.sound' hz)) rfl)
    (fun _ _ hc ↦ by
      induction z using QuotientAddGroup.induction_on with | H z =>
      exact mk_centralMul_eq hi hcent (by simp) (mk_eq_mk_iff.mpr hc)) x

@[simp]
theorem centralVAdd_mk (z : ContCohomology.Z1 G M) (c : Cocycle G B) :
    centralVAdd hi hcent (z : ContCohomology.H1 G M) (mk c) = mk (c.centralMul hi hcent z) :=
  lift_mk _ _ c

/-- The zero class acts trivially. -/
@[simp]
theorem zero_centralVAdd (x : NonabelianH1 G B) : centralVAdd hi hcent 0 x = x := by
  induction x using induction_on with | mk c =>
  rw [← QuotientAddGroup.mk_zero, centralVAdd_mk, Cocycle.centralMul_zero]

/-- The action of `H¹(G, M)` on `H¹(G, B)` is compatible with addition. -/
theorem add_centralVAdd (z z' : ContCohomology.H1 G M) (x : NonabelianH1 G B) :
    centralVAdd hi hcent (z + z') x = centralVAdd hi hcent z (centralVAdd hi hcent z' x) := by
  induction z using QuotientAddGroup.induction_on with | H z =>
  induction z' using QuotientAddGroup.induction_on with | H z' =>
  induction x using induction_on with | mk c =>
  rw [← QuotientAddGroup.mk_add, centralVAdd_mk, centralVAdd_mk, centralVAdd_mk,
    Cocycle.centralMul_centralMul]

/-- The action of `H¹(G, M)` on `H¹(G, B)` by `TauCeti.NonabelianH1.centralVAdd`, as an
`AddAction`. -/
@[reducible] def centralAddAction : AddAction (ContCohomology.H1 G M) (NonabelianH1 G B) where
  vadd := centralVAdd hi hcent
  zero_vadd := zero_centralVAdd hi hcent
  add_vadd := add_centralVAdd hi hcent

/-- The additive action of `TauCeti.NonabelianH1.centralAddAction` is
`TauCeti.NonabelianH1.centralVAdd`. -/
@[simp]
theorem centralAddAction_vadd_def (z : ContCohomology.H1 G M) (x : NonabelianH1 G B) :
    letI := centralAddAction hi hcent
    z +ᵥ x = centralVAdd hi hcent z x :=
  (rfl)

/-- **The orbit of the base point** is the image of `H¹(G, M) → H¹(G, B)`: acting by `z` on the
base point gives the image of `z` under the map induced by `i`. -/
theorem centralVAdd_one (z : ContCohomology.H1 G M) :
    centralVAdd hi hcent z 1 =
      map (ContinuousMonoidHom.id G) i
        (fun g m ↦ by simpa using hi g m)
        ((additiveEquiv G M).symm z) := by
  induction z using QuotientAddGroup.induction_on with | H z =>
  rw [one_def, centralVAdd_mk, additiveEquiv_symm_coe]
  refine (congrArg mk (Cocycle.ext fun g ↦ ?_)).trans (map_mk _ _ _ _).symm
  simp

end Action

namespace IsGroupExtension

variable {C : Type*} [Group C] [TopologicalSpace C] [MulDistribMulAction G C]
  [ContinuousSMul G M]
  {p : B →ₜ* C} (hE : IsGroupExtension G i p) (hcent : i.toMonoidHom.range ≤ Subgroup.center B)

include hE

section ContinuousMul

variable [ContinuousMul B]

/-- The action of `H¹(G, M)` preserves the image in `H¹(G, C)`. -/
@[simp]
theorem map_centralVAdd (z : ContCohomology.H1 G M) (x : NonabelianH1 G B) :
    map (ContinuousMonoidHom.id G) p hE.compatible_right
        (centralVAdd hE.map_smul_left hcent z x) =
      map (ContinuousMonoidHom.id G) p hE.compatible_right x := by
  induction z using QuotientAddGroup.induction_on with | H z =>
  induction x using induction_on with | mk c =>
  rw [centralVAdd_mk, map_mk, map_mk]
  exact congrArg NonabelianH1.mk (Cocycle.ext fun g ↦ by simp [hE.mulExact.apply_apply_eq_one])

/-- **The stabilizer of a class is trivial when the twisted invariants vanish**: if the twist of
`C` by the image `p ∘ c` of a cocycle `c` of `B` has no `G`-invariant element other than `1`, then
the only class of `H¹(G, M)` fixing the class of `c` is `0`. -/
theorem centralVAdd_mk_eq_self_iff {c : Cocycle G B}
    (hc : ∀ x ∈ MulAction.fixedPoints G
      (Twist (c.map (ContinuousMonoidHom.id G) p hE.compatible_right)), x = 1)
    {z : ContCohomology.H1 G M} :
    centralVAdd hE.map_smul_left hcent z (NonabelianH1.mk c) = NonabelianH1.mk c ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zero_centralVAdd _ _ _⟩
  induction z using QuotientAddGroup.induction_on with | H z =>
  rw [centralVAdd_mk, eq_comm, mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  -- The image of `u` in `C` is invariant for the twisted action, hence trivial.
  have hpu : p u = 1 := by
    have hfix := hc (Twist.ofOriginal (p u)) <| Twist.mem_fixedPoints_iff.mpr fun g ↦ by
      have hg := congrArg p (hu g)
      simp only [Cocycle.centralMul_apply, _root_.map_mul, _root_.map_inv,
        hE.mulExact.apply_apply_eq_one, one_mul, hE.map_smul_right] at hg
      rw [mul_assoc, eq_inv_mul_iff_mul_eq] at hg
      simpa only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun, Twist.toOriginal_ofOriginal]
        using hg.symm
    simpa using congrArg Twist.toOriginal hfix
  obtain ⟨n, rfl⟩ := (hE.mulExact u).mp hpu
  -- Hence `i z(g) = i (n⁻¹ * g • n)`, so `z` is the coboundary of `n`.
  refine ContCohomology.H1pi_eq_zero_iff.mpr (ContCohomology.mem_B1_iff.mpr ⟨n.toAdd, fun g ↦ ?_⟩)
  have hg := hu g
  rw [Cocycle.centralMul_apply, inv_mul_mul_smul_eq_mul hE.map_smul_left hcent] at hg
  have h := congrArg toAdd (hE.isEmbedding.injective (mul_right_cancel hg))
  rw [toAdd_ofAdd, toAdd_mul, toAdd_inv, toAdd_smul] at h
  rw [h, neg_add_eq_sub]

/-- **The action is free at a class whose twisted invariants vanish**: if the twist of `C` by the
image of a cocycle `c` of `B` has no `G`-invariant element other than `1`, then distinct classes of
`H¹(G, M)` move the class of `c` to distinct classes. -/
theorem centralVAdd_left_injective {c : Cocycle G B}
    (hc : ∀ x ∈ MulAction.fixedPoints G
      (Twist (c.map (ContinuousMonoidHom.id G) p hE.compatible_right)), x = 1) :
    Function.Injective fun z : ContCohomology.H1 G M ↦
      centralVAdd hE.map_smul_left hcent z (NonabelianH1.mk c) := by
  intro z z' h
  have h' := congrArg (centralVAdd hE.map_smul_left hcent (-z')) h
  simp only [← add_centralVAdd, neg_add_cancel, zero_centralVAdd] at h'
  exact (neg_add_eq_zero.mp ((hE.centralVAdd_mk_eq_self_iff hcent hc).mp h')).symm

end ContinuousMul

section IsTopologicalGroup

variable [IsTopologicalGroup B] [ContinuousSMul G B]

/-- **The fibres of `H¹(G, B) → H¹(G, C)` are the orbits of `H¹(G, M)`**: two classes have the
same image in `H¹(G, C)` exactly when one is carried to the other by a class of `H¹(G, M)`. -/
theorem map_eq_map_iff_exists_centralVAdd {x y : NonabelianH1 G B} :
    map (ContinuousMonoidHom.id G) p hE.compatible_right x =
        map (ContinuousMonoidHom.id G) p hE.compatible_right y ↔
      ∃ z : ContCohomology.H1 G M, centralVAdd hE.map_smul_left hcent z x = y := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ hz ▸ (hE.map_centralVAdd hcent z x).symm⟩
  induction x using induction_on with | mk c =>
  -- By the twisting description of the fibre, `y` comes from a cocycle `d` of `₍c₎M`.
  rw [map_mk, eq_comm, hE.map_eq_mk_map_iff_mem_range c] at h
  obtain ⟨w, rfl⟩ := h
  induction w using induction_on with | mk d =>
  -- As `M` is central, `₍c₎M` is `M` with its own action, so `d` is a cocycle of `M`.
  let e := (hE.twistKerEquiv c).symm.toContinuousMonoidHom
  have he (g : G) (x : Twist.ker c p hE.compatible_right) :
      e (ContinuousMonoidHom.id G g • x) = g • e x := hE.isEmbedding.injective <| by
    rw [ContinuousMonoidHom.id_toFun, ContinuousMulEquiv.coe_toContinuousMonoidHom,
      apply_twistKerEquiv_symm_smul, ← hE.map_smul_left,
      ← (commute_of_range_le_center i hcent _ _).eq, mul_inv_cancel_right]
  refine ⟨Cocycle.additiveEquiv G M (d.map (ContinuousMonoidHom.id G) e he), ?_⟩
  rw [centralVAdd_mk, Function.comp_apply, map_mk, ofTwistEquiv_mk]
  exact congrArg NonabelianH1.mk (Cocycle.ext fun g ↦ by simp [e])

/-- **The fibre through a class whose twisted invariants vanish is a principal homogeneous space
under `H¹(G, M)`**: if the twist of `C` by the image of a cocycle `c` of `B` has no `G`-invariant
element other than `1`, then acting on the class of `c` is a bijection from `H¹(G, M)` onto the
classes with the same image as `c` in `H¹(G, C)`. -/
noncomputable def centralFiberEquiv {c : Cocycle G B}
    (hc : ∀ x ∈ MulAction.fixedPoints G
      (Twist (c.map (ContinuousMonoidHom.id G) p hE.compatible_right)), x = 1) :
    ContCohomology.H1 G M ≃
      {y : NonabelianH1 G B // map (ContinuousMonoidHom.id G) p hE.compatible_right y =
        map (ContinuousMonoidHom.id G) p hE.compatible_right (NonabelianH1.mk c)} :=
  Equiv.ofBijective
    (fun z ↦ ⟨centralVAdd hE.map_smul_left hcent z (NonabelianH1.mk c),
      hE.map_centralVAdd hcent z _⟩)
    ⟨fun _ _ h ↦ hE.centralVAdd_left_injective hcent hc (congrArg Subtype.val h),
      fun ⟨_, hy⟩ ↦
        let ⟨z, hz⟩ := (hE.map_eq_map_iff_exists_centralVAdd hcent).mp hy.symm
        ⟨z, Subtype.ext hz⟩⟩

@[simp]
theorem coe_centralFiberEquiv_apply {c : Cocycle G B}
    (hc : ∀ x ∈ MulAction.fixedPoints G
      (Twist (c.map (ContinuousMonoidHom.id G) p hE.compatible_right)), x = 1)
    (z : ContCohomology.H1 G M) :
    (hE.centralFiberEquiv hcent hc z : NonabelianH1 G B) =
      centralVAdd hE.map_smul_left hcent z (NonabelianH1.mk c) :=
  (rfl)

end IsTopologicalGroup

end IsGroupExtension

end TauCeti.NonabelianH1
