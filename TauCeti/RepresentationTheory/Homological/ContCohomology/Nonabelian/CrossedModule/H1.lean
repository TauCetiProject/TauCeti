/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Defect
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.ExactSequence
public import TauCeti.Topology.Algebra.ConstMulAction.Discrete
public import TauCeti.Topology.Algebra.Group.CrossedModule
public import TauCeti.Topology.Discrete

/-!
# Degree-one continuous cohomology of a crossed module

Let a topological group `G` act on a crossed module `∂ : T → H` of topological groups, with `T`
discrete, compatibly with its structure (`TauCeti.CrossedModule.IsEquivariant`). A **`1`-cocycle**
is a pair `(p, u)` of continuous maps `p : G → H` and `u : G × G → T` such that

`∂ (u g k) = p g * g • p k * (p (g * k))⁻¹` and
`p g • (g • u k l) * u g (k * l) = u g k * u (g * k) l`,

where `h • t` is the action of `H` on `T`. Thinking of the crossed module as a group-like category,
whose objects are the elements of `H` and whose arrows `h ⟶ ∂ t * h` are the elements `t : T`,
the map `p` is a cocycle of `G` with values in `H` up to the arrows `u g k`, and the second
identity is their coherence. The trivial `1`-cocycle is `(1, 1)`.

Two operations move a `1`-cocycle within its class:

* the **twist** by `a : H`, `(p, u) ↦ (g ↦ a⁻¹ * p g * g • a, a⁻¹ • u)`, extending the twist of
  nonabelian `1`-cocycles (`TauCeti.NonabelianH1.Cocycle.twist`);
* the **gauge** by a continuous map `v : G → T`,
  `(p, u) ↦ (g ↦ ∂ (v g) * p g, (g, k) ↦ v g * p g • (g • v k) * u g k * (v (g * k))⁻¹)`.

Two `1`-cocycles are **cohomologous** when one is obtained from the other by a twist followed by a
gauge. This is an equivalence relation, and the quotient is the pointed set `H¹(G, T → H)`.
Viewing the crossed module as a two-term complex with `T` in degree `-1`, this is its first
cohomology.

A `1`-cocycle `f` of `G` with values in `H` gives the `1`-cocycle `(f, 1)`, and so a map
`H¹(G, H) → H¹(G, T → H)` of pointed sets. Its kernel is the image of `H¹(G, T) → H¹(G, H)`,
which is the exactness of the end

`H¹(G, T) → H¹(G, H) → H¹(G, T → H)`

of the long exact sequence of a crossed module; exactness at `H¹(G, T)` is
`TauCeti.CrossedModule.H0.mem_range_toH1_iff`. For a crossed module `1 → H` with trivial source,
the map is a bijection `H¹(G, H) ≃ H¹(G, 1 → H)`. When `H` is discrete and the boundary is
bijective, as for the identity crossed module `H → H`, the pointed set `H¹(G, T → H)` is a single
point.

A continuous `G`-equivariant homomorphism `p : H → Q` that kills the boundary sends the class of a
`1`-cocycle to the class of the composite of its map `G → H` with `p`. This is a map
`H¹(G, T → H) → H¹(G, Q)` of pointed sets, and its composite with `H¹(G, H) → H¹(G, T → H)` is the
map induced by `p`. When `1 → T → H → Q → 1` is a short exact sequence of topological `G`-groups
(`TauCeti.NonabelianH1.IsGroupExtension`), as for the crossed module of a `G`-stable normal
subgroup, the map is injective, and it is bijective as soon as `p` has a continuous section, for
instance when `Q` is discrete. So the degree-one cohomology of the crossed module of a normal
subgroup is the nonabelian cohomology of the quotient, as in degree zero
(`TauCeti.CrossedModule.H0.mulEquivOfIsGroupExtension`).

## Main definitions

* `TauCeti.CrossedModule.OneCocycle G M`: the `1`-cocycles of `G` with values in the crossed module
  `M`.
* `TauCeti.CrossedModule.OneCocycle.twist`: the twist of a `1`-cocycle by an element of `H`.
* `TauCeti.CrossedModule.OneCocycle.gauge`: the gauge of a `1`-cocycle by a continuous map
  `G → T`.
* `TauCeti.CrossedModule.OneCocycle.ofCocycle`: the `1`-cocycle `(f, 1)` of a cocycle `f` of `H`,
  with inverse `TauCeti.CrossedModule.OneCocycle.toCocycle` for trivial `T`.
* `TauCeti.CrossedModule.H1 G M`: the pointed set `H¹(G, T → H)`, with
  `TauCeti.CrossedModule.H1.mk` the class of a `1`-cocycle.
* `TauCeti.CrossedModule.H1.ofH1`: the map `H¹(G, H) → H¹(G, T → H)` of pointed sets.
* `TauCeti.CrossedModule.H1.ofH1Equiv`: `H¹(G, H) ≃ H¹(G, 1 → H)` for trivial `T`.
* `TauCeti.CrossedModule.OneCocycle.mapCocycle`: the cocycle of `Q` obtained by composing the map
  `G → H` of a `1`-cocycle with a homomorphism `p : H →ₜ* Q` that kills the boundary.
* `TauCeti.CrossedModule.H1.toNonabelianH1`: the induced map `H¹(G, T → H) → H¹(G, Q)`.
* `TauCeti.CrossedModule.H1.equivOfIsGroupExtension`: `H¹(G, T → H) ≃ H¹(G, Q)` when
  `1 → T → H → Q → 1` is a short exact sequence of `G`-groups and `p` has a continuous section.

## Main results

* `TauCeti.CrossedModule.H1.mk_eq_mk_iff`: two `1`-cocycles have the same class exactly when the
  second is, pointwise, a twist followed by a gauge of the first;
  `TauCeti.CrossedModule.H1.mk_twist` and `TauCeti.CrossedModule.H1.mk_gauge` state that the
  bundled moves preserve the class, and `TauCeti.CrossedModule.H1.mk_eq_mk_of_gauge` that a
  pointwise gauge does.
* `TauCeti.CrossedModule.OneCocycle.twist_boundary`: twisting by a boundary `∂ s` is the gauge by
  `TauCeti.CrossedModule.OneCocycle.boundaryGauge`.
* `TauCeti.CrossedModule.H1.mk_eq_one_iff`: the class of a `1`-cocycle is the base point exactly
  when a twist followed by a gauge makes it trivial.
* `TauCeti.CrossedModule.H1.ofH1_eq_one_iff`: exactness at `H¹(G, H)`.
* `TauCeti.CrossedModule.H1.subsingleton_of_bijective`: `H¹(G, T → H)` is a point when `H` is
  discrete and the boundary is bijective.
* `TauCeti.CrossedModule.H1.toNonabelianH1_ofH1`: the composite
  `H¹(G, H) → H¹(G, T → H) → H¹(G, Q)` is the map induced by `p`.
* `TauCeti.CrossedModule.H1.toNonabelianH1_injective`,
  `TauCeti.CrossedModule.H1.toNonabelianH1_surjective`: for a short exact sequence
  `1 → T → H → Q → 1`, the map `H¹(G, T → H) → H¹(G, Q)` is injective, and surjective when `p` has a
  continuous section.

## Implementation notes

Galois cohomology with coefficients in a crossed module uses discrete groups, such as the points
over an algebraic closure of a crossed module of algebraic groups. We take `T` discrete, so that
continuity of maps to `T` is local constancy, which every automorphism of `T` preserves; `H` may
carry any topology. The cohomology relation is stated by the pointwise formulas of a twist followed
by a gauge, so that `H¹(G, T → H)`, its quotient API and the exact sequence need no further
hypothesis than discreteness of `T` and compatibility of the actions. The bundled moves need
continuity: the twist uses continuous multiplication on `H` and a continuous action of `G` on `H`,
and the gauge uses continuous multiplication on `G` and `H`, a continuous action of `G` on `T` and
continuity of the action map `H × T → T`.

The twist by `a` acts on `u` through `a⁻¹`, as the twist of nonabelian cocycles does, so that
twists compose as `(z.twist a).twist b = z.twist (a * b)`. The quotient API (`H1.mk`,
`H1.mk_eq_mk_iff`, `H1.lift`, `H1.mk_eq_one_iff`) follows that of `TauCeti.NonabelianH1`.

## References

* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §3.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999),
  §1.1–1.2 (Définition 1.1.1, Lemme 1.2.1).
* M. Kisin, *Mod p points on Shimura varieties of abelian type*, J. Amer. Math. Soc. 30 (2017),
  §3.2.7.
-/

public section

open Topology

namespace TauCeti

open NonabelianH1

namespace CrossedModule

variable {G T H : Type*} [Group G] [Group T] [Group H] [MulDistribMulAction G T]
  [MulDistribMulAction G H]

/-- The twisted action of `a⁻¹ * h * g • a` on `g • a⁻¹ • t` is the action of `a⁻¹` on
`h • (g • t)`. -/
private theorem act_twist_smul_act {M : CrossedModule T H} [M.IsEquivariant G] (a h : H) (g : G)
    (t : T) :
    M.act (a⁻¹ * h * g • a) (g • M.act a⁻¹ t) = M.act a⁻¹ (M.act h (g • t)) := by
  rw [IsEquivariant.smul_act]
  simp [smul_inv', MulAut.mul_apply]

omit [MulDistribMulAction G T] in
/-- Twisting by `a` and gauging by `v`, then twisting by `b` and gauging by `w`, acts on a map
`p : G → H` as twisting by `a * b` and gauging by `g ↦ w g * b⁻¹ • v g`. -/
private theorem boundary_mul_twist_twist {M : CrossedModule T H} (p : G → H) (a b : H)
    (v w : G → T) (g : G) :
    M.boundary (w g) * (b⁻¹ * (M.boundary (v g) * (a⁻¹ * p g * g • a)) * g • b) =
      M.boundary (w g * M.act b⁻¹ (v g)) * ((a * b)⁻¹ * p g * g • (a * b)) := by
  simp only [map_mul, boundary_act, inv_inv, smul_mul']
  group

/-- The composite of two twist-and-gauge moves, as in `boundary_mul_twist_twist`, on a map
`u : G × G → T`. -/
private theorem defect_twist_twist {M : CrossedModule T H} [M.IsEquivariant G]
    (p : G → H) (u : G → G → T) (a b : H) (v w : G → T) (g k : G) :
    w g * M.act (b⁻¹ * (M.boundary (v g) * (a⁻¹ * p g * g • a)) * g • b) (g • w k) *
        M.act b⁻¹ (v g * M.act (a⁻¹ * p g * g • a) (g • v k) * M.act a⁻¹ (u g k) *
          (v (g * k))⁻¹) * (w (g * k))⁻¹ =
      w g * M.act b⁻¹ (v g) *
          M.act ((a * b)⁻¹ * p g * g • (a * b)) (g • (w k * M.act b⁻¹ (v k))) *
        M.act (a * b)⁻¹ (u g k) * (w (g * k) * M.act b⁻¹ (v (g * k)))⁻¹ := by
  simp only [smul_mul', IsEquivariant.smul_act, smul_inv']
  simp [MulAut.mul_apply, mul_inv_rev]
  group

variable [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace H]

variable (G) in
/-- A **`1`-cocycle** of `G` with values in the crossed module `M : T → H`: continuous maps
`p : G → H` and `u : G × G → T`, written as a function of two variables, with
`∂ (u g k) = p g * g • p k * (p (g * k))⁻¹` and
`p g • (g • u k l) * u g (k * l) = u g k * u (g * k) l`. -/
@[ext]
structure OneCocycle (M : CrossedModule T H) where
  /-- The map `G → H` of a `1`-cocycle. -/
  cochain : G → H
  /-- The map `G × G → T`, measuring the failure of `cochain` to be a cocycle. -/
  defect : G → G → T
  /-- The map `G → H` of a `1`-cocycle is continuous. -/
  continuous_cochain : Continuous cochain
  /-- The map `G × G → T` of a `1`-cocycle is continuous. -/
  continuous_defect : Continuous fun x : G × G ↦ defect x.1 x.2
  /-- The boundary of the defect is the failure of the cocycle identity for `cochain`. -/
  boundary_defect (g k : G) :
    M.boundary (defect g k) = cochain g * g • cochain k * (cochain (g * k))⁻¹
  /-- The coherence of the defect. -/
  defect_mul (g k l : G) :
    M.act (cochain g) (g • defect k l) * defect g (k * l) = defect g k * defect (g * k) l

namespace OneCocycle

variable {M : CrossedModule T H}

/-- The cocycle identity for the map `G → H` of a `1`-cocycle holds up to the boundary of its
defect. -/
theorem boundary_defect_mul (z : OneCocycle G M) (g k : G) :
    M.boundary (z.defect g k) * z.cochain (g * k) = z.cochain g * g • z.cochain k := by
  rw [z.boundary_defect, inv_mul_cancel_right]

/-- The trivial `1`-cocycle `(1, 1)`. -/
instance : One (OneCocycle G M) where
  one := ⟨fun _ ↦ 1, fun _ _ ↦ 1, continuous_const, continuous_const, fun _ _ ↦ by simp,
    fun _ _ _ ↦ by simp⟩

@[simp]
theorem one_cochain (g : G) : (1 : OneCocycle G M).cochain g = 1 :=
  (rfl)

@[simp]
theorem one_defect (g k : G) : (1 : OneCocycle G M).defect g k = 1 :=
  (rfl)

/-- The `1`-cocycle `(f, 1)` of a cocycle `f` of `G` with values in `H`. -/
def ofCocycle (f : Cocycle G H) : OneCocycle G M where
  cochain := f
  defect _ _ := 1
  continuous_cochain := f.continuous
  continuous_defect := continuous_const
  boundary_defect g k := by simp [f.apply_mul]
  defect_mul _ _ _ := by simp

@[simp]
theorem ofCocycle_cochain (f : Cocycle G H) (g : G) :
    (ofCocycle f : OneCocycle G M).cochain g = f g :=
  (rfl)

@[simp]
theorem ofCocycle_defect (f : Cocycle G H) (g k : G) :
    (ofCocycle f : OneCocycle G M).defect g k = 1 :=
  (rfl)

@[simp]
theorem ofCocycle_one : (ofCocycle 1 : OneCocycle G M) = 1 :=
  (rfl)

theorem ofCocycle_injective : Function.Injective (ofCocycle : Cocycle G H → OneCocycle G M) :=
  fun f f' h ↦ Cocycle.ext fun g ↦ by
    simpa only [ofCocycle_cochain] using congrFun (congrArg OneCocycle.cochain h) g

section Subsingleton

variable [Subsingleton T]

/-- For a crossed module `1 → H` with trivial source, the map `G → H` of a `1`-cocycle is a
cocycle of `G` with values in `H`. -/
def toCocycle (z : OneCocycle G M) : Cocycle G H where
  toFun := z.cochain
  continuous_toFun := z.continuous_cochain
  map_mul' g k := by
    rw [← z.boundary_defect_mul, Subsingleton.elim (z.defect g k) 1, _root_.map_one, one_mul]

@[simp]
theorem toCocycle_apply (z : OneCocycle G M) (g : G) : z.toCocycle g = z.cochain g :=
  (rfl)

@[simp]
theorem ofCocycle_toCocycle (z : OneCocycle G M) : ofCocycle z.toCocycle = z :=
  OneCocycle.ext (funext fun g ↦ by rw [ofCocycle_cochain, toCocycle_apply])
    (funext₂ fun _ _ ↦ Subsingleton.elim _ _)

@[simp]
theorem toCocycle_ofCocycle (f : Cocycle G H) : (ofCocycle f : OneCocycle G M).toCocycle = f :=
  Cocycle.ext fun g ↦ by rw [toCocycle_apply, ofCocycle_cochain]

end Subsingleton

section Discrete

variable [DiscreteTopology T] [M.IsEquivariant G]

section Twist

variable [ContinuousMul H] [ContinuousSMul G H]

/-- The **twist** `(g ↦ a⁻¹ * p g * g • a, a⁻¹ • u)` of a `1`-cocycle `(p, u)` by `a : H`. -/
def twist (z : OneCocycle G M) (a : H) : OneCocycle G M where
  cochain g := a⁻¹ * z.cochain g * g • a
  defect g k := M.act a⁻¹ (z.defect g k)
  continuous_cochain := (continuous_const.mul z.continuous_cochain).mul
    (continuous_id.smul continuous_const)
  continuous_defect := z.continuous_defect.const_smul (M.act a⁻¹)
  boundary_defect g k := by
    simp only [boundary_act, z.boundary_defect, smul_mul', smul_inv', smul_smul, inv_inv]
    group
  defect_mul g k l := by
    rw [act_twist_smul_act, ← map_mul, ← map_mul, z.defect_mul]

@[simp]
theorem twist_cochain (z : OneCocycle G M) (a : H) (g : G) :
    (z.twist a).cochain g = a⁻¹ * z.cochain g * g • a :=
  (rfl)

@[simp]
theorem twist_defect (z : OneCocycle G M) (a : H) (g k : G) :
    (z.twist a).defect g k = M.act a⁻¹ (z.defect g k) :=
  (rfl)

@[simp]
theorem twist_one (z : OneCocycle G M) : z.twist 1 = z :=
  OneCocycle.ext (funext fun g ↦ by simp) (funext₂ fun g k ↦ by simp)

/-- Twisting by `a` and then by `b` is twisting by `a * b`. -/
theorem twist_twist (z : OneCocycle G M) (a b : H) : (z.twist a).twist b = z.twist (a * b) :=
  OneCocycle.ext (funext fun g ↦ by simp [smul_mul', mul_assoc])
    (funext₂ fun g k ↦ by simp [MulAut.mul_apply])

/-- Twisting commutes with passing from a cocycle of `H` to a `1`-cocycle of the crossed
module. -/
@[simp]
theorem ofCocycle_twist (f : Cocycle G H) (a : H) :
    (ofCocycle (f.twist a) : OneCocycle G M) = (ofCocycle f).twist a :=
  OneCocycle.ext (funext fun g ↦ by simp) (funext₂ fun g k ↦ by simp)

end Twist

section Gauge

variable [ContinuousMul H] [ContinuousSMul G T] [ContinuousMul G]

/-- The **gauge** `(g ↦ ∂ (v g) * p g, (g, k) ↦ v g * p g • (g • v k) * u g k * (v (g * k))⁻¹)`
of a `1`-cocycle `(p, u)` by a continuous map `v : G → T`, for a crossed module whose action map
`hM` is continuous. -/
def gauge (hM : Continuous fun q : H × T ↦ M.act q.1 q.2) (z : OneCocycle G M) (v : C(G, T)) :
    OneCocycle G M where
  cochain g := M.boundary (v g) * z.cochain g
  defect g k := v g * M.act (z.cochain g) (g • v k) * z.defect g k * (v (g * k))⁻¹
  continuous_cochain := by
    have hv : Continuous fun g ↦ M.boundary (v g) := by
      simpa only [continuousBoundary_apply] using
        (map_continuous M.continuousBoundary).comp' v.continuous
    exact hv.mul z.continuous_cochain
  continuous_defect :=
    (((v.continuous.comp continuous_fst).mul
      (hM.comp₂ (z.continuous_cochain.comp continuous_fst)
        (continuous_fst.smul (v.continuous.comp continuous_snd)))).mul z.continuous_defect).mul
      (v.continuous.comp continuous_mul).inv
  boundary_defect g k := by
    simp only [map_mul, map_inv, boundary_act, z.boundary_defect, smul_mul',
      IsEquivariant.boundary_smul]
    group
  defect_mul g k l := by
    -- The action of `p g * g • p k` is the action of `p (g * k)` conjugated by `u g k`.
    have hc (t : T) : M.act (z.cochain g) (M.act (g • z.cochain k) t) =
        z.defect g k * M.act (z.cochain (g * k)) t * (z.defect g k)⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, ← z.boundary_defect_mul, act_boundary_mul]
    have hu : z.defect g (k * l) =
        (M.act (z.cochain g) (g • z.defect k l))⁻¹ * (z.defect g k * z.defect (g * k) l) :=
      eq_inv_mul_of_mul_eq (z.defect_mul g k l)
    simp only [act_boundary_mul]
    simp only [smul_mul', smul_inv', map_mul, map_inv, IsEquivariant.smul_act, smul_smul, hc, hu]
    group

variable (hM : Continuous fun q : H × T ↦ M.act q.1 q.2)

@[simp]
theorem gauge_cochain (z : OneCocycle G M) (v : C(G, T)) (g : G) :
    (z.gauge hM v).cochain g = M.boundary (v g) * z.cochain g :=
  (rfl)

@[simp]
theorem gauge_defect (z : OneCocycle G M) (v : C(G, T)) (g k : G) :
    (z.gauge hM v).defect g k =
      v g * M.act (z.cochain g) (g • v k) * z.defect g k * (v (g * k))⁻¹ :=
  (rfl)

@[simp]
theorem gauge_one (z : OneCocycle G M) : z.gauge hM 1 = z :=
  OneCocycle.ext (funext fun g ↦ by simp) (funext₂ fun g k ↦ by simp)

/-- Gauging by `w` and then by `v` is gauging by the pointwise product `v * w`. -/
theorem gauge_gauge (z : OneCocycle G M) (v w : C(G, T)) :
    (z.gauge hM w).gauge hM v = z.gauge hM (v * w) :=
  OneCocycle.ext (funext fun g ↦ by simp [mul_assoc]) (funext₂ fun g k ↦ by
    simp only [gauge_defect, gauge_cochain, act_boundary_mul]
    simp only [mul_apply, smul_mul', map_mul, mul_inv_rev]
    group)

variable [ContinuousSMul G H]

/-- A twist after a gauge is a gauge after the twist, by the transported map. -/
theorem twist_gauge (z : OneCocycle G M) (v : C(G, T)) (a : H) :
    (z.gauge hM v).twist a = (z.twist a).gauge hM (M.act a⁻¹ • v) :=
  OneCocycle.ext (funext fun g ↦ by
    simp only [twist_cochain, gauge_cochain, smul_apply, MulAut.smul_def,
      boundary_act, inv_inv]
    group) (funext₂ fun g k ↦ by
    simp only [twist_defect, gauge_defect, twist_cochain, smul_apply,
      MulAut.smul_def, act_twist_smul_act]
    simp only [map_mul, map_inv])

omit [M.IsEquivariant G] [ContinuousMul H] [ContinuousMul G] [ContinuousSMul G H] in
/-- The continuous map `g ↦ s⁻¹ * p g • (g • s)` attached to a `1`-cocycle `(p, u)` and `s : T`,
by which gauging is twisting by the boundary of `s` (`OneCocycle.twist_boundary`). -/
def boundaryGauge (z : OneCocycle G M) (s : T) : C(G, T) where
  toFun g := s⁻¹ * M.act (z.cochain g) (g • s)
  continuous_toFun := continuous_const.mul
    (hM.comp (z.continuous_cochain.prodMk (continuous_id.smul continuous_const)))

omit [M.IsEquivariant G] [ContinuousMul H] [ContinuousMul G] [ContinuousSMul G H] in
@[simp]
theorem boundaryGauge_apply (z : OneCocycle G M) (s : T) (g : G) :
    z.boundaryGauge hM s g = s⁻¹ * M.act (z.cochain g) (g • s) :=
  (rfl)

/-- **Twisting by a boundary is a gauge**: the twist of a `1`-cocycle `(p, u)` by `∂ s` is its
gauge by `g ↦ s⁻¹ * p g • (g • s)`. -/
theorem twist_boundary (z : OneCocycle G M) (s : T) :
    z.twist (M.boundary s) = z.gauge hM (z.boundaryGauge hM s) := by
  refine OneCocycle.ext (funext fun g ↦ ?_) (funext₂ fun g k ↦ ?_)
  · simp only [twist_cochain, gauge_cochain, boundaryGauge_apply, map_mul, map_inv, boundary_act,
      IsEquivariant.boundary_smul]
    group
  · -- The action of `p g * g • p k` is the action of `p (g * k)` conjugated by `u g k`.
    have hc (t : T) : M.act (z.cochain g) (M.act (g • z.cochain k) t) =
        z.defect g k * M.act (z.cochain (g * k)) t * (z.defect g k)⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, ← z.boundary_defect_mul, act_boundary_mul]
    rw [twist_defect, ← map_inv, act_boundary, gauge_defect, boundaryGauge_apply,
      boundaryGauge_apply, boundaryGauge_apply]
    simp only [smul_mul', smul_inv', map_mul, map_inv, IsEquivariant.smul_act, smul_smul, hc]
    group

end Gauge

/-- The **cohomology relation** on `1`-cocycles: `z ≈ z'` when `z'` is the twist of `z` by some
`a : H` followed by the gauge by some continuous `v : G → T`, written by the pointwise formulas of
`OneCocycle.twist` and `OneCocycle.gauge`, which need no continuity hypotheses. -/
instance setoid : Setoid (OneCocycle G M) where
  r z z' := ∃ (a : H) (v : C(G, T)),
    (∀ g, z'.cochain g = M.boundary (v g) * (a⁻¹ * z.cochain g * g • a)) ∧
    ∀ g k, z'.defect g k = v g * M.act (a⁻¹ * z.cochain g * g • a) (g • v k) *
      M.act a⁻¹ (z.defect g k) * (v (g * k))⁻¹
  iseqv := by
    refine ⟨fun z ↦ ⟨1, 1, fun g ↦ by simp, fun g k ↦ by simp⟩, ?_, ?_⟩
    · rintro z z' ⟨a, v, hp, hu⟩
      refine ⟨a⁻¹, (M.act a • v)⁻¹, fun g ↦ ?_, fun g k ↦ ?_⟩
      · rw [hp, boundary_mul_twist_twist]
        simp
      · rw [hp, hu, defect_twist_twist]
        simp
    · rintro z z' z'' ⟨a, v, hp, hu⟩ ⟨b, w, hp', hu'⟩
      refine ⟨a * b, w * M.act b⁻¹ • v, fun g ↦ ?_, fun g k ↦ ?_⟩
      · simp only [mul_apply, smul_apply, MulAut.smul_def]
        rw [hp', hp, boundary_mul_twist_twist]
      · simp only [mul_apply, smul_apply, MulAut.smul_def]
        rw [hu', hp, hu, defect_twist_twist]

theorem equiv_iff {z z' : OneCocycle G M} :
    z ≈ z' ↔ ∃ (a : H) (v : C(G, T)),
      (∀ g, z'.cochain g = M.boundary (v g) * (a⁻¹ * z.cochain g * g • a)) ∧
      ∀ g k, z'.defect g k = v g * M.act (a⁻¹ * z.cochain g * g • a) (g • v k) *
        M.act a⁻¹ (z.defect g k) * (v (g * k))⁻¹ :=
  Iff.rfl

end Discrete

end OneCocycle

section H1

variable [DiscreteTopology T]

variable (G) in
/-- The **degree-one cohomology** `H¹(G, T → H)` of the crossed module `M : T → H`: the
`1`-cocycles up to twists and gauges. It is a pointed set, with base point the class of the
trivial `1`-cocycle. -/
def H1 (M : CrossedModule T H) [M.IsEquivariant G] : Type _ :=
  Quotient (OneCocycle.setoid (G := G) (M := M))

namespace H1

variable {M : CrossedModule T H} [M.IsEquivariant G]

/-- The class of a `1`-cocycle in `H¹(G, T → H)`. -/
def mk (z : OneCocycle G M) : H1 G M :=
  Quotient.mk _ z

theorem mk_surjective : Function.Surjective (mk : OneCocycle G M → H1 G M) :=
  Quotient.mk_surjective

@[elab_as_elim]
theorem induction_on {motive : H1 G M → Prop} (x : H1 G M) (mk : ∀ z, motive (mk z)) :
    motive x :=
  Quotient.inductionOn x mk

/-- Two `1`-cocycles have the same class exactly when the second is, pointwise, a twist followed
by a gauge of the first. -/
theorem mk_eq_mk_iff {z z' : OneCocycle G M} :
    mk z = mk z' ↔ ∃ (a : H) (v : C(G, T)),
      (∀ g, z'.cochain g = M.boundary (v g) * (a⁻¹ * z.cochain g * g • a)) ∧
      ∀ g k, z'.defect g k = v g * M.act (a⁻¹ * z.cochain g * g • a) (g • v k) *
        M.act a⁻¹ (z.defect g k) * (v (g * k))⁻¹ :=
  Quotient.eq.trans OneCocycle.equiv_iff

/-- Define a function on `H¹(G, T → H)` by a function on `1`-cocycles that is constant on
cohomology classes. -/
def lift {B : Sort*} (f : OneCocycle G M → B) (hf : ∀ z z', z ≈ z' → f z = f z') : H1 G M → B :=
  Quotient.lift f hf

@[simp]
theorem lift_mk {B : Sort*} (f : OneCocycle G M → B) (hf : ∀ z z', z ≈ z' → f z = f z')
    (z : OneCocycle G M) : lift f hf (mk z) = f z :=
  (rfl)

/-- A function on `H¹(G, T → H)` is determined by its values on classes of `1`-cocycles, as for
`TauCeti.CrossedModule.H0.lift_unique`. -/
theorem lift_unique {B : Sort*} (f : OneCocycle G M → B) (hf : ∀ z z', z ≈ z' → f z = f z')
    (F : H1 G M → B) (hF : ∀ z, F (mk z) = f z) : F = lift f hf :=
  funext fun x ↦ by
    induction x using induction_on with | mk z => rw [lift_mk]; exact hF z

/-- The base point of `H¹(G, T → H)`, the class of the trivial `1`-cocycle. -/
instance : One (H1 G M) :=
  ⟨mk 1⟩

instance : Inhabited (H1 G M) :=
  ⟨1⟩

theorem one_def : (1 : H1 G M) = mk 1 :=
  (rfl)

@[simp]
theorem mk_one : mk (1 : OneCocycle G M) = 1 :=
  (rfl)

/-- The class of a `1`-cocycle is the base point exactly when a twist followed by a gauge, written
pointwise, makes it trivial. -/
theorem mk_eq_one_iff {z : OneCocycle G M} :
    mk z = 1 ↔ ∃ (a : H) (v : C(G, T)),
      (∀ g, M.boundary (v g) * (a⁻¹ * z.cochain g * g • a) = 1) ∧
      ∀ g k, v g * M.act (a⁻¹ * z.cochain g * g • a) (g • v k) * M.act a⁻¹ (z.defect g k) *
        (v (g * k))⁻¹ = 1 := by
  rw [one_def, mk_eq_mk_iff]
  simp only [OneCocycle.one_cochain, OneCocycle.one_defect]
  exact exists₂_congr fun a v ↦ and_congr (forall_congr' fun g ↦ eq_comm)
    (forall₂_congr fun g k ↦ eq_comm)

/-- A twisted `1`-cocycle has the same class. -/
@[simp]
theorem mk_twist [ContinuousMul H] [ContinuousSMul G H] (z : OneCocycle G M) (a : H) :
    mk (z.twist a) = mk z :=
  (mk_eq_mk_iff.mpr ⟨a, 1, fun g ↦ by simp, fun g k ↦ by simp⟩).symm

/-- A gauged `1`-cocycle has the same class. -/
@[simp]
theorem mk_gauge [ContinuousMul H] [ContinuousSMul G T] [ContinuousMul G]
    (hM : Continuous fun q : H × T ↦ M.act q.1 q.2) (z : OneCocycle G M) (v : C(G, T)) :
    mk (z.gauge hM v) = mk z :=
  (mk_eq_mk_iff.mpr ⟨1, v, fun g ↦ by simp, fun g k ↦ by simp⟩).symm

/-- Two `1`-cocycles have the same class when the second is the gauge of the first by `v`, written
pointwise as in `TauCeti.CrossedModule.OneCocycle.gauge`; unlike `H1.mk_gauge`, this needs no
continuity hypotheses. -/
theorem mk_eq_mk_of_gauge {z z' : OneCocycle G M} (v : C(G, T))
    (hp : ∀ g, z'.cochain g = M.boundary (v g) * z.cochain g)
    (hu : ∀ g k, z'.defect g k = v g * M.act (z.cochain g) (g • v k) * z.defect g k *
      (v (g * k))⁻¹) :
    mk z = mk z' :=
  mk_eq_mk_iff.mpr ⟨1, v, fun g ↦ by simp [hp], fun g k ↦ by simp [hu, M.act.map_one]⟩

/-- The map `H¹(G, H) → H¹(G, T → H)` of pointed sets, `[f] ↦ [(f, 1)]`. -/
def ofH1 : NonabelianH1 G H → H1 G M :=
  NonabelianH1.lift (fun f ↦ mk (OneCocycle.ofCocycle f)) fun f f' h ↦ by
    obtain ⟨a, ha⟩ := Cocycle.equiv_iff.mp h
    exact mk_eq_mk_iff.mpr ⟨a, 1, fun g ↦ by simp [ha], fun g k ↦ by simp⟩

@[simp]
theorem ofH1_mk (f : Cocycle G H) :
    ofH1 (NonabelianH1.mk f) = mk (OneCocycle.ofCocycle f : OneCocycle G M) :=
  NonabelianH1.lift_mk _ _ f

@[simp]
theorem ofH1_one : ofH1 (1 : NonabelianH1 G H) = (1 : H1 G M) := by
  rw [NonabelianH1.one_def, ofH1_mk, OneCocycle.ofCocycle_one, mk_one]

omit [MulDistribMulAction G H] [TopologicalSpace H] [DiscreteTopology T] [M.IsEquivariant G] in
/-- A map `p : G → H` that a continuous `v : G → T` gauges to the trivial `1`-cocycle is the
boundary of the cocycle `g ↦ (v g)⁻¹` of `T`. -/
private theorem exists_boundary_eq_of_gauge_eq_one [ContinuousInv T] {p : G → H} {v : C(G, T)}
    (hp : ∀ g, M.boundary (v g) * p g = 1)
    (hu : ∀ g k, v g * M.act (p g) (g • v k) * (v (g * k))⁻¹ = 1) :
    ∃ w : Cocycle G T, ∀ g, M.boundary (w g) = p g := by
  have hp' (g : G) : p g = M.boundary (v g)⁻¹ := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_right (hp g)
  have hv (g k : G) : v (g * k) = g • v k * v g := by
    have := hu g k
    rw [hp', act_boundary, inv_inv, mul_inv_eq_one] at this
    rw [← this]
    group
  exact ⟨⟨⇑v⁻¹, (v⁻¹).continuous, fun g k ↦ by simp [hv, smul_inv']⟩, fun g ↦ by simp [hp']⟩

/-- **Exactness at `H¹(G, H)`**: a class of `H¹(G, H)` maps to the base point of `H¹(G, T → H)`
exactly when it comes from `H¹(G, T)`. -/
theorem ofH1_eq_one_iff {c : NonabelianH1 G H} :
    ofH1 c = (1 : H1 G M) ↔
      c ∈ Set.range (NonabelianH1.map (ContinuousMonoidHom.id G) M.continuousBoundary
        M.continuousBoundary_smul) := by
  constructor
  · induction c using NonabelianH1.induction_on with | mk f =>
    rw [ofH1_mk, mk_eq_one_iff]
    rintro ⟨a, v, hp, hu⟩
    obtain ⟨w, hw⟩ := exists_boundary_eq_of_gauge_eq_one (p := fun g ↦ a⁻¹ * f g * g • a)
      (fun g ↦ by simpa only [OneCocycle.ofCocycle_cochain] using hp g)
      (fun g k ↦ by
        simpa only [OneCocycle.ofCocycle_cochain, OneCocycle.ofCocycle_defect,
          _root_.map_one, mul_one] using hu g k)
    refine ⟨NonabelianH1.mk w, ?_⟩
    rw [NonabelianH1.map_mk]
    exact (NonabelianH1.mk_eq_mk_iff.mpr ⟨a, fun g ↦ by
      rw [Cocycle.map_apply, continuousBoundary_apply, ContinuousMonoidHom.coe_id, id_eq, hw]⟩).symm
  · rintro ⟨c, rfl⟩
    induction c using NonabelianH1.induction_on with | mk w =>
    rw [NonabelianH1.map_mk, ofH1_mk, mk_eq_one_iff]
    -- The `1`-cocycle `(∂ ∘ w, 1)` is gauged to the trivial one by `g ↦ (w g)⁻¹`.
    refine ⟨1, ⟨fun g ↦ (w g)⁻¹, w.continuous.inv⟩, fun g ↦ by simp, fun g k ↦ ?_⟩
    simp [w.apply_mul]
    group

/-- When `H` is discrete and the boundary is bijective, for instance for the identity crossed
module `H → H`, the pointed set `H¹(G, T → H)` is a single point. -/
theorem subsingleton_of_bijective [DiscreteTopology H] (hM : Function.Bijective M.boundary) :
    Subsingleton (H1 G M) := by
  refine subsingleton_of_forall_eq 1 fun x ↦ ?_
  induction x using induction_on with | mk z =>
  -- Gauging by a lift of `g ↦ (p g)⁻¹` along the boundary makes the `1`-cocycle trivial.
  obtain ⟨e, he, hpe⟩ := exists_continuous_lift hM.surjective z.continuous_cochain.inv
  refine mk_eq_one_iff.mpr ⟨1, ⟨e, he⟩, fun g ↦ by simp [hpe], fun g k ↦ hM.injective ?_⟩
  simp [hpe, z.boundary_defect, smul_inv']
  group

section Subsingleton

variable [Subsingleton T]

/-- For a crossed module `1 → H` with trivial source, `H¹(G, 1 → H)` is `H¹(G, H)`. -/
noncomputable def ofH1Equiv : NonabelianH1 G H ≃ H1 G M :=
  Equiv.ofBijective ofH1 <| by
    refine ⟨fun c c' hcc' ↦ ?_, fun x ↦ ?_⟩
    · induction c using NonabelianH1.induction_on with | mk f =>
      induction c' using NonabelianH1.induction_on with | mk f' =>
      rw [ofH1_mk, ofH1_mk, mk_eq_mk_iff] at hcc'
      obtain ⟨a, v, hp, -⟩ := hcc'
      exact NonabelianH1.mk_eq_mk_iff.mpr ⟨a, fun g ↦ by
        simpa [Subsingleton.elim (v g) 1] using hp g⟩
    · induction x using induction_on with | mk z =>
      exact ⟨NonabelianH1.mk z.toCocycle, by rw [ofH1_mk, OneCocycle.ofCocycle_toCocycle]⟩

@[simp]
theorem ofH1Equiv_apply (c : NonabelianH1 G H) : (ofH1Equiv c : H1 G M) = ofH1 c :=
  Equiv.ofBijective_apply _ _ c

/-- The inverse of `ofH1Equiv` sends the class of a `1`-cocycle to the class of its map
`G → H`. -/
@[simp]
theorem ofH1Equiv_symm_mk (z : OneCocycle G M) :
    ofH1Equiv.symm (mk z) = NonabelianH1.mk z.toCocycle :=
  ofH1Equiv.symm_apply_eq.mpr <| by
    rw [ofH1Equiv_apply, ofH1_mk, OneCocycle.ofCocycle_toCocycle]

end Subsingleton

end H1

end H1

section Extension

variable {M : CrossedModule T H} {Q : Type*} [Group Q] [TopologicalSpace Q]
  [MulDistribMulAction G Q]

/-- The cocycle `g ↦ p (c g)` of `Q` of a `1`-cocycle `(c, u)`, for a continuous `G`-equivariant
homomorphism `p : H →ₜ* Q` that kills the boundary. -/
def OneCocycle.mapCocycle (p : H →ₜ* Q) (hp : ∀ (g : G) (h : H), p (g • h) = g • p h)
    (hpb : ∀ t, p (M.boundary t) = 1) (z : OneCocycle G M) : Cocycle G Q where
  toFun g := p (z.cochain g)
  continuous_toFun := p.continuous.comp z.continuous_cochain
  map_mul' g k := by
    rw [← hp, ← map_mul, ← z.boundary_defect_mul, map_mul, hpb, one_mul]

@[simp]
theorem OneCocycle.mapCocycle_apply (p : H →ₜ* Q) (hp : ∀ (g : G) (h : H), p (g • h) = g • p h)
    (hpb : ∀ t, p (M.boundary t) = 1) (z : OneCocycle G M) (g : G) :
    z.mapCocycle p hp hpb g = p (z.cochain g) :=
  (rfl)

namespace H1

variable [DiscreteTopology T] [M.IsEquivariant G]

/-- The map `H¹(G, T → H) → H¹(G, Q)` of pointed sets, `[(c, u)] ↦ [p ∘ c]`, for a continuous
`G`-equivariant homomorphism `p : H →ₜ* Q` that kills the boundary. -/
def toNonabelianH1 (p : H →ₜ* Q) (hp : ∀ (g : G) (h : H), p (g • h) = g • p h)
    (hpb : ∀ t, p (M.boundary t) = 1) : H1 G M → NonabelianH1 G Q :=
  lift (fun z ↦ NonabelianH1.mk (z.mapCocycle p hp hpb)) fun z z' h ↦ by
    obtain ⟨a, v, hc, -⟩ := OneCocycle.equiv_iff.mp h
    exact NonabelianH1.mk_eq_mk_iff.mpr ⟨p a, fun g ↦ by simp [hc, hp, hpb]⟩

section Map

variable {p : H →ₜ* Q} {hp : ∀ (g : G) (h : H), p (g • h) = g • p h}
  {hpb : ∀ t, p (M.boundary t) = 1}

@[simp]
theorem toNonabelianH1_mk (z : OneCocycle G M) :
    toNonabelianH1 p hp hpb (mk z) = NonabelianH1.mk (z.mapCocycle p hp hpb) :=
  (rfl)

@[simp]
theorem toNonabelianH1_one : toNonabelianH1 p hp hpb (1 : H1 G M) = 1 := by
  rw [one_def, toNonabelianH1_mk, NonabelianH1.one_def]
  exact congrArg NonabelianH1.mk (Cocycle.ext fun g ↦ by simp)

/-- The composite `H¹(G, H) → H¹(G, T → H) → H¹(G, Q)` is the map induced by `p`. -/
@[simp]
theorem toNonabelianH1_ofH1 (c : NonabelianH1 G H) :
    toNonabelianH1 p hp hpb (ofH1 c : H1 G M) =
      NonabelianH1.map (ContinuousMonoidHom.id G) p hp c := by
  induction c using NonabelianH1.induction_on with | mk f =>
  rw [ofH1_mk, toNonabelianH1_mk]
  exact (congrArg NonabelianH1.mk (Cocycle.ext fun g ↦ by
    rw [OneCocycle.mapCocycle_apply, OneCocycle.ofCocycle_cochain]
    exact (Cocycle.map_apply (ContinuousMonoidHom.id G) p _ f g).symm)).trans
    (NonabelianH1.map_mk (ContinuousMonoidHom.id G) p _ f).symm

end Map

section GroupExtension

variable [IsTopologicalGroup H] [ContinuousSMul G H] {p : H →ₜ* Q}

/-- When `1 → T → H → Q → 1` is a short exact sequence of `G`-groups, the map
`H¹(G, T → H) → H¹(G, Q)` is injective. -/
theorem toNonabelianH1_injective (hE : IsGroupExtension G M.continuousBoundary p) :
    Function.Injective (toNonabelianH1 (G := G) (M := M) p hE.map_smul_right
      hE.mulExact.apply_boundary_eq_one) := by
  intro x y hxy
  induction x using induction_on with | mk z =>
  induction y using induction_on with | mk z' =>
  rw [toNonabelianH1_mk, toNonabelianH1_mk, NonabelianH1.mk_eq_mk_iff] at hxy
  obtain ⟨q, hq⟩ := hxy
  simp only [OneCocycle.mapCocycle_apply] at hq
  obtain ⟨a, rfl⟩ := hE.surjective q
  -- Lift `p a = q`. The quotients of `z'.cochain g` by the twist `a⁻¹ * z.cochain g * g • a` lie
  -- in the kernel of `p`, so they are the boundaries of the values of a continuous map
  -- `v : G → T`, which gauges the twist of `z` by `a` into `z'`. The defects then agree because
  -- the boundary is injective.
  obtain ⟨v, hvc, hv⟩ := hE.mulExact.exists_continuous_eq_boundary_mul hE.isEmbedding
    (b := fun g ↦ a⁻¹ * z.cochain g * g • a)
    ((continuous_const.mul z.continuous_cochain).mul (continuous_id.smul continuous_const))
    z'.continuous_cochain (fun g ↦ by simp [hE.map_smul_right, hq g])
  refine mk_eq_mk_iff.mpr ⟨a, ⟨v, hvc⟩, fun g ↦ ?_, fun g k ↦ hE.isEmbedding.injective ?_⟩
  · rw [ContinuousMap.coe_mk, hv]
  · simp only [ContinuousMap.coe_mk, continuousBoundary_apply, map_mul M.boundary,
      map_inv M.boundary, boundary_act]
    simp only [IsEquivariant.boundary_smul, hv, OneCocycle.boundary_defect, smul_mul', smul_inv',
      smul_smul]
    group

/-- When `1 → T → H → Q → 1` is a short exact sequence of `G`-groups and `p` has a continuous
section, for instance when `Q` is discrete, the map `H¹(G, T → H) → H¹(G, Q)` is surjective. -/
theorem toNonabelianH1_surjective [ContinuousMul G]
    (hE : IsGroupExtension G M.continuousBoundary p)
    (hσ : ∃ σ : Q → H, Continuous σ ∧ Function.RightInverse σ p) :
    Function.Surjective (toNonabelianH1 (G := G) (M := M) p hE.map_smul_right
      hE.mulExact.apply_boundary_eq_one) := by
  intro c
  induction c using NonabelianH1.induction_on with | mk f =>
  obtain ⟨σ, hσc, hσp⟩ := hσ
  -- Lift `f` along the section to `σ ∘ f`. The failure of the cocycle identity for `σ ∘ f` lies
  -- in the kernel of `p`, so it is the boundary of a continuous defect `u : G × G → T`, whose
  -- coherence holds because the boundary is injective.
  have hc : Continuous (σ ∘ f) := hσc.comp f.continuous
  obtain ⟨u, huc, hu⟩ := hE.mulExact.exists_continuous_eq_boundary hE.isEmbedding
    (continuous_defect hc) <| map_defect_eq_one p.toMonoidHom hE.map_smul_right
      fun g k ↦ by simp [hσp _, f.apply_mul]
  refine ⟨mk ⟨σ ∘ f, fun g k ↦ u (g, k), hc, huc, fun g k ↦ ?_,
    fun g k l ↦ hE.isEmbedding.injective ?_⟩, ?_⟩
  · rw [← hu, defect_apply]
  · simp only [continuousBoundary_apply, map_mul M.boundary, boundary_act]
    simp only [IsEquivariant.boundary_smul, ← hu, defect_apply, Function.comp_apply, smul_mul',
      smul_inv', smul_smul, mul_assoc g k l]
    group
  · rw [toNonabelianH1_mk]
    exact congrArg NonabelianH1.mk (Cocycle.ext fun g ↦ hσp _)

/-- **The cohomology of the crossed module of a normal subgroup is the cohomology of the
quotient**: when `1 → T → H → Q → 1` is a short exact sequence of `G`-groups and `p` has a
continuous section, for instance when `Q` is discrete, `H¹(G, T → H) ≃ H¹(G, Q)`. -/
noncomputable def equivOfIsGroupExtension [ContinuousMul G]
    (hE : IsGroupExtension G M.continuousBoundary p)
    (hσ : ∃ σ : Q → H, Continuous σ ∧ Function.RightInverse σ p) : H1 G M ≃ NonabelianH1 G Q :=
  Equiv.ofBijective _ ⟨toNonabelianH1_injective hE, toNonabelianH1_surjective hE hσ⟩

@[simp]
theorem equivOfIsGroupExtension_apply [ContinuousMul G]
    (hE : IsGroupExtension G M.continuousBoundary p)
    (hσ : ∃ σ : Q → H, Continuous σ ∧ Function.RightInverse σ p) (x : H1 G M) :
    equivOfIsGroupExtension hE hσ x =
      toNonabelianH1 p hE.map_smul_right hE.mulExact.apply_boundary_eq_one x :=
  (rfl)

end GroupExtension

end H1

end Extension

end CrossedModule

end TauCeti
