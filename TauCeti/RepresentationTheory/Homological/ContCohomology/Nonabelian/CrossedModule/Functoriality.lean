/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.H0
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.H1

/-!
# Functoriality of the continuous cohomology of a crossed module

Let a topological group `G` act on a crossed module `M : T → H` and a topological group `G'` act
on a crossed module `M' : T' → H'`, compatibly with their structures, with `T` and `T'` discrete.
A **compatible pair** is a continuous homomorphism `ψ : G' →ₜ* G` together with a morphism of
crossed modules `f : M.Hom M'` whose components are equivariant along `ψ`:

`f.left (ψ g • t) = g • f.left t` and `f.right (ψ g • h) = g • f.right h`.

For `ψ` the identity this is a `G`-equivariant morphism of crossed modules; for `f` the identity
and `ψ` the inclusion of a subgroup it gives restriction. A compatible pair induces

* a homomorphism `H⁰(G, T → H) →* H⁰(G', T' → H')`, `[(h, u)] ↦ [(f.right h, f.left ∘ u ∘ ψ)]`;
* a map `H¹(G, T → H) → H¹(G', T' → H')` of pointed sets,
  `[(p, u)] ↦ [(f.right ∘ p ∘ ψ, f.left ∘ u ∘ (ψ × ψ))]`, when `f.right` is continuous.

These maps preserve identities and composition, and they commute with the maps of the exact
sequence

`Hᴳ → H⁰(G, T → H) → H¹(G, T) → H¹(G, H) → H¹(G, T → H)`

of `TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/CrossedModule/H0.lean` and
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/CrossedModule/H1.lean`, where
the maps on `H¹(G, T)` and `H¹(G, H)` are those induced on nonabelian cohomology
(`TauCeti.NonabelianH1.map`). This is the functoriality of the cohomology of crossed modules in
both the coefficients and the group, used to compare the cohomology of two crossed modules along a
morphism between them.

## Main definitions

* `TauCeti.CrossedModule.ZeroCocycle.map`: the homomorphism of `0`-cocycles induced by a compatible
  pair.
* `TauCeti.CrossedModule.H0.map`: the homomorphism `H⁰(G, T → H) →* H⁰(G', T' → H')`.
* `TauCeti.CrossedModule.OneCocycle.map`: the map of `1`-cocycles induced by a compatible pair.
* `TauCeti.CrossedModule.H1.map`: the map `H¹(G, T → H) → H¹(G', T' → H')`.

## Main results

* `TauCeti.CrossedModule.H0.map_id`, `TauCeti.CrossedModule.H0.map_map`,
  `TauCeti.CrossedModule.H1.map_id`, `TauCeti.CrossedModule.H1.map_map`: the identity pair induces
  the identity, and the maps induced by compatible pairs compose.
* `TauCeti.CrossedModule.H0.map_ofFixedPoints`, `TauCeti.CrossedModule.H0.toH1_map`,
  `TauCeti.CrossedModule.map_continuousBoundary_map`, `TauCeti.CrossedModule.H1.map_ofH1`: the
  induced maps commute with the maps `Hᴳ → H⁰(G, T → H)`, `H⁰(G, T → H) → H¹(G, T)`,
  `H¹(G, T) → H¹(G, H)` and `H¹(G, H) → H¹(G, T → H)`.
* `TauCeti.CrossedModule.OneCocycle.map_twist`, `TauCeti.CrossedModule.OneCocycle.map_gauge`: the
  map induced on `1`-cocycles sends the twist by `a` to the twist by `f.right a`, and the gauge by
  `v` to the gauge by `f.left ∘ v ∘ ψ`.

## References

* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999),
  §1.1–1.2.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §3.
* M. Kisin, *Mod p points on Shimura varieties of abelian type*, J. Amer. Math. Soc. 30 (2017),
  §3.2.7.
-/

public section

namespace TauCeti

open NonabelianH1

namespace CrossedModule

variable {G T H G' T' H' : Type*} [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
  [Group H] [MulDistribMulAction G T] [MulDistribMulAction G H] [Group G'] [TopologicalSpace G']
  [Group T'] [TopologicalSpace T'] [Group H'] [MulDistribMulAction G' T']
  [MulDistribMulAction G' H'] {M : CrossedModule T H} {M' : CrossedModule T' H'}

section Degree0

namespace ZeroCocycle

variable [DiscreteTopology T] [DiscreteTopology T'] [M.IsEquivariant G] [M'.IsEquivariant G']
  (ψ : G' →ₜ* G) (f : M.Hom M') (hl : ∀ (g : G') (t : T), f.left (ψ g • t) = g • f.left t)
  (hr : ∀ (g : G') (h : H), f.right (ψ g • h) = g • f.right h)

/-- The homomorphism of `0`-cocycles `(h, u) ↦ (f.right h, f.left ∘ u ∘ ψ)` induced by a compatible
pair `(ψ, f)`. -/
def map : ZeroCocycle G M →* ZeroCocycle G' M' where
  toFun z :=
    { elem := f.right z.elem
      cocycle := z.cocycle.map ψ f.continuousLeft (f.continuousLeft_smul hl)
      boundary_cocycle g := by
        simp [f.boundary_left, z.boundary_cocycle, hr] }
  map_one' := ZeroCocycle.ext (map_one f.right) (Cocycle.map_one _ _ _)
  map_mul' _ _ := ZeroCocycle.ext (map_mul f.right _ _) <| Cocycle.ext fun _ ↦ by
    simp only [Cocycle.map_apply, Hom.continuousLeft_apply, mul_cocycle_apply, map_mul,
      Hom.left_act, map_inv f.right]

@[simp]
theorem map_elem (z : ZeroCocycle G M) : (map ψ f hl hr z).elem = f.right z.elem :=
  (rfl)

@[simp]
theorem map_cocycle (z : ZeroCocycle G M) :
    (map ψ f hl hr z).cocycle = z.cocycle.map ψ f.continuousLeft (f.continuousLeft_smul hl) :=
  (rfl)

/-- A compatible pair sends the coboundary of `t` to the coboundary of `f.left t`. -/
@[simp]
theorem map_coboundary [ContinuousSMul G T] [ContinuousSMul G' T'] (t : T) :
    map ψ f hl hr (coboundary G M t) = coboundary G' M' (f.left t) :=
  ZeroCocycle.ext (by simp) (Cocycle.ext fun g ↦ by simp [hl])

/-- The identity pair induces the identity on `0`-cocycles. -/
@[simp]
theorem map_id :
    map (ContinuousMonoidHom.id G) (Hom.id M) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) =
      MonoidHom.id (ZeroCocycle G M) :=
  MonoidHom.ext fun _ ↦ ZeroCocycle.ext (by simp) (Cocycle.ext fun _ ↦ by simp)

/-- Mapping a `0`-cocycle twice agrees with mapping along the composite compatible pair. -/
theorem map_map {G'' T'' H'' : Type*} [Group G''] [TopologicalSpace G''] [Group T'']
    [TopologicalSpace T''] [DiscreteTopology T''] [Group H''] [MulDistribMulAction G'' T'']
    [MulDistribMulAction G'' H''] {M'' : CrossedModule T'' H''} [M''.IsEquivariant G'']
    (ψ' : G'' →ₜ* G') (f' : M'.Hom M'')
    (hl' : ∀ (g : G'') (t : T'), f'.left (ψ' g • t) = g • f'.left t)
    (hr' : ∀ (g : G'') (h : H'), f'.right (ψ' g • h) = g • f'.right h) (z : ZeroCocycle G M) :
    map ψ' f' hl' hr' (map ψ f hl hr z) =
      map (ψ.comp ψ') (f'.comp f) (fun g t ↦ by simp [hl, hl']) (fun g h ↦ by simp [hr, hr'])
        z :=
  ZeroCocycle.ext (by simp) (Cocycle.ext fun _ ↦ by simp)

end ZeroCocycle

namespace H0

variable [DiscreteTopology T] [ContinuousSMul G T] [DiscreteTopology T'] [ContinuousSMul G' T']
  [M.IsEquivariant G] [M'.IsEquivariant G'] (ψ : G' →ₜ* G) (f : M.Hom M')
  (hl : ∀ (g : G') (t : T), f.left (ψ g • t) = g • f.left t)
  (hr : ∀ (g : G') (h : H), f.right (ψ g • h) = g • f.right h)

/-- The homomorphism `H⁰(G, T → H) →* H⁰(G', T' → H')`, `[(h, u)] ↦ [(f.right h, f.left ∘ u ∘ ψ)]`,
induced by a compatible pair `(ψ, f)`. -/
def map : H0 G M →* H0 G' M' :=
  liftHom (mk.comp (ZeroCocycle.map ψ f hl hr)) fun t ↦ by
    rw [MonoidHom.comp_apply, ZeroCocycle.map_coboundary, mk_eq_one_iff]
    exact ⟨f.left t, by simp, by simp⟩

@[simp]
theorem map_mk (z : ZeroCocycle G M) : map ψ f hl hr (mk z) = mk (ZeroCocycle.map ψ f hl hr z) :=
  liftHom_mk _ _ z

/-- The identity pair induces the identity on `H⁰(G, T → H)`. -/
@[simp]
theorem map_id :
    map (ContinuousMonoidHom.id G) (Hom.id M) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) =
      MonoidHom.id (H0 G M) :=
  hom_ext <| MonoidHom.ext fun z ↦ by simp

/-- The maps induced on `H⁰` by compatible pairs compose. -/
theorem map_map {G'' T'' H'' : Type*} [Group G''] [TopologicalSpace G''] [Group T'']
    [TopologicalSpace T''] [DiscreteTopology T''] [Group H''] [MulDistribMulAction G'' T'']
    [MulDistribMulAction G'' H''] [ContinuousSMul G'' T''] {M'' : CrossedModule T'' H''}
    [M''.IsEquivariant G''] (ψ' : G'' →ₜ* G') (f' : M'.Hom M'')
    (hl' : ∀ (g : G'') (t : T'), f'.left (ψ' g • t) = g • f'.left t)
    (hr' : ∀ (g : G'') (h : H'), f'.right (ψ' g • h) = g • f'.right h) (x : H0 G M) :
    map ψ' f' hl' hr' (map ψ f hl hr x) =
      map (ψ.comp ψ') (f'.comp f) (fun g t ↦ by simp [hl, hl']) (fun g h ↦ by simp [hr, hr'])
        x := by
  induction x using induction_on with | mk z =>
  rw [map_mk, map_mk, map_mk, ZeroCocycle.map_map]

/-- The induced map on `H⁰` commutes with the map `Hᴳ →* H⁰(G, T → H)`: it sends the class of a
fixed point `h` of `H` to the class of the fixed point `f.right h` of `H'`. -/
theorem map_ofFixedPoints (h : FixedPoints.subgroup G H) (h' : FixedPoints.subgroup G' H')
    (hh : (h' : H') = f.right h) :
    map ψ f hl hr (ofFixedPoints G M h) = ofFixedPoints G' M' h' := by
  rw [ofFixedPoints_apply, ofFixedPoints_apply, map_mk]
  exact congrArg mk (ZeroCocycle.ext (by simp [hh]) (Cocycle.ext fun g ↦ by simp))

/-- The induced map on `H⁰` commutes with the map `H⁰(G, T → H) → H¹(G, T)` and the map induced on
nonabelian `H¹`. -/
@[simp]
theorem toH1_map (x : H0 G M) :
    toH1 (map ψ f hl hr x) =
      NonabelianH1.map ψ f.continuousLeft (f.continuousLeft_smul hl) (toH1 x) := by
  induction x using induction_on with | mk z =>
  simp

end H0

end Degree0

section Degree1

variable [DiscreteTopology T] [TopologicalSpace H] [TopologicalSpace H'] (ψ : G' →ₜ* G)
  (f : M.Hom M') (hl : ∀ (g : G') (t : T), f.left (ψ g • t) = g • f.left t)
  (hr : ∀ (g : G') (h : H), f.right (ψ g • h) = g • f.right h) (hc : Continuous f.right)

/-- The induced maps on nonabelian `H¹` commute with the maps `H¹(G, T) → H¹(G, H)` given by the
boundaries. -/
theorem map_continuousBoundary_map [DiscreteTopology T'] [M.IsEquivariant G]
    [M'.IsEquivariant G'] (c : NonabelianH1 G T) :
    NonabelianH1.map ψ ⟨f.right, hc⟩ hr
        (NonabelianH1.map (ContinuousMonoidHom.id G) M.continuousBoundary
          M.continuousBoundary_smul c) =
      NonabelianH1.map (ContinuousMonoidHom.id G') M'.continuousBoundary
        M'.continuousBoundary_smul
          (NonabelianH1.map ψ f.continuousLeft (f.continuousLeft_smul hl) c) := by
  induction c using NonabelianH1.induction_on with | mk u =>
  simp only [NonabelianH1.map_mk]
  exact congrArg NonabelianH1.mk (Cocycle.ext fun g ↦ by simp)

namespace OneCocycle

/-- The map of `1`-cocycles `(p, u) ↦ (f.right ∘ p ∘ ψ, f.left ∘ u ∘ (ψ × ψ))` induced by a
compatible pair `(ψ, f)` with `f.right` continuous. -/
def map (z : OneCocycle G M) : OneCocycle G' M' where
  cochain g := f.right (z.cochain (ψ g))
  defect g k := f.left (z.defect (ψ g) (ψ k))
  continuous_cochain := hc.comp (z.continuous_cochain.comp ψ.continuous)
  continuous_defect := continuous_of_discreteTopology.comp
    (z.continuous_defect.comp (ψ.continuous.prodMap ψ.continuous))
  boundary_defect g k := by simp [z.boundary_defect, hr]
  defect_mul g k l := by simpa [hl] using congrArg f.left (z.defect_mul (ψ g) (ψ k) (ψ l))

@[simp]
theorem map_cochain (z : OneCocycle G M) (g : G') :
    (map ψ f hl hr hc z).cochain g = f.right (z.cochain (ψ g)) :=
  (rfl)

@[simp]
theorem map_defect (z : OneCocycle G M) (g k : G') :
    (map ψ f hl hr hc z).defect g k = f.left (z.defect (ψ g) (ψ k)) :=
  (rfl)

/-- A compatible pair sends the trivial `1`-cocycle to the trivial `1`-cocycle. -/
@[simp]
theorem map_one : map ψ f hl hr hc (1 : OneCocycle G M) = 1 := by
  ext <;> simp

/-- A compatible pair commutes with passing from a cocycle of `H` to a `1`-cocycle of the crossed
module. -/
@[simp]
theorem map_ofCocycle (c : Cocycle G H) :
    map ψ f hl hr hc (ofCocycle c) = ofCocycle (c.map ψ ⟨f.right, hc⟩ hr) := by
  ext <;> simp

/-- A compatible pair sends the twist of a `1`-cocycle by `a` to the twist of its image by
`f.right a`. -/
@[simp]
theorem map_twist [DiscreteTopology T'] [M.IsEquivariant G] [M'.IsEquivariant G'] [ContinuousMul H]
    [ContinuousSMul G H] [ContinuousMul H'] [ContinuousSMul G' H'] (z : OneCocycle G M) (a : H) :
    (z.twist a).map ψ f hl hr hc = (z.map ψ f hl hr hc).twist (f.right a) := by
  ext <;> simp [hr]

/-- A compatible pair sends the gauge of a `1`-cocycle by `v` to the gauge of its image by
`f.left ∘ v ∘ ψ`. -/
@[simp]
theorem map_gauge [DiscreteTopology T'] [M.IsEquivariant G] [M'.IsEquivariant G'] [ContinuousMul H]
    [ContinuousSMul G T] [ContinuousMul G] [ContinuousMul H'] [ContinuousSMul G' T']
    [ContinuousMul G'] (hM : Continuous fun q : H × T ↦ M.act q.1 q.2)
    (hM' : Continuous fun q : H' × T' ↦ M'.act q.1 q.2) (z : OneCocycle G M) (v : C(G, T)) :
    (z.gauge hM v).map ψ f hl hr hc =
      (z.map ψ f hl hr hc).gauge hM' ⟨fun g ↦ f.left (v (ψ g)),
        continuous_of_discreteTopology.comp (v.continuous.comp ψ.continuous)⟩ := by
  ext <;> simp [hl]

/-- The identity pair induces the identity on `1`-cocycles. -/
@[simp]
theorem map_id (z : OneCocycle G M) :
    map (ContinuousMonoidHom.id G) (Hom.id M) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (by simpa using continuous_id) z = z := by
  ext <;> simp

/-- Mapping a `1`-cocycle twice agrees with mapping along the composite compatible pair. -/
theorem map_map [DiscreteTopology T'] {G'' T'' H'' : Type*} [Group G''] [TopologicalSpace G'']
    [Group T''] [TopologicalSpace T''] [Group H''] [TopologicalSpace H'']
    [MulDistribMulAction G'' T''] [MulDistribMulAction G'' H''] {M'' : CrossedModule T'' H''}
    (ψ' : G'' →ₜ* G') (f' : M'.Hom M'')
    (hl' : ∀ (g : G'') (t : T'), f'.left (ψ' g • t) = g • f'.left t)
    (hr' : ∀ (g : G'') (h : H'), f'.right (ψ' g • h) = g • f'.right h)
    (hc' : Continuous f'.right) (z : OneCocycle G M) :
    map ψ' f' hl' hr' hc' (map ψ f hl hr hc z) =
      map (ψ.comp ψ') (f'.comp f) (fun g t ↦ by simp [hl, hl']) (fun g h ↦ by simp [hr, hr'])
        (by simpa using hc'.comp hc) z := by
  ext <;> simp

end OneCocycle

namespace H1

variable [DiscreteTopology T'] [M.IsEquivariant G] [M'.IsEquivariant G']

/-- The map `H¹(G, T → H) → H¹(G', T' → H')` of pointed sets,
`[(p, u)] ↦ [(f.right ∘ p ∘ ψ, f.left ∘ u ∘ (ψ × ψ))]`, induced by a compatible pair `(ψ, f)` with
`f.right` continuous. -/
def map : H1 G M → H1 G' M' :=
  lift (fun z ↦ mk (z.map ψ f hl hr hc)) fun z z' h ↦ by
    obtain ⟨a, v, hp, hu⟩ := OneCocycle.equiv_iff.mp h
    refine mk_eq_mk_iff.mpr ⟨f.right a, ⟨fun g ↦ f.left (v (ψ g)),
      continuous_of_discreteTopology.comp (v.continuous.comp ψ.continuous)⟩, fun g ↦ ?_,
      fun g k ↦ ?_⟩
    · simp [hp, hr]
    · simp [hu, hl, hr]

@[simp]
theorem map_mk (z : OneCocycle G M) : map ψ f hl hr hc (mk z) = mk (z.map ψ f hl hr hc) :=
  lift_mk _ _ z

/-- The map induced by a compatible pair preserves the base point. -/
@[simp]
theorem map_one : map ψ f hl hr hc (1 : H1 G M) = 1 := by
  rw [one_def, map_mk, OneCocycle.map_one, mk_one]

/-- The identity pair induces the identity on `H¹(G, T → H)`. -/
@[simp]
theorem map_id :
    map (ContinuousMonoidHom.id G) (Hom.id M) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (by simpa using continuous_id) = (id : H1 G M → H1 G M) := by
  funext x
  induction x using induction_on with | mk z =>
  rw [map_mk, id_eq, OneCocycle.map_id]

/-- The maps induced on `H¹` by compatible pairs compose. -/
theorem map_map {G'' T'' H'' : Type*} [Group G''] [TopologicalSpace G''] [Group T'']
    [TopologicalSpace T''] [DiscreteTopology T''] [Group H''] [TopologicalSpace H'']
    [MulDistribMulAction G'' T''] [MulDistribMulAction G'' H''] {M'' : CrossedModule T'' H''}
    [M''.IsEquivariant G''] (ψ' : G'' →ₜ* G') (f' : M'.Hom M'')
    (hl' : ∀ (g : G'') (t : T'), f'.left (ψ' g • t) = g • f'.left t)
    (hr' : ∀ (g : G'') (h : H'), f'.right (ψ' g • h) = g • f'.right h)
    (hc' : Continuous f'.right) (x : H1 G M) :
    map ψ' f' hl' hr' hc' (map ψ f hl hr hc x) =
      map (ψ.comp ψ') (f'.comp f) (fun g t ↦ by simp [hl, hl']) (fun g h ↦ by simp [hr, hr'])
        (by simpa using hc'.comp hc) x := by
  induction x using induction_on with | mk z =>
  rw [map_mk, map_mk, map_mk, OneCocycle.map_map]

/-- The induced map on `H¹(G, T → H)` commutes with the map `H¹(G, H) → H¹(G, T → H)` and the map
induced on nonabelian `H¹`. -/
@[simp]
theorem map_ofH1 (c : NonabelianH1 G H) :
    map ψ f hl hr hc (ofH1 c) = ofH1 (NonabelianH1.map ψ ⟨f.right, hc⟩ hr c) := by
  induction c using NonabelianH1.induction_on with | mk u =>
  simp

end H1

end Degree1

end CrossedModule

end TauCeti
